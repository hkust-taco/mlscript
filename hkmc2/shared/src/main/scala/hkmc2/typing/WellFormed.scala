package hkmc2
package typing
package logicsub

import hkmc2.utils.*, shorthands.*
import semantics.{Term, TypeAliasSymbol, VarSymbol}
import scala.collection.mutable
import utils.*
import Message.MessageContext

/** Checks the positive and negative well-formedness judgments for a written
  * type. Its uses can supply a value and its definition can demand one, so
  * both judgments apply, including inside parameter types and bounds.
  *
  * Only Boolean combinations join the summaries of their operands. A tag
  * or other runtime pattern is neutral. Variables, general functions and
  * constrained class instances contribute the atoms below. Keep the atoms
  * until their last enclosing combination so an intervening union or
  * intersection cannot hide a conflict. */
private[logicsub] final class WellFormed(prim: PrimCtx, facts: StructuralFacts):
  private object Variable
  private type Atom = Variable.type | ClassLikeType
  private type Summary = Vector[Atom]

  private lazy val emptyInput = prim.tupTy(Bot :: Nil)
  private lazy val checked = mutable.HashSet.empty[(Identity[ClassLikeType], Identity[ClassLikeType])]
  private lazy val expanding = mutable.HashMap.empty[(ClsTag, ClsTag), (ClassLikeType, ClassLikeType)]

  // A repeated inheritance edge can be ordinary nesting, e.g. Child[Child[X]]
  // against Parent[Parent[Y]]. Distinguish descent into an existing argument
  // from an expansion that keeps generating larger argument types.
  private def descends(parent: ClassLikeType, child: ClassLikeType): Bool =
    val seen = java.util.Collections.newSetFromMap(new java.util.IdentityHashMap[Type, java.lang.Boolean])
    def visit(t: Type): Bool = (t eq child) || seen.add(t) && (t.toBasic match
      case c: ClassLikeType => c.args.exists(a => visit(a.posPart) || visit(a.negPart))
      case Inter(l, r) => visit(l) || visit(r)
      case Union(l, r) => visit(l) || visit(r)
      case _ => false)
    parent.args.exists(a => visit(a.posPart) || visit(a.negPart))

  // An invalid parameter already has a diagnostic. In particular it cannot
  // establish an overlap with the domain of another overload.
  private def failedDomain(t: Type): Bool = t.toBasic match
    case f: ClassLikeType if f.sym === prim.fnSym && f.ov.isDefined =>
      f.args.head.negPart.toBasic match
        case row: ClassLikeType => row.refinement.exists(_._2 === prim.recovery)
        case _ => false
    case _ => false

  private def summary(t: Type): Summary = t.toBasic match
    case _: InfVar => Vector(Variable)
    // A type declaration without a definition has no runtime tag. It
    // admits the same companions as an abstract type parameter.
    case ClassLikeType(sym = tag: NominalTag) if tag.sym.isInstanceOf[TypeAliasSymbol] => Vector(Variable)
    case c: ClassLikeType if c.args.forall(_ === Wildcard.empty) => Vector.empty
    case c: ClassLikeType if c.sym === prim.fnSym && c.ov.isDefined &&
        c.args.head.negPart === emptyInput && c.args(1).posPart === Top && c.args(2).posPart === Bot =>
      Vector.empty
    case c: ClassLikeType => Vector(c)
    case Inter(l, r) => summary(l) ++ summary(r)
    case Union(l, r) => summary(l) ++ summary(r)
    case _ => Vector.empty

  /** Check a maximal Boolean combination, interpreting its leaves once.
    * Keep the summary separate from the simplified type. For example, the
    * inner join in (Any | A) | B simplifies to Any but exposes A. */
  def compose[T >: Type <: TypeArg](root: Term)(leaf: Term => T, combine: (T, T, Bool) => T,
      report: (Term, Message) => Unit): T =
    def loop(term: Term): (T, Summary) = term.withoutCaptures match
      case Term.CompType(l, r, union) =>
        val (a, left) = loop(l)
        val (b, right) = loop(r)
        if a === prim.recovery || b === prim.recovery then prim.recovery -> Vector.empty
        else conflict(left, right, union) match
          case S(reason) =>
            report(term, reason)
            prim.recovery -> Vector.empty
          case N => combine(a, b, union) -> (left ++ right)
      case atom =>
        val t = leaf(term)
        // An inherited parameter is a variable in the declaration even if
        // both of its endpoints happen to be concrete at this use site.
        val atoms = atom match
          case Term.Ref(_: VarSymbol) | Term.SimpleRef(_: VarSymbol) => Vector(Variable)
          case _ => summary(t.posPart)
        if failedDomain(t.posPart) then prim.recovery -> Vector.empty else t -> atoms
    loop(root)._1

  private def conflict(left: Summary, right: Summary, union: Bool): Opt[Message] =
    def compare(a: Atom, b: Atom): Opt[Message] = (a, b) match
      case (Variable, _) | (_, Variable) =>
        if union then S(msg"In a negative union, a type variable can only be combined with a runtime pattern.")
        else S(msg"In a positive intersection, a type variable can only be combined with a runtime pattern.")
      case (x: ClassLikeType, y: ClassLikeType) =>
        val xf = x.sym === prim.fnSym
        val yf = y.sym === prim.fnSym
        if xf != yf then N
        else if union then
          if xf then S(msg"A negative union cannot contain two general function types.")
          // A nominal constructor supplies its own runtime discriminator,
          // as in the paper's annotated union. Distinct tags such as Success
          // and Failure can carry separate payloads. Erased arguments alone
          // cannot distinguish two applications of Box.
          else if x.sym.isDisjointFrom(y.sym) then N
          else S(msg"Class types with constrained arguments in a negative union must have disjoint runtime tags.")
        else if xf then
          def domain(f: ClassLikeType) = f.ov.fold[Type](Top)(i => f.args(i).negPart.discriminator)
          if disjoint(domain(x), domain(y)) then N
          else S(msg"Intersected function types must have disjoint parameter patterns.")
        else
          // Intersecting views of the same declaration meets their outputs
          // and joins their inputs. Align inherited slots before comparing.
          val key = new Identity(x) -> new Identity(y)
          if checked(key) then N else
            val result =
              if x.sym === y.sym then slots(x, y)
              else if x.sym.isStrictSubtagOf(y.sym) then inherited(x, y)
              else if y.sym.isStrictSubtagOf(x.sym) then inherited(y, x)
              else N
            if result.isEmpty then checked += key
            result

    def inherited(child: ClassLikeType, parent: ClassLikeType): Opt[Message] =
      val edge = child.sym -> parent.sym
      expanding.get(edge) match
        // Every visit checks all the other slots. Repeating the same pair
        // creates no new obligation, even if projection rebuilt the nodes.
        case S((x, y)) if x === child && y === parent => N
        case S((x, y)) if !descends(x, child) && !descends(y, parent) =>
          S(msg"Cannot check an intersection with expanding recursive parent arguments.")
        case prior =>
          expanding.update(edge, child -> parent)
          val view = child.atAncestor(parent.sym, checkingHeader = true).get
          val result = slots(view, parent)
          expanding.updateWith(edge)(_ => prior)
          result

    def slots(a: ClassLikeType, b: ClassLikeType): Opt[Message] =
      // Missing slots impose no restriction on either endpoint.
      a.args.iterator.zip(b.args.iterator).flatMap: (x, y) =>
        conflict(summary(x.posPart), summary(y.posPart), false).orElse:
          conflict(summary(x.negPart), summary(y.negPart), true)
      .nextOption()

    if left.isEmpty || right.isEmpty then N
    else left.iterator.flatMap(a => right.iterator.flatMap(b => compare(a, b))).nextOption()

  private def disjoint(a: Type, b: Type): Bool =
    facts.apart(a, b) || facts.below(a, Bot) || facts.below(b, Bot) ||
      ((a.toBasic, b.toBasic) match
        case (x: ClassLikeType, y: ClassLikeType) =>
          x.refinement.exists((l, t) => y.fieldsByLabel.get(l).exists(separateTags(t, _)))
        case _ => false)

  // Parameter discriminators are Boolean formulas over runtime tags. A
  // witness either matches no mentioned tag or has a most specific one.
  // Test those possibilities directly rather than distributing intersections
  // of unions into an exponentially large normal form. Bool has no residual
  // values once its two literals have been tested.
  private def separateTags(a: Type, b: Type): Bool =
    val tags = mutable.HashSet.empty[ClsTag]
    def collect(t: Type): Unit = t.toBasic match
      case Union(l, r) =>
        collect(l)
        collect(r)
      case Inter(l, r) =>
        collect(l)
        collect(r)
      case Neg(n) => collect(n)
      case c: ClassLikeType if prim.isBool(c) => prim.boolCases.foreach(lit => tags += lit.sym)
      case c: ClassLikeType => tags += c.sym
      case _ => ()
    def possible(tag: Opt[ClsTag], t: Type, positive: Bool): Bool = t.toBasic match
      case Top => positive
      case Bot => !positive
      case Neg(n) => possible(tag, n, !positive)
      case Union(l, r) =>
        if positive then possible(tag, l, true) || possible(tag, r, true)
        else possible(tag, l, false) && possible(tag, r, false)
      case Inter(l, r) =>
        if positive then possible(tag, l, true) && possible(tag, r, true)
        else possible(tag, l, false) || possible(tag, r, false)
      case c: ClassLikeType =>
        // An incomplete hierarchy may leave incomparable tags overlapping.
        // A strict descendant, however, has its own more specific test.
        if positive then tag.exists(k => !k.isDisjointFrom(c.sym) && !c.sym.isStrictSubtagOf(k))
        else !tag.exists(_.isSubtagOf(c.sym))
      case _: InfVar => true
    def overlap(tag: Opt[ClsTag]): Bool = possible(tag, a, true) && possible(tag, b, true)
    if overlap(N) then false else
      collect(a)
      collect(b)
      !tags.exists(k => overlap(S(k)))
