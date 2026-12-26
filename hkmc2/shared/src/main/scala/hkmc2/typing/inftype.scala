package hkmc2
package typing
package logicsub

import hkmc2.utils.*, shorthands.*
import syntax.*
import semantics.*, semantics.Term.*
import utils.*
import scala.collection.mutable.{Set => MutSet}
import scala.collection.immutable.BitSet
import Elaborator.State


sealed abstract class InfType:
  def lvl: Int
  def show(using DisplayScope, InfCtx, Raise): Str
  def showDbg: Str

/** A synthesized value (or latent effect) available when its domain is
  * inhabited. It occurs only in positive, synthesized positions. A consumer
  * checking an upper bound can observe it directly as a guarded comparison.
  * A consumer requiring an ordinary type can name it by its least upper
  * approximation, exactly as for an application through an unknown function. */
private[logicsub] final case class WhenInhabited[+A <: InfType](domain: CallDomain, value: A) extends InfType:
  def lvl: Int = domain.types.foldLeft(value.lvl)((l, t) => l.max(t.lvl))
  private def render(showType: Type => Str, post: Str): Str =
    val ds = domain.types.map(showType).toList
    val inputs = if ds.lengthIs == 1 then ds.head else ds.mkString("(", ", ", ")")
    s"whenInhabited($inputs, $post)"
  def show(using DisplayScope, InfCtx, Raise): Str =
    if summon[DisplayScope].receivers.internal.isEmpty then PrettyPrinter.guardedResult(this)
    else if domain.isEmpty then value.show
    else render(_.show, value.show)
  def showDbg: Str = render(_.showDbg, value.showDbg)

  def assuming(live: CallDomain): WhenInhabited[A] =
    if domain.isEmpty || live.isEmpty then this else copy(domain = domain.assuming(live))

private[logicsub] object WhenInhabited:
  def always[A <: InfType](value: A): WhenInhabited[A] = WhenInhabited(CallDomain.always, value)

  def result[A >: Bot.type <: InfType](domain: CallDomain, value: A): WhenInhabited[A] =
    if domain.isEmpty || value == Bot then always(value)
    else if domain.contains(Bot) then always(Bot)
    else value match
      // Whenever the result itself has a value, its required components do
      // too. This includes whenInhabited(X, X) and products containing X.
      case t: Type => WhenInhabited(domain, value).assuming(CallDomain.of(Iterator.single(t)))
      case _ => WhenInhabited(domain, value)


  /** Discharge statically known guards after renaming or simplifying a
    * higher-rank result kept outside the monomorphic constraint graph. */
  def mapped(w: WhenInhabited[InfType], domain: Type => Type, value: InfType): InfType =
    val res = result(CallDomain.of(w.domain.types.map(domain)), value)
    if res.domain.isEmpty then res.value else res

sealed trait TypeArg:
  def lvl: Int
  def show(using DisplayScope, InfCtx, Raise): Str
  def showDbg: Str
  def & (that: TypeArg): TypeArg = (this, that) match
    case (Wildcard(in1, out1), Wildcard(in2, out2)) => Wildcard(in1 | in2, out1 & out2)
    case (ty: Type, Wildcard(in2, out2)) => Wildcard(ty | in2, ty & out2)
    case (Wildcard(in1, out1), ty: Type) => Wildcard(in1 | ty, out1 & ty)
    case (ty1: Type, ty2: Type) => ty1 & ty2
  def | (that: TypeArg): TypeArg = (this, that) match
    case (Wildcard(in1, out1), Wildcard(in2, out2)) => Wildcard(in1 & in2, out1 | out2)
    case (ty: Type, Wildcard(in2, out2)) => Wildcard(ty & in2, ty | out2)
    case (Wildcard(in1, out1), ty: Type) => Wildcard(in1 & ty, out1 | ty)
    case (ty1: Type, ty2: Type) => ty1 | ty2
  def posPart: Type = this match
    case Wildcard(_, out) => out
    case ty: Type => ty
  def negPart: Type = this match
    case Wildcard(in, _) => in
    case ty: Type => ty

object TypeArg:
  /** Expands a plain type argument using the parameter's default projection.
    * Explicit intervals and constructor specializations supply their own
    * endpoints. The default imposes no restriction on the class body. */
  def forParameter(variance: Opt[Bool], input: => Type, output: => Type): TypeArg = variance match
    case Some(true) => Wildcard.out(output)
    case Some(false) => Wildcard.in(input)
    case None =>
      val in = input
      val out = output
      if in eq out then in else Wildcard(in, out)

case class Wildcard(in: Type, out: Type) extends TypeArg:
  lazy val lvl = in.lvl.max(out.lvl)
  def show(using DisplayScope, InfCtx, Raise): Str = in match
    case `out` => in.show
    case Bot =>
      out match
        case Top => "?"
        case _ => s"out ${out.show}"
    case _ =>
      out match
        case Top => s"in ${in.show}"
        case _ => s"in ${in.show} out ${out.show}"
  def showDbg: Str = s"in ${in.showDbg} out ${out.showDbg}"

object Wildcard:
  def in(ty: Type) = Wildcard(ty, Top)
  def out(ty: Type) = Wildcard(Bot, ty)
  def empty = Wildcard(Bot, Top)

/** A function's quantified type before simplification and the scheme used by its callers.
  * Each surviving quantified variable has a fresh counterpart in the stored scheme. */
private[logicsub] final case class InferredSignature(raw: PolyType, scheme: PolyType, freshened: Map[InfVar, InfVar])

/** A declaration's simplified scheme with its source and generalization
  * stages available for inspection. An alias may share the same scheme,
  * so only the defining statement should report it. */
private[logicsub] final class DefinitionScheme(val origin: TermDefinition, val signature: InferredSignature)
  extends PolyType(signature.scheme.tvs, signature.scheme.outer, signature.scheme.xbds, signature.scheme.body)

/** Constructor variables before freshening are also the variables in the
  * class body. A complete interface must use that one set of binders. */
private[logicsub] final class ConstructorScheme(val original: PolyType, staged: PolyType)
  extends PolyType(staged.tvs, staged.outer, staged.xbds, staged.body)

case class PolyType(tvs: Ls[InfVar], outer: Opt[InfVar], xbds: Ls[SubOr], body: InfType) extends InfType:
  /** Quantify each variable at the first list that needs it. Reusing a
    * partial constructor must preserve earlier arguments while giving
    * each later call fresh inputs and a fresh result. Follow bounds too,
    * since an earlier argument can constrain a variable in a later list. */
  private[logicsub] def stageConstructor(explicitCount: Int)(using InfCtx): PolyType =
    val scheme = this
    if scheme.tvs.isEmpty then return scheme
    val variables = scheme.tvs.toSet
    val stages = scala.collection.mutable.HashMap.empty[InfVar, Int]
    object Collect extends BoundTraverser:
      var index = 0
      override def visitVariable(v: InfVar): Unit =
        if variables(v) then
          stages(v) = index
          super.visitVariable(v)
      @scala.annotation.tailrec def scan(t: InfType): Unit = t match
        case PolyFunType(args, next: PolyFunType, _, _) =>
          args.foreach(visitType)
          index += 1
          scan(next)
        case _ => ()
    // Written arguments belong to the class, even when their first
    // occurrence is in a later parameter or in the latent effect.
    scheme.tvs.iterator.take(explicitCount).foreach(Collect.visitType)
    scheme.xbds.foreach(Collect.visitBound)
    Collect.scan(scheme.body)
    val groups = scheme.tvs.groupBy(v => stages.getOrElse(v, Collect.index))
    def nested(t: InfType, index: Int): InfType = t match
      case fn @ PolyFunType(ret = next: PolyFunType) =>
        val result = nested(next, index + 1)
        val body = groups.get(index + 1) match
          case S(vs) => PolyType(vs, N, Nil, result)
          case N => result
        fn.copy(ret = body)
      case _ => t
    scheme.copy(tvs = groups.getOrElse(0, Nil), body = nested(scheme.body, 0))

  lazy val lvl = (body :: tvs).map(_.lvl).max
  def show(using DisplayScope, InfCtx, Raise) = quantify((body.show, Nil))
  private[logicsub] def quantify(renderBody: DisplayScope ?=> (Str, Ls[Str]))(using scope: DisplayScope, ctx: InfCtx, raise: Raise): Str =
    given DisplayScope = scope.nest
    val lst = (outer match {
      case S(outer) =>
        val op = outer.show
        (if op === "outer" then op else s"outer $op") :: Nil
      case N => Nil
    }) ++ tvs.map(_.show)
    val (rendered, extra) = renderBody
    s"[${(lst ::: extra).mkString(", ")}] -> $rendered"
  def showDbg = s"[${(outer.toList ++ tvs).map(_.showDbg).mkString(", ")}] -> ${body.showDbg}"

/** The arities callers can supply and the positions an implementation
  * may leave unbound. Droppability never shortens the caller's tuple. */
private[hkmc2] final case class FunctionParams(arity: TupleArity, droppable: BitSet):
  // Only a suffix can be omitted. This lower bound must survive forwarding
  // through another callback type, whose implementation may already have
  // omitted that suffix. A non-droppable rest or trailing position can
  // occur arbitrarily far to the right and requires unbounded capacity.
  private val minBindings =
    var n = arity.slots
    while n > 0 && droppable(n - 1) do n -= 1
    if n > arity.leading then Int.MaxValue else n

  /** Whether an implementation with these parameters can serve the expected
    * callback at every call arity. A bounded arrow promises to ignore all
    * surplus arguments, even when passed on to a wider callback. A rest or
    * an extra optional parameter would observe those arguments. Conversely,
    * a shorter implementation may omit only a droppable suffix. */
  def implements(expected: FunctionParams): Bool =
    arity.required <= expected.arity.required &&
      (expected.arity.hasRest || !arity.hasRest && arity.leading <= expected.arity.leading) &&
      minBindings >= expected.minBindings

  def render(i: Int, arg: Str): Str = if droppable(i) then s"drop $arg" else arg

private[hkmc2] object FunctionParams:
  def fixed(n: Int): FunctionParams = FunctionParams(TupleArity.fixed(n), BitSet.empty)

  def apply(ps: ParamList): FunctionParams =
    FunctionParams(TupleArity(ps), BitSet.empty ++ (ps.allParams.iterator.zipWithIndex.collect:
      case (p, i) if p.flags.droppable => i))

  def apply(fields: Ls[Elem]): FunctionParams =
    val (leading, rest) = fields.span(_.isInstanceOf[Fld])
    val flags = leading.collect { case field: Fld => field.flags }
    val arity = TupleArity(FldFlags.requiredPrefixLength(flags), leading.length, rest.nonEmpty, rest.drop(1).length)
    val drops = BitSet.empty ++ (fields.iterator.zipWithIndex.collect:
      case (field: Fld, i) if field.flags.droppable => i
      case (spd: Spd, i) if spd.droppable => i)
    FunctionParams(arity, drops)

/** The discriminating type argument of an overloaded arrow and the
  * parameter layout retained when the arrow enters the subtype solver. */
private[hkmc2] enum Overload(val index: Int, val params: FunctionParams):
  case Signature(layout: FunctionParams) extends Overload(0, layout)
  case Application(count: Int) extends Overload(0, FunctionParams.fixed(count))

  /** An application through an inference variable demands a call at one
    * exact arity. It supplies every position, including droppable ones.
    * Only a callback signature asks which positions the callee may ignore. */
  def implements(target: Overload): Bool = target match
    case Application(_) => params.arity == target.params.arity
    case Signature(expected) => params.implements(expected)

/** An arrow with one type per parameter position. A rest position holds
  * the element type accepted at each repetition. Its local binding receives
  * the collected array. An optional parameter already includes null. */
case class PolyFunType(args: Ls[InfType], ret: InfType, eff: Type, params: FunctionParams) extends InfType:
  def arity: TupleArity = params.arity
  require(arity.slots == args.length)
  lazy val lvl = (ret :: eff :: args).iterator.map(_.lvl).max
  /** Only required positions must be inhabited for some call to be possible.
    * A rest parameter with element type Nothing can receive an empty array. */
  def requiredInputs: Iterator[InfType] =
    arity.requiredInputs(args)
  /** Specialize a direct call to its argument count. Reserve the trailing
    * arguments before filling optional positions and the intervening rest.
    * The resulting layout describes this call only. Using it as a first-class
    * function type could hide parameters that observe surplus arguments. */
  def atArity(n: Int): Opt[PolyFunType] =
    if !arity.accepts(n) then N
    else if arity.fixed then S(this)
    else
      val left = arity.leadingCount(n)
      val expanded = if !arity.hasRest then args.take(left) else
        val rest = args.drop(arity.leading)
        args.take(left) ::: List.fill(n - left - arity.trailing)(rest.head) ::: rest.tail
      S(copy(args = expanded, params = FunctionParams.fixed(n)))
  private[logicsub] def renderArgs(render: InfType => Str): Iterator[Str] =
    if arity.fixed && params.droppable.isEmpty then args.iterator.map(render) else
      args.iterator.zipWithIndex.map: (arg, i) =>
        val text =
          if arity.hasRest && i == arity.leading then s"...Array[${render(arg)}]"
          else if i < arity.leadingRequired || i >= arity.leading then render(arg) else
            // The optional marker already includes the null added by elaboration.
            val base = arg match
              case Union(t, ClassLikeType(sym = tag: LiteralTag)) if tag.sym.lit == Tree.UnitLit(true) => t
              case t => t
            base match
              case _: InfVar | Top | Bot | ClassLikeType(args = Nil, refinement = Nil) => s"${render(base)}?"
              case _ => s"(${render(base)})?"
        params.render(i, text)
  def show(using DisplayScope, InfCtx, Raise) =
    showArrow(renderArgs(_.show), ret.show, eff)
  def showDbg = s"(${renderArgs(_.showDbg).mkString(", ")}) ->{${eff.showDbg}} ${ret.showDbg}"

private[logicsub] def showArrow(args: Iterator[Str], ret: => Str, eff: Type)(using DisplayScope, InfCtx, Raise): Str =
  val params = args.mkString("(", ", ", ")")
  val effect = if eff.toBasic === Bot then "" else s"{${eff.show}}"
  s"$params ->$effect $ret"

private[logicsub] enum TypePrecedence:
  case Arrow, Union, Inter, Neg, Atom

sealed abstract class Type extends InfType with TypeArg:
  lazy val lvl = toBasic match
    case ClassLikeType(name, targs, refinement, _,_) =>
      val args = targs.iterator
      val refine = refinement.iterator.map(_._2)
      (args.map(_.lvl) ++ refine.map(_.level)).maxOption.getOrElse(0)
    case InfVar(lvl, _, _) => lvl
    case Top | Bot => 0
    case Union(lhs, rhs) => lhs.lvl.max(rhs.lvl)
    case Inter(lhs, rhs) => lhs.lvl.max(rhs.lvl)
    case Neg(ty) => ty.lvl
  def show(using DisplayScope, InfCtx, Raise): Str = showAt(TypePrecedence.Arrow)
  private[logicsub] def showAt(precedence: TypePrecedence)(using DisplayScope, InfCtx, Raise): Str =
    val out = new StringBuilder
    def append(t: Type, enclosing: TypePrecedence): Unit =
      def group(prec: TypePrecedence)(write: => Unit): Unit =
        val parens = prec.ordinal < enclosing.ordinal
        if parens then out += '('
        write
        if parens then out += ')'
      def infix(l: Type, op: Str, r: Type, prec: TypePrecedence): Unit = group(prec):
        append(l, prec)
        out ++= op
        append(r, prec)
      summon[DisplayScope].receivers.resolve(t.toBasic) match
        case Union(l, r) => infix(l, " | ", r, TypePrecedence.Union)
        case Inter(l, r) => infix(l, " & ", r, TypePrecedence.Inter)
        case Neg(n) =>
          out += '¬'
          append(n, TypePrecedence.Neg)
        // Arrow notation expresses the input's lower bound and the result's and
        // effect's upper bounds. Other intervals need explicit Function arguments.
        case ArrowType(fields, ret, eff, overload) =>
          group(TypePrecedence.Arrow):
            val args = fields.iterator.zipWithIndex.map((field, i) => overload.params.render(i, field._2.show))
            out ++= showArrow(args, ret.show, eff)
        case TupleType(fields) =>
          fields.iterator.map(_._2.show).addString(out, "[", ", ", "]")
        case instance @ ClassLikeType(sym = name, args = slots) =>
          val members = summon[DisplayScope].receivers.members(instance)
          // Structural records print as intersections. A refinement of a
          // nominal class binds directly to its application.
          val structural = name === summon[InfCtx].prim.objSym
          group(if structural && members.fields.nonEmpty then TypePrecedence.Inter else TypePrecedence.Atom):
            out ++= name.nme
            val args = name match
              case tag: NominalTag if tag.anonymous.isDefined && summon[DisplayScope].receivers.internal.isEmpty => slots.take(tag.parentArity)
              case _ => slots
            val unknown = Wildcard.empty
            val visibleCount = if summon[DisplayScope].receivers.internal.isDefined then args.length
              else args.lastIndexWhere(_ != unknown) + 1
            if visibleCount > 0 then
              val params = name match
                case tag: NominalTag =>
                  val decl = if tag.anonymous.isDefined then tag.parent else S(tag)
                  decl.iterator.flatMap(_.definition).flatMap(_.tparams)
                case _ => Iterator.empty
              args.iterator.take(visibleCount).map: arg =>
                // T alone would mean out T or in T at a projected parameter.
                // Constructors can also produce an exact argument there.
                if params.hasNext && params.next().vce.isDefined && arg.negPart === arg.posPart then
                  s"in out ${arg.posPart.show}"
                else arg.show
              .addString(out, "[", ", ", "]")
            members.appendTo(out, structural)
        case AliasName(name) => out ++= name.display(_.show)
        case v: InfVar =>
          if !v.isSkolem then out += '\''
          out ++= summon[DisplayScope].names.allocateOrGetName(v.sym, v.sym.hint)
        case Top => out += '⊤'
        case Bot => out += '⊥'
    append(this, precedence)
    out.result()
  def showDbg: Str = toBasic match
    case ClassLikeType(name, targs, refinement, _,_) =>
      val cls = if targs.isEmpty then s"${name.nme}" else s"${name.nme}[${targs.map(_.showDbg).mkString(", ")}]"
      val r = refinement.map((l, t) => t.render(FieldLabel.display(l), (t, _) => t.showDbg, declaration = false)).mkString(", ")
      cls ++ (if refinement.isEmpty then "" else s" & {$r}")
    case v @ InfVar(lvl, sym, isSkolem) =>
      val name = if sym.hint.isEmpty then s"${sym.nme}" else s"${sym.nme}(${sym.hint})"
      if isSkolem then s"${name}${sym.uid}_${lvl}" else s"'${name}${sym.uid}_${lvl}"
    case Union(lhs, rhs) => s"${lhs.parenDbg} | ${rhs.parenDbg}"
    case Inter(lhs, rhs) => s"${lhs.parenDbg} & ${rhs.parenDbg}"
    case Neg(ty) => s"¬${ty.parenDbg}"
    case Top => "⊤"
    case Bot => "⊥"

  protected[logicsub] def parenDbg: Str = toBasic match
    case _: InfVar | _: ClassLikeType | _: Neg | Top | Bot => showDbg
    case _ => s"($showDbg)"

  lazy val toBasic: BasicType
  /** Whether Boolean normalization can expose a variable outside a class or field. */
  lazy val hasSpineVariable: Bool = toBasic match
    case _: InfVar => true
    case Union(a, b) => a.hasSpineVariable || b.hasSpineVariable
    case Inter(a, b) => a.hasSpineVariable || b.hasSpineVariable
    case Neg(t) => t.hasSpineVariable
    case _ => false
  lazy val discriminator = new Discriminator().apply(true)(this).simp
  /** A runtime test must stay variable-free when its enclosing scheme opens.
    * A partial pattern may also mention a locally rigid type parameter. */
  def closedPattern: Bool = lvl === 0 && partialpattern
  // A recursive field can reach this same type while deciding whether it
  // is a finite pattern. AliasScope records that visit before descending.
  // A lazy value here would wait on its own unfinished initialization.
  def partialpattern: Bool = simp match
    case AliasName(name) => name.template.scope.pattern(name)
    case v: InfVar => v.isSkolem
    case Top | Bot => true
    case ClassLikeType(s, args, refine,congr,_) =>
      val p = args.iterator.zip(congr).forall:
        case (t, true) => t.negPart === Bot && t.posPart.partialpattern
        case (t, false) => t === Wildcard.empty
      p && refine.values.forall(f => f.presence || f.strict && f.write.isEmpty && f.read.partialpattern)
    case Union(x,y) => x.partialpattern && y.partialpattern
    case Inter(x,y) => x.partialpattern && y.partialpattern
    case Neg(x) => x.partialpattern

  lazy val simp: BasicType = (toBasic match
    case Union(x,y) => x.simp | y.simp
    case Inter(x,y) => x.simp & y.simp
    case Neg(Union(x,y)) => Neg(x).simp & Neg(y).simp
    case Neg(Inter(x,y)) => Neg(x).simp | Neg(y).simp
    case Neg(Neg(x)) => x.simp
    case Neg(x) => ~x
    case x => x).toBasic

  def disjuncts: Ite[Type] = simp match
    case Union(x,y) => x.disjuncts ++ y.disjuncts
    case x => Ite(x)
  def conjuncts: Ite[Type] = simp match
    case Inter(x,y) => x.conjuncts ++ y.conjuncts
    case x => Ite(x)

  var _dnf: Disj = null
  def toDnf(using TL) = 
    if _dnf eq null then _dnf = NormalForm.dnf(this)
    _dnf

  def |(that: Type): Type = this match
    case Top => this
    case Bot => that
    case _ => that match
      case Top => that
      case Bot => this
      case Union(l, r) => this | l | r
      case _ => if this === that then this else Union(this, that)
  def &(that: Type): Type = this match
    case Top => that
    case Bot => Bot
    case _ => that match
      case Top => this
      case Bot => Bot
      case Inter(l, h) => this & l & h
      case _ => if this === that then this else Inter(this, that)
  def unary_~ : Type = toBasic match
    case Top => Bot
    case Bot => Top
    case Inter(x,y) => ~x | ~y
    case Union(x,y) => ~x & ~y
    case Neg(x) => x
    case _ => Neg(this)

abstract class TypeExt extends Type

sealed abstract class BasicType extends Type:
  lazy val toBasic = this
final case class InfVar(vlvl: Int, sym: InfVarSymbol, isSkolem: Bool) extends BasicType
object Bot extends BasicType
object Top extends BasicType with UniversalType

/** Explicit Any and all absent annotations denote the same universal type.
  * Even inside a record or a conditional constraint, the source location must
  * never distinguish solver keys. Only a diagnostic inspects the declaration. */
private[logicsub] sealed trait UniversalType:
  final override def equals(other: Any): Bool = other.isInstanceOf[UniversalType]
  final override def hashCode: Int = classOf[UniversalType].hashCode

/** The unannotated parameter or result of a signature used without its body.
  * A missing result has no parameter. Keep the public header even when a
  * separate definition supplies an implementation with richer annotations. */
private[logicsub] final class MissingType(val header: TermDefinition, val parameter: Opt[Param])
    extends TypeExt with UniversalType:
  lazy val toBasic: BasicType = Top
  def diagnostic: Message -> Opt[Loc] =
    import Message.MessageContext
    parameter match
      case S(p) => msg"Parameter '${p.sym.nme}' of '${header.sym.nme}' has no type annotation." -> p.toLoc
      case N => msg"Function '${header.sym.nme}' has no result type annotation." -> header.headerLoc

case class Union(lhs: Type, rhs: Type) extends BasicType
case class Inter(lhs: Type, rhs: Type) extends BasicType
object Inter:
  def apply(lhs: Type, rhs: Type): Type = (lhs, rhs) match
    case (a: ClassLikeType, Neg(b: ClassLikeType)) if a.sym.isDisjointFrom(b.sym) => a
    case (Neg(a: ClassLikeType), b: ClassLikeType) if a.sym.isDisjointFrom(b.sym) => b
    case _ => new Inter(lhs, rhs)
case class Neg(t: Type) extends BasicType

/** Public fields share a structural label. A private field belongs to its
  * declaration, even when a subclass uses the same parameter name. */
type FieldLabel = Tree.Ident | TermSymbol | SymbolKey | InfVarSymbol

object FieldLabel:
  def from(key: MemberKey): FieldLabel = key match
    case name: Str => Tree.Ident(name)
    case symbol: SymbolKey => symbol
  def of(member: TermSymbol): FieldLabel = if member.isPrivate then member else member.id
  def display(label: FieldLabel): Str = label match
    case id: Tree.Ident => id.name
    case key: SymbolKey => s"[${key.name}]"
    case capture: InfVarSymbol => capture.nme
    case member: TermSymbol => member.owner.fold(member.nme)(owner => s"${owner.nme}#${member.nme}")

/** A stored immutable field carries its value type directly. A readable
  * property promises a result only when selection returns. The receiver
  * can exist even when the result is empty. A writable field also
  * requires a storage location that accepts every value of its input type.
  * Even a location with an empty input bound is distinct from a read-only
  * property, since a subsequent refinement may expose a larger input.
  *
  * A `method` is a readable property that a class can implement with a method, as the record
  * type field `f: A -> B` declares. The function that a selection reads from a method does not
  * hold the instance that the selection read it from, so a program can only call the selection.
  * Every other property promises a value that the program can also keep. A method therefore
  * supplies a method only, which every property holding a function supplies (see `provides`). */
type FieldType = Type | Writable | Readable
final case class Readable(result: Type, effect: Type, method: Bool)
final case class Writable(input: Type, output: Type)

object FieldType:
  /** A property test observes the presence of a key before reading its value. */
  val present = Readable(Top, Top, method = false)
  /** Interpret the types accepted and returned by the same location.
    * A projection through a wildcard can give even a plain field annotation
    * two distinct endpoints. */
  def declared(field: RcdField, positive: Bool)(interpret: (Term, Bool) => Type): FieldType =
    field.access match
      case RcdField.Access.Read(effect, _) =>
        Readable(interpret(field.rhs, positive), effect.fold[Type](Bot)(interpret(_, positive)),
          method = field.tsym.defn.exists(_.signatureParams.nonEmpty))
      case RcdField.Access.Stored if !field.tsym.mutable => interpret(field.rhs, positive)
      case RcdField.Access.Stored => field.rhs match
        case WildcardTy(in, out) =>
          Writable(in.fold[Type](Bot)(interpret(_, !positive)), out.fold[Type](Top)(interpret(_, positive)))
        case t => Writable(interpret(t, !positive), interpret(t, positive))

extension (field: FieldType)
  def strict: Bool = !field.isInstanceOf[Readable]
  def presence: Bool = field === FieldType.present
  def readEffect: Type = field match
    case Readable(effect = eff) => eff
    case _ => Bot
  /** Whether the program can only call this property (see `Readable`). */
  def callOnly: Bool = field match
    case r: Readable => r.method
    case _ => false
  def read: Type = field match
    case Readable(result = result) => result
    case Writable(_, output) => output
    case t: Type => t
  def write: Opt[Type] = field match
    case Writable(input, _) => S(input)
    case _ => N
  def level: Int = field match
    case Readable(result = result, effect = eff) => result.lvl.max(eff.lvl)
    case Writable(in, out) => in.lvl.max(out.lvl)
    case t: Type => t.lvl
  def showField(label: FieldLabel, declaration: Bool)(using DisplayScope, InfCtx, Raise): Str =
    field.render(FieldLabel.display(label), (t, prec) => t.showAt(prec), declaration)

  private[logicsub] def render(name: Str, show: (Type, TypePrecedence) => Str, declaration: Bool): Str =
    import TypePrecedence.*
    field match
      case Writable(in, out) =>
        val bounds = if in === out then show(in, TypePrecedence.Union) else s"in ${show(in, Arrow)} out ${show(out, Arrow)}"
        s"mut $name: $bounds"
      case Readable(result, eff, method) =>
        val prefix = if declaration then "fun " else ""
        // The arrows that a reparsed field type writes without parentheses declare a method.
        // The infix ! binds tighter than arrows and Boolean connectives.
        val ty =
          if eff === Bot then show(result, if method then Arrow else TypePrecedence.Union)
          else s"${show(result, Atom)} ! ${show(eff, Atom)}"
        s"$prefix$name: $ty"
      case t: Type =>
        // A stored function must not acquire a method parameter list on reparse.
        val ty = show(t, TypePrecedence.Union)
        s"${if declaration then "val " else ""}$name: $ty"
  def meet(other: FieldType): FieldType =
    val out = field.read & other.read
    (field, other) match
      // A value that one of the two views lets the program keep is no method.
      case (Readable(_, e, m), Readable(_, f, n)) => Readable(out, e & f, m && n)
      case (Writable(x, _), Writable(y, _)) => Writable(x | y, out)
      case (Writable(in, _), _) => Writable(in, out)
      case (_, Writable(in, _)) => Writable(in, out)
      case _ => out
  def provides(target: FieldType): Bool =
    (!target.strict || field.strict) && (target.write.isEmpty || field.write.isDefined) &&
      (target.callOnly || !field.callOnly)
  def belowField(target: FieldType)(below: (Type, Type) => Bool): Bool =
    field.provides(target) && below(field.read, target.read) && below(field.readEffect, target.readEffect) &&
      target.write.forall(in => field.write.exists(below(in, _)))

object ClassLikeType:
  /** Match a structural row against its nominal base, in either order.
    * Both the checker and the interpreter of inherited types need the
    * declaration of each property to determine whether it stores a value. */
  private[logicsub] def intersection(prim: PrimCtx, left: Type, right: Type)
      (refine: (ClassLikeType, ClassLikeType) => Type): Type =
    (AliasName.head(left).toBasic, AliasName.head(right).toBasic) match
      case (base: ClassLikeType, row: ClassLikeType) if row.sym === prim.objSym &&
          base.sym.isSubtagOf(row.sym) && base.ov.isEmpty => refine(base, row)
      case (row: ClassLikeType, base: ClassLikeType) if row.sym === prim.objSym &&
          base.sym.isSubtagOf(row.sym) && base.ov.isEmpty => refine(base, row)
      case _ => left & right

case class ClassLikeType(
  sym: ClsTag, args: Ls[TypeArg],
  refinement: Ls[(FieldLabel, FieldType)],
  congr: Ls[Bool], ov: Opt[Overload]
) extends BasicType:
  lazy val fieldsByLabel = refinement.toMap

  def member(label: FieldLabel): Opt[TermSymbol] = sym match
    case tag: NominalTag => tag.member(label).map(_._2)
    case _ => N

  def declaration(label: FieldLabel): Opt[(TermSymbol, Opt[FieldType])] = sym match
    case tag: NominalTag => tag.property(label, this)
    case _ => N

  /** A nominal annotation forgets the construction's field refinements.
    * Each instance satisfies the unconditional bounds of the declaration
    * that supplies the field, including a declaration on an ancestor. */
  def field(label: FieldLabel, required: FieldType)(using ctx: KCtx, cc: CCtx, tl: TL, raise: Raise): Opt[FieldType] =
    fieldsByLabel.get(label).orElse(declaredField(label, required))

  private def declaredField(label: FieldLabel, required: FieldType)(using ctx: KCtx, cc: CCtx, tl: TL, raise: Raise): Opt[FieldType] =
    val declared = declaration(label)
    declared.flatMap(_._2).orElse:
      // An ancestor's slots can permute, omit or combine the child's type
      // arguments. Project before substituting them into the guarantee.
      def from(tag: NominalTag): Opt[FieldType] = for
        owner <- tag.sym.asClsOrMod
        view <- atAncestor(tag, checkingHeader = false)
        bound <- declared match
          case S((method, _)) if method.k === Fun && !required.strict => ctx match
            // A guard can only inspect a pattern. Testing presence never
            // needs to instantiate the scheme of a method.
            case _ if required.presence => S(FieldType.present)
            case call: InfCtx => cc.methods.read(view, owner, method)(using call, cc)
            case _ => N
          case _ => ctx.receiver(owner).filter(_.hasInput(label)).flatMap(_.guarantee(label, view.args)).orElse:
            // A private field is its own label, which no lookup by name reaches (see NominalTag.member).
            // The constructor guarantees nothing about a private field with a written type, as it
            // infers no type for it. The written type then describes the storage of every instance.
            label match
              case field: TermSymbol => tag.storageType(field, view)
              case _ => N
      yield bound
      val member = label match
        case privateField: TermSymbol => S(privateField)
        case _ => declared.map(_._1)
      member.flatMap(_.owner) match
        case S(owner: BaseTypeSymbol) => from(ctx.prim.classTag(owner))
        case _ => sym match
          case tag: NominalTag => from(tag).orElse:
            // Labels of captured rows are unique to one class. They
            // have no source member and cannot be shadowed by a child.
            if label.isInstanceOf[InfVarSymbol] then
              tag.ancestors.collect { case base: NominalTag => base }.flatMap(from).nextOption()
            else N
          case _ => N

  /** Whether this view imposes no bounds on any argument, as for a runtime tag test. */
  def hasUnrestrictedArguments: Bool = args.forall(_ === Wildcard.empty)
  /** The same inputs as seen by the ancestor declaration. Empty slots describe
    * unrestricted arguments, including erasure-only class patterns.
    * During header validation the checker needs the slot layout itself.
    * Solving additionally requires validation of the inherited arguments. */
  def atAncestor(tag: ClsTag, checkingHeader: Bool): Opt[ClassLikeType] =
    if sym === tag then S(this)
    else if !sym.isStrictSubtagOf(tag) then N
    else
      var result = this
      while result.sym != tag do
        val next = result.sym.parent.get
        val inherited = (result.sym, next) match
          case (child: NominalTag, base: NominalTag) => child.argumentsAtParent(result.args, base, checkingHeader)
          case _ => Nil
        result = ClassLikeType(next, inherited, refinement, inherited.map(_ => false), N)
      S(result)
  /** Checks nominal inclusion, the two endpoints of each argument, and the
    * fields required by the target. The caller supplies the component test. */
  private[logicsub] def belowClass(that: ClassLikeType)(below: (Type, Type) => Bool): Bool =
    // A tag test must not inspect inherited arguments. Proving that C and
    // ~Base[?] are disjoint can itself be part of validating C's Base argument.
    ov.forall(src => that.ov.forall(dst => src.implements(dst))) &&
    (if that.hasUnrestrictedArguments then sym.isSubtagOf(that.sym)
     else atAncestor(that.sym, checkingHeader = false).exists: view =>
       val slots = view.args.padTo(that.args.length, Wildcard.empty)
       slots.length === that.args.length && slots.lazyZip(that.args).forall((x, y) =>
         below(x.posPart, y.posPart) && below(y.negPart, x.negPart))) &&
      that.refinement.forall((l, r) => fieldsByLabel.get(l).exists(_.belowField(r)(below)))

  /** Components that must all have inhabitants for this refined tag to have one.
    * An ordinary type parameter, including a covariant phantom parameter, need
    * not describe a value stored in the object. Only congruent slots count. */
  def strictComponents: Iterator[Type] =
    require(args.length === congr.length)
    refinement.iterator.collect { case (_, f) if f.strict => f.read } ++ args.iterator.zip(congr.iterator).collect:
      case (arg, true) => arg.posPart

  /** Intersects two views at the same declaration. Missing trailing slots are
    * unrestricted. Each input accepted by either view must remain writable,
    * and each output must satisfy both views' read bounds. */
  private[logicsub] def intersectView(that: ClassLikeType): ClassLikeType =
    require(sym === that.sym)
    val count = args.length.max(that.args.length)
    val left = args.padTo(count, Wildcard.empty)
    val right = that.args.padTo(count, Wildcard.empty)
    val slots = left.lazyZip(right).map: (a, b) =>
      if a === b then a else Wildcard(a.negPart | b.negPart, a.posPart & b.posPart)
    val fields = mergeMap(refinement, that.refinement)(_.meet(_))
    val labels = (refinement.iterator ++ that.refinement.iterator).map(_._1).distinct
    val flags = congr.padTo(count, false).lazyZip(that.congr.padTo(count, false)).map(_ || _)
    ClassLikeType(sym, slots, labels.map(l => l -> fields(l)).toList, flags, ov.orElse(that.ov))

  def merge(cs: Ls[ClassLikeType]): Opt[Ls[ClassLikeType]] =
    if cs.exists(_.sym.isDisjointFrom(sym)) then N
    else if cs.contains(this) then S(cs)
    else if cs.exists(c => c.sym === sym && c.ov.isDefined) then S(this :: cs)
    else if cs.exists(_.sym === sym) then
      S(cs.map(c => if c.sym === sym then intersectView(c) else c))
    else
      // A bare ancestor adds no restriction to its descendant. Argument slots
      // of different declarations have distinct meanings (e.g. Parent[Y,X]).
      // Keep constrained ancestor views as separate intersection factors.
      def bare(c: ClassLikeType) = c.hasUnrestrictedArguments && c.refinement.isEmpty
      if bare(this) && cs.exists(_.sym.isStrictSubtagOf(sym)) then S(cs)
      else S(this :: cs.filterNot(c => bare(c) && sym.isStrictSubtagOf(c.sym)))

private final class Discriminator extends TypeMap:
  // A runtime test can inspect the first occurrence of a recursive shape.
  // A back edge contributes no further finite test. Sharing the completed
  // patterns also avoids visiting both halves of a repeated product twice.
  private val patterns = scala.collection.mutable.HashMap.empty[AliasName, Type]
  override def apply(pol: Bool)(t: Type) = t.simp match
    case AliasName(name) if !name.opening => patterns.getOrElse(name, {
      patterns(name) = Top
      val pattern = apply(pol)(name.body)
      patterns(name) = pattern
      pattern
    })
    case _: InfVar => Top
    case c @ ClassLikeType(sym = _: LiteralTag) => c
    case c @ ClassLikeType(s, args, refine,congr,ov) =>
      // A declaration's default projection gives no runtime evidence.
      val a = args.iterator.zip(congr).map:
        case (t, true) => Wildcard.out(apply(pol)(t.posPart)) // TODO
        case _ => Wildcard.empty
      ClassLikeType(s, a.toList, refine.mapValues(f => if f.strict then apply(pol)(f.read) else FieldType.present), congr,ov)
    case t @ Neg(c: ClassLikeType) => if c.closedPattern then t else Top
    case t => super.apply(pol)(t)
