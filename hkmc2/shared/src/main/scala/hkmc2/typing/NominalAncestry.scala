package hkmc2
package typing
package logicsub

import scala.collection.mutable
import codegen.ClassHeader
import semantics.*, Term.*
import utils.*, shorthands.*

/** A type atom and the nominal declarations known to contain its values.
  * An unknown parent or a cycle truncates the chain. Such a chain can witness
  * inclusion, but its missing ancestors cannot prove an exclusion. */
sealed trait ClsTag:
  def nme: Str
  def parent: Opt[NominalTag]
  protected def knownRoot: Bool
  // Interned tags share ancestor sets with their parent. Building them
  // iteratively avoids both a recursive stack and a full copy per subclass.
  private var cached: Opt[(Set[ClsTag], Bool)] = None
  private def chain: (Set[ClsTag], Bool) = cached.getOrElse:
    val path = mutable.ArrayBuffer.empty[ClsTag]
    val index = mutable.HashMap.empty[ClsTag, Int]
    var node: ClsTag = this
    while node.cached.isEmpty && !index.contains(node) && node.parent.isDefined do
      index.update(node, path.length)
      path += node
      node = node.parent.get
    val (prefix, initial) = index.get(node) match
      case Some(start) =>
        val cycle = path.iterator.drop(start).toSet -> false
        path.iterator.drop(start).foreach(_.cached = Some(cycle))
        (start, cycle)
      case None =>
        val current = node.cached.getOrElse(Set.single(node) -> node.knownRoot)
        node.cached = Some(current)
        (path.length, current)
    var result = initial
    var i = prefix
    while i > 0 do
      i -= 1
      val tag = path(i)
      result = (result._1 + tag, result._2)
      tag.cached = Some(result)
    result
  def ancestors: Iterator[ClsTag] = chain._1.iterator.filterNot(_ === this)
  def isSubtagOf(that: ClsTag): Bool = this === that || chain._1.contains(that)
  def isStrictSubtagOf(that: ClsTag): Bool = this != that && isSubtagOf(that)
  def isDisjointFrom(that: ClsTag): Bool =
    if this === that then false
    else (this, that) match
      case (_: LiteralTag, _: LiteralTag) => true
      case _ => chain._2 && that.chain._2 && !isStrictSubtagOf(that) && !that.isStrictSubtagOf(this)

/** Marks a missing type after a diagnostic. This atom has no runtime class
  * and authorizes no dynamic dispatch. In particular, a written dyn or a
  * JavaScript value cannot introduce it. Its unknown ancestry proves neither
  * exclusion from another tag nor emptiness of an intersection. */
private[logicsub] final class RecoveryTag extends ClsTag:
  def nme = "‹error›"
  def parent = N
  protected def knownRoot = false

/** A singleton literal and the narrowest class known to contain it. */
final case class LiteralTag(sym: LitSymbol, parent: Opt[NominalTag]) extends ClsTag:
  def nme = sym.nme
  protected def knownRoot = false

/** A declaration's runtime tag. Parent identity comes from the resolved class
  * header. The source application supplies its type arguments. */
final class NominalTag(val sym: TypeSymbol, prim: PrimCtx) extends ClsTag:
  def nme = sym.nme
  private lazy val definition = sym.defn.collect { case cls: ClassLikeDef => cls }
  private lazy val header = sym match
    case cls: BaseTypeSymbol => cls.irClassHeader.map(_.parent).getOrElse:
      // A separately elaborated prelude can supply a source definition before
      // erasure publishes its header in the current compilation.
      definition match
        case Some(d) if d.ext.isEmpty => ClassHeader.Parent.Root
        case Some(d) => d.ext.flatMap(_.cls.classHead.symbol.flatMap(_.asClsOrMod))
          .fold(ClassHeader.Parent.Unknown)(ClassHeader.Parent.Known(_))
        case None => ClassHeader.Parent.Unknown
    case _: TypeAliasSymbol => ClassHeader.Parent.Unknown
  lazy val parent: Opt[NominalTag] = header match
    case ClassHeader.Parent.Known(p) => Some(prim.classTag(p))
    case _ if sym === prim.builtins.Int31 => Some(prim.classTag(prim.builtins.Int))
    case _ if sym === prim.builtins.Int => Some(prim.classTag(prim.builtins.Num))
    case ClassHeader.Parent.Root if sym != prim.builtins.Object &&
        !prim.builtins.primitivelyRepresentedRoots(sym) &&
        !sym.asCls.exists(prim.builtins.machineNumType(_).isDefined) => Some(prim.objSym)
    case _ => None
  protected def knownRoot = header === ClassHeader.Parent.Root && parent.isEmpty

  /** Interprets the arguments written on the direct parent under this instance's
    * parameter bounds. An unavailable argument leaves both endpoints unrestricted.
    * No inference variables are allocated while traversing an inheritance edge. */
  def argumentsAtParent(args: Ls[TypeArg], base: NominalTag, checkingHeader: Bool): Ls[TypeArg] =
    val params = base.definition.toList.flatMap(_.tparams)
    if params.isEmpty then Nil else
      val slots = definition.toList.flatMap(_.tparams)
      // Omitted arguments have unrestricted bounds. Synthetic function slots
      // beyond the source declaration have no formal to bind.
      val bindings = slots.lazyZip(args).map((p, a) => p.sym -> a).toMap
      val written = definition.flatMap(_.ext).map(_.cls.withoutCaptures).collect:
        case TyApp(_, ts) => ts
      written match
        case Some(ts) if ts.length === params.length =>
          val interpret = new ParentArguments(prim, bindings, checkingHeader)
          params.lazyZip(ts).map(interpret.argument)
        case _ => params.map(_ => Wildcard.empty)

/** Interprets a parent annotation in both polarities at once. A parameter is
  * read at its upper endpoint and consumed at its lower endpoint. Keeping both
  * is necessary for a nested invariant type or a permutation of parameters. */
private final class ParentArguments(prim: PrimCtx, bindings: Map[VarSymbol, TypeArg], checkingHeader: Bool):
  private def interval(in: Type, out: Type): TypeArg = if in === out then in else Wildcard(in, out)
  private def bound(arg: TypeArg, positive: Bool): Type = if positive then arg.posPart else arg.negPart

  def argument(param: TyParam, term: Term): TypeArg = slot(param, term, true)
  private def slot(param: TyParam, term: Term, positive: Bool): TypeArg = term match
    case WildcardTy(in, out) => Wildcard(
      in.fold[Type](Bot)(t => bound(value(t), !positive)), out.fold[Type](Top)(t => bound(value(t), positive)))
    case _ =>
      val v = value(term)
      TypeArg.forParameter(param.vce, bound(v, !positive), bound(v, positive))

  private def typeSymbol(head: Term): Opt[TypeSymbol] =
    head.symbol.flatMap(_.asTpe).orElse(head match
      case MemberRef(s) => s.asTpe
      case r: Resolvable => r.defn.flatMap(_.sym.asTpe)
      case _ => None)

  private val cache = mutable.HashMap.empty[Term, TypeArg]
  private def value(term: Term): TypeArg = cache.getOrElseUpdate(term, term match
    case Capture(t, _) => value(t)
    case SimpleRef(v: VarSymbol) => bindings.getOrElse(v, Wildcard.empty)
    case Ref(v: VarSymbol) => bindings.getOrElse(v, Wildcard.empty)
    case Lit(lit) => InfCtx.mkTag(prim.litTag(lit))
    case UnitVal() => prim.unitTy
    case Term.Neg(t) =>
      // The constructor check reports invalid patterns. An ancestor lookup
      // must never reinterpret them using the descendant's actual arguments.
      prim.negatedPattern(t, typeSymbol).getOrElse(prim.recovery)
    case CompType(l, r, union) =>
      // A forward reference can inspect this header before its constructor
      // reports the error. Never reintroduce an invalid combination here.
      def combine(a: TypeArg, b: TypeArg, union: Bool): TypeArg =
        if union then interval(a.negPart | b.negPart, a.posPart | b.posPart)
        else interval(a.negPart & b.negPart, a.posPart & b.posPart)
      // When aligning slots to check this very header, re-entering the
      // same check would recurse on e.g. C[A] extends P[C[A] & P[Int]].
      if checkingHeader then combine(value(l), value(r), union)
      else WellFormed(prim, new StructuralFacts).compose[TypeArg](term)(value, combine, (_, _) => ())
    case FunTy(Tup(params), ret, eff) if params.forall {
        case Fld(flags, _, None) => flags === FldFlags.empty
        case _ => false
      } =>
      val ps = params.map(p => value(p.term))
      val res = value(ret)
      val effect = eff.fold[TypeArg](Bot)(value)
      def arrow(positive: Bool) = prim.functionType(ps.map(bound(_, !positive)), bound(res, positive), bound(effect, positive))
      interval(arrow(false), arrow(true))
    case _ =>
      typeSymbol(term.classHead) match
        case Some(s) if s === prim.builtins.Any => Top
        case Some(s) if s === prim.builtins.Nothing => Bot
        case Some(s) =>
          val args = term match
            case TyApp(_, ts) => ts
            case _ => Nil
          val params = s.defn.toList.flatMap(_.tparams)
          if args.length != params.length then Wildcard.empty else
            def nominal(positive: Bool) =
              val xs = params.lazyZip(args).map((p, t) => slot(p, t, positive))
              ClassLikeType(prim.classTag(s), xs, Nil, xs.map(_ => false), None)
            interval(nominal(false), nominal(true))
        case None => Wildcard.empty)
