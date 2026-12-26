package hkmc2
package typing
package logicsub

import scala.collection.mutable
import codegen.ClassHeader
import semantics.*, Term.*
import Message.MessageContext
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

/** A source-level escape from static checking. The runtime value can
  * belong to any class, so a tag test cannot exclude it. */
private[logicsub] final class DynamicTag extends ClsTag:
  def nme = "dyn"
  def parent = N
  protected def knownRoot = false

/** A singleton literal and the narrowest class known to contain it. */
final case class LiteralTag(sym: LitSymbol, parent: Opt[NominalTag]) extends ClsTag:
  def nme = sym.nme
  protected def knownRoot = false

/** A declaration's runtime tag. Parent identity comes from the resolved class
  * header. The source application supplies its type arguments. */
final class NominalTag(val sym: TypeSymbol, prim: PrimCtx) extends ClsTag:
  private[logicsub] def anonymous = sym.asClsOrMod.flatMap(prim.anonymous.get)
  private[logicsub] lazy val parentArity = parent.flatMap(_.definition).fold(0)(_.tparams.length)
  def nme = if anonymous.isDefined then s"new ${parent.fold("Object")(_.nme)}" else sym.nme
  private[logicsub] lazy val definition = sym.defn.collect { case cls: ClassLikeDef => cls }
  private lazy val header = sym match
    case cls: BaseTypeSymbol => cls.irClassHeader.map(_.parent).getOrElse:
      // A separately elaborated prelude can supply a source definition before
      // erasure publishes its header in the current compilation.
      definition match
        case Some(d) if d.ext.isEmpty => ClassHeader.Parent.Root
        case Some(d) => d.ext.flatMap(_.cls.completedTypeSymbol.flatMap(_.asClsOrMod))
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

  private[logicsub] lazy val writtenParentArguments = definition.flatMap(_.ext).map(_.cls.withoutCaptures).collect:
    case TyApp(_, ts) => ts

  // A forward use can project this parent before the constructor checker
  // visits the declaration. Both must see the same rejected edge.
  private[logicsub] lazy val expansionError = prim.inheritance.check(this)

  /** Find the nearest public declaration without interpreting its signature.
    * A field's own type can contain a refinement referring back to it. */
  private[logicsub] def member(label: FieldLabel): Opt[(NominalTag, TermSymbol)] =
    val key = label match
      case name: syntax.Tree.Ident => name.name
      case k: SymbolKey => k
      case _: (TermSymbol | InfVarSymbol) => return N
    var current = this
    var seen = Set.empty[NominalTag]
    while !seen(current) do
      seen += current
      val owner = current.definition
      val declared = owner.flatMap(MemberKey.own(_, key)).flatMap(_.asTrm)
      declared.orElse(current.anonymous.flatMap(_.members.keysIterator.find(_.nme === key))).filterNot(_.isPrivate) match
        case S(member) => return S(current -> member)
        case N => current.parent match
          case N => return N
          case S(base) => current = base
    N

  /** Interpret a public field's storage type under this receiver's arguments.
    * Project to the declaring class before reading its parameters. */
  private[logicsub] def property(label: FieldLabel, instance: ClassLikeType): Opt[(TermSymbol, Opt[FieldType])] =
    member(label).map: (owner, symbol) =>
      symbol -> owner.storageType(symbol, instance.atAncestor(owner, checkingHeader = false).get)

  /** The storage type of a field that this class declares with a written type, as a parameter
    * or as a `val` of its body. The arguments of `view`, a type of this class, replace the
    * class's type parameters in the written type. The result is empty for a field without a
    * written type, whose type the constructor infers (see Receiver.guarantee). This method
    * evaluates `view` only when the field has a written type. */
  private[logicsub] def storageType(field: TermSymbol, view: => ClassLikeType): Opt[FieldType] =
    val sign = field.decl match
      case S(Param(sign = t)) => t
      case _ => field.defn.filter(_.k.isInstanceOf[syntax.Val]).flatMap(_.sign)
    sign.map: t =>
      val params = definition.get.tparams
      val slots = view.args.padTo(params.length, Wildcard.empty)
      val env = params.lazyZip(slots).map((p, a) => p.sym -> a).toMap
      new ParentArguments(prim, env, checkingHeader = false).property(t, field.k === syntax.MutVal)

  /** Interprets the arguments written on the direct parent under this instance's
    * parameter bounds. An unavailable argument leaves both endpoints unrestricted.
    * No inference variables are allocated while traversing an inheritance edge. */
  def argumentsAtParent(args: Ls[TypeArg], base: NominalTag, checkingHeader: Bool): Ls[TypeArg] =
    val params = base.definition.toList.flatMap(_.tparams)
    if params.isEmpty then Nil
    else if expansionError.isDefined then params.map(_ => prim.recovery)
    // An anonymous subclass carries the actual parent application, including
    // inferred arguments and arguments that refer to outer type parameters.
    else if anonymous.isDefined then args.take(params.length).padTo(params.length, Wildcard.empty)
    else
      val slots = definition.toList.flatMap(_.tparams)
      // Omitted arguments have unrestricted bounds. Synthetic function slots
      // beyond the source declaration have no formal to bind.
      val bindings = slots.lazyZip(args).map((p, a) => p.sym -> a).toMap
      writtenParentArguments match
        case Some(ts) if ts.length === params.length =>
          val interpret = new ParentArguments(prim, bindings, checkingHeader)
          params.lazyZip(ts).map(interpret.argument)
        case _ => params.map(_ => Wildcard.empty)

/** Rejects inheritance paths that can wrap a type argument repeatedly.
  * The vertices in Kennedy and Pierce's parameter dependency graph are
  * declaration parameters. Each occurrence of X in D[U] gives an edge
  * from X to D's parameter for U, including applications nested in the
  * parent. The edge grows if U contains X as a proper subterm. Only a
  * growing edge within a strongly connected component permits expansion.
  *
  * Traverse resolved source headers on demand so forward references and
  * mutually recursive declarations use the same finite graph. */
private[logicsub] final class InheritanceCheck(prim: PrimCtx):
  private case class Slot(owner: NominalTag, param: VarSymbol)
  private case class Edge(target: Slot, argument: Term, grows: Bool)
  private val edges = mutable.HashMap.empty[NominalTag, Map[VarSymbol, Ls[Edge]]]
  private val invalid = mutable.HashMap.empty[NominalTag, (VarSymbol, Edge)]

  private def dependencies(owner: NominalTag): Map[VarSymbol, Ls[Edge]] =
    val formals = owner.definition.iterator.flatMap(_.tparams).map(_.sym).toSet
    val result = List.newBuilder[(VarSymbol, Edge)]
    // Keep the enclosing applications as well. In C[X] extends D[C[E[X]]],
    // the occurrence contributes edges to D, C, and E. Only E receives X
    // directly. A wildcard's two endpoints are separate arguments.
    type Path = Ls[(Slot, Term)]
    def arguments(tag: NominalTag, args: Ls[Term], path: Path): Unit =
      val params = tag.definition.toList.flatMap(_.tparams)
      if params.length === args.length then params.lazyZip(args).foreach: (p, arg) =>
        def endpoint(t: Term): Unit =
          val part = t.withoutCaptures
          visit(part, (Slot(tag, p.sym) -> part) :: path)
        arg match
          case w: WildcardTy => w.subTerms.foreach(endpoint)
          case _ => endpoint(arg)
    def visit(t: Term, path: Path): Unit = t.withoutCaptures match
      case app @ TyApp(_, args) =>
        app.completedTypeSymbol match
          case S(s) => arguments(prim.classTag(s), args, path)
          // An unavailable declaration has no known slots, but an
          // enclosing application can still grow around this argument.
          case N => args.foreach(visit(_, path))
      case ref @ SimpleRef(v: VarSymbol) if formals(v) =>
        path.foreach((slot, arg) => result += v -> Edge(slot, arg, arg ne ref))
      case other => other.subTerms.foreach(visit(_, path))
    for
      parent <- owner.parent
      args <- owner.writtenParentArguments
    do arguments(parent, args, Nil)
    result.result().groupMap(_._1)(_._2)

  private def outgoing(slot: Slot): Ls[Edge] =
    edges.getOrElseUpdate(slot.owner, dependencies(slot.owner)).getOrElse(slot.param, Nil)

  private object Components extends SccAnalysis[Slot]:
    private val ids = mutable.HashMap.empty[Slot, Int]
    protected def successors(node: Slot) = outgoing(node).iterator.map(_.target)
    protected def isHandled(node: Slot) = ids.contains(node)
    protected def handleScc(members: Ls[Slot], sccId: Int): Unit =
      members.foreach(ids(_) = sccId)
      members.foreach: origin =>
        outgoing(origin).find(e => e.grows && ids(e.target) === sccId).foreach: edge =>
          invalid.getOrElseUpdate(origin.owner, origin.param -> edge)

  /** Returns one witness at the source of an expanding step in this parent. */
  def check(owner: NominalTag): Opt[Ls[(Message, Opt[Loc])]] =
    if owner.writtenParentArguments.isEmpty then N else
      Components.queryAll(owner.definition.iterator.flatMap(_.tparams).map(p => Slot(owner, p.sym)))
      invalid.get(owner).map: (param, edge) =>
        val target = edge.target
        msg"Expansive inheritance in class '${owner.nme}' wraps '${param.nme}' in a larger type." -> edge.argument.toLoc ::
          msg"Following the parent arguments would repeatedly grow this type parameter." -> param.toLoc ::
          (if target.param === param then Nil else
            msg"The cycle goes through parameter '${target.param.nme}' of '${target.owner.nme}'." -> target.param.toLoc :: Nil)

/** Interprets a parent annotation in both polarities at once. A parameter is
  * read at its upper endpoint and consumed at its lower endpoint. Keeping both
  * is necessary for a nested invariant type or a permutation of parameters. */
private[logicsub] final class ParentArguments(prim: PrimCtx, bindings: Map[VarSymbol, TypeArg], checkingHeader: Bool):
  private def interval(in: Type, out: Type): TypeArg = if in === out then in else Wildcard(in, out)
  private def bound(arg: TypeArg, positive: Bool): Type = if positive then arg.posPart else arg.negPart

  def argument(param: TyParam, term: Term): TypeArg = slot(param, term, true)
  def property(term: Term, writable: Bool): FieldType =
    val endpoints = value(term)
    if writable then Writable(endpoints.negPart, endpoints.posPart) else endpoints.posPart
  private def slot(param: TyParam, term: Term, positive: Bool): TypeArg = term match
    case ExactBounds(t) =>
      val v = value(t)
      interval(bound(v, !positive), bound(v, positive))
    case WildcardTy(in, out) => Wildcard(
      in.fold[Type](Bot)(t => bound(value(t), !positive)), out.fold[Type](Top)(t => bound(value(t), positive)))
    case _ =>
      val v = value(term)
      TypeArg.forParameter(param.vce, bound(v, !positive), bound(v, positive))

  private val cache = mutable.HashMap.empty[Term, TypeArg]
  private def value(term: Term): TypeArg = cache.getOrElseUpdate(term, term match
    case Capture(t, _) => value(t)
    case SimpleRef(v: VarSymbol) => bindings.getOrElse(v, Wildcard.empty)
    case Lit(lit) => InfCtx.mkTag(prim.litTag(lit))
    case UnitVal() => prim.unitTy
    case Term.Neg(t) =>
      // The constructor check reports invalid patterns. An ancestor lookup
      // must never reinterpret them using the descendant's actual arguments.
      prim.negatedPattern(t)(alias => value(alias).posPart).getOrElse(prim.recovery)
    case CompType(l, r, union) =>
      // A forward reference can inspect this header before its constructor
      // reports the error. Never reintroduce an invalid combination here.
      def intersect(a: Type, b: Type): Type = ClassLikeType.intersection(prim, a, b): (base, row) =>
        // Keep the nominal factor for its declared bounds. Expanding those
        // bounds here would recurse on a self-referential field signature.
        val fields = row.refinement.map: (label, field) =>
          val stored = !field.strict && base.member(label).exists(_.k.isInstanceOf[syntax.Val])
          label -> (if stored then field.read else field)
        base & row.copy(refinement = fields)
      def combine(a: TypeArg, b: TypeArg, union: Bool): TypeArg =
        if union then interval(a.negPart | b.negPart, a.posPart | b.posPart)
        else interval(intersect(a.negPart, b.negPart), intersect(a.posPart, b.posPart))
      // When aligning slots to check this very header, re-entering the
      // same check would recurse on e.g. C[A] extends P[C[A] & P[Int]].
      if checkingHeader then combine(value(l), value(r), union)
      else WellFormed(prim, new StructuralFacts).compose[TypeArg](term)(value, combine, (_, _) => ())
    case Rcd(_, stats) =>
      val fields = stats.collect { case f: RcdField if f.key.isDefined => FieldLabel.from(f.key.get) -> f }
      val visible = fields.reverse.distinctBy(_._1).reverse
      def record(positive: Bool) =
        val row = visible.mapValues(f => FieldType.declared(f, positive)((t, p) => bound(value(t), p)))
        ClassLikeType(prim.objSym, Nil, row, Nil, N)
      interval(record(false), record(true))
    case Tup(fields) if fields.forall(_.isInstanceOf[Fld]) =>
      val elems = fields.map(f => value(f.term))
      interval(prim.tupTy(elems.map(_.negPart)), prim.tupTy(elems.map(_.posPart)))
    case FunTy(Tup(params), ret, eff) if params.forall {
        case Fld(flags, _, None) => flags.copy(droppable = false) === FldFlags.empty
        case _ => false
      } =>
      val ps = params.map(p => value(p.term))
      val res = value(ret)
      val effect = eff.fold[TypeArg](Bot)(value)
      val layout = FunctionParams(params)
      def arrow(positive: Bool) = prim.functionType(
        ps.map(bound(_, !positive)), bound(res, positive), bound(effect, positive), Overload.Signature(layout))
      interval(arrow(false), arrow(true))
    case _ =>
      term.completedTypeSymbol match
        case Some(s) if s === prim.builtins.Any => Top
        case Some(s) if s === prim.builtins.Nothing => Bot
        case Some(s) =>
          val args = term match
            case TyApp(_, ts) => ts
            case _ => Nil
          val params = s.defn.toList.flatMap(_.tparams)
          if args.length > params.length then Wildcard.empty
          else if s.asAls.exists(_.defn.exists(_.rhs.isDefined)) then
            val alias = s.asAls.get.defn.get
            prim.parentAlias(alias, checkingHeader).fold[TypeArg](prim.recovery): template =>
              def project(arg: TypeArg, positive: Bool): TypeArg =
                if positive then arg else interval(arg.posPart, arg.negPart)
              def application(positive: Bool): Type =
                val actual = args.map:
                  case ExactBounds(t) => project(value(t), positive)
                  case WildcardTy(in, out) => Wildcard(
                    in.fold[Type](Bot)(t => bound(value(t), !positive)),
                    out.fold[Type](Top)(t => bound(value(t), positive)))
                  case t => project(value(t), positive)
                template.bind(actual)(sym => project(bindings.getOrElse(sym, Wildcard.empty), positive))
              interval(application(false), application(true))
          else if args.length != params.length then Wildcard.empty else
            def nominal(positive: Bool) =
              val xs = params.lazyZip(args).map((p, t) => slot(p, t, positive))
              ClassLikeType(prim.classTag(s), xs, Nil, xs.map(_ => false), None)
            interval(nominal(false), nominal(true))
        case None => Wildcard.empty)
