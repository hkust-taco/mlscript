package hkmc2
package typing
package logicsub

import scala.collection.mutable.HashMap

import hkmc2.utils.*, shorthands.*
import utils.*

import Message.MessageContext
import semantics.*, Term.*
import Elaborator.Ctx
import syntax.*
import Tree.*
import utils.Scope

/** A subtype constraint with an optional fallback. With no fallback the
  * obligation is `x <: y`. With a fallback it is `(x <: y) ∨ (c₁ ∧ … ∧ cₙ)`.
  * An empty conjunction is true, so `Some(Nil)` makes the whole clause vacuous. */
final case class SubOr(x: Type, y: Type, cs: Opt[Ls[SubOr]]):
  def lvl: Int = x.lvl max y.lvl max cs.fold(0)(_.map(_.lvl).max)
  // Cache the arms up to the first conjunction. Persistent sets let several
  // derived clauses extend one long inherited spine without rescanning it.
  private lazy val spine: Set[(Type, Type)] = cs match
    case Some(c :: Nil) => c.spine + ((x, y))
    case _ => Set.single((x, y))
  def or(k: SubOr): SubOr = cs match
    case N => SubOr(x, y, S(Ls(k)))
    case S(cs) => SubOr(x, y, S(cs.map(_.or(k))))

object SubOr:
  /** Disjoins the constraints left by decomposition with an inherited
    * alternative. Keep the inherited list itself at each leaf so all copies
    * refer to the same fallback for scoped discharge. An arm already present
    * farther down a disjunction need only occur there once. */
  def appendResidual(residual: Ls[SubOr], inherited: Ls[SubOr]): Ls[SubOr] =
    val memo = new java.util.IdentityHashMap[SubOr, Ls[SubOr]]
    def clause(c: SubOr): Ls[SubOr] =
      val prev = memo.get(c)
      if prev != null then prev else
        val tail = c.cs.fold(inherited)(append)
        val result = tail match
          case Nil => Nil
          case next :: Nil if next.spine((c.x, c.y)) => tail
          case _ => c.copy(cs = Some(tail)) :: Nil
        memo.put(c, result)
        result
    def append(cs: Ls[SubOr]): Ls[SubOr] = cs match
      case c :: Nil => clause(c)
      case _ => cs.flatMap(clause)
    append(residual)

/** Owns the disjunctions eligible for retirement at one generalization level.
  * If this scope requires D, every registered clause C ∨ D is redundant,
  * including clauses on other variables. The reverse index groups their
  * storage entries by the complete, structurally equal fallback D.
  * See `doc/logic-subtyping-constraint-graph.md` for the propagation rules. */
final class ConstraintScope:
  // Only these roots can introduce method binders at the receiver's level.
  // Sibling bodies share provisional calls until their component closes.
  // A variable that also describes instance storage stays with the receiver.
  private[logicsub] lazy val callRoots = scala.collection.mutable.HashSet.empty[InfVar]
  private[logicsub] lazy val aliases = new AliasScope
  /** Obligations involving deeper variables that cannot live on their outer
    * endpoint. Generalization collects the live entries from this level. */
  val extruded = new StoredBounds
  private val pending = HashMap.empty[Ls[SubOr], Ls[StoredBounds#Entry]]

  /** Adds a bound to its destination and indexes its fallback, if present.
    * Returns false if this propagation already selected the fallback here. */
  def store(c: SubOr, bounds: StoredBounds)(using cc: CCtx): Bool =
    if c.cs.exists(cc.cache.discharged(this, _)) then false
    else
      val entry = bounds.prepend(c)
      c.cs.foreach(cs => pending.update(cs, entry :: pending.getOrElse(cs, Nil)))
      true

  /** Retires all registered parents as soon as the caller selects this
    * fallback. The caller then checks its obligations, which may report an error. */
  def discharge(cs: Ls[SubOr]): Unit = pending.remove(cs).foreach(_.foreach(_.retire()))

/** Holds active constraints for one variable's upper bounds or one level's
  * extruded obligations. Insertion returns a handle to that occurrence so a
  * scope can remove it without searching the collection by value.
  *
  * Propagating one bound can recursively add or retire others. An iterator
  * walks the list it started with. Later prepends are invisible to it, and
  * it skips entries cleared before it reads them. */
final class StoredBounds:
  /** An entry can be consumed before a discharge reaches it through the scope index. */
  final class Entry(private[StoredBounds] var bound: Opt[SubOr]):
    def retire(): Unit = if bound.isDefined then
      bound = N
      retired += 1
      // Charge each compaction to the retired entries. Removing a batch of
      // guards during propagation must not rescan the list once per guard.
      if retired >= size - retired then
        entries = entries.filter(_.bound.isDefined)
        size -= retired
        retired = 0

  private var entries: Ls[Entry] = Nil
  private var size = 0
  private var retired = 0

  /** Visits live bounds newest first, in propagation order. */
  def iterator: Iterator[SubOr] = entries.iterator.flatMap(_.bound)
  /** Visits live bounds oldest first, preserving their order when copied by prepend. */
  def reverseIterator: Iterator[SubOr] = entries.reverseIterator.flatMap(_.bound)

  /** Consumes live obligations in insertion order, including those generated by
    * propagation during the traversal. Each batch skips newly retired entries. */
  def drain(f: SubOr => Unit): Unit =
    while entries.nonEmpty do
      entries.reverseIterator.foreach: e =>
        e.bound.foreach: c =>
          e.retire()
          f(c)

  def prepend(c: SubOr): Entry =
    val e = new Entry(S(c))
    entries = e :: entries
    size += 1
    e

/** A rigid effect with a lexical handler. Unlike an arbitrary skolem,
  * exporting its positive occurrence must report a scope error. */
private[logicsub] final class ScopedEffect(origin: Symbol)(using Elaborator.State)
    extends InfVarSymbol(origin, "")

class InfVarState:
  // A writable location stays shared across all members of an instance.
  private[logicsub] var location = false
  var lowerBounds: Ls[Type] = Nil
  val upperBounds = new StoredBounds

trait KCtx(using val prim: PrimCtx):
  private[logicsub] def receiver(sym: BaseTypeSymbol): Opt[Receiver]
  /** Declared bounds available when testing a rigid atom in either polarity. */
  def skolemBounds(v: InfVar, positive: Bool): Iterator[Type]
  def subArg(x: TypeArg, y: TypeArg): Ls[SubOr] =
    SubOr(x.posPart,y.posPart, N) :: SubOr(y.negPart,x.negPart, N) :: Nil
  def constrain(c: SubOr)(using CCtx, TL, Raise) = c match
    case SubOr(x,y,N) => ConstraintSolver.constrain(x,y)(using this)
    case SubOr(x,y,S(Nil)) =>
    case SubOr(x,y,S(cs)) => ConstraintSolver.constrain(x,y)(using SuffixCtx(cs, this))

  def addub(s: InfVar, ub: Type, cs: Opt[Ls[SubOr]])(using CCtx, TL, Raise): Unit
  def addlb(lb: Type, s: InfVar)(using CCtx, TL, Raise): Unit
  def err(parents: Ls[(Type, Type)], origin: Term, exp: Opt[InfType])
    (using CCtx, TL, Raise, Scope): Unit

/** A getter evaluates on every read. The internal zero-argument arrow keeps
  * the result and the delayed effect in the same instantiation. */
final class Getter(val arrow: PolyType | PolyFunType)
type Binding = WhenInhabited[InfType] | Getter

/** The type stored by a definition, including the implicit arrow of a getter. */
private[logicsub] def memberValue(binding: Binding): InfType = binding match
  case WhenInhabited(_, value) => value
  case g: Getter => g.arrow

/** A member's type is open in its class's parameters. Only a polymorphic
  * method or value has a binder of its own. Dependencies name the parts
  * of the receiver needed to substitute the free variables of this member,
  * including occurrences in its local constraints. */
private[logicsub] final case class MemberType(value: InfType, getter: Bool, dependencies: Ls[InfVar]):
  /** Interpret a first-order member without running its getter. The implicit
    * arrow of a getter delays both its result and its effect. Explicit
    * parameter lists leave their effects on the returned function.
    * `method` tells whether the member is a method of an instance (see `Readable`). */
  def readType(body: InfType, method: Bool)(using KCtx): Opt[Readable] =
    InfCtx.mono(body).flatMap:
      case ArrowType(Nil, result, eff, _) if getter => S(Readable(result, eff, method = false))
      case t if !getter => S(Readable(t, Bot, method))
      case _ => N

/** Monomorphic variables shared by the bodies of a recursive component.
  * A provisional constructor or member can depend on one of these variables
  * before its defining bound is available. Keep the variable itself when
  * opening an intermediate scheme so that the bound reaches every use. */
private[logicsub] final class RecursiveVariables(shared: InfCtx)(using Elaborator.State):
  private val variables = scala.collection.mutable.HashSet.empty[InfVar]
  def contains(v: InfVar): Bool = variables(v)
  def fresh(sym: Symbol, hint: Str): InfVar =
    val v = InfVar(shared.lvl, InfVarSymbol(sym, hint), false)
    shared.constraintScope.callRoots += v
    variables += v
    v
  def interval(sym: Symbol): Wildcard = Wildcard(fresh(sym, ""), fresh(sym, ""))

/** Type witnesses shared by the members of one instance. A write
  * through one selection determines what a read through another
  * selection can return. A private row carries these locations and
  * anonymous computed results through early views of this (result)
  * and selections from cousins (pending). Neither the row nor its
  * entries name fields in the source language. */
private[logicsub] final class CapturedLocations(val result: InfVar, val pending: InfVar, nominal: InfVar)(using InfCtx):
  private val captured = scala.collection.mutable.LinkedHashSet.empty[InfVar]
  private val results = scala.collection.mutable.HashSet.empty[InfVar]
  def readOnly(v: InfVar): Bool = results(v)
  def outputs: Iterator[InfVar] = results.iterator

  /** A computed value that has no field name needs an output witness.
    * Unlike a location, it cannot receive writes through that witness. */
  def output(v: InfVar): Unit =
    require(!complete)
    if captured.add(v) then results += v

  // `PendingClass.captureLocations` seals the row after it has built the field that the type of
  // each instance holds. A variable added later would be missing from that field, so that each
  // selection of a member that mentions the variable would fail.
  private var complete = false

  def slots: collection.Set[InfVar] = captured

  /** Adds `v` to the row, unless the row is complete. A selection that opens a member before the
    * end of the class body adds the variables of that member, since the body has not yet told
    * which ones type storage. */
  def capture(v: InfVar): Unit = if !complete then captured += v

  /** Completes the row: the class body has been checked and has told every shared variable. */
  def seal(): Unit = complete = true

  /** The witness supplied by construction. Only a shared location
    * needs the same variable at both endpoints. */
  def instance(using InfCtx): Opt[Type] = row(v => S(if readOnly(v) then Wildcard(Bot, v) else v))

  import CapturedLocations.witness

  // A nominal receiver can be selected before we know which slots
  // it has. Its witness receives the guaranteed row when the body closes.
  val pendingView: Type = witness(nominal)
  def field(t: Type)(using InfCtx): (FieldLabel, Type) = result.sym -> witness(t)

  /** Build the private row from the available witnesses. A selection
    * asks for an input below the stored location and an output above it,
    * just like a class argument. */
  def row(lookup: InfVar => Opt[TypeArg])(using InfCtx): Opt[Type] =
    CapturedLocations.row(slots.iterator.flatMap(v => lookup(v).map(v -> _)))

private[logicsub] object CapturedLocations:
  // These are type witnesses, not strict fields. A zero-argument arrow
  // is covariant in its result and inhabited even if the result is empty.
  // In particular, an unconstrained slot cannot make a receiver empty
  // and thereby discharge its other obligations.
  private def witness(t: Type)(using InfCtx): Type =
    InfCtx.funTy(Nil, t, Bot, FunctionParams.fixed(0))

  /** A recursive construction reserves a witness before the class body
    * determines which locations it needs. An empty row has no information
    * to display once the class has sealed it. */
  def emptyWitness(label: FieldLabel)(using ctx: InfCtx): Bool = label match
    case key: InfVarSymbol => key.origin match
      case owner: BaseTypeSymbol =>
        ctx.receiver(owner).flatMap(_.captures).exists(c => c.result.sym === key && c.complete && c.slots.isEmpty)
      case _ => false
    case _ => false

  /** Project just the witnesses requested by one selection, without
    * scanning every other location on the instance. */
  def row(slots: Iterator[(InfVar, TypeArg)])(using InfCtx): Opt[Type] =
    if slots.hasNext then S(InfCtx.refinedObj(slots.map((v, arg) => v.sym -> Slot(arg)).toList)) else N

  /** Recover the input and output of a stored type variable. A partial
    * receiver can require different endpoints from the same instance. */
  object Slot:
    def apply(slot: TypeArg)(using InfCtx): Writable =
      val out = witness(slot.posPart)
      val in = if slot.negPart eq slot.posPart then out else witness(slot.negPart)
      Writable(in, out)

    def unapply(field: FieldType)(using KCtx): Opt[TypeArg] = field match
      case Writable(ArrowType(Nil, in, Bot, _), ArrowType(Nil, out, Bot, _)) => S(Wildcard(in, out))
      case _ => N

  /** A nonempty record consisting entirely of private storage witnesses. */
  object Slots:
    def possible(t: Type)(using ctx: KCtx): Bool = t.toBasic match
      case row: ClassLikeType if row.sym === ctx.prim.objSym =>
        row.refinement.headOption.exists(_._1.isInstanceOf[InfVarSymbol])
      case _ => false

    def unapply(t: Type)(using ctx: KCtx): Opt[Ls[(InfVarSymbol, TypeArg)]] = t.toBasic match
      case row: ClassLikeType if possible(row) =>
        val slots = row.refinement.collect { case (v: InfVarSymbol, Slot(arg)) => v -> arg }
        Option.when(slots.lengthCompare(row.refinement) == 0)(slots)
      case _ => N

  /** The bindings supplied by a completed construction or projection.
    * A recursive reference can hold a variable for the entire row until
    * the class body finishes. Such a variable has no individual slots. */
  object Row:
    def unapply(field: FieldType)(using ctx: KCtx): Opt[Ls[(InfVarSymbol, TypeArg)]] = field match
      case ArrowType(Nil, ClassLikeType(sym = obj, refinement = Nil), Bot, _) if obj === ctx.prim.objSym => S(Nil)
      case ArrowType(Nil, row: ClassLikeType, Bot, _) => Slots.unapply(row)
      case _ => N

/** The receiver parameters left free by the member schemes of a class.
  * Written parameters and anonymous captures have both input and output
  * bounds. An inferred immutable field supplies only a read bound. */
private[logicsub] final class Receiver(
  val parameters: Ls[InfVar], val inputs: Ls[(FieldLabel, InfVar)],
  val recursiveInputs: Ls[(FieldLabel, TypeArg)], val recursiveArgs: Ls[Wildcard],
  val members: HashMap[TermSymbol, MemberType], val writable: Set[FieldLabel],
  val captures: Opt[CapturedLocations], private var recursion: Opt[RecursiveVariables],
  val bodyContext: Opt[InfCtx]
):
  val pending = HashMap.empty[TermSymbol, RecursiveBinding]
  val inputSet = inputs.iterator.map(_._2).toSet
  val explicit = parameters.toSet
  private val mutableInputs = inputs.iterator.collect { case (label, v) if writable(label) => v }.toSet
  private val labels = HashMap.from(inputs.iterator.map((label, v) => v -> label))
  def label(v: InfVar): Opt[FieldLabel] = labels.get(v)

  /** The class binds these variables once. An early use of `this` can
    * also refer to the eventual private row as a whole. */
  def supplies(v: InfVar): Bool =
    explicit(v) || labels.contains(v) || captures.exists(c => c.result === v || c.slots(v))

  /** The inferred results for which a class-wide substitution can
    * avoid needing to know the particular instance's refinement. */
  def derived: Set[InfVar] =
    (labels.keysIterator.filterNot(inputSet) ++ captures.iterator.flatMap(_.outputs)).toSet

  /** An immutable field can supply the type of its initializer directly.
    * Its refinement is already part of the constructed instance. */
  def register(fields: Ls[(FieldLabel, FieldType)])(using ctx: InfCtx): Unit =
    fields.foreach:
      case (label, v: InfVar) if v.lvl === ctx.lvl && !v.isSkolem && !shared(v) =>
        labels.getOrElseUpdate(v, label)
      case _ => ()

  private val guarantees = HashMap.empty[FieldLabel, FieldType]
  // Before the body finishes a nominal read knows the fields, but
  // neither their bounds nor the contents of the private row.
  private var provisional = (inputs.iterator ++ captures.iterator.map(c => c.result.sym -> c.result)).toMap

  /** Bind the written parameters of a member to the selected receiver. */
  def bindings(args: Ls[TypeArg]): Map[InfVarSymbol, TypeArg] =
    require(parameters.lengthCompare(args) === 0)
    parameters.lazyZip(args).map((v, arg) => v.sym -> arg).toMap

  /** Substitute a receiver's fields into a member signature.
    * An immutable input supplies only an upper bound. A writable input
    * supplies both endpoints of its stored variable. */
  def inputBindings(field: FieldLabel => Opt[FieldType]): Iterator[(InfVarSymbol, TypeArg)] =
    labels.iterator.flatMap: (v, label) =>
      field(label).map(f => v.sym -> Wildcard(f.write.getOrElse(Bot), f.read))

  /** Supply the free variables used by a particular structural read.
    * Missing refinements contribute the nominal guarantees. A pending
    * private row may have no witnesses yet, in which case this view
    * cannot establish the requested signature. */
  def memberBindings(view: ClassLikeType, member: MemberType)(using KCtx): Opt[Map[InfVarSymbol, TypeArg]] =
    val args = view.sym match
      case tag: NominalTag if tag.anonymous.isDefined => view.args.drop(tag.parentArity)
      case _ => view.args
    val projection = new Projection(args)
    def field(label: FieldLabel) = view.fieldsByLabel.get(label).orElse(projection.field(label))
    lazy val slots = captures.flatMap(c => field(c.result.sym)).collect:
      case ArrowType(Nil, row: ClassLikeType, Bot, _) => row.fieldsByLabel
    val projected = Map.newBuilder[InfVarSymbol, TypeArg]
    projected ++= projection.arguments
    val complete = member.dependencies.forall: v =>
      if explicit(v) then true else
        val arg = labels.get(v) match
          case S(key) => field(key).map(f => Wildcard(f.write.getOrElse(Bot), f.read))
          case N => slots.flatMap(_.get(v.sym)).flatMap(CapturedLocations.Slot.unapply)
        arg.foreach(value => projected += v.sym -> value)
        arg.isDefined
    Option.when(complete)(projected.result())

  /** Variables represented by writable inputs or private witnesses. */
  def shared(v: InfVar): Bool = mutableInputs(v) || captures.exists(_.slots(v))

  /** Records that the members of one instance share `v`, when `v` is a writable location or
    * `shared` holds. Fields and written parameters already identify their variables. */
  def capture(v: InfVar, shared: Bool)(using ctx: InfCtx): Unit =
    if (shared || ctx.varSt.get(v.sym).exists(_.location)) && !inputSet(v) && !explicit(v) then
      captures.filterNot(_.result === v).foreach: c =>
        c.capture(v)
        // A read-only alias of a writable location cannot supply the
        // location's input endpoint. Use the private witness in both directions.
        if c.slots(v) then labels.remove(v)

  /** Collect the unconditional requirements a constructor enforces on each
    * input. Only bounds expressible with the written parameters survive
    * widening to the nominal class. */
  def recordGuarantees()(using ctx: InfCtx, cc: CCtx, tl: TL, raise: Raise): Unit =
    def expressible(t: Type): Bool =
      object Check extends TypeTraverser:
        var valid = true
        override protected def invariant(pol: Bool, ty: Type): Unit = apply(pol)(ty)
        override def apply(pol: Bool)(ty: Type): Unit = if valid then ty.toBasic match
          case v: InfVar => valid = explicit(v)
          case _ => super.apply(pol)(ty)
      Check.apply(true)(t)
      Check.valid
    def upperBound(v: InfVar): Type =
      val uppers = ctx.varSt.get(v.sym).iterator.flatMap(_.upperBounds.iterator).collect:
        case SubOr(_, upper, N) if upper.lvl === 0 || expressible(upper) => upper
      uppers.foldLeft[Type](Top)(_ & _)
    // A nominal annotation forgets which variable was chosen, but
    // every construction satisfies its unconditional bounds. The
    // endpoints may mention the written parameters in either polarity.
    def interval(v: InfVar): Wildcard =
      val lowers = ctx.varSt.get(v.sym).iterator.flatMap(_.lowerBounds)
      val lower = lowers.filter(t => t.lvl === 0 || expressible(t)).foldLeft[Type](Bot)(_ | _)
      Wildcard(lower, upperBound(v))
    // An early use could not open the constructor yet. Complete each
    // such projection with what holds for all written arguments before
    // generalizing anything in this recursive component.
    val early = guarantees.toList
    provisional = Map.empty
    recursion = N
    labels.foreach: (v, label) =>
      guarantees(label) = if writable(label) then
        val bounds = interval(v)
        Writable(bounds.in, bounds.out)
      else upperBound(v)
    captures.foreach: c =>
      guarantees += c.field(c.row(v => S(if c.readOnly(v) then Wildcard(Bot, upperBound(v)) else interval(v))).getOrElse(Top))
    lazy val nominal = new Projection(Nil)
    early.foreach: (label, required) =>
      val actual = nominal.field(label).get
      ctx.unguarded.constrain(SubOr(actual.read, required.read, N))
      required.write.foreach(in => ctx.unguarded.constrain(SubOr(in, actual.write.get, N)))

  def hasInput(label: FieldLabel): Bool = guarantees.contains(label) || provisional.contains(label)

  /** Both a constructor and each method opening must use the receiver's
    * location in both directions. A one-way link would lose writes made by
    * a method when observing the field through the original instance. */
  def storage(slots: Ls[(FieldLabel, TypeArg)]): Ls[(FieldLabel, FieldType)] =
    slots.map: (label, v) =>
      label -> (if writable(label) then Writable(v.negPart, v.posPart) else v.posPart)

  /** The bounds shared by all instances with these arguments. Before
    * the constructor closes, reserve endpoints at the common scope of
    * the component. Each writable field needs two distinct endpoints. */
  def guarantee(label: FieldLabel, args: Ls[TypeArg]): Opt[FieldType] =
    new Projection(args).field(label)

  /** Read a published guarantee without creating a provisional variable.
    * Display and diagnostics must leave pending constructors untouched. */
  def completedGuarantee(label: FieldLabel, args: Ls[TypeArg]): Opt[FieldType] =
    if provisional.nonEmpty then N else guarantee(label, args)

  /** Project the nominal field bounds for one choice of class arguments.
    * All fields of a structural read share the substitution and its memo
    * table, so a common bound costs one traversal per polarity. */
  private final class Projection(args: Ls[TypeArg]):
    // Tag tests can erase all of a class's arguments. A closed field
    // needs neither the parameter map nor the traversal tables.
    lazy val arguments = bindings(args.padTo(parameters.length, Wildcard.empty))
    private object Read extends VariableMap(polarized = true):
      protected def variable(v: InfVar, pol: Bool): Type =
        if pol then arguments(v.sym).posPart else arguments(v.sym).negPart

    def field(label: FieldLabel): Opt[FieldType] =
      if provisional.nonEmpty then return provisional.get(label).map: source =>
        guarantees.getOrElseUpdate(label, {
          def endpoint() = recursion.get.fresh(source.sym, "")
          if writable(label) then Writable(endpoint(), endpoint())
          else if label.isInstanceOf[InfVarSymbol] then captures.get.pendingView
          else endpoint()
        })
      guarantees.get(label).map: bound =>
        if bound.level === 0 then bound else bound match
          case Writable(in, out) => Writable(Read.apply(false)(in), Read.apply(true)(out))
          case Readable(result, eff, method) => Readable(Read.apply(true)(result), Read.apply(true)(eff), method)
          case t: Type => Read.apply(true)(t)

/** The provisional type available while inferring a recursive component.
  * Only a binding read by one of the bodies needs to tie its inferred
  * arrow back to the monomorphic recursion variable. */
final class RecursiveBinding(prepare: => Binding):
  private lazy val value = prepare
  private var used = false
  def wasRead: Bool = used
  def read(): Binding =
    used = true
    value

class InfCtx(
  val parent: Option[InfCtx],
  val env: HashMap[Symbol, Binding | RecursiveBinding],
  val outRegAcc: Type,
  val levelScopes: Vector[ConstraintScope]
)(using
    val varSt: HashMap[InfVarSymbol, InfVarState],
    prim: PrimCtx,
    val ctx: Ctx,
    val cfg: Config
) extends KCtx:
  def skolemBounds(v: InfVar, positive: Bool): Iterator[Type] =
    require(v.isSkolem)
    v.sym match
      case alias: AliasName => Iterator.single(alias.body)
      case _ => varSt.get(v.sym).iterator.flatMap: st =>
        if positive then st.upperBounds.iterator.collect { case SubOr(_, upper, None) => upper }
        else st.lowerBounds.iterator

  // A lexical scope shares its caller's evaluation order. Only a delayed
  // computation or a branch needs to delimit the accumulated effects.
  private[logicsub] val evaluation: Evaluation = parent.fold(new Evaluation)(_.evaluation)

  // The whole group sees provisional constructors until its last body
  // finishes. Each lookup can record a distinct recursive use. Once
  // published, all lookups return the same scheme for instantiation.
  private[logicsub] lazy val constructors = HashMap.empty[BaseTypeSymbol, () => PolyType]
  private[logicsub] def constructor(sym: BaseTypeSymbol): Opt[PolyType] =
    constructors.get(sym).map(_()).orElse(parent.flatMap(_.constructor(sym)))
  private[logicsub] lazy val receivers = HashMap.empty[BaseTypeSymbol, Receiver]
  private[logicsub] def receiver(sym: BaseTypeSymbol): Opt[Receiver] =
    receivers.get(sym).orElse(parent.fold(prim.anonymous.get(sym))(_.receiver(sym)))

  /** Guards a typing obligation at the point where evaluation requires it.
    * Recursive solver propagation carries that guard in the clause itself. */
  def demand(c: SubOr)(using CCtx, TL, Raise): Unit =
    if !evaluation.dead then constrain(evaluation.reach.guard(c))

  val lvl: Int = levelScopes.length
  def constraintScope: ConstraintScope = levelScopes.last
  def +=(p: Symbol -> InfType) = env.update(p._1, WhenInhabited.always(p._2))
  def get(sym: Symbol): Opt[Binding] = env.get(sym) match
    case Some(b: RecursiveBinding) => Some(b.read())
    case Some(b: Binding) => Some(b)
    case None => parent.flatMap(_.get(sym))
  /** A lexical dependency whose component has closed can be projected on
    * another receiver even while checking the enclosing class. Reading a
    * provisional binding here would tie an unrelated call into the cycle. */
  private[logicsub] def completed(sym: Symbol): Opt[(InfCtx, Binding)] = env.get(sym) match
    case S(binding: Binding) => S(this -> binding)
    case S(_: RecursiveBinding) => N
    case N => parent.flatMap(_.completed(sym))

  private[logicsub] def arm: Opt[MatchCtx.Arm] = N
  private[logicsub] def unguarded: InfCtx = this
  def nest: InfCtx = InfCtx(Some(this), HashMap.empty, outRegAcc, levelScopes)
  def nestWithOuter(outer: InfVar): InfCtx = InfCtx(Some(this), HashMap.empty, outRegAcc | outer, levelScopes :+ new ConstraintScope)
  def nextLevel: InfCtx = InfCtx(Some(this), HashMap.empty, outRegAcc, levelScopes :+ new ConstraintScope)

  def addub(s: InfVar, ub: Type, cs: Opt[Ls[SubOr]])(using CCtx, TL, Raise): Unit =
    val k = SubOr(s, ub, cs)
    val level = k.lvl
    require(level <= lvl, s"upper bound at level $level in scope $lvl")
    if s.lvl < level then constraintScope.store(k, constraintScope.extruded)
    else
      val v = varSt.getOrElseUpdate(s.sym, new InfVarState)
      // A bound on a captured variable outlives this level. Only a discharge
      // at its owning level can retire it. Extrusions belong to this level.
      if levelScopes(s.lvl - 1).store(k, v.upperBounds) then
        v.lowerBounds.foreach(lb => constrain(SubOr(lb, ub, cs)))
  def addlb(lb: Type, s: InfVar)(using CCtx, TL, Raise): Unit =
   val k = SubOr(lb, s, N)
   val level = k.lvl
   require(level <= lvl, s"lower bound at level $level in scope $lvl")
   if s.lvl < level then constraintScope.extruded.prepend(k)
   else
     val v = varSt.getOrElseUpdate(s.sym, new InfVarState)
     v.lowerBounds = lb :: v.lowerBounds
     v.upperBounds.iterator.foreach(p => constrain(SubOr(lb, p.y, p.cs)))
  def err(parents: Ls[(Type, Type)], origin: Term, exp: Opt[InfType])
     (using CCtx, TL, Raise, Scope) = 
   given InfCtx = this
   // The solver can refute one comparison through several derivations: one for each overload of a
   // callee, for example, or for each value that reaches a variable. Their reports would all repeat
   // the header, the location and the outermost comparison of the first one, the only one raised here.
   if parents.lastOption.forall(summon[CCtx].cache.reported.add) then raise(ErrorReport(
       summon[CCtx].diagnostic(msg"Type error in ${origin.describe}${exp match
           case S(ty) => msg" with expected type ${ty.show}"
           case N => msg""
         }") ::: parents.reverse.map((lhs, rhs) =>
         val (x, y) = PrettyPrinter.displayBound(lhs, rhs)
         msg"because: cannot constrain  ${x.show}  <:  ${y.show}" -> N
       ) ::: summon[CCtx].missing.toList.map(_.diagnostic)
     ))
  // TODO
  def ubs(s: InfVarSymbol): Ls[Type] = varSt.getOrElseUpdate(s, new InfVarState).upperBounds.iterator.map(_.y).toList
  def lbs(s: InfVarSymbol): Ls[Type] = varSt.getOrElseUpdate(s, new InfVarState).lowerBounds
  // def withPrefix(x: Type, y: Type) = ???

class PrimCtx(using st: Elaborator.State, ctx: Elaborator.Ctx, cfg: Config):
  private[logicsub] lazy val inheritance = new InheritanceCheck(this)
  // An ancestry query has no lexical inference scope. Its only free
  // binders are the slots of the receiver. Header validation must stay
  // separate because it can inspect a parent before its checks finish.
  private lazy val parentAliases = new AliasScope
  private lazy val headerAliases = new AliasScope
  private[logicsub] def parentAlias(alias: semantics.TypeDef, checkingHeader: Bool): Opt[AliasTemplate] =
    val rhs = alias.rhs.get
    rhs.typeInterpretation.flatMap(_.aliasDependencies).map: used =>
      val scope = if checkingHeader then headerAliases else parentAliases
      scope.templates.getOrElseUpdate(alias.sym,
        new AliasTemplate(scope, alias, used, env =>
          new ParentArguments(this, env, checkingHeader).property(rhs, writable = false).read))
  private val tags = HashMap.empty[TypeSymbol, NominalTag]
  // An anonymous class has no enclosing declaration at which to publish
  // its members. Its tag and closed member schemes follow the instance
  // across lexical scopes, for the lifetime of this checking run.
  private[logicsub] val anonymous = HashMap.empty[BaseTypeSymbol, Receiver]
  val builtins = ctx.builtins
  /** An interned tag shares the resolved parent chain across occurrences. */
  def classTag(sym: TypeSymbol): NominalTag = tags.getOrElseUpdate(sym, new NominalTag(sym, this))
  lazy val unitTy: ClassLikeType = InfCtx.mkTag(classTag(builtins.Unit))
  val objSym = classTag(builtins.Object)
  val errSym = classTag(builtins.Error)
  private[logicsub] val recovery = InfCtx.mkTag(new RecoveryTag)
  private[logicsub] val dynamic = InfCtx.mkTag(new DynamicTag)
  val fnSym = classTag(builtins.Function)
  val arrSym = classTag(builtins.Array)
  val boolTy = InfCtx.mkTag(classTag(builtins.Bool))
  lazy val boolCases = InfCtx.mkTag(litTag(BoolLit(true))) :: InfCtx.mkTag(litTag(BoolLit(false))) :: Nil
  def isBool(t: ClassLikeType): Bool = t.sym === classTag(builtins.Bool) && t.args.isEmpty && t.refinement.isEmpty

  /** A class pattern tests only the runtime tag. Its erased arguments
    * impose no requirements on the value being matched. */
  private[logicsub] def classPattern(sym: BaseTypeSymbol): ClassLikeType =
    val params = sym.defn.get.tparams
    ClassLikeType(classTag(sym), params.map(_ => Wildcard.empty), Nil, params.map(_ => false), N)

  /** Interpret a source complement, returning the first operand that cannot
    * be tested at runtime. Check the syntax before substitution or simplification
    * can hide a parameter, e.g. in `~(Any | A)`. The solver's partial patterns
    * also admit rigid variables, which can become flexible at instantiation. */
  private[logicsub] def negatedPattern(term: Term)(interpretAlias: Term => Type): Either[Term, Type] =
    // Symbol lookup looks through type applications. Only the outermost
    // application can supply arguments, and every one must be unrestricted.
    def reference(t: Term): Opt[TypeSymbol] = t.withoutCaptures match
      case Term.TyApp(_, _) => N
      case head => head.completedTypeSymbol
    def names(t: Term, sym: TypeSymbol): Bool = reference(t).contains(sym)
    def unrestricted(t: Term): Bool = t.withoutCaptures match
      case Term.WildcardTy(in, out) => in.forall(names(_, builtins.Nothing)) && out.forall(names(_, builtins.Any))
      case _ => false
    def loop(t: Term, negated: Bool): Either[Term, Type] =
      def atom(ty: Type): Either[Term, Type] = Right(if negated then ~ty else ty)
      def record(base: Type, row: Term.Rcd): Either[Term, Type] =
        // A nominal val supplies storage even when the row omits 'val'.
        // Visit the written types before simplification can erase a variable.
        val nominal = AliasName.head(base).toBasic
        def stored(label: FieldLabel): Bool = nominal match
          case c: ClassLikeType => c.fieldsByLabel.get(label).exists(_.strict) ||
            c.member(label).exists(_.k === ImmutVal)
          case _ => false
        val fields = List.newBuilder[(FieldLabel, Type)]
        val entries = row.stats.iterator
        while entries.hasNext do entries.next() match
          case f: RcdField if f.key.isDefined && !f.tsym.mutable && f.readEffect.isEmpty =>
            val label = FieldLabel.from(f.key.get)
            if f.access != RcdField.Access.Stored && !stored(label) then return Left(t)
            loop(f.rhs, false) match
              case Right(ty) => fields += label -> ty
              case Left(invalid) => return Left(invalid)
          case _ => return Left(t)
        // Complement the whole record. Complementing every field would
        // require the field to exist even in the negative branch.
        val shape = ClassLikeType(objSym, Nil, fields.result().reverse.distinctBy(_._1).reverse, Nil, N)
        atom(ClassLikeType.intersection(this, base, shape): (c, row) =>
          c.intersectView(row.copy(sym = c.sym)))
      t.withoutCaptures match
        case Term.Neg(inner) => loop(inner, !negated)
        case Term.CompType(l, row: Term.Rcd, false) => loop(l, false).flatMap(record(_, row))
        case Term.CompType(row: Term.Rcd, r, false) => loop(r, false).flatMap(record(_, row))
        case Term.CompType(l, r, union) =>
          for
            a <- loop(l, negated)
            b <- loop(r, negated)
          yield if union != negated then a | b else a & b
        case Term.Lit(lit) => atom(InfCtx.mkTag(litTag(lit)))
        case Term.UnitVal() => atom(unitTy)
        case row: Term.Rcd => record(InfCtx.mkTag(objSym), row)
        // The empty domain in ⊥ → ⊤ makes the result and effect constraints vacuous.
        case Term.FunTy(Term.Tup(Fld(flags, p, N) :: Nil), result, N)
            if flags === FldFlags.empty && names(p, builtins.Nothing) && names(result, builtins.Any) =>
          atom(InfCtx.mkTag(fnSym))
        case other =>
          val (head, args) = other match
            case Term.TyApp(cls, ts) => cls -> ts
            case _ => other -> Nil
          reference(head) match
            case S(sym) if sym === builtins.Any && args.isEmpty => atom(Top)
            case S(sym) if sym === builtins.Nothing && args.isEmpty => atom(Bot)
            case S(sym: BaseTypeSymbol) if sym.defn.exists(_.tparams.length === args.length) && args.forall(unrestricted) =>
              atom(classPattern(sym))
            case S(alias: TypeAliasSymbol) if alias.defn.exists(_.rhs.nonEmpty) =>
              val ty = interpretAlias(other)
              if ty.closedPattern then atom(ty) else Left(other)
            case _ => Left(other)
    loop(term, true)

  def functionType(args: Ls[Type], ret: Type, eff: Type, overload: Overload): ClassLikeType =
    require(overload.params.arity.fixed && overload.params.arity.leading === args.length)
    val u = tupTy(args)
    val w = Ls(Wildcard.in(u), Wildcard.out(ret), Wildcard.out(eff))
    val i = Ls(true, false, false)
    ClassLikeType(fnSym, w, Nil, i, S(overload))
  // Keep the length first so extracting the positional fields shares the list.
  // Reuse the singleton types across all calls of the same arity.
  private val tupleLengths = HashMap.empty[Int, ClassLikeType]
  private val lengthLabel: Tree.Ident = Tree.Ident("length")
  /** The exact array type of a tuple. The length distinguishes prefixes from
    * complete tuples even in overload discriminators and structural bounds. */
  def tupTy(elems: Ls[Type]): ClassLikeType =
    val size = elems.length
    val length = tupleLengths.getOrElseUpdate(size, InfCtx.mkTag(litTag(IntLit(size))))
    val fields = elems.zipWithIndex.map:
      case (elemTy, idx) => (Tree.Ident(idx.toString): Tree.Ident, elemTy)
    ClassLikeType(arrSym, Nil, (lengthLabel -> length) :: fields, Nil, N)
  // A literal beyond the binary64 range denotes an infinity, which no finite
  // literal represents. Literals of the same sign share the first one seen.
  private val infinities = HashMap.empty[Bool, syntax.Literal]

  /** The literal that represents the value of an ordinary number. Distinct tags
    * must denote distinct values, since the solver treats them as disjoint.
    * Ordinary numbers are binary64 values at run time, so `1.0` is the
    * integer `1`, and integers that round to the same number are equal.
    * The result agrees with `Literal.sameValue`. An infinity is a decimal,
    * so that its tag does not descend from `Int`. */
  private def runtimeNumber(lit: syntax.Literal, value: Double): syntax.Literal =
    if value.isInfinite then infinities.getOrElseUpdate(value > 0, lit match
      case IntLit(n) => DecLit(BigDecimal(n)).withLoc(lit.toLoc)
      case _ => lit)
    else if value.isWhole then IntLit(BigDecimal(value).toBigInt).withLoc(lit.toLoc)
    else DecLit(BigDecimal(value)).withLoc(lit.toLoc)

  def litTag(lit: syntax.Literal): LiteralTag =
    val value = lit match
      // Int31 uses the boxed integer representation. Its literal and the corresponding
      // ordinary integer denote the same value.
      case MachineNumLit(MachineNum.Int31(n)) => IntLit(BigInt(n)).withLoc(lit.toLoc)
      case IntLit(n) if !Literal.isSafeInteger(n) => runtimeNumber(lit, n.toDouble)
      case DecLit(n) => runtimeNumber(lit, n.toDouble)
      case other => other
    val base = value match
      // A signed 31-bit integer has at most 30 non-sign bits.
      case IntLit(n) if n.bitLength <= 30 => S(builtins.Int31)
      case _: IntLit => S(builtins.Int)
      case _: StrLit => S(builtins.Str)
      case _: BoolLit => S(builtins.Bool)
      case MachineNumLit(num) => S(builtins.machineNumClass(num.tpe))
      case _: DecLit => S(builtins.Num)
      case _: UnitLit => N
    LiteralTag(LitSymbol(value), base.map(classTag))

/** The function types that have a single arrow representation. Other
  * argument intervals must retain their explicit Function arguments. */
private[logicsub] object ArrowType:
  def unapply(t: InfType)(using ctx: KCtx): Opt[(Ls[(FieldLabel, Type)], Type, Type, Overload)] = t match
    case ClassLikeType(sym = f, refinement = Nil, ov = S(overload),
        args = Wildcard(TupleType(fields), Top) :: Wildcard(Bot, ret) :: Wildcard(Bot, eff) :: Nil)
        if f === ctx.prim.fnSym => S((fields, ret, eff, overload))
    case _ => N

/** The positional fields of an exact tuple in index order. Partial array
  * refinements can arise during solving and must retain their field labels. */
private[logicsub] object TupleType:
  def unapply(t: Type)(using ctx: KCtx): Opt[Ls[(FieldLabel, Type)]] = t match
    case ClassLikeType(sym = a, args = Nil, refinement = (label: Tree.Ident, ClassLikeType(sym = tag: LiteralTag)) :: fields)
        if a === ctx.prim.arrSym && label.name === "length" =>
      tag.sym.lit match
        case IntLit(n) if n == fields.length && fields.iterator.zipWithIndex.forall((f, i) => f._1 match
            case id: Tree.Ident => id.name === i.toString
            case _ => false) =>
          S(fields.mapValues(_.read))
        case _ => N
    case _ => N

object InfCtx:
  def init(using st: Elaborator.State, ctx: Elaborator.Ctx, tl: TL, cfg: Config): InfCtx =
    given PrimCtx = new PrimCtx
    val root = InfCtx(N, HashMap.empty, Bot, Vector.single(new ConstraintScope))(using HashMap.empty)
    bindOperators(root)
    // The prelude declares Object's constructor without a body. It accepts
    // any value in its optional slot. The implicit parent of a singleton
    // with no written base invokes the same constructor with no arguments.
    val prim = root.prim
    prim.objSym.definition.foreach: obj =>
      (obj.paramsOpt.toList ::: obj.auxParams) match
        case ps :: Nil if ps.allParams.forall(_.sign.isEmpty) =>
          val fn = PolyFunType(ps.allParams.map(_ => Top), mkTag(prim.objSym), Bot, FunctionParams(ps))
          val scheme = PolyType(Nil, N, Nil, fn)
          root.constructors(prim.builtins.Object) = () => scheme
        case _ => ()
    root

  /** Give the primitive operators ordinary function types in the outermost scope.
    * The elaborator selects the symbol by arity and resolves aliases to that same
    * symbol. A local declaration with the same spelling has its own binding. */
  private def bindOperators(root: InfCtx)(using st: Elaborator.State): Unit =
    import BuiltinSymbol.Arity.*
    val prim = root.prim
    val int = mkTag(prim.classTag(prim.builtins.Int))
    val num = mkTag(prim.classTag(prim.builtins.Num))
    val big = mkTag(prim.classTag(prim.builtins.BigInt))
    val str = mkTag(prim.classTag(prim.builtins.Str))
    val bool = prim.boolTy
    def unary(arg: Type, result: Type) = prim.functionType(arg :: Nil, result, Bot, Overload.Signature(FunctionParams.fixed(1)))
    def binary(left: Type, right: Type, result: Type) = prim.functionType(left :: right :: Nil, result, Bot, Overload.Signature(FunctionParams.fixed(2)))
    def bind(name: Str, arity: BuiltinSymbol.Arity, signature: InfType): Unit =
      root += st.builtinOpsByArity((name, arity)) -> signature

    // Overload domains must be disjoint. Since Int extends Num, partition the
    // remaining numeric pairs according to the first non-integer operand.
    val nonInt = num & ~int
    val numeric = binary(int, int, int) & binary(nonInt, num, num) & binary(int, nonInt, num)
    val bigArithmetic = binary(big, big, big)
    val signed = unary(int, int) & unary(nonInt, num)
    bind("+", Unary, signed)
    bind("-", Unary, signed & unary(big, big))
    bind("~", Unary, unary(num, int) & unary(big, big))
    bind("!", Unary, unary(bool, bool))
    bind("typeof", Unary, unary(Top, str))
    val arithmetic = numeric & bigArithmetic
    // Only addition also concatenates strings.
    bind("+", Binary, arithmetic & binary(str, str, str))
    bind("-", Binary, arithmetic)
    bind("*", Binary, arithmetic)
    // Division can produce a fraction and remainder by zero produces NaN.
    val division = binary(num, num, num) & bigArithmetic
    bind("/", Binary, division)
    bind("%", Binary, division)
    val ordering = binary(num, num, bool) & binary(str, str, bool) & binary(big, big, bool)
    val equality = binary(Top, Top, bool)
    for op <- "<" :: "<=" :: ">" :: ">=" :: Nil do bind(op, Binary, ordering)
    for op <- "==" :: "!=" :: "===" :: "!==" :: Nil do bind(op, Binary, equality)
    val logical = binary(bool, bool, bool)
    root += st.andSymbol -> logical
    root += st.orSymbol -> logical

    // Sequencing evaluates both operands and preserves the second operand's type.
    val result = InfVar(root.lvl + 1, InfVarSymbol(TempSymbol(N, N, "A"), ""), false)
    bind(",", Binary, PolyType(result :: Nil, N, Nil, binary(Top, result, result)))

  def mkTag(s: ClsTag): ClassLikeType = ClassLikeType(s, Nil, Nil, Nil, N)
  def litTy(lit: Literal)(using ctx: InfCtx): ClassLikeType = mkTag(ctx.prim.litTag(lit))
  def funTy(args: Ls[Type], ret: Type, eff: Type, params: FunctionParams)(using ctx: KCtx): ClassLikeType =
    ctx.prim.functionType(args, ret, eff, Overload.Signature(params))
  /** Represent a first-order type using ordinary class and function types,
    * when no quantifier, guard or choice of arity would be lost. */
  private[logicsub] def mono(ty: InfType)(using KCtx): Opt[Type] = ty match
    case x: Type => S(x)
    // A single solver arrow describes one arity. Keep optional functions
    // intact so each direct call can select its own arity.
    case f @ PolyFunType(args, ret, eff, _) if f.arity.fixed =>
      val a = args.map(mono)
      val r = mono(ret)
      if (r::a).exists(_.isEmpty) then N
      else S(InfCtx.funTy(a.flatten, r.get, eff, f.params))
    case _ => N

  def tupTy(e: Ls[Type])(using ctx: InfCtx): ClassLikeType = ctx.prim.tupTy(e)
  def refinedObj(r: Ls[FieldLabel -> FieldType])(using ctx: InfCtx): ClassLikeType =
    ClassLikeType(ctx.prim.objSym, Nil, r, Nil, N)

/** Supplies the alternative while the solver checks the head of a disjunction.
  * Derived upper bounds inherit that alternative. A failed head passes all
  * `suffix` obligations to `cont`. Both fields participate in the solver's visit key. */
final case class SuffixCtx(suffix: Ls[SubOr], cont: KCtx)(using PrimCtx) extends KCtx:
  private[logicsub] def receiver(sym: BaseTypeSymbol) = cont.receiver(sym)
  def skolemBounds(v: InfVar, positive: Bool): Iterator[Type] = cont.skolemBounds(v, positive)
  def addub(s: InfVar, ub: Type, cs: Opt[Ls[SubOr]])(using CCtx, TL, Raise) = cs match
    case N => cont.addub(s, ub, S(suffix))
    case S(Nil) =>
    case S(cs) =>
      val residual = SubOr.appendResidual(cs, suffix)
      if residual.nonEmpty then cont.addub(s, ub, S(residual))

  // Only a guard runs with a pending suffix. Reachability tests D <: ⊥
  // and pattern tests D <: P can expose variables only positively in
  // D & ¬P. This also holds after propagation: isolating X in L <: X | P
  // gives L & ¬P <: X, and well-formedness requires P to be a pattern.
  // A general comparison may infer a lower bound only in the final arm,
  // which err hands back to the continuation without this suffix.
  def addlb(lb: Type, s: InfVar)(using CCtx, TL, Raise): Unit =
    assert(false, "A disjunction guard exposed a variable requiring a conditional lower bound")

  def err(parents: Ls[(Type, Type)], origin: Term, exp: Opt[InfType])
      (using CCtx, TL, Raise, Scope) =
    // Selecting D under an outer alternative or an arm can establish D only
    // conditionally. Only an unguarded continuation may retire its scope's
    // C ∨ D entries. Retire them as soon as D is required, before checking D.
    cont match
      case ctx: InfCtx if ctx.arm.isEmpty => summon[CCtx].cache.discharge(ctx.constraintScope, suffix)
      case _ => ()
    suffix.foreach(cont.constrain)

/** A lexical scope in a conditional arm. Constraints use the joint condition
  * of the arm and keep the level and extruded bounds of their lexical scope. */
private[logicsub] class ThenCtx(
  override val unguarded: InfCtx, enclosing: InfCtx, active: MatchCtx.Arm
) extends InfCtx(S(enclosing), HashMap.empty, unguarded.outRegAcc, unguarded.levelScopes)
    (using unguarded.varSt, unguarded.prim, unguarded.ctx, unguarded.cfg):
  override def arm = S(active)
  override def nest: ThenCtx = ThenCtx(unguarded, this, active)
  override def nestWithOuter(outer: InfVar): ThenCtx = ThenCtx(unguarded.nestWithOuter(outer), this, active)
  override def nextLevel: ThenCtx = ThenCtx(unguarded.nextLevel, this, active)
  override def constrain(c: SubOr)(using CCtx, TL, Raise) = active.enforce(c, unguarded)
