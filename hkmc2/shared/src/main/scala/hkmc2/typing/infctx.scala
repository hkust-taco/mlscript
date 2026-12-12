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
final case class SubOr(x: Type, y: Type, cs: Opt[Ls[SubOr]] = N):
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
  /** A handle into this collection. Its owner may retire it once. */
  final class Entry(private[StoredBounds] var bound: Opt[SubOr]):
    def retire(): Unit =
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

  def prepend(c: SubOr): Entry =
    val e = new Entry(S(c))
    entries = e :: entries
    size += 1
    e

class InfVarState:
  var lowerBounds: Ls[Type] = Nil
  val upperBounds = new StoredBounds

trait KCtx(using val prim: PrimCtx):
  /** Declared bounds available when testing a rigid atom in either polarity. */
  def skolemBounds(v: InfVar, positive: Bool): Iterator[Type]
  def subArg(x: TypeArg, y: TypeArg): Ls[SubOr] =
    SubOr(x.posPart,y.posPart) :: SubOr(y.negPart,x.negPart) :: Nil
  def constrain(c: SubOr)(using CCtx, TL, Raise) = c match
    case SubOr(x,y,N) => ConstraintSolver.constrain(x,y)(using this)
    case SubOr(x,y,S(Nil)) =>
    case SubOr(x,y,S(cs)) => ConstraintSolver.constrain(x,y)(using SuffixCtx(cs, this))
  def asSubcls(x: ClassLikeType, y: ClsTag): Opt[ClassLikeType] =
    if x.sym === y then S(x)
    else if x.sym.isStrictSubtagOf(y) then S(InfCtx.mkTag(y))
    else N

  def addub(s: InfVar, ub: Type, cs: Opt[Ls[SubOr]] = N)(using CCtx, TL, Raise): Unit
  def addlb(lb: Type, s: InfVar)(using CCtx, TL, Raise): Unit
  def err(parents: Ls[(Type, Type)], origin: Term, exp: Opt[InfType])
    (using CCtx, TL, Raise, Scope): Unit

/** The provisional type available inside the body of a function under inference.
  * Only a body that reads its own binding needs to tie the inferred arrow
  * back to the monomorphic recursion variable. */
final class RecursiveBinding(value: InfType):
  private var used = false
  def wasRead: Bool = used
  def read(): WhenInhabited[InfType] =
    used = true
    WhenInhabited.always(value)

class InfCtx(
  val parent: Option[InfCtx],
  val env: HashMap[Symbol, WhenInhabited[InfType] | RecursiveBinding],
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
    varSt.get(v.sym).iterator.flatMap: st =>
      if positive then st.upperBounds.iterator.collect { case SubOr(_, upper, None) => upper }
      else st.lowerBounds.iterator

  val lvl: Int = levelScopes.length
  def constraintScope: ConstraintScope = levelScopes.last
  def +=(p: Symbol -> InfType) = env.update(p._1, WhenInhabited.always(p._2))
  def get(sym: Symbol): Opt[WhenInhabited[InfType]] = env.get(sym) match
    case Some(b: RecursiveBinding) => Some(b.read())
    case Some(b: WhenInhabited[InfType]) => Some(b)
    case None => parent.flatMap(_.get(sym))
  private[logicsub] def arm: Opt[MatchCtx.Arm] = N
  private[logicsub] def unguarded: InfCtx = this
  def nest: InfCtx = InfCtx(Some(this), HashMap.empty, outRegAcc, levelScopes)
  def nestWithOuter(outer: InfVar): InfCtx = InfCtx(Some(this), HashMap.empty, outRegAcc | outer, levelScopes :+ new ConstraintScope)
  def nextLevel: InfCtx = InfCtx(Some(this), HashMap.empty, outRegAcc, levelScopes :+ new ConstraintScope)

  def addub(s: InfVar, ub: Type, cs: Opt[Ls[SubOr]] = N)(using CCtx, TL, Raise): Unit =
    val k = SubOr(s, ub, cs)
    if s.lvl < k.lvl then constraintScope.store(k, constraintScope.extruded)
    else
      val v = varSt.getOrElseUpdate(s.sym, new InfVarState)
      // A bound on a captured variable outlives this level. Only a discharge
      // at its owning level can retire it. Extrusions belong to this level.
      if levelScopes(s.lvl - 1).store(k, v.upperBounds) then
        v.lowerBounds.foreach(lb => constrain(SubOr(lb, ub, cs)))
  def addlb(lb: Type, s: InfVar)(using CCtx, TL, Raise): Unit =
   val k = SubOr(lb, s, N)
   if s.lvl < k.lvl then constraintScope.extruded.prepend(k)
   else
     val v = varSt.getOrElseUpdate(s.sym, new InfVarState)
     v.lowerBounds = lb :: v.lowerBounds
     v.upperBounds.iterator.foreach(p => constrain(SubOr(lb, p.y, p.cs)))
  def err(parents: Ls[(Type, Type)], origin: Term, exp: Opt[InfType])
     (using CCtx, TL, Raise, Scope) = 
   given InfCtx = this
   raise(ErrorReport(
       msg"Type error in ${origin.describe}${exp match
           case S(ty) => msg" with expected type ${ty.show}"
           case N => msg""
         }" -> origin.toLoc
       :: parents.reverse.map((lhs, rhs) =>
         val (x, y) = PrettyPrinter.displayBound(lhs, rhs)
         msg"because: cannot constrain  ${x.show}  <:  ${y.show}" -> N
       )
     ))
  // TODO
  def ubs(s: InfVarSymbol): Ls[Type] = varSt.getOrElseUpdate(s, new InfVarState).upperBounds.iterator.map(_.y).toList
  def lbs(s: InfVarSymbol): Ls[Type] = varSt.getOrElseUpdate(s, new InfVarState).lowerBounds
  // def withPrefix(x: Type, y: Type) = ???

class PrimCtx(using st: Elaborator.State, ctx: Elaborator.Ctx, cfg: Config):
  lazy val unitTy: ClassLikeType = InfCtx.mkTag(ctx.builtins.Unit)
  val objSym: ClsTag = ctx.get("Object").get.symbol.get.asTpe.get
  private lazy val int31Tag = PrimitiveSubtag(ctx.builtins.Int31, ctx.builtins.Int)
  /** The nominal tag used by both annotations and pattern tests for this declaration. */
  def classTag(sym: TypeSymbol): ClsTag =
    if sym === ctx.builtins.Int31 then int31Tag else sym
  private val strSym = ctx.get("Str").get.symbol.get.asTpe.get
  private val boolSym = ctx.get("Bool").get.symbol.get.asTpe.get
  lazy val boolCases = InfCtx.mkTag(litTag(BoolLit(true))) :: InfCtx.mkTag(litTag(BoolLit(false))) :: Nil
  def isBool(t: ClassLikeType): Bool = t.sym === boolSym && t.args.isEmpty && t.refinement.isEmpty
  val errSym: ClsTag = ctx.get("Error").get.symbol.get.asTpe.get
  val fnSym: ClsTag = ctx.get("Function").get.symbol.get.asTpe.get
  val arrSym: ClsTag = ctx.get("Array").get.symbol.get.asTpe.get
  def litTag(lit: syntax.Literal): LiteralTag =
    // Int31 uses the boxed integer representation. Its literal and the corresponding
    // ordinary integer denote the same value.
    val value = lit match
      case MachineNumLit(MachineNum.Int31(n)) => IntLit(BigInt(n)).withLoc(lit.toLoc)
      case other => other
    val base = value match
      // A signed 31-bit integer has at most 30 non-sign bits.
      case IntLit(n) if n.bitLength <= 30 => S(int31Tag)
      case _: IntLit => S(ctx.builtins.Int)
      case _: StrLit => S(strSym)
      case _: BoolLit => S(boolSym)
      case MachineNumLit(num) => S(ctx.builtins.machineNumClass(num.tpe))
      case _: DecLit | _: UnitLit => N
    LiteralTag(LitSymbol(value), base)

object InfCtx:
  def init(using st: Elaborator.State, ctx: Elaborator.Ctx, tl: TL, cfg: Config): InfCtx =
    given PrimCtx = new PrimCtx
    InfCtx(N, HashMap.empty, Bot, Vector.single(new ConstraintScope))(using HashMap.empty)
  def mkTag(s: ClsTag): ClassLikeType = ClassLikeType(s, Nil, Nil, Nil, N)
  def litTy(lit: Literal)(using ctx: InfCtx): ClassLikeType = mkTag(ctx.prim.litTag(lit))
  def funTy(args: Ls[Type], ret: Type, eff: Type)(using ctx: InfCtx): ClassLikeType =
    val u = tupTy(args)
    val w = Ls(Wildcard.in(u), Wildcard.out(ret), Wildcard.out(eff))
    val i = Ls(true, false, false)
    ClassLikeType(ctx.prim.fnSym, w, Nil, i, S(0))
  // def arrayTy(elem: Type)(using ctx: InfCtx) = ClassLikeType(ctx.prim.arrSym, Ls(elem), Nil, Nil)
  def tupTy(e: Ls[Type])(using ctx: InfCtx): ClassLikeType =
    // val refine = (Tree.Ident("size"): Tree.Ident, litTy(IntLit(e.length))) :: e.zipWithIndex.map:
    //   case (elemTy, idx) => (Tree.Ident(idx.toString): Tree.Ident, elemTy)
    // ClassLikeType(ctx.prim.arrSym, Ls(e.foldLeft[Type](Bot)(_ | _)), refine, Ls(true), N)
    val refine = e.zipWithIndex.map:
      case (elemTy, idx) => (Tree.Ident(idx.toString): Tree.Ident, elemTy)
    ClassLikeType(ctx.prim.arrSym, Nil, refine, Nil, N)
  def refinedObj(r: Ls[Tree.Ident -> Type])(using ctx: InfCtx): ClassLikeType =
    ClassLikeType(ctx.prim.objSym, Nil, r, Nil, N)

/** Supplies the alternative while the solver checks the head of a disjunction.
  * Derived upper bounds inherit that alternative. A failed head passes all
  * `suffix` obligations to `cont`. Both fields participate in the solver's visit key. */
final case class SuffixCtx(suffix: Ls[SubOr], cont: KCtx)(using PrimCtx) extends KCtx:
  def skolemBounds(v: InfVar, positive: Bool): Iterator[Type] = cont.skolemBounds(v, positive)
  def addub(s: InfVar, ub: Type, cs: Opt[Ls[SubOr]] = N)(using CCtx, TL, Raise) = cs match
    case N => cont.addub(s, ub, S(suffix))
    case S(Nil) =>
    case S(cs) =>
      val residual = SubOr.appendResidual(cs, suffix)
      if residual.nonEmpty then cont.addub(s, ub, S(residual))
  def addlb(lb: Type, s: InfVar)(using CCtx, TL, Raise) = ???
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
