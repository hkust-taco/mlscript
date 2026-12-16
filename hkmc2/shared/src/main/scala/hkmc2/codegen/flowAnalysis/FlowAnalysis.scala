package hkmc2
package codegen
package flowAnalysis

import scala.jdk.CollectionConverters.MapHasAsScala
import utils.*
import hkmc2.utils.*, shorthands.*
import hkmc2.Message.MessageContext
import semantics.*
import syntax.Tree
import scala.collection.mutable
import scala.collection.mutable.{Set as MutSet, Map as MutMap, LinkedHashMap, LinkedHashSet}


object FlowAnalysis:
  object TraceScope:
    val NonAffineSyms = "flow-analysis/non-affine"
    val AccumulatorSym = "flow-analysis/accumulator"
    val Effects = "flow-analysis/effects"

  class State(using val eState: Elaborator.State):
    val resultToSite = new java.util.IdentityHashMap[Result, ResultSite].asScala
    
    /** This buffer is currently only used internally for logging (`logNonAffineSyms` and `logAccumulatorSyms`) */
    val stratVars = mutable.Buffer.empty[ValVar]

    private def siteName(result: Result): Str = result match
      case FunRef(fun, _) => fun.nme
      case Lambda(_, _) => "lambda"
      case Value.SimpleRef(sym) => sym.nme
      case Value.MemberRef(sym, _) => sym.nme
      case Value.This(sym) => sym.nme
      case _ => "result"
  
    extension (instPath: InstantiationPath.Absolute)
      def mkFunName(using Elaborator.State): String =
        instPath.sites
          .map: i =>
            i.getReferredFun.get.name
          .mkString("_")
      def showInstPath(using SymbolPrinter, Raise, ShowCfg): Str =
        if instPath.sites.isEmpty then "<root>" else instPath.sites.map(_.showRefSite).mkString(".")
    
    extension (site: ResultSite)
      def getResult = site.result
      def getReferredSym: Symbol =
        site.getReferredSymOpt.getOrElse(lastWords(s"assumption failed: ${site.getResult} is not a SimpleRef, MemberRef, or ThisRef"))
      def getReferredSymOpt: Opt[Symbol] =
        site.getResult match
        case Value.SimpleRef(s) => S(s)
        case Value.MemberRef(bms, _) => S(bms)
        case Value.This(sym) => S(sym)
        case e => N
      def getReferredFun(using Elaborator.State): Option[TermSymbol] =
        site.getResult match
        case FunRef(f, _) => Some(f)
        case _ => None
      def showRefSite(using SymbolPrinter, Raise, ShowCfg): Str =
        summon[SymbolPrinter].printSymbol(site)
    
    extension (instance: FunSiteInstance)
      def showFunSiteInstance(using SymbolPrinter, Raise, ShowCfg): Str =
        val funStr = instance.site match
          case (funSym: TermSymbol, whichParamList) => s"${summon[SymbolPrinter].printSymbol(funSym)}#$whichParamList"
          case lambdaSite: ResultSite => lambdaSite.showRefSite
        s"$funStr @ ${instance.instantiationPath.showInstPath}"
    
    extension (r: Result)
      def site = resultToSite.get(r) match
        case None =>
          val site = ResultSite(r, siteName(r))
          resultToSite(r) = site
          site
        case Some(site) => site
  
  
  def apply(
    pgrm: Program,
    mono: Bool,
    nonAffineTracking: Bool,
    accumulatorTracking: Bool,
    logEffects: Bool,
  )(using Config, TraceLogger, Elaborator.State, Raise, SymbolPrinter) =
    given State = new State
    val pre = new FlowPreAnalyzer(pgrm)
    val collector = new FlowConstraintsCollector(
      pre,
      mono,
      nonAffineTracking,
      accumulatorTracking,
    )
    val solver = new FlowConstraintSolver(collector)(collector.globalScope)
    solver.solve()
    solver.log()
    if config.checkInvariants then solver.assertConcrete()
    val tl = summon[TraceLogger]
    if logEffects then tl.scoped(TraceScope.Effects):
      if tl.isTracing then EffectAnalysis.logResults(solver)
    solver
  
  // * FIXME: not all symbols have irDefn; add and look up an irHeader instead
  def hasPureAnnotation(call: Call, whichArgList: Int): Bool = call.fun match
    case Value.SimpleRef(b: BuiltinSymbol) => whichArgList == 0 && b.isPure
    case p => p.targetSymbol.exists:
      case s: TermSymbol => s.irFunDefn match
        case S(fun) => whichArgList < fun.params.size && fun.annotations.exists(_.isInstanceOf[Annot.Pure])
        case N => s.defn.exists: fun =>
          whichArgList < fun.params.size && fun.annotations.exists(_.isInstanceOf[Annot.Pure])
      case _ => false

  def mkTraceLogger(
    cfg: Config.FlowAnalysisConfig,
    prefix: Str,
    sink: DebugSink,
  )(using printer: DebugPrinter): TraceLogger =
    val debug = new DebugContext:
      override protected def forceUids: Bool = printer.showUids
    new TraceLogger(debug, sink, indentWhenDisabled = true, prefix = prefix):
      protected def phaseEnabled(config: Config.Debug): Bool = false
      protected def forceTrace(scope: Opt[Str]): Bool = scope match
        case S(TraceScope.NonAffineSyms) => cfg.logNonAffine
        case S(TraceScope.AccumulatorSym) => cfg.logAccumulator
        case S(TraceScope.Effects) => cfg.logEffects
        case _ => cfg.debug
    
end FlowAnalysis


class ResultSite(val result: Result, name: Str)(using eState: Elaborator.State) extends Symbol(using eState):
  def nme: Str = name
  def subst(using SymbolSubst): ResultSite = this
  def toLoc: Opt[Loc] = result.toLoc

/** A list of reference sites that identify an instantiation.
  *
  * - `Relative` paths start at the SCC whose [[StratGraph]] is being built.
  * - `Absolute` paths start at the program root.
  *
  * On instantiation, the instantiator appends the current relative path at the
  * SCC to a absolute path, if the instantiator is at the program root, or a
  * relative path, if the instantiator is at another polymorphic SCC, to build
  * an instantiated new path.
  */
enum InstantiationPath:
  case Relative(sites: Ls[ResultSite])
  case Absolute(sites: Ls[ResultSite])

  def sites: Ls[ResultSite]

  def :+(site: ResultSite): InstantiationPath = this match
      // ? Performance?
      case Relative(prefix) => Relative(prefix ::: site :: Nil)
      case Absolute(prefix) => Absolute(prefix ::: site :: Nil)

  def ++(suffix: Relative): InstantiationPath = this match
      // ? Performance?
      case Relative(prefix) => Relative(prefix ::: suffix.sites)
      case Absolute(prefix) => Absolute(prefix ::: suffix.sites)

object InstantiationPath:
  extension (path: Absolute)
    def inits: Iterator[Absolute] =
      for init <- path.sites.inits if init.nonEmpty yield Absolute(init)

/** Either the class or the length of a tuple. */
type CtorCls = ClassLikeSymbol | Int
/** Either a selection's symbol or a constant index. */
type SelField = TermSymbol | Int
type FunSite = (funSym: TermSymbol, whichParamList: Int) | ResultSite
type CallSite = (site: ResultSite, whichArgList: Int)
type FlowSite = ResultSite | FunSite | CallSite
type FunSiteInstance = SiteInstance[FunSite]


object TrackableFieldSelect:
  def unapply(s: Select): Opt[Path -> (field: TermSymbol, owner: ClassSymbol)] =
    s.symbol match
    case S(sSym) if sSym.asTrm.exists(_.decl.exists(_.isInstanceOf[Param])) =>
      val tSym = sSym.asTrm.get
      for
        owner <- tSym.owner
        cls <- owner.asCls
        if cls.tree.clsParams.size === 1
        // The fields of external classes are not initialized from constructor arguments
        // visible in the IR. For instance, `Array`'s `length` field is also read on tuples,
        // which are not constructed as `Array` instances.
        if !cls.defn.exists(Inheritance.isExternal)
      yield s.qual -> (tSym, cls)
    case _ => N

object PossibleTrackableTupleSelect:
  def unapply(s: Result)(using eState: Elaborator.State): Opt[Value.SimpleRef -> Int] =
    s match
    case Call(
      p,
      (Arg(N, ref@Value.SimpleRef(scrut)) :: Arg(N, Value.Lit(Tree.IntLit(n))) :: Nil) :: Nil
    ) if p.targetSymbol.contains(eState.tupleGetSymbol) => S(ref -> n.toInt)
    case _ => N

object TrackableSelect:
  def unapply(s: Result)(using pre: FlowPreAnalyzer, eState: Elaborator.State): Opt[(from: Path, field: SelField, owner: CtorCls)] =
    given fState: FlowAnalysis.State = pre.fState
    s match
    case sel@PossibleTrackableTupleSelect((ref@Value.SimpleRef(scrut)) -> ith) =>
      pre.res.getEnclosingMatchesForSel(sel.site).find(_._1.getReferredSymOpt.contains(scrut)).flatMap:
        case (_, Some(tupSize: Int)) => S(ref, ith, tupSize)
        case _ => N
    case TrackableFieldSelect(qual, field -> owner) =>
      Some((qual, field, owner))
    case _ => N

object MemberRefTo:
  def unapply(p: Path): Opt[(targetSymbol: DefinitionSymbol[?], selectedFrom: Opt[Path])] =
    p.targetSymbol.map: target =>
      target -> p.match
        case Select(qual, _) => S(qual)
        case DynSelect(qual, _, DynSelectKind.Member(_)) => S(qual)
        case SuperSelect(qual, _, _) => S(qual)
        case _ => N

object CtorProducer:
  /** Extracts result forms that produce a concrete `Ctor` flow strategy. */
  def unapply(r: Result)(using Elaborator.State): Opt[(ctorCls: CtorCls, args: Ls[Arg], selectedFrom: Opt[Path])] =
    r match
    case Instantiate(_, MemberRefTo(cls: ClassSymbol, qual), argss) => S(cls, argss.flatten, qual)
    case Call(MemberRefTo(cls: ClassCtorSymbol, qual), argss) => S(cls.associatedCls, argss.flatten, qual)
    case MemberRefTo(ctor: ModuleOrObjectSymbol, qual) => S(ctor, Nil, qual)
    case Tuple(_, args) => S(args.size, args, N)
    case _ => N

object FunRef:
  def unapply(s: Path)(using Elaborator.State): Option[TermSymbol -> Opt[Path]] = s match
    case MemberRefTo(tSym: TermSymbol, qual)
      if (tSym.k is syntax.Fun) && tSym.owner.forall(_.asMod.isDefined) => S(tSym -> qual)
    case _ => N


sealed trait Strat

sealed trait ProdStrat[Var <: Strat] extends Strat
sealed trait ConsStrat[Var <: Strat] extends Strat

final case class Constraint[Var <: Strat](prod: ProdStrat[Var], cons: ConsStrat[Var])

/** A flow variable in the subtyping graph for flow `Self` (value flow or effect flow). */
sealed abstract class StratVar[Self <: Strat](
  val name: Str,
  val sourceSymbol: Opt[Symbol],
  val generatedForFun: Opt[TermSymbol],
)(using eState: Elaborator.State)
  extends Symbol(using eState) with ProdStrat[Self] with ConsStrat[Self]:
  def nme: Str = name
  def subst(using SymbolSubst): this.type = this
  def toLoc: Opt[Loc] = sourceSymbol.flatMap(_.toLoc)
  // Bounds belong to this analysis-local variable and are populated by FlowConstraintSolver.
  val upperBounds: mutable.Set[ConsStrat[Self]] = LinkedHashSet.empty
  val lowerBounds: mutable.Set[ProdStrat[Self]] = LinkedHashSet.empty

object StratVar:
  private[flowAnalysis] def formatName(nme: String, defaultName: String, generatedForFun: Opt[TermSymbol]): Str =
    val ownName = if nme.isEmpty then defaultName else nme
    generatedForFun.fold(ownName)(fun => s"${ownName}_for_${fun.nme}")

final case class VarBinding[Var <: Strat](external: StratVar[Var], proxy: StratVar[Var])

/** A strategy tied to an IR site. */
sealed trait StratAtSite[S <: FlowSite]:
  /** The IR site that ties to this strategy.
   *
   *  For example, for a [[FunProd]], the site is the function definition; for a
   *  [[FunCons]], the site is the function call (with the index of the
   *  parameter list called).
   */
  def site: S

  /** The path of instantiations leading to this site.
   *
   *  The program's root path is `Absolute(Nil)`. In polymorphic analysis, the
   *  SCC's own strategies start at `Relative(Nil)`. Entering a constructor
   *  appends its site to the current path. Instantiating a function scheme
   *  appends the function reference, followed by the scheme's own strategies'
   *  relative paths.
   */
  def instantiationPath: InstantiationPath

  /** An instance identifying this site under a particular instantiation in the
    * global analysis. It requires an absolute instantiation path, of course.
    */
  def siteInstance: SiteInstance[S] = instantiationPath match
    case path: InstantiationPath.Absolute => SiteInstance(site, path)
    case path: InstantiationPath.Relative => lastWords("a relative path has no global site instance")

  /** Whether this strategy's instantiation path contains a constructor reference.
    * This includes strategies in the constructor body and in functions
    * instantiated (either directly or indirectly) from it.
    *
    * Since we do not specialize constructors, we do not specialize functions
    * instantiated (either directly or indirectly) from constructor bodies as
    * well.
    */
  def inConstructor(using FlowAnalysis.State, Elaborator.State): Bool =
    instantiationPath.sites.exists(_.getReferredFun.isEmpty)

case class SiteInstance[S <: FlowSite](site: S, instantiationPath: InstantiationPath.Absolute):
  def pp(using FlowAnalysis.State): Str = site match
    case (sym: TermSymbol, idx: Int) => s"${sym.nme}#$idx"
    case (r: ResultSite, idx: Int) => s"${r.getResult}#$idx"
    case r: ResultSite => s"${r.getResult}"


// * Value Flow

type ValProd = ProdStrat[ValVar]
type ValCons = ConsStrat[ValVar]

extension (c: ValCons)
  /** Whether this consumer observes the value at runtime and therefore keeps it live,
    * as opposed to a flow variable or an analysis-only marker.
    */
  def isConcreteConsumer: Bool = c match
    case _: FunCons | _: CtorCons | UnknownCons => true
    case _: ValVar | NonAffine | Accumulator | _: IntoParam | _: PossibleAccumulator => false

final class ValVar(name: Str, sourceSymbol: Opt[Symbol], generatedForFun: Opt[TermSymbol])(using fState: FlowAnalysis.State)
  extends StratVar[ValVar](name, sourceSymbol, generatedForFun)(using fState.eState):
  fState.stratVars += this
  lazy val asIntoParam = new ValVar.IntoParamImpl(this)
  lazy val asPossibleAccumulator = new ValVar.PossibleAccumulatorImpl(this)

object ValVar:
  final class IntoParamImpl private[ValVar] (val s: ValVar) extends ValCons:
    override def toString(): String = s"IntoParam($s)"
  final class PossibleAccumulatorImpl private[ValVar] (val s: ValVar) extends ValCons:
    override def toString(): String = s"PossibleAccumulator($s)"
  

  def fresh(nme: Str, sourceSymbol: Opt[Symbol], generatedForFun: Opt[TermSymbol])(using FlowAnalysis.State): ValVar =
    new ValVar(StratVar.formatName(nme, "$stratvar", generatedForFun), sourceSymbol, generatedForFun)

type IntoParam = ValVar.IntoParamImpl
type PossibleAccumulator = ValVar.PossibleAccumulatorImpl

// strategies for constraint endpoints that do not represent real producer/consumer
// but mark some properties (unknown, non-affine, etc.) of the corresponding upper/lower bounds.
sealed trait MarkerProdStrat extends ValProd
sealed trait MarkerConsStrat extends ValCons

case object UnknownProd extends MarkerProdStrat

case object UnknownCons extends MarkerConsStrat
case object NonAffine extends MarkerConsStrat
case object Accumulator extends MarkerConsStrat

/** A constructor-consuming IR site (such as a destructuring match or field access) that records
 *  every [[Ctor]] or [[MarkerProdStrat]] flowing into it in [[srcs]].
 */
sealed trait CtorCons extends ValCons with StratAtSite[ResultSite]:
  val srcs: mutable.Set[Ctor | MarkerProdStrat] = MutSet.empty

class FunProd(
  val site: FunSite,
  val instantiationPath: InstantiationPath,
)(
  val params: Ls[ValCons],
  /** The number of leading `params` that are not optional (see `LoweredParamList.paramCountLB`). */
  val requiredParamCount: Int,
  val restParam: Opt[ValCons],
  val res: ValProd,
  val capturedVarUpperbound: ValVar,
  val effect: OptEffVar,
) extends ValProd with StratAtSite[FunSite]:
  def paramInfo: (Int, Int, Bool) = (params.size, requiredParamCount, restParam.isDefined)
  val dsts: mutable.Set[FunCons | MarkerConsStrat] = MutSet.empty
  override def toString(): String =
    s"(${params.map(_.toString()).mkString(", ")}) -> ${res.toString()}"

class Ctor(
  val site: ResultSite,
  val instantiationPath: InstantiationPath,
)(
  val ctor: CtorCls,
  val args: Ls[SelField -> ValProd]
) extends ValProd with StratAtSite[ResultSite]:
  val dsts: mutable.Set[CtorCons | MarkerConsStrat] = MutSet.empty
  override def toString(): String =
    s"$ctor(${args.map(_.toString()).mkString(", ")})"


class FunCons(
  val site: CallSite,
  val instantiationPath: InstantiationPath,
)(
  val params: Ls[ValProd],
  val res: ValCons,
  val effect: OptEffVar,
) extends ValCons with StratAtSite[CallSite]:
  val srcs: mutable.Set[FunProd | MarkerProdStrat] = MutSet.empty
  override def toString(): String =
    s"(${params.map(_.toString()).mkString(", ")}) -> ${res.toString()}"

class FieldSel(
  val site: ResultSite,
  val instantiationPath: InstantiationPath,
)(
  val field: SelField,
  val selectsFrom: CtorCls,
  val consVar: ValVar
) extends CtorCons

class Dtor(
  val site: ResultSite,
  val instantiationPath: InstantiationPath,
) extends CtorCons


// * Effect Flow

type EffProd = ProdStrat[EffVar]
type EffCons = ConsStrat[EffVar]

final class EffVar(name: Str, sourceSymbol: Opt[Symbol], generatedForFun: Opt[TermSymbol])(using Elaborator.State)
  extends StratVar[EffVar](name, sourceSymbol, generatedForFun)

object EffVar:
  def fresh(nme: Str, sourceSymbol: Opt[Symbol], generatedForFun: Opt[TermSymbol])(using fState: FlowAnalysis.State): EffVar =
    new EffVar(StratVar.formatName(nme, "$effvar", generatedForFun), sourceSymbol, generatedForFun)(using fState.eState)

/** [[NoEffVar]] marks the absence of an allocated [[EffVar]] (an unboxed `None`).
 *  In producer positions it denotes a pure entity (no effects produced); in consumer
 *  positions (e.g., top-level code or `@pure` sites) it discards incoming effects.
 */
case object NoEffVar

/** Optional [[EffVar]] ([[NoEffVar]] avoids allocating an [[EffVar]] and its bound sets). */
type OptEffVar = EffVar | NoEffVar.type

extension (effect: OptEffVar)
  inline def fold[A](inline ifNone: => A)(inline f: EffVar => A): A = effect match
    case NoEffVar => ifNone
    case variable: EffVar => f(variable)

  inline def map(inline f: EffVar => EffVar): OptEffVar =
    effect.fold[OptEffVar](NoEffVar)(f)

  inline def foreach(inline f: EffVar => Unit): Unit =
    effect.fold(())(f)

/** Concrete effect atoms that can appear as lower bounds of an [[EffVar]]. */
sealed trait EffectAtom extends EffProd

/** An effect that is always observable by the caller and cannot be masked. */
case object UnsafeEta extends EffectAtom


/** The symbol for member (a function or a constructor) in an SCC. */
type SccMemberSymbol = TermSymbol | ClassSymbol

/** A strongly connected component of the call graph, with its [[members]] in
 *  traversal order. In flow analysis, collection and instantiation use the same
 *  SCC to determine which strategy variables are local.
 */
final class Scc(val members: Ls[SccMemberSymbol]):
  private val set = members.toSet
  
  def contains(sym: SccMemberSymbol): Bool =
    set.contains(sym)
  
  def functions: Iterator[TermSymbol] =
    members.iterator.collect { case f: TermSymbol => f }
  
  def constructors: Iterator[ClassSymbol] =
    members.iterator.collect { case c: ClassSymbol => c }

/** A solved strategy graph shared by the members of an SCC, reusable through
 *  polymorphic instantiation (see `Instantiator`).
 * 
 *  In practice, this is for instantiating a function producer ([[FunProd]]),
 *  corresponding to function's polymorphic splitting. But [[StratScheme]]
 *  itself is general enough to represent a scheme for arbitrary strategies.
 *  
 *  Whenever in the scheme there is an (reference to an) external strategy
 *  variable that is not part of the scheme (e.g., a captured variable), the
 *  collector creates a proxy of that external strategy variable and uses it in
 *  place of the external strategy variable in [[strategies]] and the mapping is
 *  in [[environment]]. During instantiation, the collector replaces the proxy
 *  with the strategy variable for the current scope in appropriate bounds of
 *  the instantiated variables.
 * 
 *  @param scc The SCC producing this graph.
 *  @param strategies The (solved) strategies, containing strategy variables,
 *    producers, or consumers, that need to be duplicated on instantiation.
 *  @param environment A list of environment entries (external strategy variable
 *    -> internal strategy variable).
 */
final class StratGraph(
  val scc: Scc,
  val strategies: Ls[Strat],
  val environment: Ls[VarBinding[?]],
)

/** A scheme for polymorphic instantiation of a [[StratGraph]].
 *  
 *  Instantiation duplicates the graph and returns the copy of [[root]].
 */
final class StratScheme(val graph: StratGraph, val root: ValVar)

class FlowPreAnalyzer(val pgrm: Program)(using
  val tl: TraceLogger,
  val eState: Elaborator.State,
  val fState: FlowAnalysis.State,
  val raise: Raise,
  val symbolPrinter: SymbolPrinter
) extends BlockTraverser:
  val traceSymbolPrinter = SymbolPrinter(symbolPrinter.dbgScp.nest)
  
  // Records the local definitions and captured variables of the current
  // nested function/lambda.
  // This tracking of captured variables is needed for propagating non-affine
  // information through FunProds.
  private case class CaptureTrackingInfo(
    locallyDefined: MutSet[Symbol],
    captured: LinkedHashSet[Symbol]
  )
  private var currentCaptureInfo: Opt[CaptureTrackingInfo] = N
  private var currentAffinityCount = res.affinityCounts
  
  
  ctxTracker.inTopLvl:
    applyBlock(pgrm.main)
  
  object res:
    val primitiveStratVar = ValVar.fresh("unknown", N, N)
    val rootFunDefns = LinkedHashMap.empty[TermSymbol, FunDefn]
    val rootValDefns = LinkedHashMap.empty[TermSymbol, ValDefn]
    val funSymToFunDefn = MutMap.empty[TermSymbol, FunDefn]
    val matchScrutToMatchBlock = MutMap.empty[ResultSite, Match]
    val labelSymToLabelBlk = MutMap.empty[Symbol, Label]
    val matchScrutToCtxOfMatch = MutMap.empty[ResultSite, Ls[InCtx]]
    val labelSymToCtxOfLabel = MutMap.empty[Symbol, Ls[InCtx]]
    val selToCtxOfSel = MutMap.empty[ResultSite, Ls[InCtx]]
    val modSymToBms = MutMap.empty[Symbol, BlockMemberSymbol]
    val generatedVars = LinkedHashMap.empty[Symbol, ValVar] // TODO: tighten `Symbol` type!
    val generatedEffects = LinkedHashMap.empty[Symbol, OptEffVar] // TODO: tighten `Symbol` type! // TODO: populate for getters!
    val capturedVars = LinkedHashMap.empty[FunSite, LinkedHashSet[Symbol]]
    val affinityCounts = MutMap.empty[Symbol, Int].withDefaultValue(0)
    def getEnclosingMatchesForSel(selSite: ResultSite) =
      selToCtxOfSel.get(selSite).fold(Iterator.empty):
        _.iterator
        .collect:
          case InCtx.MtchBody(m, cse) => m.scrut.site -> cse
    lazy val nonAffineSyms: Set[Symbol] = affinityCounts
      .iterator
      .collect:
        case (sym, n) if n > 1 => sym
      .filterNot:
        case ts: TermSymbol => rootFunDefns.contains(ts)
        case _ => false
      .toSet

  end res
  
  enum InCtx:
    case TopLvl()
    case Mod(mod: ClsLikeBody)
    case ModCtor(mod: ClsLikeBody)
    case Cls(cls: ClsLikeDefn)
    case ClsPreCtor(cls: ClsLikeDefn)
    case ClsCtor(cls: ClsLikeDefn)
    case Fn(f: FunDefn)
    case Lam(lam: Lambda)
    case LblBody(l: Label)
    case MtchBody(m: Match, cse: Opt[CtorCls])
    case BegnBody(b: Begin)
    case Scped(s: Scoped)
  
  private object ctxTracker:
    private var ctx: Ls[InCtx] = Nil
    private def isTopLvlLikeFunCtx(ctx0: Ls[InCtx]): Boolean =
      ctx0.forall:
        case InCtx.TopLvl() => true
        case InCtx.Mod(_) => true
        case InCtx.ModCtor(_) => true
        case InCtx.BegnBody(_) => true
        case InCtx.Scped(_) => true
        case _ => false
  
    def getAllCtx = ctx
    def isTopLvlLikeModuleCtx: Boolean =
      ctx.forall:
        case InCtx.TopLvl() => true
        case InCtx.BegnBody(_) => true
        case InCtx.Scped(_) => true
        case _ => false
    def registerStratVar(sym: Symbol, nme: String): Unit =
      val currentRootFun = ctx.tails.collectFirst:
        case InCtx.Fn(fun) :: tl if isTopLvlLikeFunCtx(tl) => fun.dSym
      res.generatedVars.getOrElseUpdate(sym, ValVar.fresh(nme, S(sym), currentRootFun))
    
    private inline def withCtx(newCtx: InCtx)(inline body: => Any)(after: => Unit = ()): Unit =
      ctx = newCtx :: ctx
      body
      ctx = ctx.tail
      after
    
    inline def inMod(mod: ClsLikeBody)(inline body: => Any) =
      withCtx(InCtx.Mod(mod))(body)()
    
    inline def inFun(fun: FunDefn)(inline body: => Any) =
      // each param list is a closure over the params of the lists before it
      def withParamListCaptureInfo(paramLists: Iterator[(LoweredParamList, Int)]): Unit = paramLists.nextOption() match
        case N => body
        case S((pl, whichParamList)) =>
          val locallyDefined = MutSet.from[Symbol](pl.paramSyms)
          locallyDefined += fun.sym
          locallyDefined += fun.dSym
          withCaptureInfo((fun.dSym, whichParamList), locallyDefined):
            withParamListCaptureInfo(paramLists)
      withCtx(InCtx.Fn(fun))(withParamListCaptureInfo(fun.params.iterator.zipWithIndex)):
        res.funSymToFunDefn(fun.dSym) = fun
        if isTopLvlLikeFunCtx(ctx) then
          res.rootFunDefns.addOne(fun.dSym -> fun)
    
    inline def inLabelBody(label: Label)(inline body: => Any) =
      withCtx(InCtx.LblBody(label))(body):
        res.labelSymToLabelBlk.addOne(label.label -> label)
        res.labelSymToCtxOfLabel.addOne(label.label -> ctx)
    
    inline def inMatchBody(m: Match, cse: Opt[CtorCls])(inline body: => Any): Unit =
      withCtx(InCtx.MtchBody(m, cse))(body):
        res.matchScrutToMatchBlock.addOne(m.scrut.site -> m)
        res.matchScrutToCtxOfMatch.addOne(m.scrut.site -> ctx)
    
    def isEnclosingMatchScrutSym(sym: Symbol): Boolean =
      ctx.exists:
        case InCtx.MtchBody(m, _) => m.scrut match
          case Value.SimpleRef(s) => s is sym
          case Value.MemberRef(bms, disamb) => disamb is sym
          case _ => false
        case _ => false
    
    inline def inBeginBody(begin: Begin)(inline body: => Any) =
      withCtx(InCtx.BegnBody(begin))(body)()
    
    inline def inScoped(scpd: Scoped)(inline body: => Any) =
      withCtx(InCtx.Scped(scpd))(body)()
    
    inline def inLam(lam: Lambda)(inline body: => Any) =
      val locallyDefined = MutSet.empty[Symbol]
      lam.params.paramSyms.foreach(locallyDefined += _)
      withCtx(InCtx.Lam(lam))(withCaptureInfo(lam.site, locallyDefined)(body))()
    
    inline def inTopLvl(inline body: => Any) =
      assert(ctx.isEmpty)
      withCtx(InCtx.TopLvl())(body):
        assert(ctx.isEmpty)
    
    inline def inModCtor(mod: ClsLikeBody)(inline body: => Any) =
      assert(ctx.head.matches{ case _: InCtx.Mod => true })
      withCtx(InCtx.ModCtor(mod))(body):
        assert(ctx.head.matches{ case _: InCtx.Mod => true })
    
    inline def inCls(cls: ClsLikeDefn)(inline body: => Any) =
      withCtx(InCtx.Cls(cls))(body)()
    
    inline def inClsPreCtor(cls: ClsLikeDefn)(inline body: => Any) =
      withCtx(InCtx.ClsPreCtor(cls))(body)()
    
    inline def inClsCtor(cls: ClsLikeDefn)(inline body: => Any) =
      withCtx(InCtx.ClsCtor(cls))(body)()
  
  end ctxTracker
  
  private def recordAffinityUse(s: LocalVarSymbol | TermSymbol): Unit =
    s match
    case _: ClassCtorSymbol => ()
    case _ => currentAffinityCount(s) += 1
  
  private def recordRefInCaptures(l: LocalVarSymbol | TermSymbol): Unit =
    (l, currentCaptureInfo) match
    case (_: ClassCtorSymbol, _) | (_, N) => ()
    case (_, S(capInfo)) =>
      if !capInfo.locallyDefined.contains(l) then
        capInfo.captured += l

  private def withCaptureInfo(owner: FunSite, locallyDefined: MutSet[Symbol])(body: => Any): Unit =
    val outerCapInfo = currentCaptureInfo
    val newCapInfo = CaptureTrackingInfo(locallyDefined, LinkedHashSet.empty)
    currentCaptureInfo = S(newCapInfo)
    body
    currentCaptureInfo = outerCapInfo
    outerCapInfo.foreach: outer =>
      outer.captured ++= newCapInfo.captured.iterator.filterNot(outer.locallyDefined.contains)
    res.capturedVars(owner) = newCapInfo.captured
  
  override def applyBlock(b: Block): Unit = b match
    case scpd@Scoped(syms, body) =>
      for s <- syms do
        s match
        case s: BlockMemberSymbol => ()
        case _ => ctxTracker.registerStratVar(s, s.nme)
      currentCaptureInfo.foreach(_.locallyDefined ++= syms)
      ctxTracker.inScoped(scpd):
        applyBlock(body)
      currentCaptureInfo.foreach(_.locallyDefined --= syms)
    case m@Match(scrut, arms, dflt, rest) =>
      applyPath(scrut)
      val outerAffinityCount = currentAffinityCount
      val mergedBranchUsage = MutMap.empty[Symbol, Int].withDefaultValue(0)
      for (cse, body) <- arms do
        val cseCls = cse match
          case Case.Cls(cls, _) => S(cls)
          case Case.Tup(n, false) => S(n)
          case _ => N
        currentAffinityCount = MutMap.empty[Symbol, Int].withDefaultValue(0)
        ctxTracker.inMatchBody(m, cseCls):
          applyBlock(body)
        for (sym, n) <- currentAffinityCount do
          mergedBranchUsage(sym) = mergedBranchUsage(sym).max(n)
        currentAffinityCount = outerAffinityCount
      for dft <- dflt do
        currentAffinityCount = MutMap.empty[Symbol, Int].withDefaultValue(0)
        ctxTracker.inMatchBody(m, N):
          applyBlock(dft)
        for (sym, n) <- currentAffinityCount do
          mergedBranchUsage(sym) = mergedBranchUsage(sym).max(n)
        currentAffinityCount = outerAffinityCount
      for (sym, n) <- mergedBranchUsage do
        currentAffinityCount(sym) = currentAffinityCount(sym) + n
      applyBlock(rest)
    case Return(res) => applyResult(res)
    case lbl@Label(label, loop, body, rest) =>
      ctxTracker.inLabelBody(lbl):
        applyBlock(body)
      applyBlock(rest)
    case bgn@Begin(sub, rest) =>
      ctxTracker.inBeginBody(bgn):
        applyBlock(sub)
      applyBlock(rest)
    case Assign(lhs, rhs, rest) =>
      lhs match
        case l: (LocalVarSymbol | TermSymbol) => recordRefInCaptures(l)
        case _ => ()
      applyResult(rhs)
      applyBlock(rest)
    case Define(defn, rest) =>
      applyDefn(defn)
      applyBlock(rest)
    case Throw(exc, _) => applyResult(exc)
    case Break(label) => ()
    case Continue(label) => ()
    case TryBlock(sub, finallyDo, rest) =>
      applyBlock(sub)
      applyBlock(finallyDo)
      applyBlock(rest)
    case AssignField(lhs, nme, rhs, rest) =>
      applyPath(lhs)
      applyResult(rhs)
      applyBlock(rest)
    case AssignDynField(lhs, fld, kind, rhs, rest) =>
      applyPath(lhs)
      applyPath(fld)
      applyResult(rhs)
      applyBlock(rest)
    case End(_) => ()
    case Unreachable(_) => ()
  
  override def applyResult(r: Result): Unit = r match
    case tupSel@PossibleTrackableTupleSelect(_, _) =>
      res.selToCtxOfSel.addOne(tupSel.site -> ctxTracker.getAllCtx)
    case Call(fun, argss) =>
      applyPath(fun)
      argss.foreach(_.foreach(applyArg))
    case Instantiate(mut, cls, argss) =>
      applyPath(cls)
      argss.foreach(_.foreach(applyArg))
    case l: Lambda =>
      applyLam(l)
    case Tuple(mut, elems) =>
      elems.foreach(applyArg)
    case Record(_, fields) =>
      fields.foreach:
        case RcdArg(idx, value) => idx.foreach(applyPath); applyPath(value)
    case Cast(value, _, _) =>
      applyResult(value)
    case p: Path => applyPath(p)
  
  private def applyValueSimpleRef(v: Value.SimpleRef, recordAffinity: Bool) =
    v.sym match
    case s: LocalVarSymbol =>
      recordRefInCaptures(s)
      if recordAffinity then recordAffinityUse(s)
    case _ => ()

  private def applyValueMemberRef(v: Value.MemberRef, recordAffinity: Bool) =
    val Value.MemberRef(_, disamb) = v
    disamb match
    case s: TermSymbol =>
      recordRefInCaptures(s)
      if recordAffinity then recordAffinityUse(s)
    case _ => ()
  
  override def applyPath(p: Path): Unit = p match
    case p@TrackableFieldSelect(qual, _ -> _) =>
      res.selToCtxOfSel.addOne(p.site -> ctxTracker.getAllCtx)
      qual match
      case v@Value.SimpleRef(l)
        if ctxTracker.isEnclosingMatchScrutSym(l) =>
          applyValueSimpleRef(v, recordAffinity = false)
      case v@Value.MemberRef(bms, disamb)
        if ctxTracker.isEnclosingMatchScrutSym(disamb) =>
          applyValueMemberRef(v, recordAffinity = false)
      case _ => applyPath(qual)
    case p: (Select | SuperSelect | DynSelect) =>
      super.applyPath(p)
    case c: Cast => applyResult(c.value)
    case v: Value => applyValue(v)
  
  override def applyValue(v: Value): Unit = v match
    case v@Value.SimpleRef(l) => applyValueSimpleRef(v, recordAffinity = true)
    case v@Value.MemberRef(_, _) => applyValueMemberRef(v, recordAffinity = true)
    case Value.This(sym) => ()
    case Value.Lit(lit) => ()
  
  override def applyFunDefn(fun: FunDefn): Unit =
    ctxTracker.inFun(fun):
      ctxTracker.registerStratVar(fun.dSym, fun.sym.nme)
      currentCaptureInfo.foreach(_.locallyDefined += fun.dSym)
      fun.params.foreach(applyParamList)
      applyBlock(fun.body)
  
  override def applyLam(lam: Lambda): Unit =
    ctxTracker.inLam(lam):
      applyParamList(lam.params)
      applyBlock(lam.body)
  
  override def applyValDefn(defn: ValDefn): Unit =
    ctxTracker.registerStratVar(defn.tsym, defn.tsym.nme)
    if ctxTracker.isTopLvlLikeModuleCtx then
      res.rootValDefns.addOne(defn.tsym -> defn)
    currentCaptureInfo.foreach(_.locallyDefined += defn.tsym)
    applyPath(defn.rhs)
  
  override def applyParamList(pl: LoweredParamList): Unit =
    pl.allParams.foreach(p => ctxTracker.registerStratVar(p.sym, p.sym.nme))
  
  override def applyArg(arg: Arg): Unit =
    applyPath(arg.value)
  
  override def applyDefn(defn: Defn): Unit = defn match
    case defn: FunDefn => applyFunDefn(defn)
    case defn: ValDefn => applyValDefn(defn)
    case cls@ClsLikeDefn(own, isym, sym, ctorSym, k, paramsOpt, auxParams, parentPath, methods,
        privateFields, publicFields, preCtor, ctor, mod, bufferable, termCompanion, _)
    =>
      cls.methodKeys.valuesIterator.foreach(applyPath)
      mod.foreach(_.methodKeys.valuesIterator.foreach(applyPath))
      ctxTracker.inCls(cls):
        paramsOpt.foreach(applyParamList)
        auxParams.foreach(applyParamList)
        privateFields.foreach(tsym => ctxTracker.registerStratVar(tsym, tsym.nme))
        publicFields.foreach: (_, tsym) =>
          ctxTracker.registerStratVar(tsym, tsym.nme)
        methods.foreach(applyFunDefn)
        ctxTracker.inClsPreCtor(cls):
          applyBlock(preCtor)
        ctxTracker.inClsCtor(cls):
          applyBlock(ctor)
      for b: ClsLikeBody <- mod do
        if ctxTracker.isTopLvlLikeModuleCtx then
          res.modSymToBms(b.isym) = sym
        ctxTracker.inMod(b):
          b.privateFields.foreach(tsym => ctxTracker.registerStratVar(tsym, tsym.nme))
          b.publicFields.foreach: (_, tsym) =>
            ctxTracker.registerStratVar(tsym, tsym.nme)
          b.methods.foreach(applyFunDefn)
          ctxTracker.inModCtor(b):
            applyBlock(b.ctor)
      
  override def applyCompanionModule(b: ClsLikeBody): Unit =
    lastWords("handled inline in `applyDefn`")
  
end FlowPreAnalyzer

class FlowConstraintsCollector(
  val preAnalyzer: FlowPreAnalyzer,
  val mono: Bool,
  val nonAffineTracking: Bool,
  val accumulatorTracking: Bool,
):
  given FlowPreAnalyzer = preAnalyzer
  given Raise = preAnalyzer.raise
  given fState: FlowAnalysis.State = preAnalyzer.fState
  given eState: Elaborator.State = preAnalyzer.eState
  given tl: TraceLogger = preAnalyzer.tl
  
  
  private case class Ctx(
    result: ValCons,
    fun: Opt[FunCtx],
    suppressEffect: Bool, // e.g., if @pure
    instPath: InstantiationPath, // the current instantiation path
  ):
    def currentEffect: OptEffVar =
      if suppressEffect then NoEffVar else fun.fold[OptEffVar](NoEffVar)(_.effect)
  
  private case class FunCtx(
    effect: OptEffVar,
    paramLists: Ls[LoweredParamList],
  ):
    def isOwnParam(sym: Symbol): Bool =
      paramLists.exists(_.paramSyms.contains(sym))
  
  private object Ctx:
    def default(using cc: ConstraintScope): Ctx =
      val path = if cc.forScc.isDefined
        then InstantiationPath.Relative(Nil)
        else InstantiationPath.Absolute(Nil)
      Ctx(result = UnknownCons, fun = N, suppressEffect = false, instPath = path)
  
  
  /** [[ConstraintScope]] represents the current scope of constraints being
    * collected. There are four types of scopes (`forScc`, `forFun`): the global
    * scope `(N, N)`, the scope of an SCC in poly mode `(S, N)`, the scope of a
    * function in an SCC in poly mode `(S, S)`, and the scope of a function in
    * mono mode `(N, S)`. It contains the following information:
    *
    * @param forScc The SCC being analyzed.
    * @param forFun The symbol of the owning root function; (nested functions
    *   retain this).
    * @param constraints The constraints collected in this scope.
    * @param strategies The (solved) strategies from instantiation.
    *   [[constraints]] (endpoints) with [[strategies]] together contribute to
    *   [[StratGraph.strategies]].
    * @param valEnv The mapping from external value variables to local proxy
    *   variables, contributing to [[StratGraph.environment]].
    * @param effEnv The mapping from external effect variables to local proxy
    *   variables, contributing to [[StratGraph.environment]].
    * @param valVars The mapping from original value variables from the
    *   pre-analyzer to value variables local to this SCC. This ensures that
    *   each original variable is not shared between different SCCs.
    * @param effVars The mapping from original effect variables from the
    *   pre-analyzer to effect variables local to this SCC.
    */
  class ConstraintScope private (
    val forScc: Opt[Scc],
    val forFun: Opt[TermSymbol],
    val constraints: mutable.Buffer[Constraint[?]],
    val strategies: mutable.Buffer[Strat],
    val valEnv: LinkedHashMap[ValVar, ValVar],
    val effEnv: LinkedHashMap[EffVar, EffVar],
    val valVars: LinkedHashMap[ValVar, ValVar],
    val effVars: LinkedHashMap[EffVar, EffVar],
  ):
    def constrain[Var <: Strat](p: ProdStrat[Var], c: ConsStrat[Var]): Unit =
      constraints.append(Constraint(p, c))
    
    def constrainOpaque(v: ValVar): Unit =
      constrain(UnknownProd, v)
      constrain(v, UnknownCons)
    
    /** Whether `v` already has a representative in this scope. Global variables
     *  exist before collection, even when their bounds have not been solved yet.
     * ! This logic is related to the one in [[variable]] and should be kept in sync with it.
     */
    def hasVariable(v: StratVar[?]): Bool =
      forScc.isEmpty || (v match
        case v: ValVar => valVars.contains(v) || valEnv.contains(v)
        case v: EffVar => effVars.contains(v) || effEnv.contains(v)
      )
    
    /** Query the strategy variable for this scope. 
     * 
     *  - If in mono mode or the global scope in poly mode, use `v`.
     *  - If in other scopes in poly mode,
     *    - If `v` belongs to the current SCC, create a local copy of `v` for
     *      this scope and cache it in [[valVars]] / [[effVars]].
     *    - If `v` does not belong to the current SCC, create a local proxy of
     *      `v` for this scope and cache it in [[valEnv]] / [[effEnv]].
     */
    def variable[Var <: Strat](v: StratVar[Var]): Var = forScc match
      case S(scc) =>
        val inScc = v.generatedForFun.exists(scc.contains)
        v match
          case v: ValVar =>
            if inScc then valVars.getOrElseUpdate(v, new ValVar(v.name, v.sourceSymbol, v.generatedForFun))
            else valEnv.getOrElseUpdate(v, ValVar.fresh(s"env_${v.name}", N, N))
          case v: EffVar =>
            if inScc then effVars.getOrElseUpdate(v, new EffVar(v.name, v.sourceSymbol, v.generatedForFun))
            else effEnv.getOrElseUpdate(v, EffVar.fresh(s"env_${v.name}", N, N))
      case N => v match
        case v: ValVar => v
        case v: EffVar => v
    
    def envBindings: Ls[VarBinding[?]] =
      (valEnv.iterator.map(VarBinding(_, _)) ++ effEnv.iterator.map(VarBinding(_, _))).toList
    
    def forActualRootFun(forFun: TermSymbol): ConstraintScope =
      assert(preAnalyzer.res.rootFunDefns.contains(forFun))
      new ConstraintScope(forScc, S(forFun), constraints, strategies, valEnv, effEnv, valVars, effVars)
  
  object ConstraintScope:
    def apply(forScc: Opt[Scc], forFun: Opt[TermSymbol]): ConstraintScope =
      new ConstraintScope(
        forScc, forFun, 
        constraints = mutable.Buffer.empty,
        strategies = mutable.Buffer.empty, 
        valEnv = LinkedHashMap.empty,
        effEnv = LinkedHashMap.empty,
        valVars = LinkedHashMap.empty,
        effVars = LinkedHashMap.empty,
      )
  
  val globalScope = ConstraintScope(N, N)
  
  def functionsInScc(fun: TermSymbol): Iterator[TermSymbol] =
    funToScheme(fun).graph.scc.functions
  
  // for fusing strictly internal parts of functions
  val synthesizedInstPathToFunSym = LinkedHashMap.empty[InstantiationPath.Absolute, TermSymbol]

  val allRealCtors = mutable.Buffer.empty[Ctor]
  private def registerCtor(c: Ctor)(using cc: ConstraintScope): Ctor =
    if cc.forScc.isEmpty then allRealCtors += c
    c
  
  private def generatedVars(sym: Symbol)(using cc: ConstraintScope): ValVar = // TODO: tighten `Symbol` type!
    cc.variable(preAnalyzer.res.generatedVars.getOrElse(sym, preAnalyzer.res.primitiveStratVar))
  
  private val unknownEffect = EffVar.fresh("unknown_effect", N, N)
  private def generatedEffects(sym: Symbol)(using cc: ConstraintScope): OptEffVar = // TODO: tighten `Symbol` type! // TODO: use at access sites of getters!
    preAnalyzer.res.generatedEffects.getOrElse(sym, unknownEffect).map(cc.variable)

  // * This is for effect analysis. The nonlocal variables that are potentially shared. 
  // * If a function accesses a nonlocal, it is conservatively considered unsafe for eta-expansion. 
  private val nonlocals = preAnalyzer.res.capturedVars.valuesIterator.flatten
    .filterNot(_ == eState.runtimeSymbol).toSet
  
  /** [[Instantiator]] instantiates a strategy graph for a function producer
    * ([[FunProd]]), represented by a polymorphic splitting scheme
    * ([[StratScheme]]).
    * 
    * @param scheme The scheme of the function being instantiated.
    * @param refSite The function reference at which to instantiate the scheme.
   */
  private class Instantiator(
    scheme: StratScheme,
    refSite: ResultSite,
  )(using cc: ConstraintScope, ctx: Ctx):
    
    private val graph = scheme.graph
    
    // Instantiation copies the strategy graph preserving shared nodes. The
    // following maps ensure that each original strategy is copied once only.
    private val copiesOfValVar = LinkedHashMap.empty[ValVar, ValVar]
    private val copiesOfEffVar = LinkedHashMap.empty[EffVar, EffVar]
    private val copiesOfFunProd = MutMap.empty[FunProd, FunProd]
    private val copiesOfFunCons = MutMap.empty[FunCons, FunCons]
    private val copiesOfCtor = MutMap.empty[Ctor, Ctor]
    private val copiesOfDtor = MutMap.empty[Dtor, Dtor]
    private val copiesOfFieldSel = MutMap.empty[FieldSel, FieldSel]
    
    private val existingVars = MutSet.empty[StratVar[?]]

    private val prefix = ctx.instPath :+ refSite

    private def newInstantiationPathOf(s: StratAtSite[?]): InstantiationPath = s.instantiationPath match
      case suffix: InstantiationPath.Relative =>
        prefix ++ suffix
      case suffix: InstantiationPath.Absolute =>
        lastWords("a scheme contains an absolute instantiation path")

    private def duplicateProdStrat[Var <: Strat](s: ProdStrat[Var]): ProdStrat[Var] = s match
      case v: ValVar => duplicateStratVar(v)
      case v: EffVar => duplicateStratVar(v)
      case p: FunProd => duplicateFunProd(p)
      case c: Ctor => duplicateCtor(c)
      case s: MarkerProdStrat => s
      case UnsafeEta => UnsafeEta

    private def duplicateConsStrat[Var <: Strat](c: ConsStrat[Var]): ConsStrat[Var] = c match
      case v: ValVar => duplicateStratVar(v)
      case v: EffVar => duplicateStratVar(v)
      case c: FunCons => duplicateFunCons(c)
      case d: Dtor => duplicateDtor(d)
      case s: FieldSel => duplicateFieldSel(s)
      case c: MarkerConsStrat => c
      case pAcc: PossibleAccumulator => duplicateStratVar(pAcc.s).asPossibleAccumulator
      case iPrm: IntoParam => duplicateStratVar(iPrm.s).asIntoParam

    private def duplicateStratVar[Var <: Strat](s: StratVar[Var]): Var =
      def registerCopy(copy: Var): Var =
        assert(s.generatedForFun.exists(graph.scc.contains))
        cc.strategies += copy
        copy
      s match
        case s: ValVar => copiesOfValVar.getOrElseUpdate(s, registerCopy(ValVar.fresh(s.name, s.sourceSymbol, cc.forFun)))
        case s: EffVar => copiesOfEffVar.getOrElseUpdate(s, registerCopy(EffVar.fresh(s.name, s.sourceSymbol, cc.forFun)))
    
    private def duplicateFunProd(p: FunProd): FunProd = copiesOfFunProd.getOrElseUpdate(p, locally:
      val copy = new FunProd(p.site, newInstantiationPathOf(p))(
        p.params.map(duplicateConsStrat),
        p.requiredParamCount,
        p.restParam.map(duplicateConsStrat),
        duplicateProdStrat(p.res),
        duplicateStratVar(p.capturedVarUpperbound),
        p.effect.map(duplicateStratVar)
      )
      cc.strategies += copy
      copy
    )

    private def duplicateFunCons(c: FunCons): FunCons = copiesOfFunCons.getOrElseUpdate(c, locally:
      val copy = new FunCons(c.site, newInstantiationPathOf(c))(
        c.params.map(duplicateProdStrat), 
        duplicateConsStrat(c.res), 
        c.effect.map(duplicateStratVar)
      )
      cc.strategies += copy
      copy
    )

    private def duplicateCtor(c: Ctor): Ctor = copiesOfCtor.getOrElseUpdate(c, locally:
      val copy = registerCtor(new Ctor(c.site, newInstantiationPathOf(c))(
        c.ctor, 
        c.args.map((a, b) => a -> duplicateProdStrat(b))
      ))
      cc.strategies += copy
      copy
    )

    private def duplicateDtor(c: Dtor): Dtor = copiesOfDtor.getOrElseUpdate(c, locally:
      val copy = new Dtor(c.site, newInstantiationPathOf(c))
      cc.strategies += copy
      copy
    )

    private def duplicateFieldSel(c: FieldSel): FieldSel = copiesOfFieldSel.getOrElseUpdate(c, locally:
      val copy = new FieldSel(c.site, newInstantiationPathOf(c))(
        c.field, 
        c.selectsFrom, 
        duplicateStratVar(c.consVar)
      )
      cc.strategies += copy
      copy
    )

    private def copiedProdStrat[Var <: Strat](s: ProdStrat[Var]): ProdStrat[Var] = s match
      case v: ValVar => copiesOfValVar(v)
      case v: EffVar => copiesOfEffVar(v)
      case p: FunProd => copiesOfFunProd(p)
      case c: Ctor => copiesOfCtor(c)
      case s: MarkerProdStrat => s
      case UnsafeEta => UnsafeEta

    private def copiedConsStrat[Var <: Strat](c: ConsStrat[Var]): ConsStrat[Var] = c match
      case v: ValVar => copiesOfValVar(v)
      case v: EffVar => copiesOfEffVar(v)
      case c: FunCons => copiesOfFunCons(c)
      case d: Dtor => copiesOfDtor(d)
      case s: FieldSel => copiesOfFieldSel(s)
      case c: MarkerConsStrat => c
      case pAcc: PossibleAccumulator => copiesOfValVar(pAcc.s).asPossibleAccumulator
      case iPrm: IntoParam => copiesOfValVar(iPrm.s).asIntoParam

    def instantiate(): ValVar =
      // Establish mapping from the scheme's proxy strategy variables to the
      // environment strategy variables. See `StratGraph.environment`.
      for b <- graph.environment do
        def bind[Var <: Strat](b: VarBinding[Var]): Unit =
          if cc.hasVariable(b.external) then existingVars += b.proxy
          b.proxy match
            case proxy: ValVar => copiesOfValVar(proxy) = cc.variable(b.external)
            case proxy: EffVar => copiesOfEffVar(proxy) = cc.variable(b.external)
        bind(b)
      
      // Traverses the strategy to duplicate the SCC. It copies structural fields and
      // leave solved edges empty until every strategy has a copy, because e.g.,
      // a strategy can be an upper bound of its own result.
      val root = duplicateStratVar(scheme.root)
      graph.strategies.foreach:
        case p: ProdStrat[?] => duplicateProdStrat(p)
        case c: ConsStrat[?] => duplicateConsStrat(c)
      
      // Internal variables inherit solved bounds without repeating their internal
      // interactions. Existing environment variables can have bounds from other
      // instances, including pending constraints, so tey must be solved again.
      def copyBounds[Var <: Strat](original: StratVar[Var], copy: StratVar[Var]): Unit =
        if existingVars(original) then
          original.lowerBounds.foreach(p => cc.constrain(copiedProdStrat(p), copy))
          original.upperBounds.foreach(c => cc.constrain(copy, copiedConsStrat(c)))
        else
          original.lowerBounds.foreach(p => copy.lowerBounds += copiedProdStrat(p))
          original.upperBounds.foreach(c => copy.upperBounds += copiedConsStrat(c))
      copiesOfValVar.foreach(copyBounds)
      copiesOfEffVar.foreach(copyBounds)
      
      for (original, copy) <- copiesOfFunProd; dst <- original.dsts do
        copy.dsts += dst.match
          case c: FunCons => copiesOfFunCons(c)
          case c: MarkerConsStrat => c
      for (original, copy) <- copiesOfFunCons; src <- original.srcs do
        copy.srcs += src.match
          case p: FunProd => copiesOfFunProd(p)
          case p: MarkerProdStrat => p
      for (original, copy) <- copiesOfCtor; dst <- original.dsts do
        copy.dsts += dst.match
          case d: Dtor => copiesOfDtor(d)
          case s: FieldSel => copiesOfFieldSel(s)
          case c: MarkerConsStrat => c
      for
        (original, copy) <- copiesOfDtor.iterator ++ copiesOfFieldSel
        src <- original.srcs
      do
        copy.srcs += src.match
          case c: Ctor => copiesOfCtor(c)
          case p: MarkerProdStrat => p
      
      root
  
  end Instantiator
  
  private def instantiate(
    scheme: StratScheme,
    refSite: ResultSite,
  )(using cc: ConstraintScope, ctx: Ctx): ValVar =
    new Instantiator(scheme, refSite).instantiate()
  
  /** Maps a function (symbol) to its corresponding polymorphic splitting scheme. */
  private val funToScheme = MutMap.empty[TermSymbol, StratScheme]

  /** Analyze and prepare reusable function schemes ([[StratScheme]]) and store
   *  them into [[funToScheme]].
   */
  // TODO: analyze in mono mode too!
  private def analyze(): Unit =
    if !mono then
      // Compute each SCC's graph without materializing the call graph
      object SccStratSchemeAnalysis extends SccAnalysis[TermSymbol]:
        protected def successors(f: TermSymbol): Ls[TermSymbol] =
          var callees = Ls.empty[TermSymbol]
          object CollectAllReferredFun extends BlockTraverser:
            override def applyPath(p: Path) = p match
              case FunRef(callee, _) =>
                if preAnalyzer.res.rootFunDefns.contains(callee) then
                  callees ::= callee
              case _ => ()
          CollectAllReferredFun.applyBlock(preAnalyzer.res.rootFunDefns(f).body)
          callees
        protected def isHandled(f: TermSymbol) = funToScheme.contains(f)
        protected def handleScc(groupedFuns: Ls[TermSymbol], sccId: Int): Unit =
          val scc = Scc(groupedFuns)
          ConstraintScope(S(scc), N).givenIn: cc ?=>
            given Ctx = Ctx.default
            for funSym <- groupedFuns do
              given ConstraintScope = cc.forActualRootFun(funSym)
              processFunctionDefn(preAnalyzer.res.funSymToFunDefn(funSym))
            if nonAffineTracking then
              for
                sym <- preAnalyzer.res.nonAffineSyms
                stratVar <- preAnalyzer.res.generatedVars.get(sym)
                if stratVar.generatedForFun.exists(scc.contains)
              do cc.constrain(cc.variable(stratVar), NonAffine)
            
            val solver = new FlowConstraintSolver(FlowConstraintsCollector.this)(cc)
            solver.solve()
            
            val strategies =
              (
                cc.constraints.iterator.flatMap(c => Iterator(c.prod, c.cons)) ++
                cc.strategies.iterator
              ).distinct.toList
            val graph = StratGraph(scc, strategies, cc.envBindings)
            for funSym <- groupedFuns do
              funToScheme(funSym) = StratScheme(graph, generatedVars(funSym))
      
      end SccStratSchemeAnalysis
      
      SccStratSchemeAnalysis.queryAll(preAnalyzer.res.rootFunDefns.keys)
    end if
  end analyze
  
  /** Collect the program's constraints by processing the program recursively,
   * and then assemble the program's global constraints.
   */
  private def collect(): Unit =
    // collect constraints from the top-level block
    globalScope.givenIn: cc ?=>
      given ctx: Ctx = Ctx.default
      cc.constrain(preAnalyzer.res.primitiveStratVar, UnknownCons)
      cc.constrain(UnknownProd, preAnalyzer.res.primitiveStratVar)
      cc.constrain(UnsafeEta, unknownEffect)
      processBlock(preAnalyzer.pgrm.main)

      // this places non-affine constraints correctly:
      // - in mono mode there are no per-scc collectors,
      // so the global collector gets all the relevant non-affine constraints;
      // - in poly mode, non-affine constraints on scc-owned symbols are handled
      // in their scc strat scheme, and the global collector collects the remaining constriants
      if nonAffineTracking then
        for
          sym <- preAnalyzer.res.nonAffineSyms
          stratVar <- preAnalyzer.res.generatedVars.get(sym)
          if mono || stratVar.generatedForFun.isEmpty
        do cc.constrain(stratVar, NonAffine)

      for
        (tsym, defn) <- preAnalyzer.res.rootValDefns
        if defn.visibility is Visibility.Public
      do
        cc.constrain(generatedVars(tsym), UnknownCons)

      if mono then
        for
          (_, fun) <- preAnalyzer.res.rootFunDefns
          if fun.visibility is Visibility.Public
        do
          cc.constrain(generatedVars(fun.dSym), UnknownCons)
      else
        for (funSym, fun) <- preAnalyzer.res.rootFunDefns do
          val synthesizedRefSite = fun.sym.asMemberRef(funSym).site
          val selfProd = instantiate(funToScheme(funSym), synthesizedRefSite)
          cc.constrain(selfProd, UnknownCons)
          synthesizedInstPathToFunSym(InstantiationPath.Absolute(synthesizedRefSite :: Nil)) = funSym
    
  end collect
    
  private def processFunctionBody(
    resName: String,
    params: NELs[LoweredParamList],
    body: Block,
    funOrLambdaSite: FunSite,
    annotations: Ls[Annot],
  )(using cc: ConstraintScope, ctx: Ctx): ValProd =
    def paramListSite(whichParamList: Int): FunSite =
      funOrLambdaSite match
        case (sym: TermSymbol, -1) => (sym, whichParamList)
        case lambdaSite: ResultSite =>
          assert(whichParamList == 0)
          lambdaSite
        case other => lastWords(s"unexpected funOrLambdaSite shape: $other")
    val res = ValVar.fresh(resName, N, cc.forFun)
    val sourceSymbol = funOrLambdaSite match
      case (sym: TermSymbol, _) => S(sym)
      case _: ResultSite => N
    val suppressEffect = annotations.exists(_.isInstanceOf[Annot.Pure])
    val effect: OptEffVar =
      if suppressEffect then NoEffVar
      else EffVar.fresh(s"effect_$funOrLambdaSite", sourceSymbol, cc.forFun)
    params.foreach: ps =>
      ps.restParam.foreach: p =>
        cc.constrainOpaque(generatedVars(p.sym))
      // * The argument of an optional parameter may be omitted, in which case the parameter is
      // * `null`, a value that is not tracked by the analysis.
      ps.params.drop(ps.paramCountLB).foreach: p =>
        cc.constrain(UnknownProd, generatedVars(p.sym))
    val funValueStrat = params.zipWithIndex.foldRight[ValProd](res):
      case ((ps, whichParamList), acc) =>
        val funSite = paramListSite(whichParamList)
        // A declared curried function runs its body only at the final list.
        // Applying earlier parameter lists only captures arguments and is pure.
        val effectParamList: OptEffVar =
          if whichParamList == params.size - 1 then effect
          else NoEffVar
        val capUB = ValVar.fresh(s"cap_ub_$funSite", N, cc.forFun)
        for
          v <- preAnalyzer.res.capturedVars(funSite)
          capturedSymStrat <- preAnalyzer.res.generatedVars.get(v)
        do
          cc.constrain(cc.variable(capturedSymStrat), capUB)
        new FunProd(funSite, ctx.instPath)(
          ps.params.map(p => generatedVars(p.sym)),
          ps.paramCountLB,
          ps.restParam.map(p => generatedVars(p.sym)),
          acc,
          capUB,
          effectParamList)
    
    val bodyCtx = ctx.copy(
      result = res,
      fun = S(FunCtx(effect, params)),
      suppressEffect = suppressEffect
    )
    processBlock(body)(using cc, bodyCtx)
    funValueStrat

  private def processFunctionDefn(fun: FunDefn)(using cc: ConstraintScope, ctx: Ctx): Unit =
    val isRoot = preAnalyzer.res.rootFunDefns.contains(fun.dSym)
    val belongsToCurrentScope = !isRoot || cc.forFun.contains(fun.dSym)
    if mono || belongsToCurrentScope then
      given ConstraintScope = if belongsToCurrentScope 
        then cc // If belongs to the current scope: just reuse the scope
        else cc.forActualRootFun(fun.dSym) // If mono mode: create scope
      fun.params match
      case Nil =>
        val bodyCtx = ctx.copy(
          result = generatedVars(fun.dSym),
          fun = S(FunCtx(generatedEffects(fun.dSym), Nil)), 
          suppressEffect = fun.annotations.exists(_.isInstanceOf[Annot.Pure])
        )
        processBlock(fun.body)(using cc, bodyCtx)
      case nel: NELs[?] =>
        val funProdStrat = processFunctionBody(
          s"${fun.dSym.nme}_res",
          nel,
          fun.body,
          (fun.dSym, -1),
          fun.annotations)
        cc.constrain(funProdStrat, generatedVars(fun.dSym))
    
  private def processClsLikeDefn(cls: ClsLikeDefn)(using cc: ConstraintScope, ctx: Ctx): Unit =
    cls.methodKeys.valuesIterator.foreach(constrainOpaqueResult)
    cls.privateFields.foreach: sym => 
      cc.constrainOpaque(generatedVars(sym))
    cls.publicFields.foreach: (_, tsym) => 
      cc.constrainOpaque(generatedVars(tsym))
    cls.methods.foreach: fun =>
      cc.constrainOpaque(generatedVars(fun.dSym))
      fun.params.foreach(_.allParams.foreach(p => cc.constrainOpaque(generatedVars(p.sym))))
      val methodCtx = ctx.copy(
        result = UnknownCons,
        fun = S(FunCtx(cc.variable(unknownEffect), fun.params)),
        suppressEffect = fun.annotations.exists(_.isInstanceOf[Annot.Pure])
      )
      processBlock(fun.body)(using cc, methodCtx /* methods are always considered impure; we don't track their effects */)
    val ctorCtx = ctx.copy(
      result = UnknownCons,
      fun = S(FunCtx(cc.variable(unknownEffect), Nil)),
      suppressEffect = false,
      instPath = ctx.instPath :+ cls.sym.asMemberRef(cls.isym).site
    )
    processBlock(cls.preCtor)(using cc, ctorCtx /* FIXME: ctor effects should NOT be discarded */)
    processBlock(cls.ctor)(using cc, ctorCtx /* FIXME: ctor effects should NOT be discarded */)
    cls.companion.foreach: mod =>
      mod.methodKeys.valuesIterator.foreach(constrainOpaqueResult)
      mod.privateFields.foreach: sym => 
        cc.constrainOpaque(generatedVars(sym))
      mod.publicFields.foreach: (_, tsym) =>
        cc.constrainOpaque(generatedVars(tsym))
      mod.methods.foreach: fun =>
        processFunctionDefn(fun)
      val modCtx = ctx.copy(result = UnknownCons, fun = S(FunCtx(cc.variable(unknownEffect), Nil)), suppressEffect = false)
      processBlock(mod.ctor)(using cc, modCtx /* FIXME: ctor effects should NOT be discarded */)
  
  private def constrainOpaqueResult(r: Result)(using cc: ConstraintScope, ctx: Ctx): Unit =
    cc.constrain(processResult(r), UnknownCons)

  private def constrainEffect(prod: EffProd)(using cc: ConstraintScope, ctx: Ctx): Unit =
    ctx.currentEffect.foreach(effect => cc.constrain(prod, effect))

  private def processBlock(b: Block)(using cc: ConstraintScope, ctx: Ctx): Unit =
    b match
    case Return(res) => cc.constrain(processResult(res), ctx.result)
    case Throw(exc, annotations) =>
      if annotations.exists(_.isInstanceOf[Annot.Pure]) then
        // TODO: the @pure annotation on throw also suppresses the effects of
        // the result. This is due to a limitation that constructors' effects
        // are not analyzed, so constructing an error object is always
        // effectful.
        constrainOpaqueResult(exc)(using cc, ctx.copy(suppressEffect = true))
      else
        constrainEffect(UnsafeEta)
        constrainOpaqueResult(exc)
    case Match(scrut, arms, dflt, rest) =>
      val scrutStrat = processResult(scrut)
      cc.constrain(scrutStrat, new Dtor(scrut.site, ctx.instPath))
      for case (Case.Cls(cls, path), _) <- arms do
        cc.constrain(processResult(path), UnknownCons)
      (arms.map(_._2) ++ dflt).foreach(processBlock)
      processBlock(rest)
    case Label(l, loop, body, rest) =>
      processBlock(body)
      processBlock(rest)
    case Break(label) => ()
    case Continue(label) => ()
    case Scoped(syms, body) => processBlock(body)
    case Begin(sub, rest) =>
      processBlock(sub)
      processBlock(rest)
    case Assign(lhs, rhs, rest) =>
      val rhsStrat = processResult(rhs)
      lhs.match
        case NoSymbol => ()
        case lhs: (LocalVarSymbol | TermSymbol) =>
          if nonlocals.contains(lhs) then constrainEffect(UnsafeEta)
          cc.constrain(rhsStrat, generatedVars(lhs))
      processBlock(rest)
    case TryBlock(sub, finallyDo, rest) =>
      processBlock(sub)
      processBlock(finallyDo)
      processBlock(rest)
    case AssignField(lhs, nme, rhs, rest) =>
      constrainEffect(UnsafeEta)
      constrainOpaqueResult(lhs)
      constrainOpaqueResult(rhs)
      processBlock(rest)
    case AssignDynField(lhs, fld, kind, rhs, rest) =>
      constrainEffect(UnsafeEta)
      constrainOpaqueResult(lhs)
      constrainOpaqueResult(fld)
      constrainOpaqueResult(rhs)
      processBlock(rest)
    case Define(defn, rest) =>
      defn match
      case ValDefn(tsym, sym, rhs) =>
        val rhsStrat = processResult(rhs)
        cc.constrain(rhsStrat, generatedVars(tsym))
      case fun: FunDefn =>
        // The eta optimizer requires lifting.
        // Other definitions are deliberately opaque.
        constrainEffect(UnsafeEta)
        processFunctionDefn(fun)
      case cls: ClsLikeDefn =>
        constrainEffect(UnsafeEta)
        processClsLikeDefn(cls)
      processBlock(rest)
    case End(msg) => ()
    case Unreachable(_) => ()
    
  private def processResult(r: Result)(using cc: ConstraintScope, ctx: Ctx): ValProd =
    def freshCallEffect(): EffVar =
      val effect = EffVar.fresh("call_effect", N, cc.forFun)
      // A call's effect contributes to the enclosing function's latent effect.
      constrainEffect(effect)
      effect
    def constrainConstructorEffect(result: Result): Unit =
      val unsafeEta = result match
        case call: Call => !FlowAnalysis.hasPureAnnotation(call, call.argss.size - 1)
        case _: Instantiate => true
        case _ => false
      // Constructor bodies are not modeled here; instantiation may have effects.
      if unsafeEta then constrainEffect(UnsafeEta)
    def handleCallLike(callSite: CallSite, fStrat: ValProd, args: List[Arg]): ValProd =
      val argsStrat = args.map(a => processResult(a.value))
      if args.exists(_.spread.isDefined) then
        // TODO: preserve callee-effect precision for spread calls
        // * Needs to address [todo:effectful-spreads]
        constrainEffect(UnsafeEta)
        cc.constrain(fStrat, UnknownCons)
        argsStrat.foreach(arg => cc.constrain(arg, UnknownCons))
        UnknownProd
      else
        val callRes = ValVar.fresh("call_res", N, cc.forFun)
        val effect: OptEffVar = callSite.site.getResult match
          case call: Call if FlowAnalysis.hasPureAnnotation(call, callSite.whichArgList) => NoEffVar
          case _ => freshCallEffect()
        cc.constrain(fStrat, new FunCons(callSite, ctx.instPath)(
          argsStrat,
          callRes,
          effect,
        ))
        callRes
    r match
      case sel@TrackableSelect(from, field, owner) =>
        constrainEffect(UnsafeEta)
        val fromStrat = processResult(from)
        val selRes = ValVar.fresh("sel_res", N, cc.forFun)
        cc.constrain(
          fromStrat,
          new FieldSel(sel.site, ctx.instPath)(field, owner, selRes))
        selRes
      case c@CtorProducer(ctor, args, selectedFrom) if args.forall(_.spread.isEmpty) =>
        constrainConstructorEffect(c)
        for qual <- selectedFrom do
          cc.constrain(processResult(qual), UnknownCons)
        val argsStrat = args.map:
          case Arg(_, a) => processResult(a)
        ctor match
        case cls: ClassSymbol =>
          cls.tree.clsParams.size match
          case 1 =>
            val clsParams = cls.tree.clsParams.head // TODO use irDefn here and elsewhere
            // TODO: properly check the parameter lists, which may change after passes like lifting
            // softTODO(argsStrat.size === clsParams.size, s"mismatched ctor arg and cls param sizes")
            registerCtor(new Ctor(c.site, ctx.instPath)(ctor, clsParams.zip(argsStrat)))
          case _ =>
            // - the size of 0 means we don't know the cls param symbols,
            // so we constrain args with UnknownCons and this CtorProducer gives UnknownProd
            // - if size > 1, we cannot handle multiple parameter class flow now,
            //   constrain args with UnknownCons and this CtorProducer gives UnknownProd
            for a <- argsStrat do cc.constrain(a, UnknownCons)
            UnknownProd
        case _: ModuleOrObjectSymbol => registerCtor(new Ctor(c.site, ctx.instPath)(ctor, Nil))
        case tupSize: Int =>
          registerCtor(new Ctor(c.site, ctx.instPath)(tupSize, (0 until tupSize).zip(argsStrat).toList))
      case c@CtorProducer(_, args, selectedFrom) =>
        constrainEffect(UnsafeEta)
        for qual <- selectedFrom do
          cc.constrain(processResult(qual), UnknownCons)
        args.foreach(arg => cc.constrain(processResult(arg.value), UnknownCons))
        UnknownProd
      case c@Call(fun, argss) =>
        // each later arg list applies the result of the previous one
        argss.iterator.zipWithIndex.foldLeft(processResult(fun)):
          case (fStrat, (args, whichArgList)) => handleCallLike((c.site, whichArgList), fStrat, args)
      case i@Instantiate(_, cls, argss) =>
        constrainConstructorEffect(i)
        constrainOpaqueResult(cls)
        argss.flatten.foreach(a => constrainOpaqueResult(a.value))
        UnknownProd
      case lam@Lambda(ps, body) =>
        processFunctionBody("lam_res", ps ne_:: Nil, body, lam.site, Nil)
      case _: Tuple => lastWords("should be handled in CtorProducer")
      case Record(_, fields) =>
        if fields.exists(_.spread) then constrainEffect(UnsafeEta)
        fields.foreach:
          case RcdArg(idx, value) =>
            idx.foreach(p => cc.constrain(processResult(p), UnknownCons))
            cc.constrain(processResult(value), UnknownCons)
        UnknownProd
      case ref @ FunRef(f, selectedFrom) =>
        // ? [todo:harry-0]
        // ? It's a special case for module getters but I'm not sure if
        // ? this is good enough. It just conservatively marks it unsafe.
        if f.irFunDefn.fold(!f.isAccessPure)(_.params.isEmpty) then constrainEffect(UnsafeEta)
        ref match
          case DynSelect(_, key, DynSelectKind.Member(_)) => cc.constrain(processResult(key), UnknownCons)
          case SuperSelect(_, base, key) =>
            cc.constrain(processResult(base), UnknownCons)
            cc.constrain(processResult(key), UnknownCons)
          case _ => ()
        for qual <- selectedFrom do
          cc.constrain(processResult(qual), UnknownCons)
        funToScheme.get(f) match
        case Some(scheme) => instantiate(scheme, ref.site)
        case None => generatedVars(f)
      case s @ SuperSelect(qual, base, key) =>
        constrainEffect(UnsafeEta)
        cc.constrain(processResult(key), UnknownCons)
        cc.constrain(processResult(qual), UnknownCons)
        cc.constrain(processResult(base), UnknownCons)
        generatedVars(s.symbol)
      case s @ Select(qual, name) =>
        constrainEffect(UnsafeEta)
        cc.constrain(processResult(qual), UnknownCons)
        s.symbol.fold(UnknownProd): selSym =>
          generatedVars(selSym)
      case DynSelect(qual, fld, kind) =>
        constrainEffect(UnsafeEta)
        cc.constrain(processResult(qual), UnknownCons)
        cc.constrain(processResult(fld), UnknownCons)
        kind match
          case DynSelectKind.Member(sym) => generatedVars(sym)
          case DynSelectKind.ArrayIdx | DynSelectKind.Unknown => UnknownProd
      // * A cast passes its operand through; a checked one may also throw.
      case Cast(value, _, check) =>
        if check then constrainEffect(UnsafeEta)
        val valueStrat = processResult(value)
        cc.constrain(valueStrat, UnknownCons)
        valueStrat
      case Value.MemberRef(_, disamb) =>
        disamb match
        case _: ClassSymbol | _: PatternSymbol =>
          // Just accessing the binding is pure.
          ()
        case sym: TermSymbol =>
          // (Accessing mutable fields is a Select)
          if !sym.isAccessPure then constrainEffect(UnsafeEta)
        case _: ModuleOrObjectSymbol =>
          lastWords("module/object references should be handled by CtorProducer")
        case _: TypeAliasSymbol =>
          lastWords("type aliases should not occur as runtime member references")
        generatedVars(disamb)
      case Value.SimpleRef(sym) =>
        if nonlocals.contains(sym) then
          if !ctx.fun.exists(_.isOwnParam(sym)) then
            constrainEffect(UnsafeEta)
        generatedVars(sym)
      case Value.This(_) => UnknownProd
      case Value.Lit(lit) => UnknownProd

  analyze()
  collect()
  
end FlowConstraintsCollector


/** The solver has to solve constraints from different scopes (either SCCs or
 *  the global scope) separately. [[collector]] specifies the states and options
 *  for the whole program, and [[scope]] specifies the actual set of constraints
 *  to be solved.
 */
class FlowConstraintSolver(
  val collector: FlowConstraintsCollector,
)(
  val scope: collector.ConstraintScope
):
  given tl: TraceLogger = collector.tl
  given fState: FlowAnalysis.State = collector.fState
  given eState: Elaborator.State = collector.eState
  given preAnalyzer: FlowPreAnalyzer = collector.preAnalyzer
  given Raise = preAnalyzer.raise
  given SymbolPrinter = preAnalyzer.traceSymbolPrinter
  
  // * These buffers are for deforatation
  // ! TODO: don't populate them when the analysis is not used for deforestation
  val ctorProdsWithDsts = mutable.Buffer.empty[Ctor]
  val ctorConssWithSrcs = mutable.Buffer.empty[CtorCons]
  val funProdsWithDsts = mutable.Buffer.empty[FunProd]
  val funConssWithSrcs = mutable.Buffer.empty[FunCons]
  
  val functionEffectVars = LinkedHashMap.empty[SiteInstance[FunSite], OptEffVar]
  val callEffectVars = LinkedHashMap.empty[SiteInstance[CallSite], OptEffVar]
  
  // * Used for logging and for avoiding double registration into the buffers above.
  private val registered: mutable.Set[Strat] = MutSet.empty
  
  private def register(strat: Strat): Unit = strat match
    case p: FunProd =>
      if scope.forScc.isEmpty then functionEffectVars(p.siteInstance) = p.effect
      if p.dsts.nonEmpty && registered.add(p) then funProdsWithDsts += p
      register(p.res) // for curried functions
    case c: FunCons =>
      if scope.forScc.isEmpty then callEffectVars(c.siteInstance) = c.effect
      if c.srcs.nonEmpty && registered.add(c) then funConssWithSrcs += c
    case c: Ctor =>
      if c.dsts.nonEmpty && registered.add(c) then ctorProdsWithDsts += c
    case d: CtorCons =>
      if d.srcs.nonEmpty && registered.add(d) then ctorConssWithSrcs += d
    case _ => ()
  
  private def addCtorDst(c: Ctor, d: CtorCons | MarkerConsStrat): Unit =
    if c.dsts.add(d) && c.dsts.size == 1 then register(c)
  private def addDtorSrc(d: CtorCons, p: Ctor | MarkerProdStrat): Unit =
    if d.srcs.add(p) && d.srcs.size == 1 then register(d)
  private def addFunDst(p: FunProd, c: FunCons | MarkerConsStrat): Unit =
    if p.dsts.add(c) && p.dsts.size == 1 then register(p)
  private def addFunSrc(c: FunCons, p: FunProd | MarkerProdStrat): Unit =
    if c.srcs.add(p) && c.srcs.size == 1 then register(c)
  
  /** Whether instances of `cls` may have the fields of `ancestor` through inheritance.
    * A class whose parent chain is not known is assumed to possibly inherit them.
    * TODO: cache inheritance set in header object to avoid retraversals, here and elsewhere (eg erased types). */
  private def mayInheritFields(cls: CtorCls, ancestor: CtorCls): Bool = (cls, ancestor) match
    case (cls: ClassLikeSymbol, ancestor: ClassLikeSymbol) =>
      def go(cur: ClassLikeSymbol, seen: Set[ClassLikeSymbol]): Bool =
        cur.irClassHeader.fold(ClassHeader.Parent.Unknown)(_.parent) match
          case ClassHeader.Parent.Unknown => true
          case ClassHeader.Parent.Root => false
          case ClassHeader.Parent.Known(parent) => parent.asClsOrMod match
            case S(parent) => (parent is ancestor) || !seen(parent) && go(parent, seen + parent)
            case N => true
      go(cls, Set(cls))
    case _ => false
  
  object AllUpperBounds extends
    SccAnalysis.NoopHandling[ValVar]
    with SccAnalysis.CachingComputedNodeValue[ValVar, collection.Set[ValCons]]:
      
      protected def successors(node: ValVar): IterableOnce[ValVar] =
        node.upperBounds.iterator.collect:
          case v: ValVar => v
      
      protected def computeValuePerScc(members: Ls[ValVar], sccId: Int): collection.Set[ValCons] =
        val res = MutSet.empty[ValCons]
        for
          m <- members
          ub <- m.upperBounds
        do ub match
          case v: ValVar => res.addAll(computed.getOrElse(v, Nil))
          case _ => res.add(ub)
        res
      
      def apply(lb: ValVar): collection.Set[ValCons] = computed.get(lb) match
        case S(res) => res
        case N =>
          query(lb)
          computed(lb)
    
  
  private def logNonAffineSyms(stratVars: => Iterable[ValVar]): Unit =
    tl.scoped(FlowAnalysis.TraceScope.NonAffineSyms):
      if tl.isTracing then
        given ShowCfg = ShowCfg.internal
        tl.log(">>> non-affine syms >>>")
        val outputRes =
          for
            stratVar <- stratVars
            if AllUpperBounds(stratVar).contains(NonAffine)
          yield summon[SymbolPrinter].printSymbol(stratVar)
        for nonAffine <- outputRes.toSortedSet do
          tl.log(nonAffine)
        tl.log("<<< non-affine syms <<<")
  
  private def logAccumulatorSyms(stratVars: => Iterable[ValVar]): Unit =
    tl.scoped(FlowAnalysis.TraceScope.AccumulatorSym):
      if tl.isTracing then
        given ShowCfg = ShowCfg.internal
        tl.log(">>> accumulator syms >>>")
        def showAccumulatorSym(stratVar: ValVar): Opt[Str] =
          AllUpperBounds(stratVar)
            .collectFirst:
              case pAcc: PossibleAccumulator if pAcc.s is stratVar => stratVar
              case iPrm: IntoParam if iPrm.s is stratVar => stratVar
            .map(summon[SymbolPrinter].printSymbol)
        val outputRes =
          for
            stratVar <- stratVars
            if AllUpperBounds(stratVar).contains(Accumulator)
            accumulatorSym <- showAccumulatorSym(stratVar)
          yield accumulatorSym
        for accumulator <- outputRes.toSortedSet do
          tl.log(accumulator)
        tl.log("<<< accumulator syms <<<")
  
  def solve(): Unit =
    scope.strategies.foreach(register)
    
    def handle[Var <: Strat](prod: ProdStrat[Var], cons: ConsStrat[Var]): Unit =
      register(prod)
      register(cons)
      (prod, cons) match
      case (c: Ctor, d: Dtor) =>
        addCtorDst(c, d)
        addDtorSrc(d, c)
      case (c: Ctor, d: FieldSel) =>
        if d.selectsFrom === c.ctor then
          addCtorDst(c, d)
          addDtorSrc(d, c)
          handle(
            c.args.find(_._1 is d.field).get._2,
            d.consVar)
        // An inherited field is initialized by a parent constructor, which can receive any
        // of the subclass constructor's arguments. This analysis does not relate them to
        // the field, so the instance and the selected value must be treated as unknown.
        // Otherwise, eg, dead-parameter elimination would drop the argument that the field holds.
        // TODO: Properly track value flows through class constructors (current and inherited)
        else if mayInheritFields(c.ctor, d.selectsFrom) then
          handle(c, UnknownCons)
          handle(UnknownProd, d)
      case (c: Ctor, UnknownCons) =>
        addCtorDst(c, UnknownCons)
        for (_, argProd) <- c.args do handle(argProd, UnknownCons)
      case (c: Ctor, x@(NonAffine | Accumulator)) =>
        addCtorDst(c, x)
        for (_, argProd) <- c.args do handle(argProd, x)
      case (c: Ctor, i: IntoParam) =>
        for (_, argProd) <- c.args do handle(argProd, i.s.asPossibleAccumulator)
      case (c: Ctor, p: PossibleAccumulator) =>
        for (_, argProd) <- c.args do handle(argProd, p)
      case (p: FunProd, c: FunCons) =>
        addFunDst(p, c)
        addFunSrc(c, p)
        val tracksAccumulator = collector.accumulatorTracking
        
        c.params.take(p.params.size).lazyZip(p.params).foreach: (argC, argP) =>
          handle(argC, argP)
          if tracksAccumulator then argP match
            case v: ValVar => handle(argC, v.asIntoParam)
            case _ => ()
        for
          restCons <- p.restParam
          arg <- c.params.drop(p.params.size)
        do
          handle(arg, restCons)
          if tracksAccumulator then restCons match
            case v: ValVar => handle(arg, v.asIntoParam)
            case _ => ()
        handle(p.res, c.res)
        // propagate effects
        p.effect.foreach: pe =>
          c.effect.foreach: ce => 
            handle(pe, ce)
      case (p: FunProd, UnknownCons) =>
        addFunDst(p, UnknownCons)
        for a <- p.params do handle(UnknownProd, a)
        p.restParam.foreach(r => handle(UnknownProd, r))
        handle(p.res, UnknownCons)
        // unknown code may call the function any number of times
        if collector.nonAffineTracking then handle(p.capturedVarUpperbound, NonAffine)
      case (p: FunProd, x@(NonAffine | Accumulator)) =>
        addFunDst(p, x)
        handle(p.capturedVarUpperbound, x)
      case (p: FunProd, i: IntoParam) =>
        handle(p.capturedVarUpperbound, i.s.asPossibleAccumulator)
      case (p: FunProd, c: PossibleAccumulator) =>
        handle(p.capturedVarUpperbound, c)
      case (UnknownProd, d: Dtor) =>
        addDtorSrc(d, UnknownProd)
      case (UnknownProd, sel: FieldSel) =>
        addDtorSrc(sel, UnknownProd)
        handle(UnknownProd, sel.consVar)
      case (UnknownProd, c: FunCons) =>
        addFunSrc(c, UnknownProd)
        for a <- c.params do handle(a, UnknownCons)
        handle(UnknownProd, c.res)
        // The conservative fallback.
        c.effect.foreach(ce => handle(UnsafeEta, ce))
      case (p: StratVar[?], c: StratVar[?]) =>
        if p.upperBounds.add(c) then
          for l <- p.lowerBounds do handle(l, c)
          for u <- c.upperBounds do u match
            // ! given p <: c and c <: u, it follows that p <: u, 
            // ! so skip handling the case p <: u.
            // ! this is an important optimization...
            case u: StratVar[?] if p.upperBounds.contains(u) => ()
            case u => handle(p, u)
      case (p: StratVar[?], c) => if p.upperBounds.add(c) then
        c match
          case pAcc: PossibleAccumulator if p is pAcc.s =>
            p.upperBounds.add(Accumulator)
            for l <- p.lowerBounds do handle(l, Accumulator)
          case _ => ()
        for l <- p.lowerBounds do handle(l, c)
      case (p, c: StratVar[?]) => if c.lowerBounds.add(p) then
        for u <- c.upperBounds do handle(p, u)
      case _ => () // ignore other cases
    end handle
    
    for c <- scope.constraints do handle(c.prod, c.cons)
  end solve
  
  def log(): Unit =
    lazy val stratVars =
      val inScope = MutSet.empty[ValVar]
      foreachStrategy:
        case v: ValVar => inScope += v
        case _ => ()
      // Select from this solver's graph while preserving the existing order of names.
      fState.stratVars.view.filter(inScope)
    logNonAffineSyms(stratVars)
    logAccumulatorSyms(stratVars)
  
  private def foreachStrategy(f: Strat => Unit): Unit =
    val visited = mutable.Set.empty[Strat]
    def visit(strat: Strat): Unit = if visited.add(strat) then
      f(strat)
      strat match
        case v: StratVar[?] =>
          v.lowerBounds.foreach(visit)
          v.upperBounds.foreach(visit)
        case p: FunProd =>
          p.params.foreach(visit)
          p.restParam.foreach(visit)
          visit(p.res)
          visit(p.capturedVarUpperbound)
          p.effect.foreach(visit)
          p.dsts.foreach(visit)
        case c: FunCons =>
          c.params.foreach(visit)
          visit(c.res)
          c.effect.foreach(visit)
          c.srcs.foreach(visit)
        case c: Ctor =>
          c.args.foreach((_, prod) => visit(prod))
          c.dsts.foreach(visit)
        case s: FieldSel =>
          visit(s.consVar)
          s.srcs.foreach(visit)
        case d: CtorCons =>
          d.srcs.foreach(visit)
        case p: PossibleAccumulator => visit(p.s)
        case p: IntoParam => visit(p.s)
        case UnsafeEta | _: MarkerProdStrat | _: MarkerConsStrat => ()

    registered.foreach(visit)
    scope.strategies.foreach(visit)
    for c <- scope.constraints do
      visit(c.prod)
      visit(c.cons)
    
    if scope.forScc.isEmpty then
      collector.allRealCtors.foreach(visit)

  def assertConcrete(): Unit =
    foreachStrategy:
      case s: StratAtSite[?] =>
        assert(s.instantiationPath.isInstanceOf[InstantiationPath.Absolute], "relative instantiation path escaped its scheme")
      case _ => ()
    
  
end FlowConstraintSolver
