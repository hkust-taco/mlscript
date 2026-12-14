package hkmc2
package codegen

import utils.*
import hkmc2.utils.*, shorthands.*
import semantics.*
import hkmc2.codegen.flowAnalysis.*
import scala.collection.mutable.{LinkedHashMap, Buffer}


type CallSiteInstance = SiteInstance[CallSite]



abstract class DeadParamElimResult extends FlowAnalysisSolverResult:
  def eliminableParamsByInstance: collection.Map[FunSiteInstance, Set[Int]]
  def eliminableCallSiteArgsByInstance: collection.Map[CallSiteInstance, Set[Int]]

  final def hasWorkToDo: Bool =
    eliminableParamsByInstance.nonEmpty || eliminableCallSiteArgsByInstance.nonEmpty

  final def polyInstPaths: Iterator[InstantiationPath.Absolute] =
    eliminableParamsByInstance.keysIterator.map(_.instantiationPath) ++
    eliminableCallSiteArgsByInstance.keysIterator.map(_.instantiationPath)

  final def eliminableParams(instance: FunSiteInstance): Set[Int] =
    eliminableParamsByInstance.getOrElse(instance, Set.empty)
    
  final def eliminableCallSiteArgs(instance: CallSiteInstance): Set[Int] =
    eliminableCallSiteArgsByInstance.getOrElse(instance, Set.empty)

end DeadParamElimResult


object NoDeadParamElim extends DeadParamElimResult:
  val eliminableParamsByInstance = Map.empty[FunSiteInstance, Set[Int]]
  val eliminableCallSiteArgsByInstance = Map.empty[CallSiteInstance, Set[Int]]


class DeadParamElimSolver(val constraintSolver: FlowConstraintSolver, traceLogger: TraceLogger) extends DeadParamElimResult:
  given tl: TraceLogger = traceLogger
  given fState: FlowAnalysis.State = constraintSolver.fState
  given eState: Elaborator.State = constraintSolver.eState
  given raise: Raise = constraintSolver.preAnalyzer.raise
  given symbolPrinter: SymbolPrinter = constraintSolver.preAnalyzer.traceSymbolPrinter

  val collector: FlowConstraintsCollector = constraintSolver.collector
  val funProds: collection.Seq[FunProd] = constraintSolver.funProdsWithDsts
  val funConss: collection.Seq[FunCons] = constraintSolver.funConssWithSrcs
  
  // handle clashes for dead param elim
  val (liveParams, liveCallSiteParams) =
    val prodRoots = Buffer.empty[(FunProd, Int)]
    val consRoots = Buffer.empty[(FunCons, Int)]
    for funProd <- funProds do
      if funProd.inConstructor || funProd.dsts.contains(UnknownCons) then
        funProd.params.indices.foreach: i =>
          prodRoots += funProd -> i
      else
        funProd.params.zipWithIndex.foreach:
          case (v: ValVar, i) =>
            val ubs = constraintSolver.AllUpperBounds(v)
            if ubs.exists(_.isConcreteConsumer) then prodRoots += funProd -> i
          case (_, i) =>
            prodRoots += funProd -> i

    for funCons <- funConss do
      if funCons.inConstructor || funCons.srcs.contains(UnknownProd) then
        funCons.params.indices.foreach: i =>
          consRoots += funCons -> i
      else
        val minSize = funCons.srcs
          .collect:
            case p: FunProd if p.restParam.isDefined => p.params.size
          .minOption
        minSize match
        case None => ()
        case Some(s) =>
          (s until funCons.params.size).foreach: i =>
            consRoots += funCons -> i
        

    val result = FlowWebComputation[(FunProd, Int), (FunCons, Int)](
      (funProd, idx) => funProd.dsts.collect:
        case c: FunCons => (c, idx),
      (funCons, idx) => funCons.srcs.collect:
        case p: FunProd => (p, idx),
      _ => Nil,
      prodRoots,
      consRoots,
    )
    (result.markedProducers, result.markedConsumers)
  end val
  
  val eliminableParamsByInstance: LinkedHashMap[FunSiteInstance, Set[Int]] = LinkedHashMap.empty
  val eliminableCallSiteArgsByInstance: LinkedHashMap[CallSiteInstance, Set[Int]] = LinkedHashMap.empty
  
  for funProd <- funProds do
    val eliminable = funProd.params.indices.filterNot: i =>
      liveParams.contains(funProd -> i)
    if eliminable.nonEmpty then
      eliminableParamsByInstance.get(funProd.siteInstance) match
      case None => eliminableParamsByInstance(funProd.siteInstance) = eliminable.toSet
      case S(existing) => assert(existing.toList.sorted === eliminable)
  
  for funCons <- funConss do
    val eliminable = funCons.params.indices.filterNot: i =>
      liveCallSiteParams.contains(funCons -> i)
    if eliminable.nonEmpty then
      eliminableCallSiteArgsByInstance.get(funCons.siteInstance) match
      case None => eliminableCallSiteArgsByInstance(funCons.siteInstance) = eliminable.toSet
      case S(existing) => assert(existing.toList.sorted === eliminable)
  
  if tl.isTracing then
    given ShowCfg = ShowCfg.internal

    for
      funCons <- funConss
      case funProd: FunProd <- funCons.srcs
    do
      val args = eliminableCallSiteArgs(funCons.siteInstance)
      val params = eliminableParams(funProd.siteInstance)
      for i <- 0 until (funCons.params.size min funProd.params.size) do
        assert(args(i) === params(i))
    tl.log(">>> dead-param-elim results >>>")
    for (instance, elim) <- eliminableParamsByInstance do
      tl.log(dbg"${instance.showFunSiteInstance} -> eliminable: {${elim.toSeq.sorted.mkString(", ")}}")
    tl.log("<<< dead-param-elim results <<<")
  end if
end DeadParamElimSolver


object DeadParamElim:
  def apply(p: Program)(using
    cfg: Config,
    tl: TL,
    raise: Raise,
    eState: Elaborator.State,
    symbolPrinter: SymbolPrinter,
  ): Program = cfg.flowBasedOpt.fold(p):
    FlowAnalysisBasedRewrite.rewriteWith(p, _, eta = false, dce = false)
