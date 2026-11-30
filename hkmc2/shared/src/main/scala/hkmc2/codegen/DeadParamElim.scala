package hkmc2
package codegen

import utils.*
import hkmc2.utils.*, shorthands.*
import semantics.*
import hkmc2.codegen.flowAnalysis.*
import scala.collection.mutable.{LinkedHashMap, Buffer}


type ConcreteCallSiteId = ConcreteId[CallId]



abstract class DeadParamElimResult extends FlowAnalysisSolverResult:
  def eliminableParamsById: collection.Map[ConcreteFunId, Set[Int]]
  def eliminableCallSiteArgsById: collection.Map[ConcreteCallSiteId, Set[Int]]

  final def hasWorkToDo: Bool =
    eliminableParamsById.nonEmpty || eliminableCallSiteArgsById.nonEmpty

  final def polyInstIds: Iterator[InstantiationId] =
    eliminableParamsById.keysIterator.map(_.instId) ++
    eliminableCallSiteArgsById.keysIterator.map(_.instId)

  final def eliminableParams(id: ConcreteFunId): Set[Int] =
    eliminableParamsById.getOrElse(id, Set.empty)
    
  final def eliminableCallSiteArgs(id: ConcreteCallSiteId): Set[Int] =
    eliminableCallSiteArgsById.getOrElse(id, Set.empty)

end DeadParamElimResult


object NoDeadParamElim extends DeadParamElimResult:
  val eliminableParamsById = Map.empty[ConcreteFunId, Set[Int]]
  val eliminableCallSiteArgsById = Map.empty[ConcreteCallSiteId, Set[Int]]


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
      if funProd.dsts.contains(UnknownCons) then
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
      if funCons.srcs.contains(UnknownProd) then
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
  
  val eliminableParamsById: LinkedHashMap[ConcreteFunId, Set[Int]] = LinkedHashMap.empty
  val eliminableCallSiteArgsById: LinkedHashMap[ConcreteCallSiteId, Set[Int]] = LinkedHashMap.empty
  
  for funProd <- funProds do
    val eliminable = funProd.params.indices.filterNot: i =>
      liveParams.contains(funProd -> i)
    if eliminable.nonEmpty then
      eliminableParamsById.get(funProd.concreteId) match
      case None => eliminableParamsById(funProd.concreteId) = eliminable.toSet
      case S(existing) => assert(existing.toList.sorted === eliminable)
  
  for funCons <- funConss do
    val eliminable = funCons.params.indices.filterNot: i =>
      liveCallSiteParams.contains(funCons -> i)
    if eliminable.nonEmpty then
      eliminableCallSiteArgsById.get(funCons.concreteId) match
      case None => eliminableCallSiteArgsById(funCons.concreteId) = eliminable.toSet
      case S(existing) => assert(existing.toList.sorted === eliminable)
  
  if tl.isTracing then
    given ShowCfg = ShowCfg.internal

    assert(eliminableCallSiteArgsById.nonEmpty === eliminableParamsById.nonEmpty)
    tl.log(">>> dead-param-elim results >>>")
    for (id, elim) <- eliminableParamsById do
      tl.log(dbg"${id.showConcreteFunId} -> eliminable: {${elim.toSeq.sorted.mkString(", ")}}")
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
