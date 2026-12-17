package hkmc2
package codegen

import scala.annotation.tailrec
import scala.collection.mutable.{Map as MutMap, LinkedHashMap}

import hkmc2.utils.*, shorthands.*
import utils.*

import hkmc2.codegen.flowAnalysis.*
import semantics.*

/** `requiredParamCount` is the number of leading parameters that are not optional. */
case class EtaTargets(paramCount: Int, requiredParamCount: Int, hasRestParam: Bool, funProds: Set[FunProd]):
  def paramInfo: (Int, Int, Bool) = (paramCount, requiredParamCount, hasRestParam)
  def ppParamInfo: Str =
    val opt = if requiredParamCount < paramCount then s"(${paramCount - requiredParamCount} optional)" else ""
    if hasRestParam then s"$paramCount$opt+rest" else s"$paramCount$opt"
  def pp: Str = s"$ppParamInfo${funProds.map(_.site).mkString("<", ", ", ">")}"

abstract class EtaExpansionResult extends FlowAnalysisSolverResult:
  def etaExpandedFunShape: collection.Map[FunSiteInstance, Ls[EtaTargets]]

  final def hasWorkToDo: Bool = etaExpandedFunShape.nonEmpty

  final def polyInstPaths: Iterator[InstantiationPath.Absolute] =
    etaExpandedFunShape.keysIterator.map(_.instantiationPath)

end EtaExpansionResult


object NoEtaExpansion extends EtaExpansionResult:
  val etaExpandedFunShape = Map.empty[FunSiteInstance, Ls[EtaTargets]]


class EtaExpansionSolver(val constraintSolver: FlowConstraintSolver, tl: TraceLogger) extends EtaExpansionResult:
  given fState: FlowAnalysis.State = constraintSolver.fState
  given eState: Elaborator.State = constraintSolver.eState
  given raise: Raise = constraintSolver.preAnalyzer.raise
  given symbolPrinter: SymbolPrinter = constraintSolver.preAnalyzer.traceSymbolPrinter
  
  private val cache = MutMap.empty[FunProd, Ls[EtaTargets]]
  
  // the result is a list describing the target shape
  // e.g., entries with arities of 1, 0, 2, 3 means
  // fun f(x) = x
  // will be expanded to
  // fun f(x)()(p1, p2)(p3, p4, p5) = x()(p1, p2)(p3, p4, p5)
  private def etaExpansionTargetShapes(pf: FunProd)(using processing: Set[FunProd]): Ls[EtaTargets] =
    given newProcessing: Set[FunProd] = processing + pf
    def funResShape(res: ValProd) =
      def isDeclaredNextParamList(resPf: FunProd): Bool =
        (pf.site, resPf.site) match
        case ((funSym1: TermSymbol, idx1: Int), (funSym2: TermSymbol, idx2: Int)) =>
          (funSym1 is funSym2) && idx2 === (idx1 + 1)
        case _ => false
      end isDeclaredNextParamList
      
      def funProdIsAffine(pf: FunProd) =
        pf.site match
        case lambdaSite: ResultSite =>
          lambdaSite.getResult match
            case lamDef: Lambda => lamDef.affine
            case other => lastWords(s"expected lambda result, got $other")
        case (fSym: TermSymbol, whichPl: Int) =>
          val fnDefn = constraintSolver.collector.preAnalyzer.res.funSymToFunDefn(fSym)
          fnDefn.affineInfo.contains(whichPl)
        case (sym, _) => lastWords(s"funProdIsAffine: expected TermSymbol funSite, got $sym")
      end funProdIsAffine
      
      res match
      case resPf: FunProd =>
        if isDeclaredNextParamList(resPf) || funProdIsAffine(resPf) then
          etaExpansionTargetShapes(resPf)
        else Nil
      case v: ValVar =>
        // iterate through all the lower bounds of prodvar
        val lbs = v.lowerBounds.iterator
        @tailrec
        def go(res: Opt[Ls[EtaTargets]]): Ls[EtaTargets] =
          if !lbs.hasNext then res.getOrElse(Nil)
          else lbs.next() match
            case pv: ValVar => go(res)
            case pf: FunProd =>
              if isDeclaredNextParamList(pf) then
                etaExpansionTargetShapes(pf)
              else if funProdIsAffine(pf) then
                val curRes = etaExpansionTargetShapes(pf)
                val mergedRes = res match
                  case N => curRes
                  case S(prevRes) =>
                    // A returned value can choose between functions with different
                    // calling conventions, including required vs optional parameters.
                    // Expand only their common prefix: forwarding a later list needs
                    // one convention shared by every possible target at that level.
                    prevRes.zip(curRes).takeWhile((a, b) => a.paramInfo === b.paramInfo).map: (a, b) =>
                      EtaTargets(a.paramCount, a.requiredParamCount, a.hasRestParam, a.funProds ++ b.funProds)
                go(S(mergedRes))
              else Nil
            case UnknownProd => Nil
            case _: Ctor | _: CtorFunProd => Nil
        end go
        
        val ubs = constraintSolver.AllUpperBounds(v)
        if ubs.exists:
          case _: FunCons | UnknownCons => true
          case _ => false
        then go(N)
        else Nil
      case UnknownProd => Nil
      case _: Ctor | _: CtorFunProd => Nil
    end funResShape

    cache.get(pf) match
    case S(res) => res
    case N =>
      val targets = EtaTargets(pf.params.size, pf.requiredParamCount, pf.restParam.isDefined, Set.single(pf))
      if !processing.contains(pf) then
        // It'd be unsound if eta-expansion postponed the evaluation of a function
        // that may have or observe (side) effects.
        val safe = EffectAnalysis.summarize(pf.effect) == EffectSummary.Pure
        val res = targets :: (if safe then funResShape(pf.res) else Nil)
        cache(pf) = res
        res
      else
        cache(pf) = targets :: Nil
        Nil
  end etaExpansionTargetShapes

  val etaExpandedFunShape: LinkedHashMap[FunSiteInstance, Ls[EtaTargets]] = LinkedHashMap.empty


  for pf <- constraintSolver.funProdsWithDsts if pf.rewritable do
    def addFunShapeIfChanged(): Unit =
      def isEtaExpanded(funSite: FunSite, shape: Ls[EtaTargets]): Bool = funSite match
        case (funSym: TermSymbol, _) =>
          val prev = constraintSolver.preAnalyzer.res.funSymToFunDefn(funSym).params.size
          val now = shape.size
          now > prev
        case _: ResultSite => shape.size > 1
      end isEtaExpanded
      val instance = pf.siteInstance
      if !etaExpandedFunShape.contains(instance) then
        val shape = etaExpansionTargetShapes(pf)(using Set.empty)
        if isEtaExpanded(instance.site, shape) then etaExpandedFunShape(instance) = shape
    end addFunShapeIfChanged
    pf.site match
    case _: ResultSite => addFunShapeIfChanged()
    case (_: TermSymbol, 0) => addFunShapeIfChanged()
    case _ => ()

  if tl.isTracing then
    given ShowCfg = ShowCfg.internal
    
    tl.log(">>> eta-expansion targets shapes >>>")
    for (instance, shape) <- etaExpandedFunShape do
      tl.log(dbg"${instance.showFunSiteInstance}: ${shape.map(_.ppParamInfo).mkString("[", ", ", "]")}")
    tl.log("<<< eta-expansion targets shapes <<<")
  end if
end EtaExpansionSolver


object EtaExpansion:
  def apply(p: Program)(using
    cfg: Config,
    tl: TL,
    raise: Raise,
    eState: Elaborator.State,
    symbolPrinter: SymbolPrinter,
  ): Program = cfg.flowBasedOpt.fold(p):
    FlowAnalysisBasedRewrite.rewriteWith(p, _, dpe = false, dce = false)
