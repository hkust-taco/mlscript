package hkmc2
package codegen
package flowAnalysis

import hkmc2.semantics.*
import hkmc2.utils.*, shorthands.*
import utils.*


enum EffectSummary:
  case Pure, UnsafeEta


object EffectAnalysis:
  
  def summarize(effect: OptEffVar): EffectSummary =
    effect.fold(EffectSummary.Pure): v =>
      if v.lowerBounds.isEmpty
      then EffectSummary.Pure
      else EffectSummary.UnsafeEta
  
  def logResults(solver: FlowConstraintSolver)(using tl: TraceLogger): Unit =
    given fState: FlowAnalysis.State = solver.fState
    given raise: Raise = solver.preAnalyzer.raise
    given symbolPrinter: SymbolPrinter = solver.preAnalyzer.traceSymbolPrinter
    given ShowCfg = ShowCfg.internal
    
    def showFunction(instance: SiteInstance[FunSite]): Str =
      s"function ${instance.showFunSiteInstance}"
    
    def showPath(path: Path): Str = path match
      case Value.SimpleRef(sym) => symbolPrinter.printSymbol(sym)
      case Value.MemberRef(_, disamb) => symbolPrinter.printSymbol(disamb)
      case Select(_, name) => name.name
      case _ => "<dynamic>"
    
    def showCall(instance: SiteInstance[CallSite]): Str =
      val (site, whichArgList) = instance.site
      val call = site.getResult match
        case Call(fun, _) => s"call ${showPath(fun)}@${site.showRefSite}"
        case Instantiate(_, cls, _) => s"instantiate ${showPath(cls)}@${site.showRefSite}"
        case other => s"call $other@${site.showRefSite}"
      s"$call#$whichArgList @ ${instance.instantiationPath.showInstPath}"
    
    tl.log(">>> effect-analysis results >>>")
    solver.functionEffectVars.iterator.map: (instance, effect) =>
      s"${showFunction(instance)} -> ${summarize(effect)}"
    .toSeq.sorted.foreach(tl.log(_))
    solver.callEffectVars.iterator.map: (instance, effect) =>
      s"${showCall(instance)} -> ${summarize(effect)}"
    .toSeq.sorted.foreach(tl.log(_))
    tl.log("<<< effect-analysis results <<<")
  end logResults
  
end EffectAnalysis


