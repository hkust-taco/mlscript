package hkmc2.analysis

import hkmc2.*
import hkmc2.io
import hkmc2.semantics.*
import hkmc2.semantics.Elaborator.{Ctx, State}
import hkmc2.utils.*, shorthands.*

/** Produce outlines and diagnostics for editable source files in one compiler session.
  * Each request parses its root anew. Imported modules share the session's compiler cache. */
class Analyzer(using cctx: CompilerCtx):

  /** Elaborate a source without emitting JavaScript or publishing a partial root artifact.
    * Diagnostics belong to this request only and follow the first report for each file. */
  def analyze(file: io.Path): AnalysisDocument =
    val diagnostics = collection.mutable.LinkedHashMap.empty[Str, collection.mutable.ListBuffer[Diagnostic]]
    given Raise = diagnostic =>
      val path = diagnostic.allMsgs.collectFirst:
        case (_, S(loc)) => loc.origin.fileName
      diagnostics.getOrElseUpdate(path.getOrElse(file).toString, collection.mutable.ListBuffer.empty) += diagnostic
    given State = new State
    given DebugPrinter = new DebugPrinter
    given TL = TraceLogger.silent
    given Config = cctx.rootConfig
    given prelude: Ctx = cctx.getPrelude(cctx.paths.preludeFile).ctx
    val parse = ParserSetup(file, DebugOutputHandler(cctx.fs, println))
    val parsed = parse.resultBlk
    val exports = parsed.definedSymbols.find(_._1 === file.baseName).map(_._2).toList
    val phaseConfig = Config.elaborationConfig(parsed, file.up)
    // The editor needs a fresh outline and diagnostics even for an unchanged,
    // partially typed document. Stop before erasure, optimization and emission.
    val blk =
      given CompilerCtx = cctx.forAnalysis(file)
      if file =/= cctx.paths.runtimeSourceFile then
        State.initRuntimeSymbolsFromFile(cctx.paths.runtimeSourceFile, prelude)
      val elab = phaseConfig.givenIn(Elaborator(TraceLogger.silent, file.up, prelude))
      val (result, _) = phaseConfig.givenIn(elab.importFrom(parsed, exports)(using prelude))
      if !phaseConfig.language.useNewResolution then
        Config.extractConfigFromStats(result).givenIn:
          Resolver(TraceLogger.silent).traverseBlock(result)(using Resolver.ICtx.empty)
      result

    val builder = SymbolTreeBuilder(file, parse.origin, parsed, blk)
    AnalysisDocument(
      "mlscript.symbol-tree",
      1,
      N,
      file.toString,
      S(builder.buildRoot()),
      diagnostics.iterator.map((path, reports) => FileDiagnostics(path, reports.toList)).toList,
      builder.dependencies(),
    )

end Analyzer
