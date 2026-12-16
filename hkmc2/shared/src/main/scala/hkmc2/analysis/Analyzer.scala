package hkmc2.analysis

import hkmc2.*
import hkmc2.io
import hkmc2.semantics.*
import hkmc2.semantics.Elaborator.{Ctx, State}
import hkmc2.utils.*, shorthands.*

/** Analyzes source files for an editor. Each request returns the outline of one file, its import
  * statements, and the diagnostics of its parsing and elaboration (see [[AnalysisDocument]]).
  * The requests use the compiler session of `cctx`, and share its cache with the compilations
  * of that session. */
class Analyzer(using cctx: CompilerCtx):

  /** Parses and elaborates `file`, and describes the result.
    *
    * The request stops after elaboration. It writes no output file, and reports none of the
    * diagnostics that the later phases of a compilation of `file` report (erasure, lowering and
    * code generation). It reads `file` on every call and adds no cache entry for it, so a later
    * compilation of `file` builds it in full.
    *
    * The files that `file` imports are built and cached as for a compilation, which reports
    * their diagnostics in the request that builds them (see `CompilerCtx.getElaboratedBlock`).
    *
    * The diagnostics of the result are those of this request, grouped by the file that each is
    * about (see [[FileDiagnostics.Collector]]). */
  def analyze(file: io.Path): AnalysisDocument =
    val diagnostics = new FileDiagnostics.Collector
    given Raise = diagnostics.raiseFor(file)
    given State = new State
    given DebugPrinter = new DebugPrinter
    given TL = TraceLogger.silent
    given Config = cctx.rootConfig
    val prelude = cctx.getPrelude(cctx.paths.preludeFile).ctx
    val parse = ParserSetup(file, DebugOutputHandler(cctx.fs, println))
    val parsed = parse.resultBlk
    val exports = parsed.definedSymbols.find(_._1 === file.baseName).map(_._2).toList
    val phaseConfig = Config.elaborationConfig(parsed, file.up)
    // The steps below are those with which `CompilerCtx.getElaboratedBlock` elaborates a
    // compilation unit, without its debug output. The elaborated block has all that the outline
    // needs, so the request skips the erasure, lowering and optimization of a compilation.
    val blk =
      given CompilerCtx = cctx.forAnalysis(file)
      if file =/= cctx.paths.runtimeSourceFile then
        State.initRuntimeSymbolsFromFile(cctx.paths.runtimeSourceFile, prelude)
      val elab = phaseConfig.givenIn(Elaborator(TraceLogger.silent, file.up, prelude))
      // As in compilation, an import can shadow a prelude binding but not a definition in this file.
      given Ctx = prelude.nestLocal(file.baseName, isTopLevel = true)
      val (result, _) = phaseConfig.givenIn(elab.importFrom(parsed, exports))
      if !phaseConfig.language.useNewResolution then
        Config.extractConfigFromStats(result).givenIn:
          Resolver(TraceLogger.silent).traverseBlock(result)(using Resolver.ICtx.empty)
      result

    val builder = SymbolTreeBuilder(file, parse.origin, blk)
    AnalysisDocument(
      "mlscript.symbol-tree",
      1,
      N,
      file.toString,
      S(builder.buildRoot()),
      diagnostics.result,
      builder.dependencies(),
    )

end Analyzer
