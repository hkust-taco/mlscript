package hkmc2.analysis

import hkmc2.*
import hkmc2.io
import hkmc2.utils.*, shorthands.*

/** Analyzes source files for an editor. Each request returns the outline of one file, its import
  * statements, and the diagnostics of its parsing and elaboration (see [[AnalysisDocument]]).
  * The requests use the compiler session of `cctx`, and share its cache with the compilations
  * of that session. */
class Analyzer(using cctx: CompilerCtx):

  /** Parses and elaborates `file`, and describes the result.
    *
    * The request runs the first two phases of a compilation of `file` and stops there (see
    * `CompilerCtx.elaborateForAnalysis`). It emits no module for `file` and reports none of the
    * diagnostics of the later phases (erasure, lowering and code generation). Debug directives
    * for parsing and elaboration can write to their configured destinations, including files.
    * Each call reads `file` and adds no cache entry for it, so a later compilation builds it in full.
    *
    * The files that `file` imports are built and cached as for a compilation, and each request
    * reports their diagnostics, including a request that reuses all of them from the cache
    * (see `CompilerCtx.getElaboratedBlock`).
    *
    * The diagnostics of the result are those of `file` and of the files it imports, grouped by
    * the source that produced each diagnostic (see [[FileDiagnostics.Collector]]). */
  def analyze(file: io.Path): AnalysisDocument =
    val diagnostics = new FileDiagnostics.Collector
    val source = cctx.elaborateForAnalysis(file, diagnostics.raiseFor)
    val builder = SymbolTreeBuilder(file, source.origin, source.term)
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
