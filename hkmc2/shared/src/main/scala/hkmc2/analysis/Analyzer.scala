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
    * `CompilerCtx.elaborateForAnalysis`). It writes no output file, and reports none of the
    * diagnostics of the later phases (erasure, lowering and code generation). It reads `file` on
    * every call and adds no cache entry for it, so a later compilation of `file` builds it in full.
    *
    * The files that `file` imports are built and cached as for a compilation, which reports
    * their diagnostics in the request that builds them (see `CompilerCtx.getElaboratedBlock`).
    *
    * The diagnostics of the result are those of this request, grouped by the file that each is
    * about (see [[FileDiagnostics.Collector]]). */
  def analyze(file: io.Path): AnalysisDocument =
    val diagnostics = new FileDiagnostics.Collector
    val source = cctx.elaborateForAnalysis(file)(using diagnostics.raiseFor(file))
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
