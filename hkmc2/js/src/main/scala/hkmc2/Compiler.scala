package hkmc2

import scala.util.Try
import scala.scalajs.js.annotation.*
import org.scalajs.dom
import org.scalajs.dom.document
import hkmc2.utils.shorthands._
import scala.util.matching.Regex
import scala.scalajs.js, js.JSConverters.*
import scala.collection.immutable

import io.*
import analysis.*

@JSExportTopLevel("Compiler")
class Compiler(using cctx: CompilerCtx):
  
  // The diagnostics of the compilation request in progress. Each request reads and then clears them.
  private val requestDiagnostics = new FileDiagnostics.Collector
  
  private val compiler = MLsCompiler(requestDiagnostics.raiseFor)
  private val analyzer = new Analyzer

  @JSExport
  def analyze(filePath: Str): js.Dynamic =
    AnalysisJsCodec.document(analyzer.analyze(Path(filePath)))

  @JSExport
  def compile(filePath: Str): CompilationResult =
    try
      val written = compiler.compileModule(Path(filePath))
      val perFileDiagnostics = requestDiagnostics.result.iterator.map(AnalysisJsCodec.fileDiagnostics).toJSArray
      new CompilationResult:
        val compiled = written
        val diagnostics = perFileDiagnostics
    finally requestDiagnostics.clear()

/** The result of [[Compiler.compile]], a plain JavaScript object. */
trait CompilationResult extends js.Object:
  /** Whether the requested module's code was emitted (see `MLsCompiler.compileModule`); a diagnostic loader does not count.
    * A request that reuses a cached WASM artifact with errors reports no diagnostics, so only this distinguishes it
    * from a successful compilation. */
  val compiled: Bool
  /** The diagnostics reported by this request, including those of the imported sources that it built.
    * Each group has the `path` of the file that its `diagnostics` are about, and the groups are in the order
    * in which their files first received one. Every location of a message names its own `file`, which
    * differs from the group's `path` when a message refers to another file. */
  val diagnostics: js.Array[js.Dynamic]

/** Compile sources stored in `fs` using the supplied library paths. A JavaScript host
  * can pass a `DummyFileSystem`, which calls back into its own storage, or an
  * `InMemoryFileSystem`, which the compiler manages.
  * Reuse one instance to cache unchanged dependencies across requests. */
@JSExportTopLevel("BrowserCompiler")
class BrowserCompiler(fs: FileSystem, paths: MLsCompiler.Paths):
  private given CompilerCtx = CompilerCtx.fresh(fs, paths, Config.default(Path("/")))
  private val compiler = new Compiler

  @JSExport
  def compile(filePath: Str): CompilationResult =
    compiler.compile(filePath)

  @JSExport
  def analyze(filePath: Str): js.Dynamic =
    compiler.analyze(filePath)

@JSExportTopLevel("Paths")
final class Paths(prelude: Str, runtime: Str, runtimeSource: Str, term: Str, std: Str = "/std") extends MLsCompiler.Paths:
  val preludeFile = Path(prelude)
  val runtimeFile = Path(runtime)
  val runtimeSourceFile = Path(runtimeSource)
  val termFile = Path(term)
  def moduleResolver(using io.FileSystem): ModuleResolver = new ModuleResolver.StandardLibrary(Path(std))
