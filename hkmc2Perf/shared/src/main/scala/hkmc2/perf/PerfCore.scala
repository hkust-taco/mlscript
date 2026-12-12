package hkmc2
package perf

import scala.collection.mutable.ArrayBuffer

import hkmc2.utils.*, shorthands.*


/** The measurements shared by the JVM and the Scala.js builds of the compiler.
  * Paths follow the test layout (see `TestFolders` in the `hkmc2JVM` tests), relative to `root`,
  * the repository root. */
class PerfCore(root: Str):
  
  private def path(rel: Str): io.Path = io.Path(root + "/" + rel)
  
  private val testDir = "hkmc2/shared/src/test"
  private val compileDir = testDir + "/mlscript-compile"
  
  private val paths: MLsCompiler.Paths = new MLsCompiler.Paths:
    val preludeFile = path(testDir + "/mlscript/decls/Prelude.mls")
    val runtimeFile = path(compileDir + "/Runtime.mjs")
    val runtimeSourceFile = path(compileDir + "/Runtime.mls")
    val termFile = path(compileDir + "/Term.mjs")
    def moduleResolver(using io.FileSystem): ModuleResolver = new ModuleResolver.StandardLibrary(path(compileDir))
  
  /** A context with an empty cache, so that each run compiles all the dependencies of its files. */
  def freshCtx(): CompilerCtx =
    CompilerCtx.fresh(io.FileSystem.default, paths, Config.default(path(testDir)))
  
  /** Compiles `files` (relative to `root`) in a fresh context.
    * Returns the compiler and its context, so that the caller decides how long they are retained.
    * Throws if any file reports an error. */
  def compile(files: Ls[Str]): (MLsCompiler, CompilerCtx) =
    given cctx: CompilerCtx = freshCtx()
    val errors = ArrayBuffer.empty[Str]
    val compiler = MLsCompiler(mkRaise = file => d =>
      if d.kind is Diagnostic.Kind.Error then errors += s"$file: ${d.theMsg}"
      else if d.kind is Diagnostic.Kind.Internal then errors += s"$file: [internal] ${d.theMsg}")
    files.foreach: f =>
      compiler.compileModule(path(f))
    if errors.nonEmpty then
      throw new Exception("Compilation reported errors:\n" + errors.mkString("\n"))
    (compiler, cctx)
  
  /** Compiles `files` `iterations` times, each in a fresh context; returns the time of each run in ms. */
  def timeCompile(files: Ls[Str], iterations: Int): Ls[Double] =
    (1 to iterations).toList.map: _ =>
      val start = System.nanoTime()
      compile(files)
      (System.nanoTime() - start) / 1e6
  
  /** What a worksheet session holds: the Prelude, `Runtime`, `Predef` and a few standard modules,
    * elaborated in one compiler context, after compiling a small worksheet that imports them. */
  def loadWorksheet(): AnyRef = compile(PerfCore.worksheetFile :: Nil)

object PerfCore:
  val worksheetFile = "hkmc2Perf/bench/Worksheet.mls"
  
  /** Formats a flat JSON object; values are numbers or arrays of numbers. */
  def json(fields: (Str, Any)*): Str =
    def value(v: Any): Str = v match
      case xs: Iterable[?] => xs.map(value).mkString("[", ",", "]")
      case d: Double => if d.isNaN || d.isInfinite then "null" else d.toString
      case s: Str => "\"" + s.replace("\\", "\\\\").replace("\"", "\\\"") + "\""
      case x => x.toString
    fields.map((k, v) => "\"" + k + "\":" + value(v)).mkString("{", ",", "}")
