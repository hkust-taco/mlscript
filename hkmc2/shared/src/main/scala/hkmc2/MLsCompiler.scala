package hkmc2

import hkmc2.utils.*, shorthands.*
import hkmc2.io
import utils.*

import hkmc2.semantics.*


/** Parse one source file before resolving imports. Package discovery uses the same
  * grammar as compilation to decide which sources to make available to the resolver. */
private[hkmc2] class ModuleParser(file: io.Path, val block: Str)(using Elaborator.State, Raise):
  
  val fph = new FastParseHelpers(block)
  val origin = Origin(file, 0, fph)
  
  val lexer = new syntax.Lexer(origin, dbg = false)
  val tokens = lexer.bracketedTokens
  
  val rules = syntax.ParseRules()
  val parser = new syntax.Parser(origin, tokens, rules, raise, dbg = false):
    // * Tracing is not supported for compiled files,
    // * as debug flags to enable traces are only available after parsing.
    def doPrintDbg(msg: => Str): Unit = ()
  
  val result = parser.parseAll(parser.block(allowNewlines = true))
  val resultBlk = new syntax.Tree.Block(result)

class ParserSetup(file: io.Path, outputHandler: DebugOutputHandler)
    (using Elaborator.State, Raise, CompilerCtx, Config, DebugPrinter)
    extends ModuleParser(file, CompilerCtx.get.fs.read(file)):
  val effectiveConfig = Config.elaborationConfig(result, file.up)
  
  if effectiveConfig.debug.showParsedTree
  then
    outputHandler.emit(
      effectiveConfig.debug.out,
      s"Parsed tree\n${result.map(_.showAsTree).mkString("\n")}",
    )
  else DebugOutputHandler.showParsedDefinitions(result, effectiveConfig, file.up): (tree, out) =>
    outputHandler.emit(out, s"Parsed tree\n${tree.showAsTree}")

object MLsCompiler:
  /** The class contains the necessary paths to files for the MLscript compiler. */
  trait Paths:
    def preludeFile: io.Path
    def runtimeFile: io.Path
    def runtimeSourceFile: io.Path
    def termFile: io.Path
    /** The module resolver of a compilation session that uses these paths. The given file
      * system is the session's, for resolvers that check which files exist. */
    def moduleResolver(using io.FileSystem): ModuleResolver

/**
  * Compiles an MLscript source module using its configured JavaScript or WASM target.
  *
  * @param mkRaise generates a separate `Raise` function for each file.
  */
class MLsCompiler
    (mkRaise: io.Path => Raise)
    (using cctx: CompilerCtx):
  
  // * The paths and the configuration are properties of the compilation session,
  // * carried by the context so that nothing can disagree with what is cached in it.
  private given Config = cctx.rootConfig
  import cctx.paths.*
  
  
  /** Compiles `file` with its configured target, returning whether it emitted the requested module's code.
    * A JavaScript module is written even if its source has errors. WASM code is not emitted if its source has errors or if compiling
    * it, its runtime, or one of its imports fails. A failed WASM compilation replaces the failed module's `.mjs`
    * with a diagnostic loader that throws on import, retaining existing WAT; the result remains `false`.
    * Dependencies compiled successfully during the request may already have been written.
    * The reserved `RuntimeWasm.mjs` host library is never replaced by a diagnostic loader.
    * Callers must check the result before automatically loading output, since existing files may be stale.
    *
    * The request reports the diagnostics of `file` and of the sources it imports, transitively, whether it builds
    * their artifacts or reuses them from the cache (see `CompilerCtx.getElaboratedBlock`). So a request for an
    * unchanged source reports what the previous request for it reported.
    */
  def compileModule(file: io.Path): Bool =
    
    given Raise = mkRaise(file)
    given DebugPrinter = new DebugPrinter(N)
    
    val compilerTL = TraceLogger.silent
    
    val preludeCtx = cctx.getPrelude(preludeFile)(using compilerTL, mkRaise(preludeFile)).ctx
    val artifact = cctx.requestArtifact(file, preludeCtx, mkRaise)(using compilerTL)
    artifact.typeDiagnostics.foreach(summon[Raise])
    val exportedSymbol = artifact.compilationUnit.defaultExport
    
    given Elaborator.State = artifact.state
    given Config = artifact.config
    if config.language.version.isEmpty then
      raise:
        import hkmc2.Message.MessageContext
        WarningReport(msg"Missing language version specification for file `${file.relativeToOrSame(config.baseDir).toString}`" -> artifact.tree.toLoc.map(_.left)
          :: msg"Specify a version with #lang; the latest available is #lang(${Config.Language.latestVersion.name})" -> N :: Nil)
    if artifact.config.target is CompilationTarget.Wasm then
      return new codegen.wasm.WasmCompiler(using cctx, compilerTL).compile(file, artifact, mkRaise).isDefined
    given Elaborator.Ctx = artifact.ctx
    val jsb = compilerTL.givenIn:
      codegen.js.JSBuilder(artifact.ir)
    val baseScp: utils.Scope =
      utils.Scope.empty(utils.Scope.Cfg.default)
    // * This line serves for `import.meta.url`, which retrieves directory and file names of mjs files.
    // * Having `module id"import" with ...` in `prelude.mls` will generate `globalThis.import` that is undefined.
    baseScp.addToBindings(Elaborator.State.importSymbol, "import", shadow = false)
    val nestedScp = baseScp.nest
    val out = cctx.moduleResolver.jsTarget(file)
    val je = nestedScp.givenIn:
      jsb.program(exportedSymbol, out)
    val jsStr = je.stripBreaks.mkString(100)
    cctx.fs.write(out, jsStr)
    true
  
  
end MLsCompiler
