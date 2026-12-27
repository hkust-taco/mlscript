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
    * Both backends materialize the selected source dependencies, including on cache hits.
    * A JS entry point is written even when it has errors, unless modules in its graph
    * claim the same output. A dependency with frontend errors keeps its previous output.
    * WASM code is not emitted if its source has errors or if compiling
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
    val request = cctx.outermostRequest(mkRaise)
    val artifact = cctx.requestArtifact(file, preludeCtx, N, request)(using compilerTL)
    
    given Config = artifact.config
    if config.language.version.isEmpty then
      raise:
        import hkmc2.Message.MessageContext
        WarningReport(msg"Missing language version specification for file `${file.relativeToOrSame(config.baseDir).toString}`" -> artifact.tree.toLoc.map(_.left)
          :: msg"Specify a version with #lang; the latest available is #lang(${Config.Language.latestVersion.name})" -> N :: Nil)
    if artifact.config.target is CompilationTarget.Wasm then
      new codegen.wasm.WasmCompiler(using cctx, compilerTL).compile(file, artifact, mkRaise).isDefined
    else emitJsGraph(file, artifact, compilerTL, request)

  /** Emit the JS graph in dependency order. Check ownership of every deployment path
    * before the first write so a resolver collision cannot overwrite an existing module. */
  private[hkmc2] def emitJsGraph(file: io.Path, root: CompilerCache.Artifact, compilerTL: TraceLogger,
      request: CompilerCtx.Request): Bool =
    import hkmc2.Message.MessageContext
    val support = new codegen.wasm.WasmCompiler.SupportPaths
    val hostOutput = cctx.moduleResolver.reservedJsTarget(support.hostSource)
    val owners = collection.mutable.HashMap.empty[io.Path, io.Path]
    val visited = collection.mutable.HashMap.empty[io.Path, CompilerCache.Artifact]
    val linked = collection.mutable.HashMap.empty[ImportSymbol, Str]
    val modules = collection.mutable.ListBuffer.empty[(io.Path, CompilerCache.Artifact)]
    // Follow deferred edges only after the frontend has released its path locks.
    // Reuse the exact artifact already seen on another arm of a diamond or cycle.
    def link(path: io.Path, binding: Import): Bool =
      val dep = visited.getOrElse(binding.file,
        cctx.requestArtifact(binding.file, root.ctx, S(root.profile), request)(using compilerTL, mkRaise(binding.file)))
      if !dep.checkImport(binding.file.last, binding.toLoc, root.profile)(using mkRaise(path)) then false
      else
        linked(binding.sym) = dep.compilationUnit.modulePath
        visit(binding.file, dep) && !dep.hasErrors

    def visit(path: io.Path, artifact: CompilerCache.Artifact): Bool =
      val out = artifact.compilationUnit.outputPath
      if out == support.runtimeWatPath || hostOutput.contains(out) && path != support.hostSource then
        mkRaise(path)(ErrorReport(
          msg"The output path '${out.toString}' is reserved for WASM runtime support" -> N :: Nil,
          source = Diagnostic.Source.Compilation))
        false
      else owners.get(out) match
        case S(owner) if owner == path => true
        case S(owner) =>
          mkRaise(path)(ErrorReport(
            msg"The JavaScript output path '${out.toString}' is already in use by '${owner.toString}'" -> N :: Nil,
            source = Diagnostic.Source.Compilation))
          false
        case N =>
          owners(out) = path
          visited(path) = artifact
          // The importer reports conflicting targets. A failed JS build must never write
          // JS code to the path of an explicitly Wasm dependency's loader.
          val valid = artifact.profile.funcToCls == root.profile.funcToCls
            && (path == runtimeSourceFile || visit(runtimeSourceFile, artifact.state.runtimeArtifact))
            && artifact.sourceImports.forall(dep =>
              dep.artifact.config.target.backend != Backend.JS || visit(dep.path, dep.artifact))
            && artifact.deferredImports.forall(link(path, _))
          // The frontend has already reported a failed dependency. Emitting its incomplete
          // IR can add spurious errors about missing symbols and replace a working output.
          // An explicit request for the root retains the JS error-recovery contract.
          if valid && ((artifact eq root) || !artifact.hasErrors) then modules += path -> artifact
          valid
    if !visit(file, root) then return false
    modules.foreach: (path, artifact) =>
      artifact.emitJs(mkRaise(path)): report =>
        renderJs(artifact, compilerTL, linked)(using report)
    true

  private def renderJs(artifact: CompilerCache.Artifact, compilerTL: TraceLogger,
      linked: collection.Map[ImportSymbol, Str])(using Raise): Str =
    given Config = artifact.config
    given Elaborator.State = artifact.state
    given Elaborator.Ctx = artifact.ctx
    val jsb = compilerTL.givenIn:
      codegen.js.JSBuilder(artifact.ir)
    val baseScp: utils.Scope =
      utils.Scope.empty(utils.Scope.Cfg.default)
    // * This line serves for `import.meta.url`, which retrieves directory and file names of mjs files.
    // * Having `module id"import" with ...` in `prelude.mls` will generate `globalThis.import` that is undefined.
    baseScp.addToBindings(Elaborator.State.importSymbol, "import", shadow = false)
    val nestedScp = baseScp.nest
    val out = artifact.compilationUnit.outputPath
    val je = nestedScp.givenIn:
      jsb.program(artifact.compilationUnit.defaultExport, out, linked)
    je.stripBreaks.mkString(100)
  
  
end MLsCompiler
