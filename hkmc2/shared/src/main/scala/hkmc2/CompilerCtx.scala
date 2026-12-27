package hkmc2

import collection.mutable.{Map as MutMap, Set as MutSet}

import hkmc2.utils.*, shorthands.*
import hkmc2.io
import utils.TraceLogger

import semantics.*
import Elaborator.*


import CompilerCache.*


class CompilerCtx(
    val importing: Opt[(io.Path, CompilerCtx)],
    val beingCompiled: Set[io.Path],
    val fs: io.FileSystem,
    /** Maps import specifiers to sources, and sources to the paths of the JavaScript modules compiled
      * from them. Fixed for the compilation session like `paths`: a cached unit records the paths of
      * its own module and of the modules it imports, which the units that inline its code import too. */
    val moduleResolver: ModuleResolver,
    cache: CompilerCache,
    /** The record of the artifact build that this context serves, if any: what the build
      * depends on and what it reports. The context of a session has none. */
    private val buildRecorder: Opt[CompilerCtx.BuildRecorder],
    private val graphProfile: Opt[CompilationProfile],
    /** Where the prelude and runtime of this compilation session live. Fixed alongside
      * `rootConfig`, and for the same reason: they take part in lowering — the lowered program
      * imports the runtime by path — so a unit lowered against different ones is a different
      * artifact, and the units cached here are shared. */
    val paths: MLsCompiler.Paths,
    /** The defaults of the whole compilation session. Each unit starts from these defaults
      * with the requested profile and applies its own directives. The defaults stay fixed
      * so the identities of the symbols shared within a profile are independent of which
      * unit is compiled or imported first. */
    val rootConfig: Config,
):
  private val outputHandler: DebugOutputHandler = importing match
    case S((_, parent)) => parent.outputHandler
    case N => DebugOutputHandler(fs, println)

  private abstract class PhaseTraceLogger(context: DebugContext)(using DebugPrinter)
      extends TraceLogger(context, outputHandler, indentWhenDisabled = true, prefix = ""):
    protected final def forceTrace(scope: Opt[Str]): Bool = false
  
  def allFilesBeingImported: Ls[io.Path] =
    importing match
    case S((path, parent)) => path :: parent.allFilesBeingImported
    case N => Nil

  /** Run a nested artifact request while publishing its dependency on the artifact currently
    * being built. The cache owns this shared state because several root compilations may use
    * distinct `CompilerCtx` chains while contending for the same artifact path locks. */
  private[hkmc2] def withActiveDependency[A]
        (file: io.Path)
        (onCycle: Ls[io.Path] => A)
        (request: => A)
        : A =
    importing match
    case S((requester, _)) => cache.withActiveDependency(requester, file)(onCycle)(request)
    case N => request
  
  /** The root of a source graph selects one profile. Worksheets only choose a backend
    * for their imports, as successive blocks share the same precompiled support modules. */
  private[hkmc2] def importProfile(local: Config): CompilationProfile =
    graphProfile.getOrElse(rootConfig.profile.copy(backend = local.target.backend))

  private def derive(newFile: io.Path, recorder: CompilerCtx.BuildRecorder, profile: CompilationProfile): CompilerCtx =
    CompilerCtx(S(newFile, this), beingCompiled + newFile, fs, moduleResolver, cache, S(recorder), S(profile), paths, rootConfig)

  /** Parses and elaborates `file` for an analysis request (see `analysis.Analyzer`), as a
    * compilation of `file` does before it erases and lowers the result (see `elaborate`).
    *
    * The request neither reads nor adds a cache entry for `file`. The files that `file` imports
    * are requested from this session's cache, as for a compilation. Each source reports through
    * its own `mkRaise` sink whether the request builds or reuses it (see `getElaboratedBlock`),
    * and an import chain that leads back to `file` is reported as a cycle. */
  private[hkmc2] def elaborateForAnalysis(file: io.Path, mkRaise: io.Path => Raise): CompilerCtx.ElaboratedSource =
    given Raise = mkRaise(file)
    withUnitState: state =>
      given SymbolPrinter = symbolPrinter(using state)
      val prelude = getPrelude(paths.preludeFile)(using TraceLogger.silent, mkRaise(paths.preludeFile)).ctx
      // The log of this recorder is dropped with it: no artifact is made for `file`, whose own
      // diagnostics go to the given `Raise` on every analysis.
      val dependencies = new CompilerCtx.BuildRecorder(file, outermostRequest(mkRaise))
      given Config = rootConfig
      val source = elaborate(file, prelude, dependencies, state, new DebugContext, N)
      source.term.resolvedFields = Nil
      source

  // A cache miss owns the unit through ABI publication, including builds with
  // errors. End temporary resolution before the cache can expose the result,
  // and unwind outstanding subscriptions if compilation throws.
  private def withUnitState[A](build: Elaborator.State => A): A =
    val state = new Elaborator.State
    try build(state) finally state.newResolverState.finish()

  /** The outermost request that a request made through this context belongs to: that of the
    * artifact build that the context serves, or else a new one with a sink for each source. */
  private[hkmc2] def outermostRequest(mkRaise: io.Path => Raise): CompilerCtx.Request =
    buildRecorder.fold(new CompilerCtx.Request(mkRaise))(_.request)

  /** Schedule a JS dependency whose symbols the importer does not need. Its source
    * directives can move the emitted URL even if the importing file never changes. */
  private[hkmc2] def deferImport(binding: Import): Unit =
    buildRecorder.foreach(_.defer(binding, fs.getLastChangedTimestamp(binding.file)))

  /** Records that an import of the artifact being built closes a cycle of source imports, which
    * limits the reuse of the artifact to the current request (see `SourceDependency.CircularImport`). */
  private[hkmc2] def recordImportCycle(): Unit =
    buildRecorder.foreach(_.noteCycle())

  /** Resolve a specifier and remember the decision for cached importers.
    * An unsuccessful lookup matters too. Installing a package or a vendor file can
    * change which module wins even when the fallback path has not changed. */
  private[hkmc2] def resolveImport(path: Str, from: io.Path): Opt[ModuleResolver.ResolvedModule] =
    val result = moduleResolver.tryResolveModulePath(path, from)
    buildRecorder.foreach(_.noteResolution(path, from, result))
    result

  /** For a file import, return the source to elaborate or the deployed JavaScript
    * module to load. Return none if the file is missing and cannot be generated. */
  private[hkmc2] def importFileTarget(path: io.Path): Opt[io.Path] =
    val target = lookupImportFile(path)
    // Elaborating an MLscript source records its timestamp. Other files are never
    // elaborated, so their removal would otherwise leave a cached import valid.
    if target.isEmpty || path.ext =/= "mls" then
      buildRecorder.foreach(_.noteFile(path, target))
    target

  // Compiler support files have host-configured deployment paths. Explicit source
  // imports and the implicit imports inserted by lowering must use the same URLs.
  private def termSourceFile: io.Path = paths.runtimeSourceFile.up / "Term.mls"

  private[hkmc2] def standaloneTarget(file: io.Path): io.Path =
    if file == paths.runtimeSourceFile then moduleResolver.targetPathForSource(file).getOrElse(paths.runtimeFile)
    else if file.last === "Term.mls" && file == termSourceFile then moduleResolver.targetPathForSource(file).getOrElse(paths.termFile)
    else moduleResolver.jsTarget(file)

  private def lookupImportFile(path: io.Path): Opt[io.Path] =
    // Generated .mjs files may not exist yet when compilation jobs run in parallel.
    // Check for a missing output first. An existing directory at either path cannot
    // satisfy the import, and a concurrent writer may create the output at any time.
    if path.ext === "mjs" && !fs.exists(path) then
      val source = path.up / io.RelPath(path.baseName + ".mls")
      // The emitter assigns the output by the source's path, which may move it
      // away from the .mjs path written in this import.
      sourceTimestamp(source).map(_ => standaloneTarget(source))
    else if sourceTimestamp(path).isEmpty then N
    else path.ext match
      case "mjs" | "js" => S(moduleResolver.targetPathForSource(path).getOrElse(path))
      case _ => S(path)
  
  /** The source file's modification time, or none if the path is missing or names a directory.
    * Import resolution and cache validation must agree on which paths denote sources. */
  private[hkmc2] def sourceTimestamp(path: io.Path): Opt[Long] =
    try S(fs.getLastChangedTimestamp(path))
    catch
      case _: io.FileSystem.FileNotFoundException => N
      // Host filesystems can throw native errors for a deleted dependency. Check
      // for deletion only on failure, keeping cache hits to one stat per source.
      case scala.util.control.NonFatal(_) if !fs.exists(path) => N

  /** The printer of the symbols of one source file in its debug output. */
  private def symbolPrinter(using Elaborator.State): SymbolPrinter =
    new SymbolPrinter(
      Scope.empty(Scope.Cfg.default.copy(
        escapeChars = false,
        useSuperscripts = true,
        includeZero = true,
      ))
    )

  /** Emits the debug output of a compilation phase to the destination `out`, which the directives
    * of the source select. */
  private def display(title: Str, contents: Str, out: Config.DebugOutput): Unit =
    outputHandler.emit(out, s"${title}\n${contents}")

  /** Parses and elaborates the source at `file`, and prints the debug output that the directives
    * of `file` request for these two phases. A compilation and an analysis request both start
    * with this step, so the two report the same diagnostics for it and bind the same names.
    *
    * @param prelude The prelude context, in which the scope of `file` is nested.
    * @param dependencies Records the artifacts and the files that the elaboration of `file` requests.
    * @param state The owner of the symbols that the elaboration creates for `file`.
    * @param debug Receives the debug settings that the directives of `file` configure, which the
    *   trace loggers of the later phases of a compilation also read. */
  private def elaborate
        (file: io.Path, prelude: Ctx, dependencies: CompilerCtx.BuildRecorder, state: Elaborator.State, debug: DebugContext,
         requested: Opt[CompilationProfile])
        (using Raise, SymbolPrinter, Config)
        : CompilerCtx.ElaboratedSource =
    given Elaborator.State = state
    
    val parse =
      given CompilerCtx = this
      ParserSetup(file, outputHandler)
    val parsed = parse.resultBlk
    val phaseConfig = Config.elaborationConfig(parsed, file.up)
    debug.configure(phaseConfig.debug)
    val etl = new PhaseTraceLogger(debug):
      protected def phaseEnabled(config: Config.Debug): Bool = config.elaboration
    
    // An import can shadow a prelude name such as `fs`, but cannot displace a
    // definition in the importing file. Keep the two lexical scopes distinct.
    val scope = prelude.nestLocal(file.baseName, isTopLevel = true)
    given Elaborator.Ctx = scope
    // An import can reach the file first. Compute its standalone identity from
    // the same syntax without letting the request change the file's defaults.
    val standalone = if requested.isEmpty then phaseConfig.profile
      else Config.elaborationConfig(parsed, file.up)(using rootConfig).profile
    val selected = requested.fold(standalone)(_.copy(
      backend = phaseConfig.target.backend, funcToCls = phaseConfig.funcToCls))
    val artifactCtx = derive(parse.origin.fileName, dependencies, selected)
    val elab =
      given CompilerCtx = artifactCtx
      given Config = phaseConfig
      Elaborator(etl, file.up, prelude)
    
    val nme = file.baseName
    val exportedSymbol = parsed.definedSymbols.find(_._1 === nme).map(_._2)
    val isRuntime = file.toString === paths.runtimeSourceFile.toString
    // Elaboration synthesizes references to runtime definitions (e.g. assertFail).
    // The runtime itself supplies these symbols once its own body is elaborated.
    if !isRuntime then
      state.initRuntimeSymbolsFromFile(paths.runtimeSourceFile, prelude)(
        using etl, summon[Raise], artifactCtx)
    val (term, _) = phaseConfig.givenIn(elab.importFrom(parsed, exportedSymbol.toList))
    if isRuntime then
      state.initRuntimeSymbolsFromBlock(term)
    
    val config = Config.extractConfigFromStats(term)
    DebugOutputHandler.showElaboratedTree(term, config)(display)
    DebugOutputHandler.showElaboratedTerm(term, config, 100)(display)(using
      Scope.empty(Scope.Cfg.default.copy(escapeChars = false, useSuperscripts = true, includeZero = true)),
      summon[Raise])
    if !config.language.useNewResolution then config.givenIn:
      val resolver = Resolver(TraceLogger.silent)
      resolver.traverseBlock(term)(using Resolver.ICtx.empty)
    CompilerCtx.ElaboratedSource(parse.origin, parsed, term, config, exportedSymbol, scope, elab.sourceImports, standalone, selected)

  /** Elaborate (and, when compiler paths are set, lower) a compilation unit, caching the result.
    *
    * This entry point uses the file's standalone settings. Source imports additionally request
    * the program's profile. Passing arbitrary importer options could invalidate one another's
    * cached artifacts and give a worksheet two sets of symbols for one module (for example,
    * `State.tupleSymbol` and the symbols reached through an `import` statement).
    *
    * The given `Raise` receives the diagnostics of the artifact and of every artifact that its
    * build requested, transitively, each of them once and in the order in which a build of all
    * of them reports them. It makes no difference which of these artifacts the request builds
    * and which it reuses from the cache: every artifact keeps what its build reported
    * (see [[Artifact.buildLog]]). A host can therefore show the result of the latest request
    * for a file as the complete state of that file.
    *
    * A request made while building an importer delivers these diagnostics to the `Raise` of the
    * outermost request, skipping the artifacts that this one has already received. The
    * `Raise` given to such a nested request receives nothing: the importer's own `Raise` notes
    * whether the importer has errors, and must not count those of the artifacts it imports
    * (see [[Artifact.hasErrors]]). */
  def getElaboratedBlock
        (file: io.Path, prelude: Ctx)
        (using TL, Raise)
        : Artifact =
    requestArtifact(file, prelude, N, outermostRequest(_ => summon[Raise]))

  /** JS programs link the runtime that owns their profile's symbols. The Wasm
    * system module uses the declarations of the standalone JS runtime. */
  private[hkmc2] def runtimeArtifact(file: io.Path, prelude: Ctx)(using TL, Raise): Artifact =
    val required = graphProfile.filter(_.backend == Backend.JS)
    val runtime = requestArtifact(file, prelude, required, outermostRequest(_ => summon[Raise]))
    required.foreach(runtime.checkImport(file.last, N, _))
    runtime

  /** Fetch a compilation unit and report each diagnostic through the sink for its producing
    * source, including diagnostics replayed from dependencies. A nested request inherits the
    * sinks of the outermost request so imported errors never mark the importer as failed. */
  private[hkmc2] def requestArtifact
        (file: io.Path, prelude: Ctx, profile: Opt[CompilationProfile], request: CompilerCtx.Request)
        (using TL, Raise)
        : Artifact =
    
    val lastMod = fs.getLastChangedTimestamp(file)
    
    def mk = withUnitState: state =>
      val dependencies = new CompilerCtx.BuildRecorder(file, request)
      given reporter: Diagnostic.Reporter = new Diagnostic.Reporter(dependencies.report)
      val debug = new DebugContext
      given Elaborator.State = state

      given Config = profile.fold(rootConfig)(rootConfig.forProfile)

      given SymbolPrinter = symbolPrinter

      val source = elaborate(file, prelude, dependencies, state, debug, profile)
      given Elaborator.Ctx = source.scope
      val parsed = source.tree
      val blk0 = source.term
      val artifactConfig = source.config
      val exportedSymbol = source.exportedSymbol
      val ltl = new PhaseTraceLogger(debug):
        protected def phaseEnabled(config: Config.Debug): Bool = config.lowering
      val dtl = new PhaseTraceLogger(debug):
        protected def phaseEnabled(config: Config.Debug): Bool = config.optimizations

      def collectCompilationUnitSymbols(program: codegen.Program): Set[codegen.ScopedSymbol] =
        program.main match
        case codegen.Scoped(syms, _) =>
          syms.iterator.collect:
            case sym: BlockMemberSymbol => sym
          .toSet
        case _ => Set.empty
      def findQuote(t: semantics.Statement): Bool = t match
        case Term.Quoted(_) | Term.Unquoted(_) => true
        case Term.Ref(sym) => sym === State.termSymbol
        case _ => t.subTerms.exists(findQuote)
      val output = moduleResolver.moduleTarget(standaloneTarget(file), source.profile, source.standalone, rootConfig.baseDir)
      val runtime = if file == paths.runtimeSourceFile then output else state.runtimeArtifact.compilationUnit.outputPath
      // Quotations need Term's default export, but never require its declarations.
      // Keep the configured host URL when the host supplies no Term source.
      val stats = if findQuote(blk0) then
        val path = paths.termFile
        val termSource = termSourceFile
        val binding = Import(State.termSymbol, path.toString, termSource, ImportKind.Default)(N)
        if source.profile.backend == Backend.JS then
          sourceTimestamp(termSource) match
            case S(stamp) => dependencies.defer(binding, stamp)
            case N => dependencies.noteFile(termSource, N)
        binding :: blk0.stats
      else blk0.stats
      val supportImports = if artifactConfig.funcToCls && source.profile.backend == Backend.JS then
        val host = paths.runtimeSourceFile.up / "RuntimeJS.mjs"
        val deployed = moduleResolver.targetPathForSource(host).getOrElse(host)
        Import(State.runtimeJsSymbol, deployed.toString, host, ImportKind.Default)(N) :: stats
      else stats
      val blk = new Term.Blk(
        Import(State.runtimeSymbol, runtime.toString, runtime, ImportKind.Default)(N) :: supportImports,
        blk0.res
      )
      // Prepending runtime imports preserves the fields discovered during resolution.
      blk.resolvedFields = blk0.resolvedFields
      blk0.resolvedFields = Nil
      val importedModulePaths = CompilerCtx.collectImportedModulePaths(blk)(using state)
      softAssert(artifactConfig.target.backend == source.profile.backend,
        s"Elaboration and emission chose different backends for $file")
      softAssert(artifactConfig.funcToCls == source.profile.funcToCls,
        s"Elaboration and emission chose different function representations for $file")
      // The JS emitter, the Wasm loader and the import provenance of references inlined into
      // other units must all take this path from the same artifact.
      val compilationUnit = CompilationUnit(
        output,
        exportedSymbol,
        artifactConfig,
        importedModulePaths,
      )
      state.publishCompilationUnit(compilationUnit)

      // Runs the compilation pipeline on a freshly lowered compilation unit.
      // The unit's own top-level symbols are preserved as a private ABI, because other
      // compilation units may inline bodies of this one that still refer to them.
      // Note that this must run the *whole* pipeline (and not just the lowering proper),
      // as the `irDefn` fields the inliner reads are owned by the latest rewrite of each definition,
      // and only fully-transformed definitions are valid to splice into another unit.
      def optimize(lowered: codegen.Program): codegen.Program =
        given Config = artifactConfig
        given ShowCfg = ShowCfg(
          showErasedTypes = false,
          showExpansionMappings = false,
          showFlowSymbols = true,
          debug = false,
        )
        val irPrintingScp = Scope.empty(Scope.Cfg.default.copy(
          escapeChars = false,
          useSuperscripts = false,
          includeZero = false,
        ))
        val blockPrinter = codegen.Printer()
        val printer = (p: codegen.Program) =>
          blockPrinter.worksheet(p)(using irPrintingScp).mkString(100)
        val pipeline = new codegen.CompilationPipeline:
          override def extraSymbolsToPreserveFrom(prog: codegen.Program): Set[codegen.ScopedSymbol] =
            collectCompilationUnitSymbols(prog)
          override def preOptimizeHook(prog: codegen.Program): Unit =
            DebugOutputHandler.showLoweredTree(prog)(display)
            DebugOutputHandler.showIR(prog, false, blockPrinter, 100)(display)(using artifactConfig, irPrintingScp)
        val optimized = ltl.givenIn:
          pipeline.run(lowered, printer, exportedSymbol.toSet, dtl)
        DebugOutputHandler.showIR(optimized, true, blockPrinter, 100)(display)(using artifactConfig, irPrintingScp)
        optimized

      // Every compilation unit is lowered, so that its symbols carry the IR definitions an
      // importer's inliner may splice in — and so that the importer never has to lower it itself,
      // which it could only do by elaborating it afresh, under symbols nobody else would share.
      val ir =
        artifactConfig.givenIn:
          given Elaborator.State = state
          given codegen.Erasure = codegen.Erasure(blk, summon[Raise])(using artifactConfig, prelude, state)
          val low = ltl.givenIn:
            new codegen.Lowering()(using artifactConfig, ltl, summon[Raise], state, prelude, summon[SymbolPrinter])
          optimize(low.program(blk, Set.empty))
      // The local Erasure given is lazy. Lowering must have consumed it
      // before the discovery list for named fields and mutable copies can go.
      blk.resolvedFields = Nil

      state.publishCompilationUnitAbi:
        CompilationUnitAbi:
          CompilerCtx.allocateModulePrivateExportNames(ir)(using state, summon[Raise])
      Artifact(parsed, blk0, ir, artifactConfig, prelude, state, compilationUnit, rootConfig, source.standalone, source.profile,
        dependencies.result, source.sourceImports, dependencies.deferredImports, dependencies.buildLog, reporter.hasErrors, lastMod)
    
    val lookup = cache.upsert(file, profile)(
      isCurrent = (cachedFile, art) =>
        // All profiles share the session defaults. Mixing sessions in a cache can give one
        // source two sets of symbols within the same profile. Report that misuse while retaining
        // the published identity so existing importers and new requests agree.
        softAssert(art.rootConfig === rootConfig,
          s"Cached artifact for $cachedFile was elaborated under a different root configuration")
        def sourceIsCurrent(path: io.Path, timestamp: Long): Bool =
          sourceTimestamp(path).exists(timestamp >= _)
        (art.ctx is prelude)
          && sourceIsCurrent(cachedFile, art.lastChangedTimestamp)
          && art.dependencies.forall {
            case SourceDependency.Present(path, timestamp) => sourceIsCurrent(path, timestamp)
            case SourceDependency.FileTarget(path, target) => lookupImportFile(path) == target
            case SourceDependency.Resolution(path, from, previous) =>
              moduleResolver.tryResolveModulePath(path, from) == previous
            case SourceDependency.CircularImport(requestId) => request.id is requestId
          },
      create = mk,
    )
    // A fresh build forwarded its diagnostics as it ran. An artifact built by a concurrent
    // request can be new to this request even if it waited for that build to finish.
    lookup match
      case Lookup.Created(artifact) => request.received(artifact)
      case Lookup.Reused(artifact) => request.deliver(artifact)
    buildRecorder.foreach(_.note(file, lookup.value))
    lookup.value

  /** Elaborate the prelude at `file`, caching the result. The given `Raise` receives the
    * diagnostics of the prelude on every request, whether the request elaborates the prelude
    * or reuses the cached artifact. */
  def getPrelude
        (file: io.Path)
        (using tl: TL, raise: Raise)
        : PreludeArtifact =
    // The prelude context is shared so every compilation unit sees the same prelude
    // symbols. Callers still elaborate their own files with a fresh State; the frozen
    // State remains the owner captured by the prelude symbols themselves.
    // The prelude is elaborated once per context, under its own file directives applied
    // to the root configuration. Were it elaborated per requester, cached compilation
    // units would keep referring to whichever elaboration came first, and a body inlined
    // across units would then carry prelude symbols that the importing file does not recognize.
    val lastMod = fs.getLastChangedTimestamp(file)
    val lookup = cache.upsertPrelude(file)(
      isCurrent = art =>
        // * See the corresponding assertion in `getElaboratedBlock` above.
        softAssert(art.config === rootConfig,
          s"Cached prelude for $file was elaborated under a different root configuration")
        art.lastChangedTimestamp >= lastMod,
      create = withUnitState: state =>
        val diagnostics = collection.mutable.ListBuffer.empty[Diagnostic]
        given Raise = diagnostic =>
          diagnostics += diagnostic
          raise(diagnostic)
        val debug = new DebugContext
        given Elaborator.State = state
        given Config = rootConfig
        given CompilerCtx = this
        given DebugPrinter = new DebugPrinter(S(state))
        val parse = ParserSetup(file, outputHandler)
        val elaborationConfig = Config.elaborationConfig(parse.resultBlk, file.up)
        debug.configure(elaborationConfig.debug)
        val etl = new PhaseTraceLogger(debug):
          protected def phaseEnabled(config: Config.Debug): Bool = config.elaboration
        // The prelude defines the builtins consulted during its own resolution.
        // Seed lookup with the block's original symbols, as block elaboration does,
        // so those lookups share the declarations that are being elaborated.
        val initCtx = State.init.nestLocal("prelude", isTopLevel = true).withMembers(parse.resultBlk.definedSymbols)
        val elab =
          given Config = elaborationConfig
          // The prelude cache depends only on this file. Even looking up a missing import
          // would introduce an untracked dependency, and compiling a source here would
          // require the very builtin definitions whose erasure we have yet to compute.
          new Elaborator(etl, file.up, initCtx):
            override def importPath(path: syntax.Tree.StrLit, alias: Opt[syntax.Tree.Ident], dynamic: Bool)(loc: Opt[Loc])
                  (using Config, Ctx, ResolutionContext): Nothing =
              lastWords(s"The prelude must be self-contained, but $file imports '${path.value}'")
        val (blk, ctx) = elaborationConfig.givenIn(elab.importFrom(parse.resultBlk, Nil)(using initCtx))
        // Prelude declarations have no executable program, but their signatures and nominal hierarchy
        // must be erased before any compilation unit can use them.
        given Ctx = ctx
        elaborationConfig.givenIn(codegen.Erasure(blk, summon[Raise]))
        blk.resolvedFields = Nil
        PreludeArtifact(parse.resultBlk, blk, ctx, state, rootConfig, diagnostics.toList, lastMod),
    )
    lookup match
      case Lookup.Created(artifact) => artifact
      case Lookup.Reused(artifact) =>
        artifact.diagnostics.foreach(raise)
        artifact
  
  
object CompilerCtx:
  
  inline def get(using cctx: CompilerCtx) = cctx


  /** Collect import provenance after elaboration has assembled all user and synthetic imports.
    *
    * Only locally-owned symbols belong in the table. A default `.mls` import retains the
    * imported compilation unit's symbol, whose defining-unit provenance must remain authoritative.
    */
  private def collectImportedModulePaths(blk: Term.Blk)(using state: State): Map[ImportSymbol, (Str, ImportKind)] =
    var paths = Map.empty[ImportSymbol, (Str, ImportKind)]
    def collect(statement: semantics.Statement): Unit =
      statement match
      case Import(sym, path, _, kind) if sym.getState is state =>
        val binding = (path, kind)
        paths.get(sym) match
        case S(previous) => assert(previous === binding, (sym, previous, binding))
        case N => paths = paths.updated(sym, binding)
      case _ =>
      statement.subStatements.foreach(collect)
    collect(blk)
    paths

  def fresh(fs: io.FileSystem, paths: MLsCompiler.Paths, rootConfig: Config): CompilerCtx =
    CompilerCtx(N, Set.empty, fs, paths.moduleResolver(using fs), new PlatformCompilerCache, N, N, paths, rootConfig)

  /** A source file after parsing and elaboration (see `CompilerCtx.elaborate`).
    *
    * @param origin The origin of the locations in the file, which holds its text.
    * @param tree The parsed statements of the file.
    * @param term The elaborated statements of the file.
    * @param config The configuration of the file: that of the session, as changed by the file's directives.
    * @param exportedSymbol The definition named after the file, which its importers refer to, if any.
    * @param scope The scope in which the statements of the file were elaborated, nested in the prelude's.
    * @param sourceImports The source bindings and their defining artifacts for the linker. */
  private[hkmc2] final class ElaboratedSource(
    val origin: Origin,
    val tree: syntax.Tree.Block,
    val term: Term.Blk,
    val config: Config,
    val exportedSymbol: Opt[BlockMemberSymbol],
    val scope: Ctx,
    val sourceImports: Ls[SourceImport],
    val standalone: CompilationProfile,
    val profile: CompilationProfile,
  )

  /** The diagnostics sink of one outermost artifact request, which the artifact builds that the
    * request starts share. It passes the diagnostics of each artifact to its sink once, however
    * many importers request that artifact while the request lasts.
    *
    * A request and the builds it starts run on one thread, so the set below needs no lock. */
  private[hkmc2] final class Request(mkRaise: io.Path => Raise):
    /** Identifies this request. An artifact that cut an import cycle keeps the token among its
      * dependencies (see `SourceDependency.CircularImport`). The token refers to nothing, so a
      * cached artifact retains neither `mkRaise` nor the artifacts delivered to the request that built it. */
    val id: Object = new Object
    
    // The artifacts whose build logs this request has received, from their builds or from `deliver`.
    private val delivered = MutSet.empty[Artifact]
    
    /** Route both fresh and replayed diagnostics by the source that produced them. */
    def report(event: BuildEvent.Reported): Unit =
      given Raise = mkRaise(event.file)
      // A note can point into another file. Only the main message identifies the problem site.
      event.diagnostic.allMsgs.headOption.flatMap(_._2).foreach: loc =>
        softAssert(loc.origin.fileName === event.file,
          s"Diagnostic for ${event.file} has its main location in ${loc.origin.fileName}")
      raise(event.diagnostic)
    
    /** Note that the build of `artifact`, which this request ran, reported the artifact's log. */
    def received(artifact: Artifact): Unit = delivered += artifact
    
    /** Replay the build log of `artifact` unless the request has already received it. */
    def deliver(artifact: Artifact): Unit =
      if delivered.add(artifact) then artifact.buildLog.foreach:
        case event: BuildEvent.Reported => report(event)
        case BuildEvent.Requested(requested) => deliver(requested)
  
  /** Records what one artifact build depends on and what it reports. A build runs on one thread.
    * @param file The source of this build, including diagnostics that have no location.
    * @param request The outermost request, which receives the diagnostics of this build and of
    *   the artifacts requested during it. */
  private[hkmc2] final class BuildRecorder(file: io.Path, val request: Request):
    private val events = collection.mutable.ListBuffer.empty[BuildEvent]
    
    /** Reports a diagnostic of the artifact being built: records it and passes it to the request. */
    val report: Raise = diagnostic =>
      val event = new BuildEvent.Reported(file, diagnostic)
      events += event
      request.report(event)
    
    /** What the build has reported and requested so far, in order. */
    def buildLog: Ls[BuildEvent] = events.toList
    
    // Keep the timestamp in the set element rather than mapping paths to timestamps. If a source
    // changes while one artifact is being built and two branches observe different versions, both
    // versions remain in the snapshot; the older one then makes the artifact immediately stale.
    private val dependencies = MutSet.empty[SourceDependency]

    def note(path: io.Path, artifact: Artifact): Unit =
      dependencies += SourceDependency.Present(path, artifact.lastChangedTimestamp)
      dependencies ++= artifact.dependencies
      events += BuildEvent.Requested(artifact)

    private val deferred = collection.mutable.ListBuffer.empty[Import]
    def defer(binding: Import, timestamp: Long): Unit =
      dependencies += SourceDependency.Present(binding.file, timestamp)
      deferred += binding
    def deferredImports: Ls[Import] = deferred.toList

    def noteFile(path: io.Path, target: Opt[io.Path]): Unit =
      dependencies += SourceDependency.FileTarget(path, target)

    def noteCycle(): Unit =
      dependencies += SourceDependency.CircularImport(request.id)

    def noteResolution(path: Str, from: io.Path, result: Opt[ModuleResolver.ResolvedModule]): Unit =
      dependencies += SourceDependency.Resolution(path, from, result)

    def result: Set[SourceDependency] = dependencies.toSet
  
  
  private val modulePrivatePrefix = "_$_modulePrivate_$_"
  
  import codegen.*
  
  /** Allocate the defining unit's private export namespace once so all importers reuse it.
    *
    * Ordinary top-level names are reserved first, then the private aliases are allocated with a
    * distinctive prefix. `Scope` handles escaping and collision suffixes exactly as it does for
    * other generated JavaScript names; symbol UIDs influence traversal order only and never become
    * part of the external name. */
  def allocateModulePrivateExportNames(p: Program)(using State, Raise): Map[BlockMemberSymbol, Str] =
    p.main match
    case Scoped(syms, _) =>
      val orderedSymbols = syms.toList.sortBy(_.uid)
      val privateNameScope = Scope.empty(Scope.Cfg.default)
      orderedSymbols.foreach(privateNameScope.allocateName(_))
      orderedSymbols.collect:
        case sym: BlockMemberSymbol =>
          sym -> privateNameScope.allocateName(sym, prefix = modulePrivatePrefix, shadow = true)
      .toMap
    case _ => Map.empty
  
end CompilerCtx



object CompilerCache:
  
  class Artifact(
    val tree: syntax.Tree.Block,
    val term: semantics.Term.Blk,
    val ir: codegen.Program,
    val config: Config,
    val ctx: Elaborator.Ctx,
    val state: Elaborator.State,
    val compilationUnit: Elaborator.CompilationUnit,
    val rootConfig: Config,
    val standalone: CompilationProfile,
    val profile: CompilationProfile,
    val dependencies: Set[SourceDependency],
    val sourceImports: Ls[SourceImport],
    val deferredImports: Ls[Import],
    /** What building this artifact reported, and which artifacts the build requested, in order.
      * Replaying it gives a request that reuses the artifact the diagnostics that the request
      * building it received (see `CompilerCtx.getElaboratedBlock`). */
    val buildLog: Ls[BuildEvent],
    /** Whether building this artifact reported an error, not counting the errors of the artifacts
      * it imports. The Wasm backend compiles only artifacts without errors whose imports it
      * compiles too: the IR of an artifact with errors may be incomplete. */
    val hasErrors: Bool,
    val lastChangedTimestamp: Long,
  ):
    /** Diagnose a source constraint at each import, including unused and dynamic
      * imports. A local handler opt-in never weakens the root's requirements. */
    def checkImport(name: Str, loc: Opt[Loc], required: CompilationProfile)(using Raise): Bool =
      import hkmc2.Message.MessageContext
      if config.target.backend != required.backend then
        raise(ErrorReport(
          msg"Cannot import ${config.target.displayName} source '$name' from a ${required.backend.displayName} compilation unit" ->
            loc :: msg"The imported file specifies its target here" -> config.targetDirective.flatMap(_.toLoc) :: Nil,
          source = Diagnostic.Source.Compilation))
        false
      else if config.funcToCls != required.funcToCls then
        raise(ErrorReport(
          msg"Cannot import '$name' because this program requires `funcToCls: ${required.funcToCls.toString}`" -> loc ::
            msg"The imported file specifies `funcToCls: ${config.funcToCls.toString}` here" -> config.funcToClsDirective.flatMap(_.toLoc) :: Nil,
          source = Diagnostic.Source.Compilation))
        false
      else if config.profile.instrumentation.ordinal < required.instrumentation.ordinal then
        val feature = if config.effectHandlers.isEmpty then "effect handlers" else "stack safety"
        raise(ErrorReport(
          msg"Cannot import '$name' because this program requires $feature" ->
            loc :: msg"The imported file disables $feature here" -> config.handlersDirective.flatMap(_.toLoc) :: Nil,
          source = Diagnostic.Source.Compilation))
        false
      else true

    // A JS importer needs its dependencies on disk even when it reuses their frontend
    // artifacts. Remember the version written and its diagnostics, without retaining
    // another copy of the generated text for every module in the session.
    private var emittedJs: Opt[(Long, Ls[Diagnostic])] = N

    /** Write this artifact's JS module, restoring a deleted or modified output. Concurrent
      * requests share one emission and each receives the code generator's diagnostics.
      * Visit dependencies before entering this lock so no emission waits for another. */
    def emitJs(report: Raise)(build: Raise => Str)(using cctx: CompilerCtx): Unit = synchronized:
      val path = compilationUnit.outputPath
      emittedJs match
        case S((stamp, diagnostics)) if cctx.sourceTimestamp(path).contains(stamp) =>
          diagnostics.foreach(report)
        case _ =>
          val diagnostics = collection.mutable.ListBuffer.empty[Diagnostic]
          val js = build: diagnostic =>
            diagnostics += diagnostic
            report(diagnostic)
          cctx.fs.write(path, js)
          emittedJs = cctx.sourceTimestamp(path).map(_ -> diagnostics.toList)

    // Wasm importers need the backend interface, including symbols allocated during code generation.
    // Retain the module and its interface on the artifact so repeated requests share those identities
    // and avoid rebuilding shared dependencies. JS import names already live in the cached frontend
    // artifact, so importers do not need the generated JS.
    // Request dependencies before entering this artifact's lock.
    // The memoized module, with the warnings that building it reported.
    private var cachedWasm: Opt[(codegen.wasm.text.CompiledWasmFile, Ls[Diagnostic])] = N
    def materialize(outputs: Ls[(io.Path, Str)])(using cctx: CompilerCtx): Unit = synchronized:
      outputs.foreach: (path, content) =>
        if !cctx.fs.exists(path) || cctx.fs.read(path) =/= content then cctx.fs.write(path, content)

    /** The Wasm module of this artifact, which `build` compiles on the first request for it.
      * `build` reports to the `Raise` it is given, and `report` receives these diagnostics on every
      * request: a request that reuses the memoized module receives the warnings of the build again.
      * The result is `None` if `build` reported an error, since the module it returns is then
      * incomplete. Such a module is not memoized, so the next request builds it and reports its
      * errors again.
      *
      * The artifact of the runtime unit holds the Wasm system module, which provides
      * the singleton for the prelude's `()` object (see `WasmCompiler.runtime`). The runtime unit compiles to
      * JavaScript, and no Wasm file can import it, so it has no Wasm module of its own. */
    def compiledWasm
          (report: Raise)
          (build: Raise => codegen.wasm.text.CompiledWasmFile)
          : Opt[codegen.wasm.text.CompiledWasmFile] =
      synchronized:
        cachedWasm match
        case S((compiled, warnings)) =>
          warnings.foreach(report)
          S(compiled)
        case N =>
          val diagnostics = collection.mutable.ListBuffer.empty[Diagnostic]
          val reporter = new Diagnostic.Reporter(diagnostic =>
            diagnostics += diagnostic
            report(diagnostic))
          val compiled = build(reporter)
          Option.unless(reporter.hasErrors):
            cachedWasm = S((compiled, diagnostics.toList))
            compiled

  /** One step of an artifact build that matters to the diagnostics of the requests using the artifact. */
  enum BuildEvent:
    /** The build of `file` reported `diagnostic`. Locations on notes can refer to other sources. */
    case Reported(file: io.Path, diagnostic: Diagnostic)
    /** The build requested `artifact`, whose own log holds what that request reported at this point. */
    case Requested(artifact: Artifact)

  /** @param loc The location of the import statement in the importing unit. */
  final case class SourceImport(sym: ImportSymbol, path: io.Path, artifact: Artifact, loc: Opt[Loc])

  /** A source version, file target, module lookup or import cycle observed while building
    * an artifact or one of its transitive dependencies. */
  enum SourceDependency:
    /** An import that closes a cycle of source imports, in the request that `requestId` identifies
      * (see `Request.id`). No artifact exists yet for the imported file, so the
      * importing unit reports an error and binds the import to a placeholder.
      *
      * Which import of a cycle closes it depends on the file that the request starts from, and the
      * importing unit records no dependency on the files of the cycle that are still being built.
      * No timestamp can therefore tell when the placeholder is out of date. An artifact with this
      * dependency is current only for the request that built it, in which repeated imports of one
      * file must share one artifact and its symbols. A later request builds the artifact again:
      * it reports the cycle again, or links the import if an edit has removed the cycle. */
    case CircularImport(requestId: Object)
    case Present(path: io.Path, lastChangedTimestamp: Long)
    case FileTarget(path: io.Path, target: Opt[io.Path])
    case Resolution(path: Str, from: io.Path, result: Opt[ModuleResolver.ResolvedModule])

  class PreludeArtifact(
    val tree: syntax.Tree.Block,
    val term: semantics.Term.Blk,
    val ctx: Elaborator.Ctx,
    val state: Elaborator.State,
    val config: Config,
    /** What elaborating the prelude reported, in order. */
    val diagnostics: Ls[Diagnostic],
    val lastChangedTimestamp: Long,
  )

  /** The dependencies between artifact builds that are active right now.
    *
    * Registering an edge and checking whether it closes a cycle are one short synchronized
    * operation. The expensive artifact request runs outside this monitor, while its edge remains
    * visible to other requesters. Edge counts make overlapping equal requests safe, and the
    * scoped API guarantees cleanup when a request fails. */
  private[hkmc2] final class ActiveDependencyGraph:
    private val edges = MutMap.empty[io.Path, MutMap[io.Path, Int]]

    private def pathBetween(from: io.Path, to: io.Path): Opt[Ls[io.Path]] =
      def loop(current: io.Path, visited: Set[io.Path]): Opt[Ls[io.Path]] =
        if current === to then S(current :: Nil)
        else if visited.contains(current) then N
        else
          edges.get(current).iterator
            .flatMap(_.keys)
            .toArray
            .sortBy(_.toString)
            .iterator
            .map(next => loop(next, visited + current).map(current :: _))
            .collectFirst:
              case S(path) => path
      loop(from, Set.empty)

    private def register(from: io.Path, to: io.Path): Either[Ls[io.Path], Unit] = synchronized:
      pathBetween(to, from) match
      case S(path) => Left(from :: path)
      case N =>
        val outgoing = edges.getOrElseUpdate(from, MutMap.empty)
        outgoing(to) = outgoing.getOrElse(to, 0) + 1
        Right(())

    private def unregister(from: io.Path, to: io.Path): Unit = synchronized:
      edges.get(from) match
      case S(outgoing) =>
        outgoing.get(to) match
        case S(1) =>
          outgoing.remove(to)
          if outgoing.isEmpty then edges.remove(from)
        case S(count) => outgoing(to) = count - 1
        case N => assert(false, s"Inactive compiler dependency $from -> $to was released")
      case N => assert(false, s"Inactive compiler dependency $from -> $to was released")

    def withDependency[A]
          (from: io.Path, to: io.Path)
          (onCycle: Ls[io.Path] => A)
          (request: => A)
          : A =
      register(from, to) match
      case Left(cycle) => onCycle(cycle)
      case Right(()) =>
        try request
        finally unregister(from, to)

  /** Whether this caller built the value or obtained one another caller already published.
    * Only the creator received diagnostics directly from the build. */
  enum Lookup[+A]:
    val value: A
    case Created(value: A)
    case Reused(value: A)

  /** A cache whose expensive computations are serialized per path rather than globally.
    *
    * The supplied maps provide the platform's concurrency semantics: JVM uses `TrieMap`, while
    * JavaScript uses ordinary mutable maps on its single execution thread. Keeping a stable lock
    * per path makes every successful requester for a profile observe the same published
    * artifact and symbol identities without a cache-wide monitor. */
  private[hkmc2] final class ArtifactCache[A <: AnyRef](
      entries: MutMap[io.Path, A],
      pathLocks: MutMap[io.Path, AnyRef],
  ):
    private def pathLock(path: io.Path): AnyRef =
      pathLocks.getOrElseUpdate(path, new Object)

    def getOrCreate(path: io.Path)(isCurrent: A => Bool, create: => A): Lookup[A] =
      selectOrCreate(path)(entry => Option.when(isCurrent(entry))(entry), create)((_, entry) => entry)

    /** Look up one value in a path's entry, publishing the updated entry atomically on a miss.
      * The lock also covers the first parse, which determines whether profiles can vary. */
    def selectOrCreate[B](path: io.Path)(select: A => Opt[B], create: => B)(store: (Opt[A], B) => A): Lookup[B] =
      pathLock(path).synchronized:
        val previous = entries.get(path)
        previous.flatMap(select) match
        case S(entry) => Lookup.Reused(entry)
        case N =>
          val entry = create
          entries(path) = store(previous, entry)
          Lookup.Created(entry)

  /** The standalone request supplies defaults. Fixed choices also select the artifact
    * used to diagnose a conflict, so an invalid request cannot create a variant with
    * the wrong backend or calling convention under the requester's profile. */
  private[hkmc2] final class Variants(
      val standalone: CompilationProfile,
      val fixedBackend: Bool,
      val fixedFunctions: Bool,
      val builds: Map[CompilationProfile, Artifact],
  ):
    def select(requested: Opt[CompilationProfile]): Opt[Artifact] =
      val profile = requested.getOrElse(standalone)
      val constrained = if fixedBackend then profile.copy(backend = standalone.backend) else profile
      builds.get(if fixedFunctions then constrained.copy(funcToCls = standalone.funcToCls) else constrained)
  
end CompilerCache


trait CompilerCache:
  // TODO also use hash comparison to avoid needless re-parses?

  protected def elabCache: CompilerCache.ArtifactCache[Variants]
  protected def preludeCache: CompilerCache.ArtifactCache[PreludeArtifact]

  // This mutable graph belongs to one cache, just like the path locks it protects requesters
  // from deadlocking on. It must not be moved to symbols or other globally shared compiler state.
  private val activeDependencies = new ActiveDependencyGraph

  private[hkmc2] def withActiveDependency[A]
        (from: io.Path, to: io.Path)
        (onCycle: Ls[io.Path] => A)
        (request: => A)
        : A =
    activeDependencies.withDependency(from, to)(onCycle)(request)
  
  /** Return the current artifact at `path` for the requested profile, or atomically rebuild it.
    *
    * The artifact records all of its transitive source dependencies, so `isCurrent` can decide
    * whether this particular artifact must be rebuilt without scanning or clearing unrelated
    * cache entries. `create` runs under a lock dedicated to `path`: concurrent requesters reuse
    * one symbol identity for the same file and profile, while unrelated files remain free to elaborate in
    * parallel. Imports recursively acquire their own path locks rather than holding a cache-wide
    * monitor through the entire rebuilding chain. */
  def upsert(path: io.Path, profile: Opt[CompilationProfile])
        (isCurrent: (io.Path, Artifact) => Bool, create: => Artifact): Lookup[Artifact] =
    elabCache.selectOrCreate(path)(_.select(profile).filter(isCurrent(path, _)), create): (previous, artifact) =>
      val fixedBackend = artifact.config.targetDirective.isDefined
      val fixedFunctions = artifact.config.funcToClsDirective.isDefined
      val builds = previous match
        case S(prev) if prev.standalone == artifact.standalone
            && prev.fixedBackend == fixedBackend && prev.fixedFunctions == fixedFunctions => prev.builds
        case _ => Map.empty[CompilationProfile, Artifact]
      Variants(artifact.standalone, fixedBackend, fixedFunctions, builds.updated(artifact.profile, artifact))

  /** Diff-test and compile-test runners request the Prelude in parallel.
    *
    * Only the first requester for this path elaborates it; concurrent requesters block on that
    * path alone and reuse the same frozen artifact once it is available. */
  def upsertPrelude(path: io.Path)(isCurrent: PreludeArtifact => Bool, create: => PreludeArtifact): Lookup[PreludeArtifact] =
    preludeCache.getOrCreate(path)(isCurrent, create)
  
end CompilerCache
