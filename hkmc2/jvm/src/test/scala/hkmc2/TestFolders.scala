package hkmc2

import hkmc2.utils.*, shorthands.*


/** Centralized definitions of which test directories belong to which SBT project.
  * Each project specifies the `mlscript/` subdirectories (for diff tests) and the
  * `mlscript-compile/` subdirectories (for compile tests) that it owns. */
object TestFolders:
  
  /** Directory configuration files named `.mls` are not standalone test sources. */
  def isTestSource(file: os.BasePath): Bool =
    file.ext === "mls" && file.baseName.nonEmpty
  
  /** Helper to check whether `file` is inside (i.e. a descendant of) `dir`. */
  def isInDir(file: os.Path, dir: os.Path): Bool =
    file.startsWith(dir)
  
  /** The base test directory: `hkmc2/shared/src/test`. */
  def mainTestDir(wd: os.Path): os.Path =
    wd/"hkmc2"/"shared"/"src"/"test"
  
  /** The diff test directory: `hkmc2/shared/src/test/mlscript`. */
  def diffTestDir(wd: os.Path): os.Path =
    mainTestDir(wd)/"mlscript"
  
  /** The compile test directory: `hkmc2/shared/src/test/mlscript-compile`. */
  def compileTestDir(wd: os.Path): os.Path =
    mainTestDir(wd)/"mlscript-compile"
  
  /** The packages test directory: `hkmc2/shared/src/test/mlscript-packages`. */
  def packagesTestDir(wd: os.Path): os.Path =
    mainTestDir(wd)/"mlscript-packages"
  
  /** The compiler paths of the test layout, which every test runner shares.
    * They are part of a `CompilerCtx`, so all the runners of one project must agree on them. */
  def compilerPaths(wd: os.Path): MLsCompiler.Paths =
    import io.PlatformPath.given
    new MLsCompiler.Paths:
      val preludeFile: io.Path = mainTestDir(wd)/"mlscript"/"decls"/"Prelude.mls"
      val runtimeFile: io.Path = compileTestDir(wd)/"Runtime.mjs"
      val runtimeSourceFile: io.Path = compileTestDir(wd)/"Runtime.mls"
      val termFile: io.Path = compileTestDir(wd)/"Term.mjs"
      def moduleResolver(using io.FileSystem): ModuleResolver =
        LocalModuleResolver(compileTestDir(wd), S(wd/"node_modules"))

  /** A fresh context for compile tests. Its root configuration is fixed because cached
    * compilation units are shared between tests and must not depend on test order. */
  def compilerCtx(wd: os.Path): CompilerCtx =
    import io.PlatformPath.given
    CompilerCtx.fresh(io.FileSystem.default, compilerPaths(wd), Config.default(mainTestDir(wd)))

  /** Select a separate compilation session for browser fixtures. Their imports share
    * the web declarations and cannot reuse artifacts compiled against the base Prelude. */
  class TestContexts(wd: os.Path, base: CompilerCtx):
    private val browserDemo = compileTestDir(wd)/"apps"/"parsing-web-demo"
    private val hostInterfaces = diffTestDir(wd)/"newres"/"HostInterfaces.mls"
    private lazy val web = CompilerCtx.fresh(base.fs, base.paths, base.rootConfig.copy(webPrelude = true))

    def forFile(file: os.Path): CompilerCtx =
      if file.startsWith(browserDemo) || file === hostInterfaces then web else base
  
  // ——— Diff test subdirectories excluded from the main DiffTestRunner ———
  
  /** Diff test subdirectories that belong to the hkmc2NofibTests project. */
  def nofibDiffDir(wd: os.Path): os.Path =
    diffTestDir(wd)/"nofib"
  
  /** Diff test subdirectories that belong to the hkmc2HandlerTests project. */
  def handlerDiffDir(wd: os.Path): os.Path =
    diffTestDir(wd)/"handlers-bench"
  
  /** Diff test subdirectories that belong to the hkmc2AppsTests project. */
  def appsDiffDir(wd: os.Path): os.Path =
    diffTestDir(wd)/"apps"
  
  /** Diff test subdirectories that belong to the hkmc2WasmTests project. */
  def wasmDiffDir(wd: os.Path): os.Path =
    diffTestDir(wd)/"wasm"
  
  /** Diff test subdirectories that belong to the hkmc2SlopTests project. */
  def slopDiffDir(wd: os.Path): os.Path =
    diffTestDir(wd)/"slop"

  /** Diff test directories that are always excluded (staging, mlscript-compile, mlscript-packages). */
  def alwaysExcludedDiffDirs(wd: os.Path): Ls[os.Path] =
    (diffTestDir(wd)/"ucs"/"staging") :: compileTestDir(wd) :: packagesTestDir(wd) :: Nil
  
  /** All diff test directories excluded from the main DiffTestRunner. */
  def mainExcludedDiffDirs(wd: os.Path): Ls[os.Path] =
    nofibDiffDir(wd) ::
    handlerDiffDir(wd) ::
    appsDiffDir(wd) ::
    wasmDiffDir(wd) ::
    slopDiffDir(wd) ::
    alwaysExcludedDiffDirs(wd)
  
  /** Check whether a file should be excluded from the given list of excluded
    * directories and/or individual files. */
  def isExcluded(file: os.Path, excludedDirs: Ls[os.Path]): Bool =
    excludedDirs.exists(dir => isInDir(file, dir))
  
  // ——— Compile test directories ———
  
  /** Compile test directories for the main hkmc2JVM project.
    * We walk from `mainTestDir` so test names include the `mlscript-compile/` prefix. */
  def mainCompileDirs(wd: os.Path): Ls[os.Path] =
    mainTestDir(wd) :: Nil
  
  /** Directories whose compile files are excluded from the main CompileTestRunner. */
  def mainExcludedCompileDirs(wd: os.Path): Ls[os.Path] =
    nofibCompileDirs(wd) ::: handlerCompileDirs(wd) ::: appsCompileDirs(wd) ::: wasmCompileDirs(wd)
  
  /** Compile test directories for the hkmc2NofibTests project.
    * We walk from `mainTestDir` so test names include the `mlscript-compile/` prefix. */
  def nofibCompileDirs(wd: os.Path): Ls[os.Path] =
    compileTestDir(wd)/"nofib" :: Nil

  /** Compile test directories for the hkmc2HandlerTests project.
    * We walk from `mainTestDir` so test names include the `mlscript-compile/` prefix. */
  def handlerCompileDirs(wd: os.Path): Ls[os.Path] =
    compileTestDir(wd)/"handlers-bench" :: Nil
  
  /** Compile test directories for the hkmc2AppsTests project.
    * We walk from `mlscript-compile/apps/` directly. */
  def appsCompileDirs(wd: os.Path): Ls[os.Path] =
    compileTestDir(wd)/"apps" :: Nil
  
  /** Compile test directories for the hkmc2WasmTests project.
    * We walk from `mainTestDir` so test names include the `mlscript-compile/` prefix.. */
  def wasmCompileDirs(wd: os.Path): Ls[os.Path] =
    compileTestDir(wd)/"wasm" :: Nil
  
end TestFolders
