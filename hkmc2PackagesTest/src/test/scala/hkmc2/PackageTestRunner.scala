package hkmc2

import org.scalatest.funspec

import hkmc2.utils.*, shorthands.*
import io.PlatformPath.given

import hkmc2.io.FileSystem

/** Build each test package in a separate session and verify its vendored outputs. */
class PackageTestRunner extends funspec.AnyFunSpec:
  import PackageTestRunner.*
  import PackageTestRunner.given
  
  for packageDir <- os.list(packagesDir).filter(dir => os.isDir(dir) && os.isFile(dir/"manifest.json")) do
    val allFiles = os.walk(packageDir)
      .filter(os.isFile)
      .filter(TestFolders.isTestSource)
      .filter(file => !file.startsWith(packageDir / "vendors"))
    val packageName = packageDir.baseName
    val manifest = PackageManifest.read(packageDir)
    val moduleResolver = PackageModuleResolver(packageDir, manifest, S(nodeModulesPath), stdlibDir)
    val vendoredSources = moduleResolver.vendoredSources
    val copiedVendorFiles = moduleResolver.copiedVendorFiles
    
    // The compiler context is created per package to avoid interference.
    given cctx: CompilerCtx = CompilerCtx.fresh(fs, pathsForPackage(moduleResolver), Config.default(mainTestDir))
    
    val wrap: (=> Unit) => Unit = body => PackageTestRunner.synchronized(body)
    def compile(file: os.Path): Unit =
      val report = ReportFormatter(System.out.println, mainTestDir, colorize = true, wrap = Some(wrap))
      val compiler = MLsCompiler(mkRaise = report.mkRaise)
      assert(compiler.compileModule(file), s"Not compiled: ${displayPath(file)}")
      if report.hasDiagnostics then
        val lines = report.badLines.distinct.sorted.mkString(", ")
        fail(s"Unexpected diagnostics compiling ${displayPath(file)} at lines $lines")
    
    // The resolver decides which sources compile into `vendors/` before compilation starts,
    // from its own reading of their imports. A source that compilation reaches from a vendored
    // module without the resolver having found it would compile to a module beside that source,
    // which the vendored module would then import from outside the package.
    def assertVendoredDependencies(file: os.Path): Unit =
      given Raise = _ => ()
      given DebugPrinter = new DebugPrinter(N)
      val tl = utils.TraceLogger.silent
      val prelude = cctx.getPrelude(cctx.paths.preludeFile)(using tl).ctx
      def assertInPackage(dependency: io.Path, target: io.Path): Unit =
        assert(os.Path(target.toString).startsWith(packageDir),
          s"${displayPath(file)} depends on ${dependency.toString}, which is not vendored")
      cctx.getElaboratedBlock(file, prelude)(using tl).dependencies.foreach:
        case CompilerCache.SourceDependency.Present(path, _) =>
          assertInPackage(path, moduleResolver.jsTarget(path))
        case CompilerCache.SourceDependency.FileTarget(path, S(target)) =>
          assertInPackage(path, target)
        case _ => ()
    
    describe(s"$packageName (${"file" countBy allFiles.size})"):
    
      if vendoredSources.nonEmpty || copiedVendorFiles.nonEmpty then
        it("vendors"):
          os.remove.all(packageDir / "vendors")
          copiedVendorFiles.foreach: file =>
            os.makeDir.all(file.target / os.up)
            os.copy.over(file.source, file.target)
            
          vendoredSources.foreach: file =>
            os.makeDir.all(file.target / os.up)
            PackageTestRunner.synchronized:
              println(s"Vendoring: [${fansi.Bold.On(packageName)}] ${fansi.Color.Green(displayPath(file.source))}")
            compile(file.source)
            assert(os.exists(file.target), s"Expected vendored artifact at ${file.target}")
            assertVendoredDependencies(file.source)
          
          copiedVendorFiles.foreach: file =>
            assert(os.exists(file.target), s"Expected copied vendor artifact at ${file.target}")
          
      allFiles.foreach: file =>
        val relativeName = file.relativeTo(packageDir).toString()
        
        it(relativeName):
          
          PackageTestRunner.synchronized:
            println(s"Compiling: [${fansi.Bold.On(packageName)}] ${fansi.Color.Green(relativeName)}")
          
          compile(file)
end PackageTestRunner

object PackageTestRunner:
  
  val mainTestDir = TestFolders.mainTestDir(os.pwd)
  val packagesDir = TestFolders.packagesTestDir(os.pwd)
  val stdlibDir = mainTestDir / "mlscript-compile"
  
  def displayPath(path: os.Path): Str =
    if path.startsWith(mainTestDir) then path.relativeTo(mainTestDir).toString
    else if path.startsWith(os.pwd) then path.relativeTo(os.pwd).toString
    else path.toString
  
  def pathsForPackage(resolver: PackageModuleResolver): MLsCompiler.Paths = new MLsCompiler.Paths:
    def moduleResolver(using io.FileSystem): ModuleResolver = resolver
    val preludeFile = mainTestDir / "mlscript" / "decls" / "Prelude.mls"
    val runtimeSourceFile = stdlibDir / PackageModuleResolver.RuntimeSourceFile
    // The resolver vendors both support sources into every package. Importers must load
    // them from the paths that it compiles them to, so those paths are asked of it.
    val runtimeFile = resolver.jsTarget(runtimeSourceFile)
    val termFile = resolver.jsTarget(stdlibDir / PackageModuleResolver.TermSourceFile)

  val nodeModulesPath = os.pwd / "node_modules"
  
  given fs: FileSystem = io.FileSystem.default
  
end PackageTestRunner
