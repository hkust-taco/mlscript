package hkmc2

class AnalysisTest extends AnalysisTestBase:
  protected def withSession(check: (CompilerCtx, io.Path) => Unit): Unit =
    val fs = new io.InMemoryFileSystem(CompilerTest.loadStandardLibrary())
    val root = io.Path("/")
    check(CompilerCtx.fresh(fs, CompilerTest.paths, Config.default(root)), root)
