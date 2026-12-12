package hkmc2

import io.PlatformPath.given

class AnalysisTest extends AnalysisTestBase:
  protected def withSession(check: (CompilerCtx, io.Path) => Unit): Unit =
    val dir = os.temp.dir(prefix = "mlscript-analysis-")
    try check(TestFolders.compilerCtx(os.pwd), dir)
    finally os.remove.all(dir)
