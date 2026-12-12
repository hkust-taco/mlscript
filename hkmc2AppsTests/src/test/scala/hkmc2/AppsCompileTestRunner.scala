package hkmc2

import hkmc2.utils.*, shorthands.*


class AppsCompileTestRunner extends CompileTestRunnerBase(
  compileDirs = TestFolders.appsCompileDirs(os.pwd),
):
  protected def cctx: CompilerCtx = AppsCompileTestRunner.cctx
  override protected def contextFor(file: os.Path): CompilerCtx = AppsCompileTestRunner.contexts.forFile(file)

end AppsCompileTestRunner


object AppsCompileTestRunner:
  
  given cctx: CompilerCtx = TestFolders.compilerCtx(os.pwd)
  private val contexts = new TestFolders.TestContexts(os.pwd, cctx)

end AppsCompileTestRunner
