package hkmc2

import java.util.concurrent.{ConcurrentLinkedQueue, CountDownLatch, Executors, ThreadFactory, TimeUnit, TimeoutException}
import java.util.concurrent.atomic.AtomicInteger
import collection.concurrent.TrieMap
import scala.concurrent.{Await, ExecutionContext, ExecutionContextExecutorService, Future}
import scala.concurrent.duration.*
import scala.jdk.CollectionConverters.*

import org.scalatest.funsuite.AnyFunSuite
import org.scalatest.BeforeAndAfterAll

import hkmc2.CompilerCache.{ActiveDependencyGraph, ArtifactCache, Lookup}


class CompilerCacheTest extends AnyFunSuite with BeforeAndAfterAll:
  // Global executor threads inherit the test class loader and keep its compiled-module caches
  // reachable after SBT finishes this run. Terminating this suite's workers releases that loader.
  private given executionContext: ExecutionContextExecutorService =
    ExecutionContext.fromExecutorService(Executors.newFixedThreadPool(2))

  override protected def afterAll(): Unit =
    try
      executionContext.shutdownNow()
      assert(executionContext.awaitTermination(completionTimeout.toMillis, TimeUnit.MILLISECONDS),
        "Compiler cache test workers should terminate when their suite finishes")
    finally super.afterAll()

  // Allow more time for both worker startup and completion on shared CI runners.
  private val (startupTimeout, completionTimeout) =
    if TimeOutTests.OnCI then (15.seconds, 15.seconds)
    else (5.seconds, 10.seconds)

  private final class Entry

  private def newCache(): ArtifactCache[Entry] =
    new ArtifactCache[Entry](TrieMap.empty, TrieMap.empty)

  test("a reader can finish loading a module while another session replaces it"):
    // An open stream reproduces the overlap deterministically. A worksheet only
    // sees a module after Node has finished reading it.
    import io.PlatformPath.given
    val dir = os.temp.dir(prefix = "compiler-output-")
    try
      val file = dir / "modules" / "Library.mjs"
      val old = "export const before = 1;"
      val next = "export const after = 2;"
      val fs = io.FileSystem.default
      fs.write(file, old)
      val reader = java.nio.file.Files.newInputStream(file.toNIO)
      try
        fs.write(file, next)
        assert(new String(reader.readAllBytes(), java.nio.charset.StandardCharsets.UTF_8) == old)
        assert(fs.read(file) == next)
        assert(os.list(file / os.up).toList == file :: Nil)
      finally reader.close()
    finally os.remove.all(dir)

  test("artifact cache evaluates independent paths concurrently"):
    val cache = newCache()
    val bothStarted = new CountDownLatch(2)
    val release = new CountDownLatch(1)

    def request(path: io.Path): Future[Lookup[Entry]] = Future:
      cache.getOrCreate(path)(_ => true,
        {
          bothStarted.countDown()
          release.await()
          new Entry
        })

    val requests = List(request(io.Path("/A.mls")), request(io.Path("/B.mls")))
    val overlapped =
      try bothStarted.await(startupTimeout.toMillis, TimeUnit.MILLISECONDS)
      finally release.countDown()
    Await.result(Future.sequence(requests), completionTimeout)

    assert(overlapped, "Building one path should not hold the cache monitor while it evaluates")

  test("artifact cache publishes one identity for concurrent requests to the same path"):
    val cache = newCache()
    val buildStarted = new CountDownLatch(1)
    val release = new CountDownLatch(1)
    val buildCount = new AtomicInteger
    val path = io.Path("/A.mls")

    def request(): Future[Lookup[Entry]] = Future:
      cache.getOrCreate(path)(_ => true,
        {
          buildCount.incrementAndGet()
          buildStarted.countDown()
          release.await()
          new Entry
        })

    val first = request()
    assert(buildStarted.await(startupTimeout.toMillis, TimeUnit.MILLISECONDS), "The first artifact build should start")
    val second = request()
    release.countDown()
    val firstResult = Await.result(first, completionTimeout)
    val secondResult = Await.result(second, completionTimeout)

    assert(buildCount.get() == 1, "Concurrent requesters should share one build for a path")
    // Only the creator receives diagnostics during the build. The waiter must replay them.
    (firstResult, secondResult) match
      case (Lookup.Created(created), Lookup.Reused(reused)) =>
        assert(created eq reused, "Concurrent requesters should observe one artifact identity")
      case _ => fail("Only the first requester should report a fresh build")

  test("active dependency graph detects cycles of more than two artifacts"):
    val graph = new ActiveDependencyGraph
    val fileA = io.Path("/A.mls")
    val fileB = io.Path("/B.mls")
    val fileC = io.Path("/C.mls")

    graph.withDependency(fileA, fileB)(cycle => fail(s"Unexpected cycle: $cycle")):
      graph.withDependency(fileB, fileC)(cycle => fail(s"Unexpected cycle: $cycle")):
        graph.withDependency(fileC, fileA)(cycle => assert(cycle == List(fileC, fileA, fileB, fileC))):
          fail("The dependency closing the cycle should not be requested")

  test("active dependency graph permits shared acyclic dependencies"):
    val graph = new ActiveDependencyGraph
    val fileA = io.Path("/A.mls")
    val fileB = io.Path("/B.mls")
    val fileC = io.Path("/C.mls")

    graph.withDependency(fileA, fileC)(cycle => fail(s"Unexpected cycle: $cycle")):
      graph.withDependency(fileB, fileC)(cycle => fail(s"Unexpected cycle: $cycle")):
        succeed

  test("active dependency graph releases dependencies after failures"):
    val graph = new ActiveDependencyGraph
    val fileA = io.Path("/A.mls")
    val fileB = io.Path("/B.mls")

    intercept[IllegalStateException]:
      graph.withDependency(fileA, fileB)(cycle => fail(s"Unexpected cycle: $cycle")):
        throw new IllegalStateException("failed request")
    graph.withDependency(fileB, fileA)(cycle => fail(s"Stale dependency caused a cycle: $cycle")):
      succeed

  test("concurrent circular imports do not deadlock artifact path locks"):
    import io.PlatformPath.given

    val tempDir = os.temp.dir(prefix = "compiler-cache-deadlock-")
    val fileA: io.Path = tempDir / "A.mls"
    val fileB: io.Path = tempDir / "B.mls"
    os.write(tempDir / "A.mls",
      """|import "./B.mls"
         |
         |module A with...
         |fun value() = B.value()
         |""".stripMargin)
    os.write(tempDir / "B.mls",
      """|import "./A.mls"
         |
         |module B with...
         |fun value() = A.value()
         |""".stripMargin)

    // ParserSetup reads a source only after getOrCreate has acquired that source's path lock.
    // Holding both reads at this barrier therefore ensures the two root builds own A and B's
    // locks respectively before either can process its import and request the opposite lock.
    val bothRootsLocked = new CountDownLatch(2)
    val synchronizedRoots = Set(fileA, fileB)
    val underlyingFs = io.FileSystem.default
    val synchronizedFs = new io.FileSystem:
      def read(path: io.Path): String =
        if synchronizedRoots.contains(path) then
          bothRootsLocked.countDown()
          assert(bothRootsLocked.await(startupTimeout.toMillis, TimeUnit.MILLISECONDS),
            "Both root compilations should reach source parsing while holding their path locks")
        underlyingFs.read(path)

      def write(path: io.Path, content: String): Unit = underlyingFs.write(path, content)
      def append(path: io.Path, content: String): Unit = underlyingFs.append(path, content)
      def exists(path: io.Path): Boolean = underlyingFs.exists(path)
      def getLastChangedTimestamp(path: io.Path): Long =
        underlyingFs.getLastChangedTimestamp(path)

    val workerThreads = new ConcurrentLinkedQueue[Thread]
    val threadFactory: ThreadFactory = runnable =>
      val thread = new Thread(runnable, "compiler-cache-deadlock-reproducer")
      thread.setDaemon(true)
      workerThreads.add(thread)
      thread
    val executor = Executors.newFixedThreadPool(2, threadFactory)
    val executionContext = ExecutionContext.fromExecutorService(executor)
    val diagnostics = new ConcurrentLinkedQueue[Diagnostic]

    try
      val paths = TestFolders.compilerPaths(os.pwd)
      given CompilerCtx = CompilerCtx.fresh(
        synchronizedFs,
        paths,
        Config.default(TestFolders.mainTestDir(os.pwd)),
      )

      def compile(file: io.Path): Future[Boolean] = Future({
        val compiler = MLsCompiler(mkRaise = _ => diagnostic =>
          diagnostics.add(diagnostic)
          ())
        compiler.compileModule(file)
      })(using executionContext)

      try Await.result(Future.sequence(List(compile(fileA), compile(fileB))), completionTimeout)
      catch case timeout: TimeoutException =>
        val workerStacks = workerThreads.asScala.map: thread =>
          s"${thread.getName}: ${thread.getState}\n${thread.getStackTrace.mkString("\n")}"
        fail(s"Concurrent circular imports did not finish:\n${workerStacks.mkString("\n\n")}", timeout)
      assert(diagnostics.asScala.exists(_.theMsg.contains("Circular imports")),
        "A circular import diagnostic should be reported")
    finally
      executionContext.shutdownNow()
      os.remove.all(tempDir)


  test("removing and restoring a standard library source invalidates transitive importers"):
    // A worksheet cannot remove a source between requests to the same compiler cache.
    import io.PlatformPath.given
    val dir = os.temp.dir(prefix = "compiler-missing-import-")
    try
      val standardPaths = TestFolders.compilerPaths(os.pwd)
      val paths = new MLsCompiler.Paths:
        export standardPaths.{preludeFile, runtimeFile, runtimeSourceFile, termFile}
        def moduleResolver(using io.FileSystem): ModuleResolver = new ModuleResolver.StandardLibrary(dir)
      given CompilerCtx = CompilerCtx.fresh(io.FileSystem.default, paths, Config.default(dir))
      val diagnostics = collection.mutable.ArrayBuffer.empty[Diagnostic]
      val compiler = MLsCompiler(_ => diagnostic => diagnostics += diagnostic)
      val wasm = "#lang(0.3.x)\n#config(target: Wasm)\n"
      val leaf = wasm + "fun Leaf() = 42"
      os.write(dir/"Main.mls", wasm + "import \"./Middle.mls\"\nfun Main() = Middle()")
      os.write(dir/"Middle.mls", wasm + "import \"std/Leaf.mls\"\nfun Middle() = Leaf()")
      os.write(dir/"Leaf.mls", leaf)
      assert(compiler.compileModule(dir/"Main.mls") && diagnostics.isEmpty)

      os.remove(dir/"Leaf.mls")
      assert(!compiler.compileModule(dir/"Main.mls"))
      assert(diagnostics.exists(_.theMsg.contains("Cannot resolve the import path")))

      def middleArtifact(): CompilerCache.Artifact =
        given DebugPrinter = new DebugPrinter(None)
        given utils.TraceLogger = utils.TraceLogger.silent
        given Raise = _ => ()
        val cctx = summon[CompilerCtx]
        cctx.getElaboratedBlock(dir/"Middle.mls", cctx.getPrelude(cctx.paths.preludeFile).ctx)
      val importerOfMissingSource = middleArtifact()
      diagnostics.clear()
      // A directory with the missing source's name cannot satisfy the import. Only a
      // regular file should invalidate the cached missing dependency and trigger a read.
      os.makeDir(dir/"Leaf.mls")
      assert(!compiler.compileModule(dir/"Main.mls"))
      assert(middleArtifact() eq importerOfMissingSource, "A directory must not invalidate the importer of a missing source")
      assert(diagnostics.exists(_.theMsg.contains("Cannot resolve the import path")),
        "A request that reuses the importer must report the missing import again")
      diagnostics.clear()
      os.remove(dir/"Leaf.mls")
      os.write(dir/"Leaf.mls", leaf)
      assert(compiler.compileModule(dir/"Main.mls") && diagnostics.isEmpty)

      // Replacing a cached source with an older directory must invalidate it even
      // when no compilation observes the intermediate deletion.
      os.remove(dir/"Leaf.mls")
      os.makeDir(dir/"Leaf.mls")
      os.mtime.set(dir/"Leaf.mls", 0L)
      assert(!compiler.compileModule(dir/"Main.mls"))
      assert(diagnostics.exists(_.theMsg.contains("Cannot resolve the import path")))
    finally os.remove.all(dir)

  // The four tests below check which diagnostics a request receives for artifacts that an earlier
  // request built. A worksheet imports a module in a compiler session that other tests share and run
  // in parallel with, so a diff test cannot fix which request builds an artifact and which reuses it.
  
  /** Runs `run` in a directory holding a diamond of sources, each with one error of its own:
    * `Main` imports `Left` and `Right`, which both import `Leaf`. */
  private def withErroneousDiamond(run: os.Path => Unit): Unit =
    val dir = os.temp.dir(prefix = "compiler-recorded-diagnostics-")
    try
      os.write(dir/"Leaf.mls", "#lang(0.3.x)\nval Leaf = missingInLeaf\n")
      os.write(dir/"Left.mls", "#lang(0.3.x)\nimport \"./Leaf.mls\"\nval Left = missingInLeft\n")
      os.write(dir/"Right.mls", "#lang(0.3.x)\nimport \"./Leaf.mls\"\nval Right = missingInRight\n")
      os.write(dir/"Main.mls",
        "#lang(0.3.x)\nimport \"./Left.mls\"\nimport \"./Right.mls\"\nval Main = missingInMain\n")
      run(dir)
    finally os.remove.all(dir)
  
  /** A compilation session for the sources in `dir`, and a function that compiles the source of
    * the given name in it and returns the main messages of the request's diagnostics, in order. */
  private def diagnosingCompiler(dir: os.Path, fs: io.FileSystem): (CompilerCtx, String => List[String]) =
    import io.PlatformPath.given
    val cctx = CompilerCtx.fresh(fs, TestFolders.compilerPaths(os.pwd), Config.default(dir))
    val messages = collection.mutable.ListBuffer.empty[String]
    val compiler = MLsCompiler(_ => diagnostic => messages += diagnostic.theMsg)(using cctx)
    def compile(name: String): List[String] =
      messages.clear()
      compiler.compileModule(dir/s"$name.mls")
      messages.toList
    (cctx, compile)
  
  private def missingNames(messages: List[String]): List[String] =
    messages.filter(_.startsWith("Name not found: ")).map(_.stripPrefix("Name not found: "))
  
  test("a request reports the diagnostics of the artifacts it reuses, once each and in build order"):
    withErroneousDiamond: dir =>
      val (_, compile) = diagnosingCompiler(dir, io.FileSystem.default)
      val built = compile("Main")
      // `Right` requests `Leaf` after `Left` did, so the request receives the error of `Leaf` once.
      assert(missingNames(built) == List("missingInLeaf", "missingInLeft", "missingInRight", "missingInMain"))
      assert(compile("Main") == built, "A request that reuses every artifact must report what the first one did")
      assert(missingNames(compile("Leaf")) == List("missingInLeaf"))
      assert(missingNames(compile("Right")) == List("missingInLeaf", "missingInRight"))
      
      // What a request reports must not depend on which artifacts earlier requests built.
      val (_, compileElsewhere) = diagnosingCompiler(dir, io.FileSystem.default)
      val right = compileElsewhere("Right")
      assert(compileElsewhere("Main") == built)
      assert(compileElsewhere("Right") == right)
  
  test("rebuilding one artifact reports its new diagnostics next to those of the artifacts reused"):
    withErroneousDiamond: dir =>
      val (_, compile) = diagnosingCompiler(dir, io.FileSystem.default)
      compile("Main")
      os.write.over(dir/"Left.mls", "#lang(0.3.x)\nimport \"./Leaf.mls\"\nval Left = missingAfterEdit\n")
      os.mtime.set(dir/"Left.mls", os.mtime(dir/"Main.mls") + 2000)
      // The request rebuilds `Left` and `Main`, and reuses `Leaf` and `Right`.
      assert(missingNames(compile("Main")) == List("missingInLeaf", "missingAfterEdit", "missingInRight", "missingInMain"))
  
  test("a request that fails after building artifacts leaves their diagnostics to the next request"):
    withErroneousDiamond: dir =>
      import io.PlatformPath.given
      val hostFailure = new java.io.IOException("The host cannot write this file")
      var failNextWrite = true
      val storage = io.FileSystem.default
      val fs = new io.FileSystem:
        export storage.{read, append, exists, getLastChangedTimestamp}
        def write(path: io.Path, content: String): Unit =
          if failNextWrite then
            failNextWrite = false
            throw hostFailure
          storage.write(path, content)
      val (_, compile) = diagnosingCompiler(dir, fs)
      assert(intercept[java.io.IOException](compile("Main")) eq hostFailure)
      assert(missingNames(compile("Main")) == List("missingInLeaf", "missingInLeft", "missingInRight", "missingInMain"),
        "The artifacts that the failed request built must report their errors to the request that reuses them")
  
  test("every request reports the diagnostics of the prelude"):
    import io.PlatformPath.given
    val dir = os.temp.dir(prefix = "compiler-prelude-diagnostics-")
    try
      val standardPaths = TestFolders.compilerPaths(os.pwd)
      os.write(dir/"Prelude.mls", os.read(os.Path(standardPaths.preludeFile.toString)) + "\nval broken = missingInPrelude\n")
      val paths = new MLsCompiler.Paths:
        export standardPaths.{runtimeFile, runtimeSourceFile, termFile, moduleResolver}
        val preludeFile: io.Path = dir/"Prelude.mls"
      val cctx = CompilerCtx.fresh(io.FileSystem.default, paths, Config.default(dir))
      given DebugPrinter = new DebugPrinter(None)
      given utils.TraceLogger = utils.TraceLogger.silent
      def preludeErrors(): List[String] =
        val messages = collection.mutable.ListBuffer.empty[String]
        given Raise = diagnostic => messages += diagnostic.theMsg
        cctx.getPrelude(paths.preludeFile)
        missingNames(messages.toList)
      assert(preludeErrors() == List("missingInPrelude"))
      assert(preludeErrors() == List("missingInPrelude"), "A request that reuses the prelude must report its errors again")
    finally os.remove.all(dir)

  // A worksheet cannot install or remove dependencies between requests to one compiler cache.
  private def withLocalImports(run: (os.Path, () => List[String]) => Unit): Unit =
    import io.PlatformPath.given
    val dir = os.temp.dir(prefix = "compiler-local-imports-")
    try
      val standardPaths = TestFolders.compilerPaths(os.pwd)
      val paths = new MLsCompiler.Paths:
        export standardPaths.{preludeFile, runtimeFile, runtimeSourceFile, termFile}
        def moduleResolver(using io.FileSystem): ModuleResolver =
          LocalModuleResolver(dir/"lib", Some(dir/"node_modules"))
      given CompilerCtx = CompilerCtx.fresh(io.FileSystem.default, paths, Config.default(dir))
      val errors = collection.mutable.ListBuffer.empty[String]
      val compiler = MLsCompiler(_ => diagnostic => errors += diagnostic.theMsg)
      def compile(): List[String] =
        errors.clear()
        assert(compiler.compileModule(dir/"Main.mls"))
        errors.toList
      run(dir, () => compile())
    finally os.remove.all(dir)

  test("local imports notice a newly installed vendor file through a cached importer"):
    withLocalImports: (dir, compile) =>
      os.write(dir/"Main.mls", "#lang(0.3.x)\nimport \"./Middle.mls\"\nfun Main() = Middle()")
      os.write(dir/"Middle.mls", "#lang(0.3.x)\nimport \"std/Leaf.mls\"\nfun Middle() = Leaf()")
      assert(compile().exists(_.contains("Cannot resolve the import path")))
      os.makeDir(dir/"lib")
      os.write(dir/"lib"/"Leaf.mls", "#lang(0.3.x)\nfun Leaf() = 42")
      assert(compile().isEmpty)
      assert(os.read(dir/"Main.mjs").contains("./Middle.mjs"))
      os.remove(dir/"lib"/"Leaf.mls")
      assert(compile().exists(_.contains("Cannot resolve the import path")))

  test("local imports notice installation and removal of a scoped package"):
    withLocalImports: (dir, compile) =>
      val pkg = dir/"node_modules"/"@example"/"pkg"
      os.write(dir/"Main.mls", "#lang(0.3.x)\nimport \"@example/pkg/sub\"\nfun Main() = sub")
      assert(compile().exists(_.contains("Cannot resolve the import path")))
      os.makeDir.all(pkg)
      assert(compile().isEmpty)
      assert(os.read(dir/"Main.mjs").contains("from \"@example/pkg/sub\""))
      os.remove(pkg)
      assert(compile().exists(_.contains("Cannot resolve the import path")))

  test("JavaScript imports notice asset removal and replacement"):
    withLocalImports: (dir, compile) =>
      os.write(dir/"Main.mls", "#lang(0.3.x)\nimport \"./Helper.js\"\nfun Main() = Helper")
      os.write(dir/"Helper.js", "export default 42;")
      assert(compile().isEmpty)
      os.remove(dir/"Helper.js")
      assert(compile().exists(_.contains("Cannot resolve the import path")))
      os.write(dir/"Helper.js", "export default 43;")
      assert(compile().isEmpty)
      assert(os.read(dir/"Main.mjs").contains("from \"./Helper.js\""))

  test("JavaScript imports notice the source of a generated module appearing and disappearing"):
    withLocalImports: (dir, compile) =>
      os.write(dir/"Main.mls", "#lang(0.3.x)\nimport \"./Helper.mjs\"\nfun Main() = Helper")
      assert(compile().exists(_.contains("Cannot resolve the import path")))
      os.write(dir/"Helper.mls", "#lang(0.3.x)\nfun Helper() = 42")
      assert(compile().isEmpty)
      assert(os.read(dir/"Main.mjs").contains("from \"./Helper.mjs\""))
      os.remove(dir/"Helper.mls")
      os.makeDir(dir/"Helper.mls")
      assert(compile().exists(_.contains("Cannot resolve the import path")))

  test("WASM roots share cached dependencies and restore deleted outputs"):
    import io.PlatformPath.given
    val tempDir = os.temp.dir(prefix = "wasm-cache-")
    val fixtures = TestFolders.compileTestDir(os.pwd)/"wasm"/"modules"/"diamond"
    val executor = Executors.newFixedThreadPool(2)
    val executionContext = ExecutionContext.fromExecutorService(executor)
    try
      os.list(fixtures).filter(_.ext == "mls").foreach: source =>
        os.copy(source, tempDir/source.last)
      val left: io.Path = tempDir/"Left.mls"
      val right: io.Path = tempDir/"Right.mls"
      val counterWat: io.Path = tempDir/"Counter.wat"
      val reads = TrieMap.empty[io.Path, AtomicInteger]
      val writes = TrieMap.empty[io.Path, AtomicInteger]
      val bothRootsLocked = new CountDownLatch(2)
      val fs = new io.FileSystem:
        def read(path: io.Path): String =
          reads.getOrElseUpdate(path, new AtomicInteger).incrementAndGet()
          if path == left || path == right then
            bothRootsLocked.countDown()
            assert(bothRootsLocked.await(startupTimeout.toMillis, TimeUnit.MILLISECONDS))
          io.FileSystem.default.read(path)
        def write(path: io.Path, content: String): Unit =
          writes.getOrElseUpdate(path, new AtomicInteger).incrementAndGet()
          io.FileSystem.default.write(path, content)
        def append(path: io.Path, content: String): Unit = io.FileSystem.default.append(path, content)
        def exists(path: io.Path): Boolean = io.FileSystem.default.exists(path)
        def getLastChangedTimestamp(path: io.Path): Long = io.FileSystem.default.getLastChangedTimestamp(path)
      given CompilerCtx = CompilerCtx.fresh(fs, TestFolders.compilerPaths(os.pwd), Config.default(TestFolders.mainTestDir(os.pwd)))
      val compiler = MLsCompiler(_ => diagnostic => fail(diagnostic.toString))
      val requests = List(left, right).map: root =>
        Future(compiler.compileModule(root))(using executionContext)
      Await.result(Future.sequence(requests), 30.seconds)
      assert(writes(counterWat).get() == 1, "Concurrent roots should materialize their shared dependency once")
      val oldCounter = os.read(tempDir/"Counter.wat")
      val oldLeft = os.read(tempDir/"Left.mjs")
      os.remove(tempDir/"Counter.wat")
      os.remove(tempDir/"Left.mjs")
      compiler.compileModule(left)
      assert(reads.filter(_._1.ext == "mls").values.forall(_.get() == 1),
        "Regenerating backend outputs must reuse frontend artifacts")
      assert(os.read(tempDir/"Counter.wat") == oldCounter)
      assert(os.read(tempDir/"Left.mjs") == oldLeft)
    finally
      executionContext.shutdownNow()
      os.remove.all(tempDir)

  test("concurrent requests publish one identity per backend for an unpinned file"):
    // A worksheet cannot race requests for different backends or observe cached symbol identity.
    import io.PlatformPath.given
    val dir = os.temp.dir(prefix = "compiler-profiles-")
    try
      val file: io.Path = dir/"PortableCounter.mls"
      os.copy(TestFolders.compileTestDir(os.pwd)/"slop"/"PortableCounter.mls", dir/"PortableCounter.mls")
      val cctx = TestFolders.compilerCtx(os.pwd)
      given DebugPrinter = new DebugPrinter(None)
      given utils.TraceLogger = utils.TraceLogger.silent
      given Raise = diagnostic => fail(diagnostic.toString)
      val prelude = cctx.getPrelude(cctx.paths.preludeFile).ctx
      val start = new CountDownLatch(2)
      def request(backend: Backend): CompilerCache.Artifact =
        cctx.requestArtifact(file, prelude, Some(cctx.rootConfig.profile.copy(backend = backend)), cctx.outermostRequest(_ => summon[Raise]))
      val jobs = List(Backend.Wasm, Backend.JS, Backend.JS, Backend.Wasm).map: backend =>
        Future:
          start.countDown()
          assert(start.await(startupTimeout.toMillis, TimeUnit.MILLISECONDS))
          request(backend)
      val artifacts = Await.result(Future.sequence(jobs), completionTimeout)
      val js = cctx.getElaboratedBlock(file, prelude)
      val wasm = request(Backend.Wasm)
      assert(artifacts == List(wasm, js, js, wasm))
      assert(js.state ne wasm.state)
      assert(js.compilationUnit.outputPath == (file.up / "PortableCounter.mjs"))
      assert(wasm.compilationUnit.outputPath == (file.up / ".mls-build" / "abi1_wasm_fastopt" / "PortableCounter.mjs"))
    finally os.remove.all(dir)

  test("JavaScript and WASM compilation preserve the shared runtime IR"):
    // Cross-backend cache isolation is not observable through source-language diff tests.
    import io.PlatformPath.given
    val tempDir = os.temp.dir(prefix = "wasm-runtime-isolation-")
    try
      val jsFile: io.Path = tempDir/"JavaScriptUnit.mls"
      val wasmFile: io.Path = tempDir/"WasmUnit.mls"
      os.write(tempDir/"JavaScriptUnit.mls", "#lang(0.3.x)\nfun JavaScriptUnit() = ()")
      os.write(tempDir/"WasmUnit.mls", "#lang(0.3.x)\n#config(target: Wasm)\nfun WasmUnit() = ()")
      given CompilerCtx = TestFolders.compilerCtx(os.pwd)
      given DebugPrinter = new DebugPrinter(None)
      given utils.TraceLogger = utils.TraceLogger.silent
      given Raise = diagnostic => fail(diagnostic.toString)
      val cctx = summon[CompilerCtx]
      val prelude = cctx.getPrelude(cctx.paths.preludeFile).ctx
      val runtime = cctx.getElaboratedBlock(cctx.paths.runtimeSourceFile, prelude)
      val unit = runtime.state.runtimeModuleSymbol.asMod.get.defn.get.body.members("Unit").asObj.get
      val originalUnit = unit.irClsLikeDefn.get
      val originalHeader = unit.irClassHeader.get
      val compiler = MLsCompiler(_ => summon[Raise])
      assert(compiler.compileModule(jsFile))
      val jsArtifact = cctx.getElaboratedBlock(jsFile, prelude)
      val originalJs = os.read(tempDir/"JavaScriptUnit.mjs")

      val bothStarted = new CountDownLatch(2)
      val requests = List(jsFile, wasmFile).map: file =>
        Future:
          bothStarted.countDown()
          assert(bothStarted.await(startupTimeout.toMillis, TimeUnit.MILLISECONDS))
          assert(compiler.compileModule(file))
      Await.result(Future.sequence(requests), completionTimeout)

      assert(unit.irClsLikeDefn.exists(_ eq originalUnit),
        "Generating Wasm support must preserve the cached JavaScript runtime's Unit definition")
      assert(unit.irClassHeader.exists(_ eq originalHeader),
        "Generating Wasm support must preserve the cached JavaScript runtime's Unit class header")
      assert(cctx.getElaboratedBlock(cctx.paths.runtimeSourceFile, prelude) eq runtime)
      assert(cctx.getElaboratedBlock(jsFile, prelude) eq jsArtifact)
      assert(compiler.compileModule(jsFile))
      assert(os.read(tempDir/"JavaScriptUnit.mjs") == originalJs,
        "Reusing the JavaScript artifact after Wasm compilation must produce the same output")
    finally os.remove.all(tempDir)

  test("WASM units with errors are not emitted, and their importers say why on every request"):
    import io.PlatformPath.given
    val tempDir = os.temp.dir(prefix = "compiler-cached-errors-")
    try
      // These requests exercise cache/error state, not source-language diagnostic wording
      // (which is covered by the WasmFailedImports and ModuleErrors diff tests).
      os.write(tempDir/"Broken.mls", "#lang(0.3.x)\n#config(target: Wasm)\nfun Broken() = missing")
      os.write(tempDir/"Importer.mls", "#lang(0.3.x)\n#config(target: Wasm)\nimport \"./Broken.mls\"\nfun Importer() = Broken()")
      os.write(tempDir/"Dynamic.mls", "#lang(0.3.x)\n#config(target: Wasm)\nmodule M with\n  val value = 42\nfun Dynamic() = M")
      given CompilerCtx = TestFolders.compilerCtx(os.pwd)
      val diagnostics = collection.mutable.ArrayBuffer.empty[Diagnostic]
      val compiler = MLsCompiler(_ => diagnostic => { diagnostics += diagnostic; () })
      def reportsErrors(name: String): Boolean =
        diagnostics.clear()
        compiler.compileModule(tempDir/s"$name.mls")
        diagnostics.exists(_.isInstanceOf[ErrorReport])
      assert(reportsErrors("Broken"), "Building an artifact must report its errors")
      // Every request after the first reuses the frontend artifacts. `Importer` has no errors itself, but its import
      // cannot be compiled, and the backend failure of `Dynamic` is not memoized.
      for _ <- 0 until 2 do
        assert(reportsErrors("Importer"), "A module must report an import that cannot be compiled on every request")
        assert(reportsErrors("Dynamic"), "A backend failure must be reported on every request")
      assert(!compiler.compileModule(tempDir/"Broken.mls"), "Reusing an artifact with errors must not compile it")
      for name <- List("Broken", "Importer", "Dynamic") do
        assert(os.exists(tempDir/s"$name.mjs") && !os.exists(tempDir/s"$name.wat"),
          s"The failed WASM unit $name must have a diagnostic loader and no WAT")
    finally os.remove.all(tempDir)
