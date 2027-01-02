package hkmc2

import org.scalatest.funsuite.AnyFunSuite
import io.{InMemoryFileSystem, Path, node}
import hkmc2.utils.*, shorthands.*
import scala.scalajs.js
import scala.scalajs.js.annotation._
import scala.scalajs.js.Dynamic.global

class CompilerTest extends AnyFunSuite:
  private class CountingFileSystem(initialFiles: Map[String, String])
      extends InMemoryFileSystem(initialFiles):
    private val readCounts = scala.collection.mutable.Map.empty[Path, Int]

    override def read(path: Path): String =
      readCounts.updateWith(path)(_.map(_ + 1).orElse(Some(1)))
      super.read(path)

    def readCount(path: Path): Int = readCounts.getOrElse(path, 0)

  import CompilerTest.*
  
  private def createCompiler(): (InMemoryFileSystem, Compiler) =
    val stdLib = loadStandardLibrary()
    val fs = new InMemoryFileSystem(stdLib)
    given CompilerCtx = CompilerCtx.fresh(fs, paths, Config.default(io.Path("/")))
    (fs, new Compiler)

  private def compilerWithResolver(fs: InMemoryFileSystem, resolver: ModuleResolver): Compiler =
    val sessionPaths = new MLsCompiler.Paths:
      export paths.{preludeFile, runtimeFile, runtimeSourceFile, termFile}
      def moduleResolver(using io.FileSystem): ModuleResolver = resolver
    given CompilerCtx = CompilerCtx.fresh(fs, sessionPaths, Config.default(Path("/")))
    new Compiler

  test("the Node source cache distinguishes files from directories and missing paths"):
    // JVM worksheets cannot exercise Node's native stat errors or distinguish them from
    // a successful stat of a directory at the same path.
    val root = Path(node.process.cwd())
    val fs = io.FileSystem.default
    val ctx = CompilerCtx.fresh(fs, paths, Config.default(root))
    assert(fs.exists(root))
    assert(ctx.sourceTimestamp(root).isEmpty)
    assert(ctx.sourceTimestamp(root / "build.sbt").isDefined)
    assert(ctx.sourceTimestamp(root / "build.sbt" / "Missing.mls").isEmpty)

  test("HTTP imports retain the full URL when the binding name needs escaping"):
    // Worksheet IR hides specifiers and showing generated JavaScript also executes it.
    // Inspect the compiled module without asking the host to load a remote dependency.
    val (fs, compiler) = createCompiler()
    val url = "http://example.invalid/assets/3d-kit.mjs?version=1.2#latest"
    val reservedUrl = "https://example.invalid/await"
    fs.write("/Main.mls", s"""#lang(0.3.x)
                             |import "$url"
                             |import "$reservedUrl"
                             |fun Main() = [_3d_kit_mjs, id"await"]
                             |""".stripMargin)
    val result = compiler.compile("/Main.mls")
    assert(result.compiled && result.diagnostics.isEmpty, js.JSON.stringify(result))
    val main = fs.read("/Main.mjs")
    assert(main.contains(s"from \"$url\""), main)
    assert(main.contains(s"from \"$reservedUrl\""), main)
    assert(!main.contains("import * as await from"), main)

  test("relocated standard library imports share the source cache and use deployed JavaScript paths"):
    // Worksheets cannot relocate modules or count reads of a source reached by two specifiers.
    // The output filenames contain literal URL delimiters and a percent sign. Both direct and
    // inlined imports must identify these files when the host resolves the emitted URL.
    val fs = new CountingFileSystem(loadStandardLibrary())
    val resolver = new ModuleResolver.StandardLibrary(Path("/lib")):
      override def targetPathForSource(source: Path): Opt[Path] = source.toString match
        case "/lib/Library.mls" => S(Path("/dist/vendor#1/lib%.mjs"))
        case "/lib/value.js" => S(Path("/dist/vendor#1/data?.js"))
        case "/src/Main.mls" => S(Path("/dist/main.mjs"))
        case _ => N
    val compiler = compilerWithResolver(fs, resolver)
    fs.write("/lib/value.js", "export default 42;")
    fs.write("/lib/Library.mls", """#lang(0.3.x)
                                   |import "std/value.js"
                                   |fun helper() = "This body is deliberately too large for automatic inlining."
                                   |module Library {
                                   |  fun read() = helper() + value
                                   |}
                                   |""".stripMargin)
    fs.write("/src/Main.mls", """#lang(0.3.x)
                                |import "std/Library.mls"
                                |import "../lib/Library.mls" as Other
                                |Library.read() + Other.read()
                                |""".stripMargin)

    for file <- "/src/Main.mls" :: "/lib/Library.mls" :: Nil do
      val result = compiler.compile(file)
      assert(result.compiled && result.diagnostics.isEmpty, js.JSON.stringify(result))
    assert(fs.readCount(Path("/lib/Library.mls")) == 1)
    val library = fs.read("/dist/vendor#1/lib%.mjs")
    val main = fs.read("/dist/main.mjs")
    assert(library.contains("from \"./data%3F.js\""), library)
    assert(main.contains("from \"./vendor%231/data%3F.js\""), main)
    assert(main.linesIterator.exists(line => line.contains("modulePrivate") && line.contains("./vendor%231/lib%25.mjs")), main)

  test("a Wasm session default preserves the shared JS host declarations"):
    // Worksheets set a target per block and cannot change the session defaults
    // that the compiler uses when it first elaborates the prelude.
    val fs = new CountingFileSystem(loadStandardLibrary())
    given CompilerCtx = CompilerCtx.fresh(fs, paths, Config.default(Path("/")).copy(target = CompilationTarget.Wasm))
    val compiler = new Compiler
    fs.write("/Native.mls", "#lang(0.3.x)\nfun Native() = 42")
    fs.write("/Host.mls", "#lang(0.3.x)\n#config(target: JS)\nfun Host() = 42")
    for path <- "/Native.mls" :: "/Host.mls" :: Nil do
      val result = compiler.compile(path)
      assert(result.compiled && result.diagnostics.isEmpty, js.JSON.stringify(result))
    assert(fs.exists(Path("/Native.wat")) && fs.exists(Path("/Host.mjs")))
    assert(fs.readCount(paths.preludeFile) == 1 && fs.readCount(paths.runtimeSourceFile) == 1)

  test("a JS request restores transitive and namespace outputs without replacing standalone Wasm files"):
    // Only a host session can set a Wasm default, overwrite output files and request
    // the same JS root twice with its original dependency cache.
    val fs = new CountingFileSystem(loadStandardLibrary())
    val defaults = Config.default(Path("/")).copy(target = CompilationTarget.Wasm)
    given CompilerCtx = CompilerCtx.fresh(fs, paths, defaults)
    val compiler = new Compiler
    def compile(path: String): Unit =
      val result = compiler.compile(path)
      assert(result.compiled && result.diagnostics.isEmpty, js.JSON.stringify(result))
    fs.write("/Library.mls", "#lang(0.3.x)\nfun Library() = 42")
    fs.write("/Bridge.mls", "#lang(0.3.x)\nimport \"./Library.mls\"\nfun Bridge() = Library()")
    fs.write("/Main.mls", "#lang(0.3.x)\n#config(target: JS)\nimport \"./Bridge.mls/*\" as B\nfun Main() = B")
    compile("/Library.mls")
    val original = fs.read("/Library.mjs")
    val wat = fs.read("/Library.wat")
    val library = "/.mls-build/abi1_js_fastopt/Library.mjs"
    val bridge = "/.mls-build/abi1_js_fastopt/Bridge.mjs"
    compile("/Main.mls")
    assert(fs.read("/Main.mjs").contains("./.mls-build/abi1_js_fastopt/Bridge.mjs"))
    assert(fs.read(bridge).contains("./Library.mjs"))
    val jsLibrary = fs.read(library)
    assert(jsLibrary.contains("export default Library"))
    fs.write(library, "stale")
    compile("/Main.mls")
    assert(fs.read(library) == jsLibrary)
    assert(fs.read("/Library.mjs") == original && fs.read("/Library.wat") == wat)
    assert(!fs.exists(Path("/Bridge.mjs")))
    assert(fs.readCount(Path("/Library.mls")) == 2)
    assert(fs.readCount(Path("/Bridge.mls")) == 1)

  test("dynamic source bindings follow profile changes and restore edited output across a cycle"):
    // A worksheet cannot remove outputs, edit a dependency's preset or count source reads.
    val fs = new CountingFileSystem(loadStandardLibrary())
    val compiler = compilerWithResolver(fs, new ModuleResolver.StandardLibrary(Path("/std")))
    val a = Path("/A.mls")
    val b = Path("/B.mls")
    val standalone = Path("/B.mjs")
    val variant = Path("/.mls-build/abi1_js_noopt/B.mjs")
    fs.write(a, "#lang(0.3.x)\n#config(noOpt: true)\nimport dyn \"./B.mls\"\nfun A() = B()")
    val source = "import \"./A.mls\"\nfun B() = A"
    fs.write(b, "#lang(0.3.x)\n" + source)
    fs.write(standalone, "existing")
    def compile(): Unit =
      val result = compiler.compile(a.toString)
      assert(result.compiled && result.diagnostics.isEmpty, js.JSON.stringify(result))
    compile()
    assert(fs.read("/A.mjs").contains("./.mls-build/abi1_js_noopt/B.mjs"))
    assert(fs.read(standalone) == "existing")
    val output = fs.read(variant)
    fs.write(variant, "stale")
    compile()
    assert(fs.read(variant) == output && fs.readCount(a) == 1 && fs.readCount(b) == 1)
    fs.write(b, "#lang(0.3.x)\n#config(noOpt: true)\n" + source)
    compile()
    assert(fs.read("/A.mjs").contains("from \"./B.mjs\""))
    assert(fs.read(standalone) != "existing")

  test("function conversion selects separate artifacts and checks edited constraints on static and dynamic imports"):
    // Only a host session can reuse the same cache across source edits and inspect the
    // deployment paths of the support modules, including imports reached via a cycle.
    val fs = new CountingFileSystem(loadStandardLibrary())
    val compiler = compilerWithResolver(fs, new ModuleResolver.StandardLibrary(Path("/std")))
    val lib = Path("/Library.mls")
    val body = "fun Library(f: Int -> Int) = f(1)"
    fs.write(lib, "#lang(0.3.x)\n" + body)
    val root = "#lang(0.3.x)\n#config(funcToCls: true)\n"
    fs.write("/Static.mls", root + "import \"./Library.mls\"\nfun Static() = 0")
    fs.write("/Dynamic.mls", root + "import dyn \"./Library.mls\"\nfun Dynamic() = 1")
    def compile(file: String): Unit =
      val result = compiler.compile(file)
      assert(result.compiled && result.diagnostics.isEmpty, js.JSON.stringify(result))
    compile("/Static.mls")
    compile(lib.toString)
    compile("/Dynamic.mls")
    assert(fs.readCount(lib) == 2)
    val profile = "/.mls-build/abi1_js_ftc_fastopt/"
    val variant = profile + "Library.mjs"
    assert(fs.read(variant).contains("f.call(null, 1)"))
    assert(fs.read("/Library.mjs").contains("f(1)"))
    assert(fs.exists(Path(profile + "std/Runtime.mjs")))
    assert(fs.exists(Path(profile + "std/Iter.mjs")))
    val previous = fs.read(variant)
    fs.write(lib, "#lang(0.3.x)\n#config(funcToCls: false)\n" + body)
    for file <- "/Static.mls" :: "/Dynamic.mls" :: Nil do
      val conflict = compiler.compile(file)
      assert(!conflict.compiled && js.JSON.stringify(conflict).contains("funcToCls: true"), js.JSON.stringify(conflict))
      assert(fs.read(variant) == previous)
    fs.write(lib, "#lang(0.3.x)\n" + body)
    compile("/Dynamic.mls")
    compile("/Static.mls")

  test("stack limits share library artifacts and edits to instrumentation constraints invalidate importers"):
    // Only a session can compare reads across entry points and change directives under a cached importer.
    val fs = new CountingFileSystem(loadStandardLibrary())
    val compiler = compilerWithResolver(fs, new ModuleResolver.StandardLibrary(Path("/std")))
    val lib = Path("/Lib.mls")
    val src = "fun Lib(f: () -> Int) = f() + 1"
    fs.write(lib, "#lang(0.3.x)\n" + src)
    for (name, limit) <- ("A", 64) :: ("B", 96) :: Nil do
      val file = s"/$name.mls"
      fs.write(file, s"""#lang(0.3.x)
                        |#config(effectHandlers: EffectHandlers(stackSafety: $limit))
                        |import "./Lib.mls"
                        |fun $name() = 1
                        |""".stripMargin)
      val result = compiler.compile(file)
      assert(result.compiled && result.diagnostics.isEmpty, js.JSON.stringify(result))
    assert(fs.readCount(lib) == 1)
    val variant = "/.mls-build/abi1_js_stacksafe_fastopt/Lib.mjs"
    assert(fs.read(variant).contains("checkDepth"))
    for (setting, feature) <- ("None", "effect handlers") :: ("EffectHandlers(stackSafety: None)", "stack safety") :: Nil do
      fs.write(lib, s"#lang(0.3.x)\n#config(effectHandlers: $setting)\n" + src)
      val standalone = compiler.compile(lib.toString)
      assert(standalone.diagnostics.isEmpty, js.JSON.stringify(standalone))
      val conflict = compiler.compile("/A.mls")
      assert(js.JSON.stringify(conflict).contains("this program requires " + feature), js.JSON.stringify(conflict))
    fs.write(lib, "#lang(0.3.x)\n#config(effectHandlers: EffectHandlers(debug: true))\n" + src)
    assert(compiler.compile("/A.mls").diagnostics.isEmpty)

  test("configured runtime and quotation modules keep one deployed path per JS profile"):
    // The browser host can place compiler support files outside the standard library tree.
    val fs = new InMemoryFileSystem(loadStandardLibrary())
    val custom = new Paths("/std/Prelude.mls", "/host/runtime.mjs", "/std/Runtime.mls", "/host/terms.mjs")
    val compiler = new BrowserCompiler(fs, custom)
    for (name, directive, prefix) <- ("Main", "", "") ::
        ("Other", "#config(noOpt: true)", ".mls-build/abi1_js_noopt/") :: Nil do
      val file = s"/$name.mls"
      fs.write(file, s"""#lang(0.3.x)
                        |$directive
                        |import "./std/Predef.mls"
                        |fun $name() = `1
                        |""".stripMargin)
      val result = compiler.compile(file)
      assert(result.compiled && result.diagnostics.isEmpty, js.JSON.stringify(result))
      val main = fs.read(s"/$name.mjs")
      val predef = fs.read(s"/${prefix}std/Predef.mjs")
      for path <- "host/runtime.mjs" :: "host/terms.mjs" :: Nil do
        assert(fs.exists(Path(s"/$prefix$path")))
        assert(main.contains(s"from \"./$prefix$path\""), main)
        assert(predef.contains(s"from \"./../$path\""), predef)

  test("a JS entry point cannot replace a dependency with the same deployed path"):
    // Only a custom resolver can assign two distinct source files one output URL.
    val fs = new CountingFileSystem(loadStandardLibrary())
    val out = Path("/dist/main.mjs")
    val resolver = new ModuleResolver.StandardLibrary(Path("/lib")):
      override def targetPathForSource(source: Path): Opt[Path] = source.toString match
        case "/lib/Library.mls" | "/Main.mls" => S(out)
        case _ => N
    val compiler = compilerWithResolver(fs, resolver)
    fs.write("/lib/Library.mls", "#lang(0.3.x)\nfun Library() = 42")
    fs.write("/Main.mls", "#lang(0.3.x)\nimport \"std/Library.mls\"\nfun Main() = Library()")
    fs.write(out, "previous output")
    val result = compiler.compile("/Main.mls")
    assert(!result.compiled && result.diagnostics.nonEmpty)
    assert(fs.read(out) == "previous output")

  test("a JavaScript import can precede compilation of its relocated MLscript source"):
    // A worksheet cannot assign the generated helper a different deployment path.
    val fs = new CountingFileSystem(loadStandardLibrary())
    val resolver = new ModuleResolver.StandardLibrary(Path("/std")):
      override def targetPathForSource(source: Path): Opt[Path] = source.toString match
        case "/src/Helper.mls" => S(Path("/dist/vendor/helper.mjs"))
        case "/src/Main.mls" => S(Path("/dist/main.mjs"))
        case _ => N
    val compiler = compilerWithResolver(fs, resolver)
    fs.write("/src/Helper.mls", "#lang(0.3.x)\nfun Helper() = 42")
    fs.write("/src/Main.mls", "#lang(0.3.x)\nimport \"./Helper.mjs\"\nfun Main() = Helper()")
    val main = compiler.compile("/src/Main.mls")
    assert(main.diagnostics.isEmpty, js.JSON.stringify(main))
    assert(fs.readCount(Path("/src/Helper.mls")) == 0)
    assert(compiler.compile("/src/Helper.mls").diagnostics.isEmpty)
    assert(fs.exists(Path("/dist/vendor/helper.mjs")))
    assert(fs.read("/dist/main.mjs").contains("from \"./vendor/helper.mjs\""))

    // A real asset at the requested path takes precedence over the generated fallback.
    fs.write("/src/Helper.mjs", "export default () => 0;")
    assert(compiler.compile("/src/Main.mls").diagnostics.isEmpty)
    assert(fs.read("/dist/main.mjs").contains("from \"./../src/Helper.mjs\""))

  test("relocated WASM modules load their dependencies from deployed paths"):
    // Worksheets cannot relocate modules.
    val fs = new InMemoryFileSystem(loadStandardLibrary())
    val resolver = new ModuleResolver.StandardLibrary(Path("/lib")):
      override def targetPathForSource(source: Path): Opt[Path] = source.toString match
        case "/lib/Library.mls" => S(Path("/dist/vendor/lib.mjs"))
        case "/src/Main.mls" => S(Path("/dist/main.mjs"))
        case _ => N
    val compiler = compilerWithResolver(fs, resolver)
    val wasm = "#lang(0.3.x)\n#config(target: Wasm)\n"
    fs.write("/lib/Library.mls", wasm + "fun Library() = 42")
    fs.write("/src/Main.mls", wasm + "import \"std/Library.mls\"\nfun Main() = Library()")

    val result = compiler.compile("/src/Main.mls")
    assert(result.compiled && result.diagnostics.isEmpty, js.JSON.stringify(result))
    val outputs = fs.allFiles.keySet.filter(path => path.startsWith("/dist/") || path.startsWith("/src/") || path.startsWith("/lib/"))
    assert(outputs == Set("/lib/Library.mls", "/src/Main.mls",
      "/dist/main.mjs", "/dist/main.wat", "/dist/vendor/lib.mjs", "/dist/vendor/lib.wat"))
    val main = fs.read("/dist/main.mjs")
    assert(main.contains("wat: \"./main.wat\"") && main.contains("dependencies: [\"./vendor/lib.mjs\"]"), main)
    assert(fs.read("/dist/vendor/lib.mjs").contains("wat: \"./lib.wat\""))

  test("relocated WASM modules cannot overwrite a dependency's WAT or loader"):
    // Only a custom resolver can assign sibling .js and .mjs loaders with a shared WAT.
    val fs = new InMemoryFileSystem(loadStandardLibrary())
    val resolver = new ModuleResolver.StandardLibrary(Path("/lib")):
      override def targetPathForSource(source: Path): Opt[Path] = source.toString match
        case "/lib/Library.mls" | "/Alias.mls" | "/Broken.mls" => S(Path("/dist/app.mjs"))
        case "/Main.mls" => S(Path("/dist/app.js"))
        case _ => N
    val compiler = compilerWithResolver(fs, resolver)
    val wasm = "#lang(0.3.x)\n#config(target: Wasm)\n"
    fs.write("/lib/Library.mls", wasm + "fun Library() = 42")
    assert(compiler.compile("/lib/Library.mls").compiled)
    val wat = fs.read("/dist/app.wat")
    val loader = fs.read("/dist/app.mjs")
    for name <- "Main" :: "Alias" :: "Broken" :: Nil do
      val file = s"/$name.mls"
      // A frontend error skips dependency compilation but can still write a diagnostic loader.
      val body = if name === "Broken" then "missing" else "Library()"
      fs.write(file, wasm + s"import \"std/Library.mls\"\nfun $name() = $body")
      val result = compiler.compile(file)
      assert(!result.compiled && result.diagnostics.nonEmpty, js.JSON.stringify(result))
      assert(fs.read("/dist/app.wat") == wat, s"$file overwrote its dependency's WAT")
      assert(fs.read("/dist/app.mjs") == loader, s"$file overwrote its dependency's loader")
      assert(!fs.exists(Path("/dist/app.js")), "A conflicting graph must not emit loaders")

  test("relocated WASM host library is imported and protected from replacement"):
    // A worksheet cannot change the host library's deployment path or inspect a failed build's files.
    val fs = new InMemoryFileSystem(loadStandardLibrary())
    val host = Path("/dist/.support/host.mjs")
    val resolver = new ModuleResolver.StandardLibrary(Path("/std")):
      override def targetPathForSource(source: Path): Opt[Path] = source.toString match
        case "/std/RuntimeWasm.mls" | "/src/Collision.mls" => S(host)
        case "/src/Main.mls" => S(Path("/dist/main.mjs"))
        case _ => N
    val compiler = compilerWithResolver(fs, resolver)
    val wasm = "#lang(0.3.x)\n#config(target: Wasm)\n"
    fs.write("/src/Main.mls", wasm + "fun Main() = 42")
    val library = compiler.compile("/std/RuntimeWasm.mls")
    assert(library.compiled && library.diagnostics.isEmpty, js.JSON.stringify(library))
    val original = fs.read(host)
    val main = compiler.compile("/src/Main.mls")
    assert(main.compiled && main.diagnostics.isEmpty, js.JSON.stringify(main))
    val loader = fs.read("/dist/main.mjs")
    assert(loader.contains("import RuntimeWasm from \"./.support/host.mjs\""), loader)
    for header <- wasm :: "#lang(0.3.x)\n" :: Nil do
      fs.write("/src/Collision.mls", header + "fun Collision() = 0")
      val collision = compiler.compile("/src/Collision.mls")
      assert(!collision.compiled && collision.diagnostics.nonEmpty, js.JSON.stringify(collision))
      assert(fs.read(host) == original, "Neither a module nor its failure loader may overwrite the host library")

  test("relocated WASM outputs cannot replace the shared runtime WAT"):
    // Two different JavaScript filenames can have the same sibling WAT in a custom deployment.
    val fs = new InMemoryFileSystem(loadStandardLibrary())
    val runtimeWat = Path("/std/RuntimeWasm.wat")
    val resolver = new ModuleResolver.StandardLibrary(Path("/std")):
      override def targetPathForSource(source: Path): Opt[Path] = source.toString match
        case "/Main.mls" => S(Path("/std/RuntimeWasm.js"))
        case "/Broken.mls" | "/Script.mls" => S(runtimeWat)
        case _ => N
    val compiler = compilerWithResolver(fs, resolver)
    val wasm = "#lang(0.3.x)\n#config(target: Wasm)\n"
    fs.write("/OK.mls", wasm + "fun OK() = 0")
    assert(compiler.compile("/OK.mls").compiled)
    val original = fs.read(runtimeWat)
    fs.write("/Main.mls", wasm + "fun Main() = 42")
    fs.write("/Broken.mls", wasm + "fun Broken() = missing")
    fs.write("/Script.mls", "#lang(0.3.x)\nfun Script() = 1")
    for file <- "/Main.mls" :: "/Broken.mls" :: "/Script.mls" :: Nil do
      val result = compiler.compile(file)
      assert(!result.compiled && result.diagnostics.nonEmpty, js.JSON.stringify(result))
      assert(fs.read(runtimeWat) == original, s"Compiling $file replaced the shared runtime")

  test("compiler parses each compilation unit only once"):
    val fs = new CountingFileSystem(loadStandardLibrary())
    given CompilerCtx = CompilerCtx.fresh(fs, paths, Config.default(io.Path("/")))
    val compiler = new Compiler
    val inputPath = Path("/singleParse.mls")
    fs.write(inputPath, "fun answer() = 42")

    compiler.compile(inputPath.toString)
    compiler.compile(inputPath.toString)

    assert(fs.readCount(inputPath) == 1,
      "The first compilation should parse the source once and the second should reuse its artifact")

  test("resolver names and explicit aliases bind the same physical source"):
    // The worksheet resolver always uses the filename as the binding name.
    val fs = new CountingFileSystem(loadStandardLibrary())
    val resolver = new ModuleResolver:
      def tryResolveModulePath(path: Str, from: Path): Opt[ModuleResolver.ResolvedModule] =
        if path === "pkg" then
          val source = Path("/Lib.mls")
          S(ModuleResolver.ResolvedModule.File(source, "Public"))
        else N
    val compiler = compilerWithResolver(fs, resolver)
    fs.write("/Lib.mls", "#lang(0.3.x)\nfun Lib() = 21")
    fs.write("/Main.mls", """#lang(0.3.x)
                            |import "pkg"
                            |import "pkg" as Other
                            |fun Main() = Public() + Other()
                            |""".stripMargin)
    val result = compiler.compile("/Main.mls")
    assert(result.compiled && result.diagnostics.isEmpty, js.JSON.stringify(result))
    assert(fs.readCount(Path("/Lib.mls")) == 1)

  test("JS and Wasm reuse separate builds of a relocated source in either request order"):
    // Worksheets cannot select deployment paths, count parses or edit a source between
    // requests to a single compiler. Both profiles must notice a change in its directives.
    for wasmFirst <- true :: false :: Nil do
      val fs = new CountingFileSystem(loadStandardLibrary())
      val resolver = new ModuleResolver.StandardLibrary(Path("/lib")):
        override def targetPathForSource(source: Path): Opt[Path] = source.toString match
          case "/lib/Library.mls" => S(Path("/dist/vendor/lib #1.mjs"))
          case "/Main.mls" => S(Path("/dist/app.mjs"))
          case _ => N
      val compiler = compilerWithResolver(fs, resolver)
      val library = "/lib/Library.mls"
      val main = "/Main.mls"
      val portable = "#lang(0.3.x)\nfun Library() = 42"
      fs.write(library, portable)
      fs.write(main, "#lang(0.3.x)\n#config(target: Wasm)\nimport \"std/Library.mls\"\nfun Main() = Library()")
      def compile(path: String): Unit =
        val result = compiler.compile(path)
        assert(result.compiled && result.diagnostics.isEmpty, js.JSON.stringify(result))

      val jsPath = Path("/dist/vendor/lib #1.mjs")
      val dir = "/.mls-build/abi1_wasm_fastopt/dist/vendor/"
      val loader = Path(dir + "lib #1.mjs")
      val wat = Path(dir + "lib #1.wat")
      if wasmFirst then
        compile(main)
        assert(!fs.exists(jsPath))
        compile(library)
      else
        compile(library)
        assert(!fs.exists(loader))
        compile(main)
      val originalJs = fs.read(jsPath)
      val originalLoader = fs.read(loader)
      assert(originalJs.contains("export default Library"))
      assert(originalLoader.contains("wat: \"./lib%20%231.wat\""))
      assert(fs.read("/dist/app.mjs").contains("../.mls-build/abi1_wasm_fastopt/dist/vendor/lib%20%231.mjs"))
      assert(fs.exists(wat) && !fs.exists(Path("/dist/vendor/lib #1.wat")))
      fs.write(loader, "stale")
      compile(main)
      compile(library)
      assert(fs.read(jsPath) == originalJs && fs.read(loader) == originalLoader)
      assert(fs.readCount(Path(library)) == 2)

      fs.write(library, "#lang(0.3.x)\n#config(target: JS)\nfun Library() = 43")
      compile(library)
      val constrainedJs = fs.read(jsPath)
      val conflict = compiler.compile(main)
      assert(!conflict.compiled && conflict.diagnostics.nonEmpty)
      assert(fs.read(jsPath) == constrainedJs && fs.read(loader) == originalLoader)
      assert(fs.readCount(Path(library)) == 3)
      fs.write(library, portable)
      compile(main)
      compile(library)
      assert(fs.readCount(Path(library)) == 5)
      assert(fs.read(jsPath) == originalJs && fs.read(loader) == originalLoader)

  test("WASM artifacts use the virtual filesystem and invalidate with their dependencies"):
    val fs = new CountingFileSystem(loadStandardLibrary())
    given CompilerCtx = CompilerCtx.fresh(fs, paths, Config.default(io.Path("/")))
    val compiler = MLsCompiler(_ => diagnostic => fail(diagnostic.toString))
    val a = Path("/A.mls")
    val b = Path("/B.mls")
    fs.write(a, "#lang(0.3.x)\n#config(target: Wasm)\nfun A() = 41")
    fs.write(b, "#lang(0.3.x)\n#config(target: Wasm)\nimport \"./A.mls\"\nfun B() = A()")
    compiler.compileModule(b)
    val before = fs.read(Path("/B.wat"))
    compiler.compileModule(a)
    assert(fs.readCount(a) == 1 && fs.readCount(b) == 1)
    assert(fs.exists(Path("/std/RuntimeWasm.wat")))
    fs.write(a, "#lang(0.3.x)\n#config(target: Wasm)\nfun A() = 42")
    compiler.compileModule(b)
    assert(fs.readCount(a) == 2 && fs.readCount(b) == 2)
    assert(fs.read(Path("/B.wat")) != before, "Inlined dependency changes must regenerate the importer")
  
  test("creating a missing standard library source invalidates transitive importers"):
    // A worksheet cannot add a source between requests to the same compiler cache.
    val (fs, compiler) = createCompiler()
    val wasm = "#lang(0.3.x)\n#config(target: Wasm)\n"
    fs.write("/Main.mls", wasm + "import \"./Middle.mls\"\nfun Main() = Middle()")
    fs.write("/Middle.mls", wasm + "import \"std/Added.mls\"\nfun Middle() = Added()")
    val missing = compiler.compile("/Main.mls")
    assert(!missing.compiled && missing.diagnostics.nonEmpty, js.JSON.stringify(missing))

    fs.write("/std/Added.mls", wasm + "fun Added() = 42")
    val repaired = compiler.compile("/Main.mls")
    assert(repaired.compiled && repaired.diagnostics.isEmpty, js.JSON.stringify(repaired))
    assert(fs.exists(Path("/std/Added.wat")))

  test("compiler can compile a simple program"):
    val (fs, compiler) = createCompiler()
    
    // Write test program to the file system
    val code = """|import "/std/Option.mls"
                  |import "std/Stack.mls"
                  |import "./std/Predef.mls"
                  |
                  |open Stack
                  |open Option
                  |open Predef
                  |
                  |fun findFirst(xs, f) = if xs is
                  |  Nil then None
                  |  Cons(x, xs') and
                  |    f(x) then Some(x)
                  |    else findFirst(xs', f)
                  |
                  |let nums = 1 :: 2 :: 3 :: 4 :: 5 :: Nil
                  |let result = (nums |. findFirst) \ _ * 6 is 24
                  |""".stripMargin
    val inputPath = "/findFirstTest.mls"
    val outputPath = "/findFirstTest.mjs"
    
    fs.write(inputPath, code)
    
    val diagnostics = compiler.compile(inputPath).diagnostics
    
    val hasErrors = diagnostics.exists: perFile =>
      val fileDiagnostics = perFile.diagnostics.asInstanceOf[scala.scalajs.js.Array[scala.scalajs.js.Dynamic]]
      fileDiagnostics.exists(_.kind is "error")
    assert(!hasErrors, "Compilation should succeed without errors")
    
    val outputExists = fs.exists(Path(outputPath))
    assert(outputExists, "Output JavaScript file should be generated")
    
    val output = fs.read(outputPath)
    assert(output.contains("findFirst"), "Output should contain the findFirst function")
  
  // Diff tests run the compiler on the JVM. This checks lowering stack usage under Scala.js,
  // where retaining the continuation frames of earlier declarations exhausts the JS stack.
  test("compiler lowers large module initializers without overflowing the JavaScript stack"):
    val (fs, compiler) = createCompiler()
    val fields = (0 until 80).map(i => s"val field$i = {value: $i}").mkString("\n")
    fs.write("/Large.mls", s"#lang(0.3.x)\n\nmodule Large with ...\n$fields\n")

    val result = compiler.compile("/Large.mls")
    assert(result.compiled && result.diagnostics.isEmpty, js.JSON.stringify(result))
    assert(fs.exists(Path("/Large.mjs")), "Compilation should produce the module")

  test("compiler can compile two files that import each other"):
    val (fs, compiler) = createCompiler()
    
    val foo = """|import "./std/Predef.mls"
                 |
                 |open Predef
                 |
                 |module Foo with...
                 |
                 |fun sayHello() = print of "Hello, world!"
                 |""".stripMargin
    fs.write("/Foo.mls", foo)
    
    val bar = """|import "./Foo.mls"
                 |
                 |Foo.sayHello()
                 |""".stripMargin
    fs.write("/Bar.mls", bar)
    
    val diag1 = compiler.compile("/Foo.mls")
    val diag2 = compiler.compile("/Bar.mls")
    
    assert(fs.exists(Path("/Foo.mjs")), "First output should exist")
    assert(fs.exists(Path("/Bar.mjs")), "Second output should exist")

  test("private ABI allocation avoids existing top-level names"):
    given state: semantics.Elaborator.State = new semantics.Elaborator.State
    given Raise = diagnostic => fail(diagnostic.toString)
    val existing = semantics.BlockMemberSymbol("_$_modulePrivate_$_helper", Nil)
    val helper = semantics.BlockMemberSymbol("helper", Nil)
    val program = codegen.Program(Nil, codegen.Scoped(Set(existing, helper), codegen.End()))

    val names = CompilerCtx.allocateModulePrivateExportNames(program)

    assert(names(helper) == "_$_modulePrivate_$_helper1",
      "The private name should receive the normal scope collision suffix")

  test("private ABI names survive UID shifts and invalidate cached importers"):
    val (fs, compiler) = createCompiler()

    def source(prefix: String, suffix: String): String =
      s"""|$prefix
          |fun helper() = "This body is deliberately too large for automatic inlining."
          |module A with
          |  fun exposed() = helper() + "$suffix"
          |""".stripMargin

    fs.write("/A.mls", source("", "before"))
    // Export the value so module emission must retain the inlined suffix even
    // when it can discard a pure final expression.
    fs.write("/B.mls", """import "./A.mls"
                           |val B = A.exposed()
                           |""".stripMargin)
    compiler.compile("/A.mls")
    compiler.compile("/B.mls")

    val privateExport = """export \{ helper as (\S*modulePrivate\S*) \};""".r
    val privateImport = """import \{ (\S*modulePrivate\S*) as helper \}""".r
    val initialExport = privateExport.findFirstMatchIn(fs.read("/A.mjs")).map(_.group(1))

    // The extra definition shifts `helper`'s UID, but its scope-allocated ABI name stays stable.
    // Changing the inlined suffix also verifies that requesting cached `B` notices the stale `A`.
    fs.write("/A.mls", source("fun shiftsFollowingSymbolIds() = 0", "after"))
    compiler.compile("/B.mls")
    compiler.compile("/A.mls")

    val aExport = privateExport.findFirstMatchIn(fs.read("/A.mjs")).map(_.group(1))
    val bJs = fs.read("/B.mjs")
    val bImport = privateImport.findFirstMatchIn(bJs).map(_.group(1))
    assert(initialExport.nonEmpty, "The defining module should export the referenced private helper")
    assert(aExport == initialExport, "Shifting symbol UIDs should not change private ABI names")
    assert(bImport == aExport, "The importer and exporter should use the same private ABI name")
    assert(bJs.contains("after"), "The cached importer should be rebuilt after its dependency changes")

  test("cached artifacts validate only their transitive dependencies"):
    val fs = new CountingFileSystem(loadStandardLibrary())
    given CompilerCtx = CompilerCtx.fresh(fs, paths, Config.default(io.Path("/")))
    val compiler = new Compiler

    fs.write("/A.mls", """fun helper() = "before"
                           |module A with
                           |  fun value() = helper()
                           |""".stripMargin)
    fs.write("/B.mls", """import "./A.mls"
                           |module B with
                           |  fun value() = A.value()
                           |""".stripMargin)
    fs.write("/C.mls", """import "./B.mls"
                           |let result = B.value()
                           |""".stripMargin)
    fs.write("/Unrelated.mls", "let result = 0")

    compiler.compile("/C.mls")
    compiler.compile("/Unrelated.mls")
    val initialReads = List("/A.mls", "/B.mls", "/C.mls", "/Unrelated.mls")
      .map(path => Path(path) -> fs.readCount(Path(path))).toMap

    fs.write("/A.mls", """fun helper() = "after"
                           |module A with
                           |  fun value() = helper()
                           |""".stripMargin)
    compiler.compile("/C.mls")
    compiler.compile("/Unrelated.mls")

    List("/A.mls", "/B.mls", "/C.mls").foreach: path =>
      assert(fs.readCount(Path(path)) == initialReads(Path(path)) + 1,
        s"Changing A should rebuild the transitive importer $path exactly once")
    assert(fs.readCount(Path("/Unrelated.mls")) == initialReads(Path("/Unrelated.mls")),
      "Changing A should not rebuild an unrelated cached artifact")

  test("cross-state import dependencies use deterministic module-path ordering"):
    val (fs, compiler) = createCompiler()

    def source(moduleName: String, importedName: String): String =
      s"""|import "./nested/../$importedName.js"
          |fun helper() = "This body is deliberately too large for automatic inlining."
          |module $moduleName with
          |  fun exposed() = helper() + $importedName
          |""".stripMargin

    fs.write("/Alpha.js", "export default 1;")
    fs.write("/Zulu.js", "export default 2;")
    fs.write("/Z.mls", source("Z", "Alpha"))
    fs.write("/A.mls", source("A", "Zulu"))
    // Reverse source order makes UID-only ordering expose state-local UID ties from the two
    // equivalently-shaped imported units. Module paths must decide both import and alias order.
    fs.write("/B.mls", """import "./Z.mls"
                           |import "./A.mls"
                           |A.exposed() + Z.exposed()
                           |""".stripMargin)

    compiler.compile("/B.mls")

    val js = fs.read("/B.mjs")
    val hostDependencies = js.linesIterator.filter(_.startsWith("import * as "))
    val privateDependencies = js.linesIterator.filter(_.contains("modulePrivate")).toList
    assert(hostDependencies.toList == List(
      "import * as Alpha from \"./Alpha.js\";",
      "import * as Zulu from \"./Zulu.js\";",
    ))
    assert(privateDependencies == List(
      "import { _$_modulePrivate_$_helper as helper } from \"./A.mjs\";",
      "import { _$_modulePrivate_$_helper as helper1 } from \"./Z.mjs\";",
    ))

  test("importers reuse immutable inliner body summaries"):
    val stdLib = loadStandardLibrary()
    val fs = new InMemoryFileSystem(stdLib)
    given cctx: CompilerCtx = CompilerCtx.fresh(fs, paths, Config.default(io.Path("/")))
    val compiler = new Compiler

    fs.write("/A.mls", """module A with
                           |  fun value(n) = n + 1
                           |""".stripMargin)
    fs.write("/B.mls", """import "./A.mls"
                           |A.value(1)
                           |""".stripMargin)
    fs.write("/C.mls", """import "./A.mls"
                           |A.value(2)
                           |""".stripMargin)

    compiler.compile("/B.mls")

    given DebugPrinter = new DebugPrinter
    given TL = TraceLogger.silent
    given Raise = diagnostic => fail(diagnostic.toString)
    val prelude = cctx.getPrelude(paths.preludeFile).ctx
    val artifact = cctx.getElaboratedBlock(Path("/A.mls"), prelude)
    var valueDefn: Opt[codegen.FunDefn] = N
    (new codegen.BlockTraverser:
      override def applyFunDefn(fun: codegen.FunDefn): Unit =
        if fun.dSym.nme === "value" then valueDefn = S(fun)
        super.applyFunDefn(fun)
    ).applyProgram(artifact.ir)
    val summary = valueDefn.flatMap(_.inlinerBodySummary |> Option.apply).getOrElse:
      fail("The imported function definition should carry a body summary")

    compiler.compile("/C.mls")

    assert(valueDefn.flatMap(_.inlinerBodySummary |> Option.apply).exists(_ is summary),
      "The second importer should reuse the published summary instead of replacing it")
  
  test("generic method inference does not mutate shared prelude parameters"):
    val fs = new InMemoryFileSystem(loadStandardLibrary())
    given cctx: CompilerCtx = CompilerCtx.fresh(fs, paths, Config.default(io.Path("/")))
    given DebugPrinter = new DebugPrinter
    given TL = TraceLogger.silent
    given Raise = diagnostic => fail(diagnostic.toString)
    val prelude = cctx.getPrelude(paths.preludeFile).ctx
    val map = prelude.builtins.Array.defn.get.body.members("map").asTrm.get.defn.get
    val parameter = map.tparams.get.head.sym
    val originalShapes = parameter.shapes.toVector
    val originalListeners = parameter.shapeListeners.length
    val callbackSignature = map.params.head.params.head.sign.get
    val originalInterpretation = callbackSignature.typeInterpretation

    fs.write("/Generic.mls", """module Generic with
                                 |  fun identity[A](x: A): A = x
                                 |""".stripMargin)
    fs.write("/First.mls", """#lang(0.3.x, strictResolution: true)
                               |import "./Generic.mls"
                               |class Item(val first: Int)
                               |[0].map((x, ...) => Generic.identity(Item(1)))
                               |  .map((x, ...) => x.first)
                               |""".stripMargin)
    fs.write("/Second.mls", """#lang(0.3.x, strictResolution: true)
                                |import "./Generic.mls"
                                |class Item(val second: Int)
                                |[0].map((x, ...) => Generic.identity[Item](Item(2)))
                                |  .map((x, ...) => x.second)
                                |""".stripMargin)
    val compiler = new MLsCompiler(_ => summon[Raise])
    compiler.compileModule(Path("/First.mls"))
    compiler.compileModule(Path("/Second.mls"))

    assert(parameter.shapes.toVector == originalShapes,
      "Consumer inference must not publish into the shared prelude parameter")
    assert(parameter.shapeListeners.length == originalListeners,
      "Consumer inference must not attach listeners to the shared prelude parameter")
    assert(callbackSignature.typeInterpretation == originalInterpretation,
      "Interpreting a legacy signature must not cache consumer listeners on shared syntax")

  test("imported inferred results leave the cached definition's listeners and candidates unchanged"):
    val fs = new InMemoryFileSystem(loadStandardLibrary())
    given cctx: CompilerCtx = CompilerCtx.fresh(fs, paths, Config.default(io.Path("/")))
    given DebugPrinter = new DebugPrinter
    given TL = TraceLogger.silent
    given Raise = diagnostic => fail(diagnostic.toString)
    fs.write("/Generic.mls", """#lang(0.3.x, strictResolution: true)
                                 |module Generic with
                                 |  class Known(val known: Int)
                                 |  val mapped = [Known(4)].map((item, ...) => Known(5))
                                 |  fun identity[A](x: A) = x
                                 |""".stripMargin)
    val compiler = new MLsCompiler(_ => summon[Raise])
    compiler.compileModule(Path("/Generic.mls"))
    val prelude = cctx.getPrelude(paths.preludeFile).ctx
    val library = cctx.getElaboratedBlock(io.Path("/Generic.mls"), prelude)
    val module = library.compilationUnit.defaultExport.get.asModOrObj.get.defn.get
    val identity = module.body.members("identity").asTrm.get.defn.get
    val parameters = identity.params.flatMap(_.params.map(_.sym)) ::: identity.tparams.get.map(_.sym)
    val before = parameters.map(p => (p.shapes.toVector, p.shapeListeners.toVector))
    List("first", "second").foreach: field =>
      val path = s"/$field.mls"
      fs.write(path, s"""#lang(0.3.x, strictResolution: true)
                       |import "./Generic.mls"
                       |class Item(val $field: Int)
                       |Generic.identity(Item(1)).$field
                       |Generic.mapped.map((item, ...) => item.known)
                       |""".stripMargin)
      compiler.compileModule(Path(path))
      assert(parameters.map(p => (p.shapes.toVector, p.shapeListeners.toVector)) == before,
        "A consumer must not change the cached definition's inference graph")


  test("explicit type applications reuse their binder without mutating the source"):
    // Diff tests cover supplied union interfaces; inspect allocation and source
    // isolation here, which successful program execution cannot establish.
    import semantics.{Statement, Term}
    val fs = new InMemoryFileSystem(loadStandardLibrary())
    given cctx: CompilerCtx = CompilerCtx.fresh(fs, paths, Config.default(io.Path("/")))
    given DebugPrinter = new DebugPrinter
    given TL = TraceLogger.silent
    given Raise = diagnostic => fail(diagnostic.toString)
    fs.write("/Types.mls", """#lang(0.3.x, strictResolution: true)
                               |module Types with
                               |  fun identity[A](x: A) = x
                               |Types.identity[Int | Str](1)
                               |""".stripMargin)
    val compiler = new MLsCompiler(_ => summon[Raise])
    compiler.compileModule(Path("/Types.mls"))
    val prelude = cctx.getPrelude(paths.preludeFile).ctx
    val unit = cctx.getElaboratedBlock(io.Path("/Types.mls"), prelude)
    val module = unit.compilationUnit.defaultExport.get.asModOrObj.get.defn.get
    val definition = module.body.members("identity").asTrm.get.defn.get
    val parameter = definition.tparams.get.head.sym
    val sourceShapes = parameter.shapes.toVector
    val sourceListeners = parameter.shapeListeners.toVector
    def applications(statement: Statement): List[Term.App] =
      val here = statement match
        case app: Term.App => app :: Nil
        case _ => Nil
      here ::: statement.subStatements.toList.flatMap(applications)
    val calls = applications(unit.term)
    assert(calls.length == 1)
    val state = unit.state.newResolverState.context
    assert(state.allocatedTypeInstanceCount == 1)
    val site = calls.head.lhs match
      case application: Term.TyApp => state.typeApplicationSite(application)
      case _ => fail("Expected an explicit type application")
    state.instantiateTypeParameters(definition.tsym, site, parameter :: Nil, None)
    assert(state.allocatedTypeInstanceCount == 1, "Observation must reuse the specialization's binder")
    assert(parameter.shapes.toVector == sourceShapes)
    assert(parameter.shapeListeners.toVector == sourceListeners)

  test("mutable array parameter flow stays private to each importer"):
    val fs = new InMemoryFileSystem(loadStandardLibrary())
    given cctx: CompilerCtx = CompilerCtx.fresh(fs, paths, Config.default(io.Path("/")))
    given DebugPrinter = new DebugPrinter
    given TL = TraceLogger.silent
    given Raise = diagnostic => fail(diagnostic.toString)
    val prelude = cctx.getPrelude(paths.preludeFile).ctx
    val parameter = prelude.builtins.Array.defn.get.tparams.head.sym
    val originalShapes = parameter.shapes.toVector
    val originalListeners = parameter.shapeListeners.toVector
    fs.write("/Arrays.mls", """#lang(0.3.x, strictResolution: true)
                                |module Arrays with
                                |  fun empty() = mut []
                                |  fun singleton[A](x: A) = mut [x]
                                |""".stripMargin)
    val compiler = new MLsCompiler(_ => summon[Raise])
    List("first", "second").foreach: field =>
      val path = s"/$field.mls"
      fs.write(path, s"""#lang(0.3.x, strictResolution: true)
                       |import "./Arrays.mls"
                       |class Item(val $field: Int)
                       |let xs = Arrays.empty()
                       |xs.push(Item(1))
                       |xs.0.$field
                       |Arrays.singleton(Item(2)).0.$field
                       |""".stripMargin)
      compiler.compileModule(Path(path))
      assert(parameter.shapes.toVector == originalShapes,
        "Mutable element inference must not publish into the shared Array parameter")
      assert(parameter.shapeListeners.toVector == originalListeners,
        "Mutable element inference must not attach listeners to the shared Array parameter")


  test("non-strict files still check their exported interfaces"):
    val fs = new InMemoryFileSystem(loadStandardLibrary())
    given cctx: CompilerCtx = CompilerCtx.fresh(fs, paths, Config.default(io.Path("/")))
    given DebugPrinter = new DebugPrinter
    given TL = TraceLogger.silent
    val errors = scala.collection.mutable.ArrayBuffer.empty[Diagnostic]
    given Raise = errors += _
    fs.write("/Unsafe.mls", """#lang(0.3.x, strictResolution: false)
                                |module Unsafe with
                                |  fun foo(x) = x.a
                                |Unsafe.foo({a: 1})
                                |""".stripMargin)
    val compiler = new MLsCompiler(_ => summon[Raise])
    compiler.compileModule(Path("/Unsafe.mls"))
    assert(errors.exists(_.allMsgs.exists(_._1.show.contains("exposed by this compilation unit"))))

  test("compiler can report errors"):
    val (fs, compiler) = createCompiler()
    
    fs.write("/test.mls", """fun f(x) = x + y""") // `y` is not defined.
    
    val diagnostics = compiler.compile("/test.mls").diagnostics
    
    assert(diagnostics.length is 1, "Should report diagnostics for only one file")
    
    val hasErrors = diagnostics.exists: perFile =>
      val fileDiagnostics = perFile.diagnostics.asInstanceOf[scala.scalajs.js.Array[scala.scalajs.js.Dynamic]]
      fileDiagnostics.exists(_.kind is "error")
    
    assert(hasErrors, "Compilation should report errors")

  test("diagnostics of an imported source name that source in their group and locations"):
    // A worksheet prints diagnostics as text, so it cannot check the structured result that
    // a JavaScript host receives. A host marks the reported offsets in the file they name.
    val (fs, compiler) = createCompiler()
    val dependency = "#lang(0.3.x)\n\n\nval Dependency = missingName\n"
    fs.write("/Dependency.mls", dependency)
    fs.write("/Importer.mls", "#lang(0.3.x)\nimport \"./Dependency.mls\"\nval Importer = Dependency\n")
    val result = compiler.compile("/Importer.mls")
    val groups = result.diagnostics
    assert(groups.map(_.path.toString).toList == ("/Dependency.mls" :: Nil), js.JSON.stringify(result))
    val locations =
      for
        group <- groups
        diagnostic <- group.diagnostics.asInstanceOf[js.Array[js.Dynamic]]
        message <- diagnostic.allMessages.asInstanceOf[js.Array[js.Dynamic]]
        if message.location != null
      yield message.location
    assert(locations.nonEmpty, js.JSON.stringify(result))
    locations.foreach: location =>
      assert(location.file is "/Dependency.mls", js.JSON.stringify(result))
      val marked = dependency.substring(location.start.asInstanceOf[Int], location.end.asInstanceOf[Int])
      assert(marked == "missingName", js.JSON.stringify(result))
      assert(location.startLine is 4, js.JSON.stringify(result))

  test("compiler says whether it wrote a WASM module whose cached errors it reports again"):
    val (fs, compiler) = createCompiler()
    fs.write("/Broken.mls", "#lang(0.3.x)\n#config(target: Wasm)\nfun Broken() = missing")
    val first = compiler.compile("/Broken.mls")
    assert(!first.compiled && first.diagnostics.nonEmpty, js.JSON.stringify(first))
    val failureLoader = fs.read(Path("/Broken.mjs"))
    fs.write("/Broken.mjs", "export default () => 42;")
    // The second request reuses the artifact that the first one built, which keeps its errors.
    val second = compiler.compile("/Broken.mls")
    assert(!second.compiled, js.JSON.stringify(second))
    assert(js.JSON.stringify(second.diagnostics) == js.JSON.stringify(first.diagnostics), js.JSON.stringify(second))
    assert(fs.read(Path("/Broken.mjs")) == failureLoader, "A cached failure must replace an existing loader")
    assert(!fs.exists(Path("/Broken.wat")), "A WASM module with errors must not produce WAT")

  test("WASM runtime errors replace existing loaders on fresh and cached requests"):
    // Diff tests cannot replace the shared runtime source between requests or observe cached failure results
    // and output replacement. The virtual filesystem also gives source edits deterministic cache versions.
    val (fs, compiler) = createCompiler()
    // Map.clear has a unit result in the shared prelude. Rebuilding the runtime must preserve that result type.
    val runtime = fs.read(paths.runtimeSourceFile) + "\nfun clearEntries(entries: Map[Int, Int]): () = entries.clear()\n"
    val brokenRuntime = runtime + "\nfun brokenRuntime() = missing\n"
    val watOutputs = Vector(Path("/std/RuntimeWasm.wat"), Path("/Main.wat"))
    fs.write("/Main.mls", "#lang(0.3.x)\n#config(target: Wasm)\nfun Main() = ()")
    fs.write(paths.runtimeSourceFile, brokenRuntime)

    def checkFailure(): Unit =
      val first = compiler.compile("/Main.mls")
      assert(!first.compiled && first.diagnostics.nonEmpty, js.JSON.stringify(first))
      // The errors are those of the runtime artifact, which the artifact of `Main` requested when it was built.
      val cached = compiler.compile("/Main.mls")
      assert(!cached.compiled, js.JSON.stringify(cached))
      assert(js.JSON.stringify(cached.diagnostics) == js.JSON.stringify(first.diagnostics), js.JSON.stringify(cached))

    checkFailure()
    assert(watOutputs.forall(path => !fs.exists(path)),
      "An erroneous runtime must block runtime and module WAT emission")
    val failureLoader = fs.read(Path("/Main.mjs"))
    assert(!fs.exists(Path("/std/RuntimeWasm.mjs")), "A runtime error must not create the host library")

    // Fixing the runtime must invalidate both its failed artifact and the module that depends on it.
    fs.write(paths.runtimeSourceFile, runtime)
    val repaired = compiler.compile("/Main.mls")
    assert(repaired.compiled && repaired.diagnostics.isEmpty, js.JSON.stringify(repaired))
    assert(fs.read(Path("/Main.mjs")) != failureLoader, "A successful compilation must replace the diagnostic loader")
    val existingWat = watOutputs.map(path => path -> fs.read(path))

    fs.write(paths.runtimeSourceFile, brokenRuntime)
    checkFailure()
    assert(fs.read(Path("/Main.mjs")) == failureLoader, "A failed rebuild must replace the previous successful loader")
    existingWat.foreach: (path, content) =>
      assert(fs.read(path) == content, s"A failed compilation must preserve existing WAT at $path")

  test("WASM failure loaders preserve the reserved host runtime path"):
    // A real filesystem diff test cannot replace the host library source without affecting other tests.
    val (fs, compiler) = createCompiler()
    val source = "/std/RuntimeWasm.mls"
    val loader = Path("/std/RuntimeWasm.mjs")
    fs.write(source, "#lang(0.3.x)\n#config(target: Wasm)\nfun RuntimeWasm() = 42")
    val first = compiler.compile(source)
    assert(!first.compiled && first.diagnostics.nonEmpty, js.JSON.stringify(first))
    assert(!fs.exists(loader), "A failed WASM source must not create the reserved runtime loader")

    val hostLibrary = "export default {};"
    fs.write(loader, hostLibrary)
    val second = compiler.compile(source)
    assert(!second.compiled && second.diagnostics.nonEmpty, js.JSON.stringify(second))
    assert(fs.read(loader) == hostLibrary, "A failed WASM source must not overwrite the host library")

object CompilerTest:
  private[hkmc2] def loadStandardLibrary(): Map[String, String] =
    val projectRoot = node.process.cwd()
    val compilePath = node.path.join(projectRoot, "hkmc2", "shared", "src", "test", "mlscript-compile")
    val preludePath = node.path.join(projectRoot, "hkmc2", "shared", "src", "test", "mlscript", "decls", "Prelude.mls")
    
    node.fs.readdirSync(compilePath).filter(name => name.endsWith(".mls") || name == "RuntimeJS.mjs").iterator.flatMap: fileName =>
      val filePath = node.path.join(compilePath, fileName)
      if node.fs.existsSync(filePath) then
        Some(s"/std/$fileName" -> node.fs.readFileSync(filePath, "utf-8"))
      else
        None
    .toMap + ("/std/Prelude.mls" -> node.fs.readFileSync(preludePath, "utf-8"))
  
  private[hkmc2] val paths = new Paths("/std/Prelude.mls", "/std/Runtime.mjs", "/std/Runtime.mls", "/std/Term.mjs")
