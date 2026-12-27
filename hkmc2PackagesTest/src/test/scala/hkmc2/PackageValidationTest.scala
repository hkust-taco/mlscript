package hkmc2

import org.scalatest.funsuite.AnyFunSuite

/** Invalid manifests and colliding deployments must fail before any output is written.
  * These cases need independent directory layouts that a successful package fixture or an
  * MLscript worksheet cannot exercise. */
class PackageValidationTest extends AnyFunSuite:

  private def withWorkspace(check: os.Path => Unit): Unit =
    val dir = os.temp.dir(prefix = "mlscript-package-")
    try check(dir)
    finally os.remove.all(dir)

  private def source(file: os.Path, body: String): Unit =
    os.write.over(file, s"#lang(0.3.x)\n$body\n", createFolders = true)

  private def vendor(prefix: String, path: String, files: String*): ujson.Obj =
    ujson.Obj("prefix" -> prefix, "path" -> path, "files" -> ujson.Arr.from(files))

  private def manifest(dir: os.Path, main: String, moduleName: String, vendors: ujson.Obj*): Unit =
    val json = ujson.Obj("name" -> dir.last, "main" -> main, "moduleName" -> moduleName,
      "vendors" -> ujson.Arr.from(vendors))
    os.write.over(dir / "manifest.json", ujson.write(json), createFolders = true)

  private def resolve(dir: os.Path): PackageModuleResolver =
    given io.FileSystem = io.FileSystem.default
    val std = dir / os.up / "std"
    source(std / "Runtime.mls", "module Runtime")
    source(std / "Term.mls", "module Term")
    PackageModuleResolver(dir, PackageManifest.read(dir), None, std)

  test("different scopes cannot deploy distinct modules or assets to one target"):
    withWorkspace: root =>
      val app = root / "app"
      val lib = root / "lib"
      source(app / "Main.mls", "fun Main() = 0")
      manifest(app, "Main.mls", "Main",
        vendor("shared/", "../one", "Value.mls"), vendor("lib/", "../lib", "Lib.mls"))
      manifest(lib, "Lib.mls", "Lib", vendor("shared/", "../two", "Value.mls"))
      source(lib / "Lib.mls", """import "shared/Value.mls"
fun Lib() = Value()""")
      source(root / "one" / "Value.mls", "fun Value() = 1")
      source(root / "two" / "Value.mls", "fun Value() = 2")

      def checkCollision(): Unit =
        val error = intercept[Exception](resolve(app))
        assert(error.getMessage.contains((app / "vendors" / "shared" / "Value.mjs").toString))
        assert(!os.exists(app / "vendors"))

      checkCollision()
      // A static JavaScript module can also collide with a compiled one.
      source(lib / "Lib.mls", "fun Lib() = 2")
      manifest(lib, "Lib.mls", "Lib", vendor("shared/", "../two", "Value.mjs"))
      os.remove(root / "two" / "Value.mls")
      os.write(root / "two" / "Value.mjs", "export default 2")
      checkCollision()

  test("the declared entry must be a package source that defines the named symbol"):
    withWorkspace: root =>
      val dir = root / "app"
      source(dir / "src" / "entry.mls", "fun Run() = 42")
      source(dir / "Elsewhere.mls", "fun Other() = 0")
      source(dir / "vendors" / "Generated.mls", "fun Run() = 0")
      source(root / "External.mls", "fun Run() = 0")

      for main <- List("Missing.mls", "../External.mls", "vendors/Generated.mls") do
        manifest(dir, main, "Run")
        assert(intercept[IllegalArgumentException](PackageManifest.read(dir)).getMessage.contains(main))

      manifest(dir, "src/entry.mls", "Other")
      assert(intercept[IllegalArgumentException](PackageManifest.read(dir)).getMessage.contains("Other"))

      // The manifest names a source symbol, which need not have the file's basename.
      manifest(dir, "src/entry.mls", "Run")
      assert(PackageManifest.read(dir).moduleName == "Run")

  test("manifest paths cannot redirect output or select files outside their roots"):
    withWorkspace: root =>
      val app = root / "app"
      source(app / "Main.mls", "fun Main() = 0")
      source(root / "lib" / "Value.mls", "fun Value() = 1")
      source(root / "Other.mls", "fun Other() = 2")
      manifest(app, "Main.mls", "Main", vendor("../escape/", "../lib", "Value.mls"))
      intercept[IllegalArgumentException](resolve(app))
      manifest(app, "Main.mls", "Main", vendor("lib/", "../lib", "../Other.mls"))
      intercept[IllegalArgumentException](resolve(app))
      manifest(app, "Main.mls", "Main", vendor("lib/", "../lib", "Value.mls"))
      source(root / "lib" / "Value.mls", """import "lib/../Other.mls"""")
      intercept[IllegalArgumentException](resolve(app))

  test("vendor discovery follows dynamic source imports across a cycle"):
    withWorkspace: root =>
      val app = root / "app"
      val lib = root / "lib"
      source(app / "Main.mls", "fun Main() = 0")
      source(lib / "Entry.mls", """import dyn "./Helper.mls" as Helper""")
      source(lib / "Helper.mls", """import "./Entry.mls"""")
      manifest(app, "Main.mls", "Main", vendor("lib/", "../lib", "Entry.mls"))
      val sources = resolve(app).vendoredSources.map(_.source)
      assert(sources.count(_ == lib / "Helper.mls") == 1)
      assert(sources.count(_ == lib / "Entry.mls") == 1)

  test("only package sources and selected dependencies can supply deployment paths"):
    import io.PlatformPath.given
    withWorkspace: root =>
      val app = root / "app"
      val external = root / "Other.mls"
      val asset = root / "other.js"
      source(app / "Main.mls", "fun Main() = 0")
      source(external, "fun Other() = 1")
      os.write(asset, "export default 2")
      manifest(app, "Main.mls", "Main")
      val resolver = resolve(app)
      assert(resolver.jsTarget(app / "Main.mls").toString == (app / "Main.mjs").toString)
      intercept[IllegalArgumentException](resolver.jsTarget(external))
      intercept[IllegalArgumentException](resolver.targetPathForSource(asset))

  test("a .js asset beside a like-named source is independent of its generated .mjs"):
    withWorkspace: root =>
      val app = root / "app"
      val lib = root / "lib"
      source(app / "Main.mls", "fun Main() = 0")
      source(lib / "Value.mls", "fun Value() = 1")
      os.write(lib / "Value.js", "export default 2")
      os.write(lib / "Value.mjs", "export default 3")
      manifest(app, "Main.mls", "Main", vendor("lib/", "../lib", "Value.mls"))
      val resolver = resolve(app)
      assert(resolver.copiedVendorFiles.map(_.target) == (app / "vendors" / "lib" / "Value.js") :: Nil)

  test("one manifest cannot bind the same prefix to two roots even with disjoint filenames"):
    withWorkspace: root =>
      val app = root / "app"
      source(app / "Main.mls", "fun Main() = 0")
      source(root / "one" / "First.mls", "fun First() = 1")
      source(root / "two" / "Second.mls", "fun Second() = 2")
      manifest(app, "Main.mls", "Main",
        vendor("lib/", "../one", "First.mls"), vendor("lib/", "../two", "Second.mls"))
      assert(intercept[IllegalArgumentException](resolve(app)).getMessage.contains("lib/"))

      // Another manifest can independently bind that prefix when its targets are disjoint.
      manifest(app, "Main.mls", "Main", vendor("lib/", "../one", "First.mls"))
      manifest(root / "one", "First.mls", "First", vendor("lib/", "../two", "Second.mls"))
      source(root / "one" / "First.mls", """import "lib/Second.mls"
fun First() = Second()""")
      val targets = resolve(app).vendoredSources.map(_.target).toSet
      assert(targets.contains(app / "vendors" / "lib" / "First.mjs"))
      assert(targets.contains(app / "vendors" / "lib" / "Second.mjs"))

  test("a missing prefixed file cannot silently bind to a package-local namesake"):
    import io.PlatformPath.given
    withWorkspace: root =>
      val app = root / "app"
      val lib = root / "lib"
      source(app / "Main.mls", "fun Main() = 0")
      source(app / "lib" / "Missing.mls", "fun Missing() = 0")
      source(lib / "Value.mls", "fun Value() = 1")
      manifest(app, "Main.mls", "Main", vendor("lib/", "../lib", "Value.mls"))
      // Returning None here would tell the compiler to load app/lib/Missing.mls.
      val resolver = resolve(app)
      val result = resolver.tryResolveModulePath("lib/Missing.mls", app)
      assert(result.contains(ModuleResolver.ResolvedModule.File(lib / "Missing.mls", "Missing")))

  test("a vendor glob skips the dependency's previous build outputs"):
    withWorkspace: root =>
      val app = root / "app"
      val lib = root / "lib"
      source(app / "Main.mls", "fun Main() = 0")
      source(lib / "src" / "Value.mls", "fun Value() = 1")
      os.write(lib / "vendors" / "old" / "Stale.mjs", "export default 0", createFolders = true)
      manifest(app, "Main.mls", "Main", vendor("lib/", "../lib", "**/*.mls", "**/*.mjs"))
      val resolver = resolve(app)
      assert(resolver.vendoredSources.exists(_.source == lib / "src" / "Value.mls"))
      assert(resolver.copiedVendorFiles.isEmpty)

  test("a JavaScript glob selects the same dependencies before and after building the library"):
    withWorkspace: root =>
      val app = root / "app"
      val lib = root / "lib"
      source(app / "Main.mls", "fun Main() = 0")
      manifest(app, "Main.mls", "Main", vendor("lib/", "../lib", "*.mjs"))
      source(lib / "Unused.mls", "fun Unused() = 1")
      os.write(lib / "Asset.mjs", "export default 2")

      // Building the dependency separately emits Unused.mjs beside its source.
      // Both builds must select the same modules and keep the static asset.
      val clean = resolve(app)
      os.write(lib / "Unused.mjs", "export default 1")
      val rebuilt = resolve(app)
      assert(clean.copiedVendorFiles.map(_.source) == (lib / "Asset.mjs") :: Nil)
      assert(rebuilt.copiedVendorFiles == clean.copiedVendorFiles)
      assert(!clean.vendoredSources.exists(_.source == lib / "Unused.mls"))
      assert(rebuilt.vendoredSources.toSet == clean.vendoredSources.toSet)

  test("a vendor containing another package skips the nested package's generated vendors"):
    withWorkspace: root =>
      val app = root / "app"
      val inner = root / "lib" / "inner"
      source(app / "Main.mls", "fun Main() = 0")
      source(inner / "Entry.mls", "fun Entry() = 42")
      manifest(inner, "Entry.mls", "Entry")
      manifest(app, "Main.mls", "Main", vendor("lib/", "../lib", "**/*.mls"))
      os.write(inner / "Asset.js", "export default 1")
      val old = inner / "vendors" / "old"
      source(old / "Stale.mls", "fun Stale() = 0")
      os.write(old / "StaleAsset.mjs", "export default 0")
      val ordinary = root / "lib" / "ordinary" / "vendors" / "Keep.js"
      os.write(ordinary, "export default 2", createFolders = true)

      val resolver = resolve(app)
      val assets = resolver.copiedVendorFiles.map(_.source).toSet
      assert(assets == Set(inner / "Asset.js", ordinary))
      val sources = resolver.vendoredSources.map(_.source)
      assert(sources.contains(inner / "Entry.mls"))
      assert(!sources.contains(old / "Stale.mls"))

  test("a dependency manifest must reject missing files even when no import names them"):
    withWorkspace: root =>
      val app = root / "app"
      val lib = root / "lib"
      source(app / "Main.mls", """import "lib/Lib.mls"
fun Main() = Lib()""")
      source(lib / "Lib.mls", """import "dep/Other.mls"
fun Lib() = Other()""")
      source(root / "dep" / "Other.mls", "fun Other() = 2")
      manifest(app, "Main.mls", "Main", vendor("lib/", "../lib", "Lib.mls"))
      manifest(lib, "Lib.mls", "Lib", vendor("dep/", "../dep", "Other.mls", "Missing.mls"))

      // A dependency can live outside the runner’s direct children. It then has no
      // separate build to check the files that its own imports do not reach.
      val error = intercept[Exception](resolve(app))
      assert(error.getMessage.contains("Missing.mls"))
      assert(!os.exists(app / "vendors"))

      // Validation must not select an unimported file for compilation.
      source(root / "dep" / "Missing.mls", "fun Missing() = 3")
      val sources = resolve(app).vendoredSources.map(_.source)
      assert(sources.contains(root / "dep" / "Other.mls"))
      assert(!sources.contains(root / "dep" / "Missing.mls"))
