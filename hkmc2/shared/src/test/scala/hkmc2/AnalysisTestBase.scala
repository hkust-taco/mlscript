package hkmc2

import org.scalatest.funsuite.AnyFunSuite
import hkmc2.utils.*, shorthands.*

/** Exercise the same document and cache contracts on both compiler platforms.
  * A worksheet cannot observe an analysis-only request or its interaction with later builds. */
abstract class AnalysisTestBase extends AnyFunSuite:
  protected def withSession(check: (CompilerCtx, io.Path) => Unit): Unit

  private def child(node: analysis.SymbolNode, name: String): analysis.SymbolNode =
    node.children.find(_.name === name).getOrElse:
      fail(s"Expected child '$name' under '${node.name}', got ${node.children.map(_.name).mkString(", ")}")

  test("analyze returns an elaboration-backed recursive symbol tree without emitting JavaScript"):
    withSession: (session, dir) =>
      val inputPath = dir / "OutlineSample.mls"
      val outputPath = dir / "OutlineSample.mjs"
      val fs = session.fs

      fs.write(inputPath,
        """|#lang(0.3.x)
           |module OutlineSample {
           |  class Box {
           |    fun get() = 1
           |  }
           |
           |  object Tools {
           |    fun identity(x) = x
           |  }
           |
           |  fun top(x) = x
           |}
           |""".stripMargin)

      val document = new analysis.Analyzer(using session).analyze(inputPath)

      assert(document.schema === "mlscript.symbol-tree")
      assert(document.version === 1)
      assert(document.rootFile === inputPath.toString)
      assert(document.root.isDefined)
      assert(!fs.exists(outputPath), "Analysis should not emit a JavaScript output file")

      val root = document.root.get
      assert(root.kind === analysis.SymbolKind.File)
      val module = child(root, "OutlineSample")
      assert(module.kind === analysis.SymbolKind.Module)
      assert(child(module, "Box").kind === analysis.SymbolKind.Class)
      assert(child(child(module, "Box"), "get").kind === analysis.SymbolKind.Function)
      assert(child(module, "Tools").kind === analysis.SymbolKind.Object)
      assert(child(child(module, "Tools"), "identity").kind === analysis.SymbolKind.Function)
      assert(child(module, "top").kind === analysis.SymbolKind.Function)
      assert(document.diagnostics.isEmpty)

  test("the outline includes local definitions in statement initializers in source order"):
    withSession: (session, dir) =>
      val source = dir / "Locals.mls"
      session.fs.write(source,
        """|#lang(0.3.x)
           |fun Locals() = {
           |  let y = {
           |    fun nested() = 2
           |    nested()
           |  }
           |  fun after() = y
           |  after()
           |}
           |""".stripMargin)
      val document = new analysis.Analyzer(using session).analyze(source)
      assert(document.diagnostics.isEmpty)
      assert(child(document.root.get, "Locals").children.map(_.name) === ("nested" :: "after" :: Nil))

  test("the outline preserves the owners of definitions inside expressions"):
    withSession: (session, dir) =>
      val source = dir / "Nested.mls"
      session.fs.write(source,
        """|#lang(0.3.x)
           |val record = {
           |  fun local() = 42
           |  answer: local()
           |}
           |open class Base {}
           |val refined = new Base with {
           |  fun answer(x) = {
           |    fun helper() = x
           |    helper()
           |  }
           |}
           |abstract class Effect { fun perform(arg: Str): Str }
           |fun run() = handle h = Effect {
           |  fun perform(arg)(k) = {
           |    fun local() = arg
           |    k(local())
           |  }
           |} in h.perform("done")
           |""".stripMargin)
      val document = new analysis.Analyzer(using session).analyze(source)
      assert(document.diagnostics.isEmpty)
      val root = document.root.get
      assert(child(root, "record").children.map(_.name) === ("local" :: Nil))
      val refined = child(root, "refined")
      assert(refined.children.map(_.name) === ("answer" :: Nil))
      assert(child(refined, "answer").children.map(_.name) === ("x" :: "helper" :: Nil))
      val run = child(root, "run")
      assert(run.children.map(_.name) === ("perform" :: Nil))
      assert(child(run, "perform").children.map(_.name) === ("arg" :: "k" :: "local" :: Nil))

  test("the outline visits parent arguments before the class body"):
    withSession: (session, dir) =>
      val source = dir / "Derived.mls"
      session.fs.write(source,
        """|#lang(0.3.x)
           |open class Base(x) {}
           |class Derived extends Base({
           |  fun initializer() = 1
           |  initializer()
           |}) {
           |  val member = 42
           |}
           |""".stripMargin)
      val document = new analysis.Analyzer(using session).analyze(source)
      assert(document.diagnostics.isEmpty)
      val derived = child(document.root.get, "Derived")
      assert(derived.children.map(_.name) === ("initializer" :: "member" :: Nil))

  test("analysis reports only the current edit and leaves compilation free to emit the root"):
    withSession: (session, dir) =>
      given CompilerCtx = session
      val source = dir / "Edit.mls"
      val output = dir / "Edit.mjs"
      val analyzer = new analysis.Analyzer
      session.fs.write(source, "#lang(0.3.x)\nval Edit = missingName\n")
      val broken = analyzer.analyze(source)
      assert(broken.diagnostics.map(_.path) === (source.toString :: Nil))
      session.fs.write(source, "#lang(0.3.x)\nval Edit = 42\n")
      assert(analyzer.analyze(source).diagnostics.isEmpty)
      assert(!session.fs.exists(output))
      val compiler = MLsCompiler(_ => diagnostic => fail(diagnostic.theMsg))
      assert(compiler.compileModule(source))
      assert(session.fs.exists(output))

  test("the outline includes every constructor list and the parameters of a pattern"):
    withSession: (session, dir) =>
      val source = dir / "Pair.mls"
      session.fs.write(source,
        """|#lang(0.3.x)
           |class Pair(first)(second) {}
           |pattern PairLike(x, y) = [x, y]
           |class Point(val x, mut val y) {
           |  fun sum = x + y
           |}
           |pattern Nullable(pattern T) = null | T
           |""".stripMargin)
      val document = new analysis.Analyzer(using session).analyze(source)
      assert(document.diagnostics.isEmpty)
      val root = document.root.get
      def parameters(node: analysis.SymbolNode): Ls[Str] =
        node.children.collect:
          case param if param.kind is analysis.SymbolKind.Parameter => param.name
      assert(parameters(child(root, "Pair")) === ("first" :: "second" :: Nil))
      val pattern = root.children.find(_.kind is analysis.SymbolKind.Pattern).get
      assert(parameters(pattern) === ("x" :: "y" :: Nil))

      // The elaborator generates a field for each class parameter, a type for each pattern, and an
      // `apply` method for a pattern with pattern parameters. Their nodes have the origin `Synthetic`,
      // as do the nodes of the parameters of a generated method.
      def outline(node: analysis.SymbolNode, indent: Str): Ls[Str] =
        val origin = if node.origin is analysis.SymbolOrigin.Synthetic then " (synthetic)" else ""
        s"$indent${node.kind.wireName} ${node.name}$origin" :: node.children.flatMap(outline(_, indent + "  "))
      assert(root.children.flatMap(outline(_, "")).mkString("\n") ===
        """|class Pair
           |  parameter first
           |  parameter second
           |  value first (synthetic)
           |  value second (synthetic)
           |type PairLike (synthetic)
           |pattern PairLike
           |  parameter x
           |  parameter y
           |class Point
           |  parameter x
           |  parameter y
           |  value x (synthetic)
           |  mutable-value y (synthetic)
           |  function sum
           |type Nullable (synthetic)
           |pattern Nullable
           |  parameter T
           |  function apply (synthetic)
           |    parameter T (synthetic)
           |    parameter input (synthetic)""".stripMargin)
      // A `val` parameter declares a public field, and any other class parameter a private one.
      def fields(cls: analysis.SymbolNode): Ls[(Str, Bool, Bool)] =
        cls.children.collect:
          case field if field.origin is analysis.SymbolOrigin.Synthetic =>
            (field.name, field.flags.exported, field.flags.mutable)
      val point = child(root, "Point")
      assert(fields(point) === ("x", true, false) :: ("y", true, true) :: Nil)
      assert(fields(child(root, "Pair")) === ("first", false, false) :: ("second", false, false) :: Nil)
      // A generated field is no statement of the body that the source gives the class.
      assert(!child(root, "Pair").flags.hasBody && point.flags.hasBody)
      val stableIds = Iterator.unfold(root :: Nil):
        case node :: rest => S(node.stableId -> (node.children ::: rest))
        case Nil => N
      .toList
      assert(stableIds.distinct === stableIds)

  test("type parameters precede value parameters and members in source outlines"):
    withSession: (session, dir) =>
      val source = dir / "Box.mls"
      session.fs.write(source,
        """|#lang(0.3.x)
           |class Box[T](value: T) { fun get() = value }
           |type Alias[A] = Box[A]
           |fun identity[X](x: X) = x
           |""".stripMargin)
      val document = new analysis.Analyzer(using session).analyze(source)
      assert(document.diagnostics.isEmpty)
      val root = document.root.get
      def parameters(name: Str): Ls[Str] = child(root, name).children.collect:
        case node if node.kind is analysis.SymbolKind.Parameter => node.name
      assert(parameters("Box") === ("T" :: "value" :: Nil))
      assert(parameters("Alias") === ("A" :: Nil))
      assert(parameters("identity") === ("X" :: "x" :: Nil))

  test("a bodiless signature contributes its named parameters in declaration order"):
    withSession: (session, dir) =>
      val source = dir / "Methods.mls"
      val text =
        """|#lang(0.3.x)
           |abstract class Methods {
           |  fun pick: (first: Int, Int) -> (last: Int) -> Int
           |  fun plain: Int -> Int
           |}
           |""".stripMargin
      session.fs.write(source, text)
      val document = new analysis.Analyzer(using session).analyze(source)
      assert(document.diagnostics.isEmpty)
      val methods = child(document.root.get, "Methods")
      val params = child(methods, "pick").children
      assert(params.map(_.name) === ("first" :: "last" :: Nil))
      params.foreach: param =>
        val range = param.selectionRange.get
        assert(text.substring(range.start, range.end) === param.name)
      assert(child(methods, "plain").children.isEmpty)

  test("auxiliary constructor parameters alone do not give a class a body"):
    withSession: (session, dir) =>
      val source = dir / "Constructors.mls"
      session.fs.write(source,
        """|#lang(0.3.x)
           |class Plain { constructor(x) }
           |class Field { constructor(val x) }
           |class Initialized {
           |  constructor(x)
           |  let copy = x
           |}
           |""".stripMargin)
      val document = new analysis.Analyzer(using session).analyze(source)
      assert(document.diagnostics.isEmpty)
      val root = document.root.get
      assert(!child(root, "Plain").flags.hasBody)
      assert(!child(root, "Field").flags.hasBody)
      assert(child(root, "Initialized").flags.hasBody)

  test("implicit parameters are synthetic even when a placeholder has a source range"):
    withSession: (session, dir) =>
      val source = dir / "Implicit.mls"
      session.fs.write(source,
        """|#lang(0.3.x)
           |fun byCase: Int -> Int = case {
           |  0 then 1
           |  else 2
           |}
           |fun byPlaceholder: Int -> Int = => _ + 1
           |fun explicit(_0: Int) = _0
           |fun byLambda: Int -> Int = x => x
           |""".stripMargin)
      val document = new analysis.Analyzer(using session).analyze(source)
      assert(document.diagnostics.isEmpty)
      val root = document.root.get
      def parameter(name: Str): analysis.SymbolNode = child(root, name).children.head
      assert(parameter("byCase").origin is analysis.SymbolOrigin.Synthetic)
      assert(parameter("byPlaceholder").origin is analysis.SymbolOrigin.Synthetic)
      assert(parameter("byPlaceholder").range.nonEmpty)
      assert(parameter("explicit").origin is analysis.SymbolOrigin.Source)
      assert(parameter("byLambda").origin is analysis.SymbolOrigin.Source)

  test("analysis lets an import shadow a prelude name in the file's own scope"):
    withSession: (session, dir) =>
      given CompilerCtx = session
      val source = dir / "Shadow.mls"
      session.fs.write(dir / "Library.mls", "#lang(0.3.x)\nmodule Library { val answer = 42 }\n")
      session.fs.write(source,
        """|#lang(0.3.x)
           |import "./Library.mls" as fs
           |val Shadow = fs.answer
           |""".stripMargin)
      val analyzer = new analysis.Analyzer
      assert(analyzer.analyze(source).diagnostics.isEmpty)
      // The prelude's dynamic `fs` would also accept a member missing from Library.
      session.fs.write(source, session.fs.read(source).replace("fs.answer", "fs.missing"))
      val errors = analyzer.analyze(source).diagnostics.flatMap(_.diagnostics)
      assert(errors.exists(_.kind is Diagnostic.Kind.Error), errors.map(_.theMsg))

  test("outline ranges use one-based coordinates at line starts, inside lines and at EOF"):
    withSession: (session, dir) =>
      val source = dir / "Ranges.mls"
      val text = "#lang(0.3.x)\n\nval Ranges = 1\n"
      session.fs.write(source, text)
      val root = new analysis.Analyzer(using session).analyze(source).root.get
      assert(root.range.contains(analysis.SourceRange(source.toString, 0, text.length, 1, 1, 4, 1)))
      val value = child(root, "Ranges")
      assert(value.range.contains(analysis.SourceRange(source.toString, text.indexOf("val"), text.length - 1, 3, 1, 3, 15)))
      val start = text.indexOf("Ranges")
      assert(value.selectionRange.contains(analysis.SourceRange(source.toString, start, start + 6, 3, 5, 3, 11)))

  test("analysis groups the diagnostics of an imported source under that source"):
    withSession: (session, dir) =>
      val dependency = dir / "BrokenDependency.mls"
      val importer = dir / "DependencyImporter.mls"
      session.fs.write(dependency, "#lang(0.3.x)\nval BrokenDependency = missingName\n")
      session.fs.write(importer,
        """|#lang(0.3.x)
           |import "./BrokenDependency.mls"
           |val DependencyImporter = BrokenDependency
           |""".stripMargin)
      val document = new analysis.Analyzer(using session).analyze(importer)
      // The offsets of these diagnostics index into the dependency, so an editor
      // that marked them in the importer would underline unrelated text.
      assert(document.diagnostics.map(_.path) === (dependency.toString :: Nil))
      assert(document.diagnostics.flatMap(_.diagnostics).map(_.theMsg) === ("Name not found: missingName" :: Nil))

  test("analysis and compilation each report a shared import's diagnostics once, even on cache hits"):
    withSession: (session, dir) =>
      given CompilerCtx = session
      val leaf = dir / "Leaf.mls"
      val main = dir / "Main.mls"
      session.fs.write(leaf, "#lang(0.3.x)\nval Leaf = missingInLeaf\n")
      session.fs.write(dir / "Left.mls", "#lang(0.3.x)\nimport \"./Leaf.mls\"\nval Left = Leaf\n")
      session.fs.write(dir / "Right.mls", "#lang(0.3.x)\nimport \"./Leaf.mls\"\nval Right = Leaf\n")
      session.fs.write(main,
        "#lang(0.3.x)\nimport \"./Left.mls\"\nimport \"./Right.mls\"\nval Main = [Left, Right]\n")
      def check(groups: Ls[analysis.FileDiagnostics]): Unit =
        assert(groups.map(_.path) === (leaf.toString :: Nil))
        assert(groups.head.diagnostics.map(_.theMsg) === ("Name not found: missingInLeaf" :: Nil))
      val analyzer = new analysis.Analyzer
      check(analyzer.analyze(main).diagnostics)
      // The second analysis finds the dependency in the session's cache. An editor replaces the
      // diagnostics it shows with those of the latest analysis, which must therefore repeat them.
      check(analyzer.analyze(main).diagnostics)
      // Compiling the same file must see the error even if analysis built both importers first.
      val collector = new analysis.FileDiagnostics.Collector
      MLsCompiler(collector.raiseFor).compileModule(main)
      check(collector.result)
      check(analyzer.analyze(main).diagnostics)
