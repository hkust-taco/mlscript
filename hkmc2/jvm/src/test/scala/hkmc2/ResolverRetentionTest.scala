package hkmc2
package semantics

import org.scalatest.funsuite.AnyFunSuite
import java.lang.reflect.Modifier
import scala.collection.mutable
import scala.jdk.CollectionConverters.*

import hkmc2.utils.*, shorthands.*
import io.PlatformPath.given


/** Diff tests cannot observe whether a completed artifact keeps its compilation
  * session alive. Walk strong references instead of relying on GC timing, and
  * report a retaining path when the lifetime contract is violated.
  */
class ResolverRetentionTest extends AnyFunSuite:
  private final class DiagnosticCollector:
    val diagnostics = mutable.ArrayBuffer.empty[Diagnostic]
    def report(diagnostic: Diagnostic): Unit = diagnostics += diagnostic

  private def fields(value: AnyRef): Iterator[(Str, AnyRef)] =
    def from(cls: Class[?]): Iterator[(Str, AnyRef)] =
      if cls == null || cls == classOf[Object] then Iterator.empty
      else
        val own = cls.getDeclaredFields.iterator.filterNot(field => Modifier.isStatic(field.getModifiers)).flatMap: field =>
          if field.trySetAccessible() then Option(field.get(value)).iterator.map(field.getName -> _)
          else Iterator.empty
        own ++ from(cls.getSuperclass)
    from(value.getClass)

  private def children(value: AnyRef): Iterator[(Str, AnyRef)] = value match
    case value if value.getClass.getName.startsWith("hkmc2.") || value.getClass.getName.startsWith("scala.") => fields(value)
    case entries: scala.collection.Map[?, ?] => entries.iterator.zipWithIndex.flatMap:
      case ((key: AnyRef, item: AnyRef), index) => Iterator(s"key[$index]" -> key, s"value[$index]" -> item)
      case _ => Iterator.empty
    case entries: java.util.Map[?, ?] => entries.entrySet.iterator.asScala.zipWithIndex.flatMap:
      case (entry, index) => Iterator(s"key[$index]" -> entry.getKey, s"value[$index]" -> entry.getValue).collect:
        case (name, item: AnyRef) => name -> item
    case array: Array[?] => array.iterator.zipWithIndex.collect:
      case (item: AnyRef, index) => s"[$index]" -> item
    case entries: Iterable[?] => entries.iterator.zipWithIndex.collect:
      case (item: AnyRef, index) => s"[$index]" -> item
    case product: Product => product.productIterator.zipWithIndex.collect:
      case (item: AnyRef, index) => s"_$index" -> item
    case _ => Iterator.empty

  private case class Counts(hosts: Int, listeners: Int, candidates: Int)

  // Include compiler lambdas and synthetic outer pointers, and use identity even
  // for value classes, equal syntax trees, and collections with shared storage.
  private def inspect(root: AnyRef, state: NewResolverState, consumers: Elaborator.State*): Counts =
    val parents = new java.util.IdentityHashMap[AnyRef, (AnyRef, Str)]
    val pending = mutable.Queue(root)
    parents.put(root, (root, "artifact"))
    def path(value: AnyRef): Str =
      val (parent, name) = parents.get(value)
      if value eq root then name
      else s"${path(parent)}.$name(${value.getClass.getSimpleName})"
    var hosts, listeners, candidates = 0
    while pending.nonEmpty do
      val value = pending.dequeue()
      value match
        case _: Elaborator | _: CompilerCtx | _: CompilerCtx.Request | _: CompilerCtx.BuildRecorder |
            _: Diagnostic.Reporter | _: DiagnosticCollector | _: InterfaceExposure | _: SourceDeclarations | _: codegen.Erasure =>
          fail(s"Retained compilation service at ${path(value)}")
        case _: ResolutionWorkspace | _: ResolutionWorkspace.Memo[?, ?] | _: ResolutionWorkspace.PendingDependencies | _: DeclaredType.References |
            _: TraceLogger | _: ImplicitNamespaces | _: ResolvedValues | _: ResolvedValues.Snapshot | _: DiscoveredFields =>
          fail(s"Retained temporary resolution data at ${path(value)}")
        case block: Term.Blk if block.resolvedFields.nonEmpty =>
          fail(s"Retained field discovery results at ${path(value)}")
        case unit: Elaborator.State if consumers.exists(_ eq unit) =>
          fail(s"Retained downstream consumer at ${path(value)}")
        case data: Publisher.Data[?] if data.owner eq state =>
          hosts += 1
          listeners += data.listeners.size
          candidates += data.shapes.size
        case _ => ()
      children(value).foreach: (name, child) =>
        if child != null && !parents.containsKey(child) then
          parents.put(child, (value, name))
          pending.enqueue(child)
    Counts(hosts, listeners, candidates)

  test("the shared lightweight placeholder cannot keep the first compilation alive"):
    val owner = new Elaborator.State
    val state = owner.newResolverState
    given context: ResolutionContext = state.context
    Term.Missing.addShapeListener(_ => ())
    context.completeBlock(Term.Missing)
    state.finish()
    inspect(Term.Missing, state, owner)

  test("cache hits and re-exports preserve inference without retaining compilation services"):
    val cctx = TestFolders.compilerCtx(os.pwd)
    given DebugPrinter = new DebugPrinter()
    val trace = TraceLogger.silent
    val collector = new DiagnosticCollector
    given Raise = collector.report
    val preludeSink = new DiagnosticCollector
    val pre = cctx.getPrelude(cctx.paths.preludeFile)(using trace, preludeSink.report)
    assert(pre eq cctx.getPrelude(cctx.paths.preludeFile)(using trace, preludeSink.report))
    assert(preludeSink.diagnostics.isEmpty)
    val prelude = pre.ctx
    val dir = os.temp.dir(prefix = "resolver-retention-")
    def build(name: Str, code: Str) =
      val file = dir / s"$name.mls"
      os.write(file, "#lang(0.3.x, strictResolution: true)\n" + code)
      val result = cctx.getElaboratedBlock(file, prelude)(using trace, summon[Raise])
      val messages = collector.diagnostics.iterator.map(_.theMsg).toList
      assert(messages.size == (if name == "Bad" then 1 else 0), messages)
      collector.diagnostics.clear()
      assert(result eq cctx.getElaboratedBlock(file, prelude)(using trace, summon[Raise]))
      assert(collector.diagnostics.iterator.map(_.theMsg).toList == messages)
      collector.diagnostics.clear()
      result

    val initial = inspect(pre, pre.state.newResolverState)
    val library = build("Library",
      """module Library {
        |  class Item(val value: Int)
        |  class Cell {
        |    mut val amount: Int = 0
        |    fun add(x) = set amount = amount + x
        |  }
        |  private val record = mut {item: 1}
        |  fun copied() = mut {...record}
        |  private fun forward[A](value: A) = value
        |  fun captured[A](value: A) = () => forward(value)
        |  fun annotated(callback: Int -> Int): Int = callback(1)
        |  fun rest(...values: Array[Int]): Int = values.length
        |  type Preferred[A] = A
        |  module Preferred { val Pick = Item(2) }
        |  class Box[A](val value: A)
        |  fun boxed(value: Box[Preferred[Item]]): Int = value.value.value
        |  open class Extensible { open fun increment(value: Int): Int = value + 1 }
        |  @annotations.bufferable
        |  class Buffered { fun read(): Int = 1 }
        |}""".stripMargin)
    val before = inspect(library, library.state.newResolverState)
    val middle = build("Middle",
      """import "./Library.mls"
        |module Middle {
        |  fun call[A](x: A) = Library.captured(x)
        |  fun boxed(): Int = Library.boxed(Library.Box(.Pick))
        |  class Extended extends Library.Extensible {
        |    override fun increment(value) = value + 2
        |  }
        |  fun read(): Int = Library.Buffered.read(null, 0)()
        |  fun change(cell: Library.Cell) = cell.add(1)
        |}""".stripMargin)
    val exported = inspect(middle, middle.state.newResolverState)
    val first = build("First",
      """import "./Middle.mls"
        |module First { fun use(): Int = Middle.call(1)() }""".stripMargin)
    val second = build("Second",
      """import "./Middle.mls"
        |module Second { fun use(): Str = Middle.call("test")() }""".stripMargin)
    val pattern = build("Patterns",
      """module Patterns {
        |  class Color
        |  module Color {
        |    object Red extends Color
        |    object Green extends Color
        |  }
        |  fun name(c: Color) = if c is
        |    Red then "red"
        |    .Green then "green"
        |    else "other"
        |  fun paint(c: Color) = name(c)
        |  fun both() = [paint(Red), paint(Green)]
        |}""".stripMargin)
    inspect(pattern, pattern.state.newResolverState)
    // An import can populate the cache before a direct request asks for
    // diagnostics. Neither state may retain the compiler that built it.
    val checkedFile = dir / "Checked.mls"
    os.write(checkedFile,
      """#lang(0.3.x, strictResolution: true, typeCheck: TypeChecking())
        |module Checked {
        |  pattern One = 1
        |  fun pick(x) = if x is One then 1 else 0
        |  fun wrong(): 1 = 2
        |}""".stripMargin)
    val client = build("Client",
      """import "./Checked.mls"
        |module Client { fun use() = Checked.pick(1) }""".stripMargin)
    val checked = cctx.getElaboratedBlock(checkedFile, prelude)(using trace, summon[Raise])
    inspect(checked, checked.state.newResolverState, client.state)
    val diagnostics = checked.typeDiagnostics.map(_.theMsg)
    assert(diagnostics.size == 1 && diagnostics.head.contains("Type error"), diagnostics)
    inspect(checked, checked.state.newResolverState, client.state)
    val bad = build("Bad", "module Bad { fun missing(x: Nonexistent) = x }")
    inspect(bad, bad.state.newResolverState)
    inspect(first, first.state.newResolverState, second.state)
    inspect(second, second.state.newResolverState, first.state)
    assert(inspect(middle, middle.state.newResolverState, first.state, second.state) == exported)
    assert(inspect(library, library.state.newResolverState, middle.state, first.state, second.state) == before)
    assert(inspect(pre, pre.state.newResolverState, library.state, middle.state, bad.state) == initial)
