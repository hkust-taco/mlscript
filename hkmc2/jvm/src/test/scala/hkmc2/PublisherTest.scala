package hkmc2

import org.scalatest.funsuite.AnyFunSuite
import scala.collection.mutable.ArrayBuffer

import hkmc2.utils.*, shorthands.*
import hkmc2.semantics.{Elaborator, ResolutionContext, Term, VarSymbol, DynShape, OpaqueTypeShape, TermShape}


class PublisherTest extends AnyFunSuite:
  private class IntHost extends Host[Int]:
    def showDbg(using DebugPrinter): String = "integer shapes"
    def publish(shape: Int)(using ResolutionContext): Unit =
      if currentShapes.add(shape) then notifyShapeListeners(shape)

  // Diff tests cannot observe graph-copy growth or exercise a publisher whose
  // own equality compares values. Completion and imports must distinguish hosts
  // independently of that equality, and reuse their private copies afterwards.
  test("equal publishers have independent completion and bounded private copies"):
    case class EqualHost(name: String) extends IntHost
    given source: ResolutionContext = new Elaborator.State().newResolverState.context
    val first = EqualHost("same")
    first.publish(1)
    source.completeBlock(Term.UnitVal())
    val second = EqualHost("same")
    assert(first == second)
    assert(!source.canResolve(first))
    assert(source.canResolve(second))
    second.publish(2)
    source.completeBlock(Term.UnitVal())
    assert(!source.canResolve(second))
    val consumer = new Elaborator.State().newResolverState.context
    for context <- source :: consumer :: Nil do
      // Checking write permission across a block or import boundary must
      // not copy any of the publisher's candidates or listeners.
      assert(!context.canResolve(first))
      assert(!context.canResolve(second))
      assert(context.copiedHostCount == 0)
      val left = first.inferenceHost(using context)
      val right = second.inferenceHost(using context)
      assert(!(left eq right))
      (1 to 1000).foreach: _ =>
        assert(first.inferenceHost(using context) eq left)
        assert(second.inferenceHost(using context) eq right)
      assert(context.copiedHostCount == 2)
    first.publish(3)
    second.publish(4)(using consumer)
    assert(first.shapes.toList == List(1))
    assert(second.shapes.toList == List(2))
    assert(first.currentShapes.toList == List(1, 3))
    assert(second.currentShapes.toList == List(2))
    assert(first.currentShapes(using consumer).toList == List(1))
    assert(second.currentShapes(using consumer).toList == List(2, 4))

  test("empty copies accept independent publications and replay a reentrant subscription once"):
    given owner: ResolutionContext = new Elaborator.State().newResolverState.context
    val host = new IntHost
    val consumer = new Elaborator.State().newResolverState.context
    val received = ArrayBuffer.empty[Int]
    host.inferenceHost.observe: _ =>
      host.subscribeToShapes(received += _)
    val copy = host.inferenceHost(using consumer)
    host.publish(1)
    copy.publish(2)(using consumer)
    assert(received.toList == List(1))
    assert(host.shapes.toList == List(1))
    assert(copy.shapes.toList == List(2))

  test("copies and renamings keep their portable key when a singleton gains a distinct value"):
    given ResolutionContext = new Elaborator.State().newResolverState.context
    val byParity = new CandidateKey[Int]:
      def apply(value: Int)(using ResolutionContext): Any =
        // Only mapFrom's portable key is available for the rewritten value.
        assert(value != 2, "Promotion must reuse the key supplied during renaming")
        value % 2
    val source = Candidates[Int](summon)
    source.add(1)
    source.add(3)
    val renamed = Candidates[Int](byParity)
    renamed.mapFrom(source)(_ + 1, _ % 2)
    val copied = Candidates[Int](byParity)
    copied.copyFrom(renamed)
    val before = copied.snapshot
    assert(!copied.add(6))
    assert(copied.add(3))
    assert(!copied.add(5))
    assert(!copied.add(8))
    assert(before.toList == List(2))
    assert(copied.toList == List(2, 3))
    assert(renamed.single == Some(2))
    val drained = ArrayBuffer.empty[Int]
    renamed.foreachGrowing: value =>
      drained += value
      renamed.add(value + 1)
    assert(drained.toList == List(2, 3))

  test("candidate iteration distinguishes a snapshot from draining appended values"):
    given ResolutionContext = new Elaborator.State().newResolverState.context
    val candidates = Candidates[Int](summon)
    candidates.add(1)
    val snapshot = candidates.snapshot
    candidates.add(2)
    assert(snapshot.toList == List(1))
    val visited = ArrayBuffer.empty[Int]
    candidates.foreach: value =>
      visited += value
      candidates.add(value + 2)
    assert(visited.toList == List(1, 2))
    visited.clear()
    candidates.foreachGrowing: value =>
      visited += value
      if value < 6 then candidates.add(value + 1)
    assert(visited.toList == List(1, 2, 3, 4, 5, 6))

  test("candidate snapshots stay exhausted when publication appends more values"):
    given ResolutionContext = new Elaborator.State().newResolverState.context
    val candidates = Candidates[Int](summon)
    val empty = candidates.snapshot
    candidates.add(1)
    assert(!empty.hasNext)
    intercept[NoSuchElementException](empty.next())
    val one = candidates.iterator
    candidates.add(2)
    assert(one.hasNext)
    assert(one.next() == 1)
    assert(!one.hasNext)
    candidates.add(3)
    assert(!one.hasNext)
    intercept[NoSuchElementException](one.next())

  test("candidate existence checks are bounded under publication and short-circuit"):
    given ResolutionContext = new Elaborator.State().newResolverState.context
    val candidates = Candidates[Int](summon)
    assert(!candidates.exists(_ => fail("An empty host has no candidates")))
    candidates.add(1)
    candidates.add(2)
    val visited = ArrayBuffer.empty[Int]
    val found = candidates.exists: value =>
      visited += value
      candidates.add(value + 2)
      value == 3
    assert(!found)
    assert(visited.toList == List(1, 2))
    visited.clear()
    assert(candidates.exists: value =>
      visited += value
      value == 2)
    assert(visited.toList == List(1, 2))

  test("subscribing during notification replays each shape exactly once"):
    given ResolutionContext = new Elaborator.State().newResolverState.context
    val host = new IntHost
    val original = ArrayBuffer.empty[Int]
    val added = ArrayBuffer.empty[Int]
    val last = ArrayBuffer.empty[Int]
    host.subscribeToShapes: shape =>
      original += shape
      if shape == 1 then host.subscribeToShapes(added += _)
    host.subscribeToShapes(last += _)
    host.publish(1)
    host.publish(2)
    assert(original.toList == List(1, 2))
    assert(added.toList == List(1, 2))
    assert(last.toList == List(1, 2))

  test("publishing during replay does not replay the newly published shape again"):
    given ResolutionContext = new Elaborator.State().newResolverState.context
    val host = new IntHost
    host.publish(1)
    host.publish(2)
    val received = ArrayBuffer.empty[Int]
    host.subscribeToShapes: shape =>
      received += shape
      if shape == 1 then host.publish(3)
    host.publish(4)
    assert(received.toList == List(1, 3, 2, 4))

  // A diff test cannot distinguish which graph and substitution a callback
  // received when the values themselves have no type parameters.
  test("replay and later deliveries use the listener's graph with the delivering activation"):
    given owner: Elaborator.State = new Elaborator.State
    val source = owner.newResolverState.context
    val consumer = new Elaborator.State().newResolverState.context
    val scheme = semantics.testResolution(Term.UnitVal())
    val parameter = VarSymbol(syntax.Tree.Ident("A"), mut = false)
    def activation(context: ResolutionContext): ResolutionContext =
      context.withInstances(context.instantiateTypeParameters(scheme, semantics.FlowSymbol.app(), parameter :: Nil, N))
    val registration = activation(source)
    val imported = activation(consumer)
    val host = new IntHost
    host.publish(1)(using source)
    val received = ArrayBuffer.empty[(Int, ResolutionContext)]
    val listener = ShapeListener.direct[Int]: value =>
      received += value -> summon[ResolutionContext]
      if value == 1 then host.publish(2)(using source)
    host.subscribeDirect(listener)(using registration)
    host.publish(3)(using imported)
    assert(received.toList == List(1 -> registration, 2 -> source, 3 -> imported.inGraph(source)))
    assert(host.currentShapes(using source).toList == List(1, 2))

  test("imported listeners route captured destinations through each consumer state"):
    val original = new Elaborator.State().newResolverState.context
    val first = new Elaborator.State().newResolverState.context
    val second = new Elaborator.State().newResolverState.context
    val source = new IntHost
    val target = new IntHost
    locally:
      given ResolutionContext = original
      // Include a cycle: each consumer must install a host copy before invoking
      // listeners that can immediately return to that same host.
      source.subscribeToShapes(target.publish)
      target.subscribeToShapes(source.publish)
      source.publish(1)
    val sourceListeners = source.shapeListeners.size
    val targetListeners = target.shapeListeners.size
    source.publish(2)(using first)
    source.publish(3)(using second)
    assert(source.currentShapes(using original).toList == List(1))
    assert(target.currentShapes(using original).toList == List(1))
    assert(target.currentShapes(using first).toList == List(1, 2))
    assert(target.currentShapes(using second).toList == List(1, 3))
    assert(source.shapeListeners.size == sourceListeners)
    assert(target.shapeListeners.size == targetListeners)

  test("imports lazily retain exporter-private inference on third-party hosts"):
    val declaration = new Elaborator.State().newResolverState.context
    val exporter = new Elaborator.State().newResolverState.context
    val consumer = new Elaborator.State().newResolverState.context
    val source = new IntHost
    val target = new IntHost
    source.publish(1)(using declaration)
    source.subscribeToShapes(target.publish)(using exporter)
    source.publish(2)(using exporter)
    source.publish(3)(using consumer)
    // Unrelated exporter state must not be copied merely to import this host.
    (1 to 1000).foreach: n =>
      val unrelated = new IntHost
      unrelated.publish(n)(using exporter)
    val exported = source.inferenceHost(using exporter)
    assert(consumer.copiedHostCount == 1)
    exported.publish(4)(using consumer)
    assert(source.currentShapes(using declaration).toList == List(1))
    assert(source.currentShapes(using exporter).toList == List(1, 2))
    assert(source.currentShapes(using consumer).toSet == Set(1, 3))
    assert(consumer.local(exported).shapes.toSet == Set(1, 2, 4))
    assert(target.currentShapes(using consumer).toSet == Set(1, 2, 4))
    assert(consumer.copiedHostCount == 3)
    assert(target.currentShapes(using exporter).toList == List(1, 2))

  test("re-exported listeners retain intermediate exporters' private destinations"):
    val declaration = new Elaborator.State().newResolverState.context
    val exporter = new Elaborator.State().newResolverState.context
    val middle = new Elaborator.State().newResolverState.context
    val consumer = new Elaborator.State().newResolverState.context
    val source = new IntHost
    val target = new IntHost
    val referencedTarget = new IntHost
    val reference = referencedTarget.inferenceHost(using declaration)
    locally:
      given ResolutionContext = declaration
      source.subscribeToShapes: shape =>
        target.publish(shape)
        reference.publish(shape)
    source.publish(1)(using declaration)
    source.publish(2)(using exporter)
    val exportedSource = source.inferenceHost(using exporter)
    val exportedTarget = target.inferenceHost(using exporter)
    val exportedReference = referencedTarget.inferenceHost(using exporter)
    exportedSource.publish(3)(using middle)
    val forwarded = middle.local(exportedSource)
    forwarded.publish(4)(using consumer)
    assert(source.currentShapes(using declaration).toList == List(1))
    assert(target.currentShapes(using exporter).toList == List(1, 2))
    assert(middle.local(exportedTarget).shapes.toList == List(1, 2, 3))
    assert(consumer.local(middle.local(exportedTarget)).shapes.toList == List(1, 2, 3, 4))
    assert(consumer.local(middle.local(exportedReference)).shapes.toList == List(1, 2, 3, 4))

  test("completing a block freezes its nodes while retaining symbol and elimination flow"):
    given owner: Elaborator.State = new Elaborator.State
    given state: ResolutionContext = owner.newResolverState.context
    val variable = new VarSymbol(new syntax.Tree.Ident("x"), mut = false)
    val use = Term.NewSel(Term.SimpleRef(variable)(S(new syntax.Tree.Ident("x"))),
      new syntax.Tree.Ident("value"), None)(semantics.FlowSymbol.sel("value"))
    use.hasDynamicTarget = true
    variable.subscribeToShapes: shape =>
      if use.currentShapes.add(shape) then use.notifyShapeListeners(shape)
    def publish(shape: TermShape)(using ResolutionContext): Unit =
      if variable.currentShapes.add(shape) then variable.notifyShapeListeners(shape)
    val before = DynShape()
    val after = OpaqueTypeShape(Term.UnitVal())(semantics.TypeInterfaceReason.Unavailable(Term.UnitVal()))
    publish(before)
    val originalListeners = use.shapeListeners.toVector
    state.completeBlock(use)
    publish(after)
    assert(variable.currentShapes.toSet == Set(before, after))
    assert(use.currentShapes.toSet == Set(before, after))
    assert(use.shapes.toSet == Set(before))
    assert(use.shapeListeners.toVector == originalListeners)
    intercept[AssertionError]:
      state.recordResolution(use, false)(use.tupleIndex = Some(0))
    assert(use.tupleIndex.isEmpty && use.hasDynamicTarget)
    // A new node in the same worksheet state is still open for resolution.
    val next = Term.UnitVal()
    next.inferenceHost
    assert(state.canResolve(next))
    state.recordResolution(use, true)(fail("An unchanged decision must not be written again"))

  test("temporary observers replay once, detach, and are not inherited by consumers"):
    given original: ResolutionContext = new Elaborator.State().newResolverState.context
    val host = new IntHost
    val observed = ArrayBuffer.empty[Int]
    val routed = ArrayBuffer.empty[Int]
    host.publish(1)
    host.subscribeToShapes(routed += _)
    val detach = host.inferenceHost.observe(observed += _)
    host.publish(2)
    val consumer = new Elaborator.State().newResolverState.context
    host.publish(3)(using consumer)
    assert(observed.toList == List(1, 2))
    assert(routed.toList == List(1, 2, 3))
    detach()
    host.publish(4)
    assert(observed.toList == List(1, 2))
    assert(routed.toList == List(1, 2, 3, 4))

  test("observer cancellation preserves notification order and cleans up a failed replay"):
    given ResolutionContext = new Elaborator.State().newResolverState.context
    val host = new IntHost
    val observed = ArrayBuffer.empty[Int]
    var cancel: () => Unit = () => fail("No value should replay on an empty host")
    cancel = host.inferenceHost.observe: value =>
      observed += value
      cancel()
    val listener: ShapeListener[Int] = value => observed += -value
    val remove = host.inferenceHost.observe(listener)
    host.inferenceHost.observe(listener)
    host.publish(1)
    remove()
    remove()
    intercept[IllegalArgumentException]:
      host.inferenceHost.observe(_ => throw new IllegalArgumentException)
    host.publish(2)
    assert(observed.toList == List(1, -1, -1, -2))

  test("unknown provenance is lazy and does not affect shape identity"):
    import semantics.{ShapeProvenance, UnknownValueShape, RecordShape}
    import Message.MessageContext
    var evaluated = 0
    def provenance = ShapeProvenance {
      evaluated += 1
      Nil
    }
    val source = Term.UnitVal()
    val first = UnknownValueShape(source, fromPublicInterface = false)(provenance)
    val second = UnknownValueShape(source, fromPublicInterface = false)(provenance)
    // Publication compares semantic keys; the witnesses remain distinct objects.
    given ResolutionContext = new Elaborator.State().newResolverState.context
    val candidates = Candidates[semantics.ShapeEvent](summon)
    assert(candidates.add(first))
    assert(!candidates.add(second))
    // A narrower payload must use the same semantic comparison policy.
    val terms = Candidates[TermShape](summon)
    assert(terms.add(first))
    assert(!terms.add(second))
    assert(RecordShape.Unknown(first) == RecordShape.Unknown(second))
    assert(evaluated == 0)
    first.provenance.diagnostic(msg"Operation failed", None)
    first.provenance.diagnostic(msg"Operation failed", None)
    assert(evaluated == 1)
    var noteEvaluated = 0
    val extended = first.provenance.via {
      noteEvaluated += 1
      msg"A deferred provenance step" -> None
    }
    assert(noteEvaluated == 0)
    extended.diagnostic(msg"Operation failed", None)
    extended.diagnostic(msg"Operation failed", None)
    assert(noteEvaluated == 1)
    assert(evaluated == 1)
