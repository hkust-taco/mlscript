package hkmc2
package utils

import scala.collection.mutable
import scala.collection.mutable.ArrayBuffer

import hkmc2.utils.*, shorthands.*
import hkmc2.semantics.{NewResolverState, ResolutionContext, Symbol}


type ShapeListener[-A] = A => ResolutionContext ?=> Unit

private[hkmc2] object ShapeListener:
  /** A listener that takes its payload and delivery context in one call. */
  type Direct[-A] = (A, ResolutionContext) => Unit

  /** Compile a contextual lambda into a single callback. Inlining the lambda
    * here avoids constructing a context function for every delivered value.
    * Pass a lambda or a stable listener, since evaluation occurs at delivery.
    */
  inline def direct[A](inline listener: ShapeListener[A]): Direct[A] =
    (shape, current) => listener(shape)(using current)

/** Equality policy chosen at the host's payload type, never by the collection. */
trait CandidateKey[-A]:
  def apply(value: A)(using ResolutionContext): Any

object CandidateKey:
  private object ByValue extends CandidateKey[Any]:
    def apply(value: Any)(using ResolutionContext): Any = value

  given [A]: CandidateKey[A] = ByValue

/** Distinct candidates in publication order. The index provides constant-time
  * deduplication; the append-only buffer permits bounded replay during callbacks.
  */
final class Candidates[A](key: CandidateKey[A]) extends Iterable[A]:
  // Most inference hosts retain zero or one candidate. Reserve enough space
  // for two in both collections, accounting for the hash table's load factor.
  private val keys = new mutable.HashSet[Any](4, 0.75)
  private val ordered = new ArrayBuffer[A](2)
  def add(candidate: A)(using ResolutionContext): Bool =
    val added = keys.add(key(candidate))
    if added then ordered += candidate
    added
  /** Copy a host's existing candidates with their portable semantic keys. This
    * also serves post-resolution syntax cloning, which has no inference context.
    */
  def copyFrom(other: Candidates[A]): Unit =
    assert(isEmpty, "Candidate copies must start with an empty host")
    keys ++= other.keys
    ordered ++= other.ordered
  /** A completed graph may be renamed without an inference context. The caller
    * supplies portable keys for the rewritten values, as in `copyFrom` above.
    */
  def mapFrom(other: Candidates[A])(f: A => A, portableKey: A => Any): Unit =
    assert(isEmpty, "Candidate copies must start with an empty host")
    other.foreach: candidate =>
      val value = f(candidate)
      if keys.add(portableKey(value)) then ordered += value
  override def size: Int = ordered.size
  override def knownSize: Int = ordered.size
  /** The sole candidate, if there is exactly one at the time of the query. */
  private[hkmc2] def single: Opt[A] = if ordered.size == 1 then S(ordered(0)) else N
  /** The candidates present when iteration starts. */
  def snapshot: Iterator[A] =
    val limit = ordered.size
    new Iterator[A]:
      private var index = 0
      def hasNext: Bool = index < limit
      def next(): A =
        if !hasNext then throw new NoSuchElementException("next on empty candidate iterator")
        val value = ordered(index)
        index += 1
        value
  def iterator: Iterator[A] = snapshot
  // Callbacks can publish into this buffer. Capture the initial bound for every
  // ordinary traversal, so publication delivers new candidates only once.
  override def foreach[U](f: A => U): Unit = foreachInitial(f)
  private[utils] inline def foreachInitial[U](inline f: A => U): Unit =
    val limit = ordered.size
    var index = 0
    while index < limit do
      f(ordered(index))
      index += 1
  override def exists(p: A => Bool): Bool =
    val limit = ordered.size
    var index = 0
    while index < limit do
      if p(ordered(index)) then return true
      index += 1
    false
  /** Also visits candidates appended by `f`. */
  def foreachGrowing[U](f: A => U): Unit =
    var i = 0
    while i < ordered.size do
      f(ordered(i))
      i += 1
  override def toString: Str = ordered.mkString("{", ", ", "}")

object Publisher:
  import ShapeListener.{Direct, direct}
  private[hkmc2] final class Data[A](key: CandidateKey[A]):
    private[hkmc2] var owner: NewResolverState | Null = null
    private[hkmc2] var completed = false
    def isOpenIn(state: NewResolverState): Bool = (owner eq state) && !completed
    // Even unused syntax owns a host. Reserving the default 16 slots in each
    // buffer wastes space across a cached unit. Most hosts have at most two
    // listeners, and interface exposure usually needs at most one observer.
    val listeners = new ArrayBuffer[Direct[A]](2)
    val shapes: Candidates[A] = Candidates(key)
    // Observers belong to this pass and never travel to a copied graph. An
    // immutable snapshot lets a callback detach while others are being notified.
    private var observers = Vector.empty[Direct[A]]
    inline def observe(inline listener: ShapeListener[A])(using ResolutionContext): () => Unit =
      observeDirect(direct(listener))
    private def observeDirect(listener: Direct[A])(using state: ResolutionContext): () => Unit =
      val data = state.local(this)
      // Two registrations of the same listener have independent lifetimes.
      val registration: Direct[A] = (shape, current) => listener(shape, current)
      data.observers :+= registration
      def detach(): Unit =
        val index = data.observers.indexWhere(_ eq registration)
        if index >= 0 then data.observers = data.observers.patch(index, Nil, 1)
      try data.shapes.foreachInitial(shape => registration(shape, state))
      catch
        case error: Throwable =>
          detach()
          throw error
      () => detach()
    def copy(state: NewResolverState): Data[A] =
      val result = new Data[A](key)
      result.owner = state
      // Preserve intermediate exporters' private graph nodes as well as the
      // listener's original registration graph when this host is re-exported.
      val origin = owner
      listeners.foreach: listener =>
        result.listeners += ((shape, current) =>
          listener(shape, if origin == null then current else current.inGraph(origin.context)))
      result.shapes.copyFrom(shapes)
      result

    def publish(shape: A)(using state: ResolutionContext): Unit =
      val data = state.local(this)
      if data.shapes.add(shape) then data.notify(shape)
    def notify(shape: A)(using current: ResolutionContext): Unit =
      // Appended listeners receive this candidate through replay.
      val count = listeners.size
      val observed = observers
      var i = 0
      while i < count do
        listeners(i)(shape, current)
        i += 1
      i = 0
      while i < observed.size do
        observed(i)(shape, current)
        i += 1
    def subscribe(listener: ShapeListener[A])(using origin: ResolutionContext): Unit =
      register(origin.local(this), direct(listener), replay = true)

  /** Attach a listener to the local host selected by the caller. A raw
    * data reference needs origin.local first. A publisher's inferenceHost
    * already performed that lookup.
    */
  private[utils] inline def register[A](data: Data[A], inline listener: Direct[A], inline replay: Bool)
      (using origin: ResolutionContext): Unit =
    // Keep this adapter on the companion. Inlining a method on Data makes
    // Scala capture that host for access to inGraph in every copied listener.
    // Bind the graph at registration. Each publication supplies its own
    // activation, including when the listener runs in an importing unit.
    val bound: Direct[A] = (shape, current) => listener(shape, current.inGraph(origin))
    data.listeners += bound
    // Install before replay so a reentrant publication reaches the listener.
    // The graph adapter is the identity in the registration context.
    if replay then data.shapes.foreachInitial(shape => bound(shape, origin))

trait Publisher[A](using key: CandidateKey[A]):
  private[hkmc2] val originalData = new Publisher.Data[A](key)
  // Syntax nodes do not all carry an elaborator owner. Bind their original host
  // on first use; subsequent consumers only mutate copies in their own state.
  private[hkmc2] def initialData(state: NewResolverState): Publisher.Data[A] =
    val foreignSymbol = this match
      case symbol: Symbol => !state.isOwnedSym(symbol)
      case _ => false
    if originalData.owner == null && !foreignSymbol then originalData.owner = state
    originalData

  private[hkmc2] def shapeListeners: ArrayBuffer[ShapeListener.Direct[A]] = originalData.listeners
  private[hkmc2] def inferenceHost(using state: ResolutionContext): Publisher.Data[A] = state.data(this)
  private[hkmc2] def addShapeListener(listener: ShapeListener[A])(using origin: ResolutionContext): Unit =
    Publisher.register(inferenceHost, ShapeListener.direct(listener), replay = false)
  private[hkmc2] def addDirect(listener: ShapeListener.Direct[A])(using ResolutionContext): Unit =
    Publisher.register(inferenceHost, listener, replay = false)

  private[hkmc2] def currentShapes(using state: ResolutionContext): Candidates[A] =
    state.data(this).shapes
  private[hkmc2] def shapes: Candidates[A] = originalData.shapes

  private[hkmc2] def notifyShapeListeners(shape: A)(using ResolutionContext): Unit =
    inferenceHost.notify(shape)

trait Host[A](using CandidateKey[A]) extends Publisher[A]:
  private[hkmc2] def subscribeToShapes(listener: ShapeListener[A])(using ResolutionContext): Unit =
    Publisher.register(inferenceHost, ShapeListener.direct(listener), replay = true)
  private[hkmc2] def subscribeDirect(listener: ShapeListener.Direct[A])(using ResolutionContext): Unit =
    Publisher.register(inferenceHost, listener, replay = true)
  private[hkmc2] def replayShapes(listener: ShapeListener.Direct[A])(using current: ResolutionContext): Unit =
    currentShapes.foreachInitial(shape => listener(shape, current))
  def showDbg(using DebugPrinter): Str


