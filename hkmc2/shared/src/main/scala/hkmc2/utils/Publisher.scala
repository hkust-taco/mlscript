package hkmc2
package utils

import scala.collection.mutable
import scala.collection.mutable.ArrayBuffer

import hkmc2.utils.*, shorthands.*
import hkmc2.semantics.{NewResolverState, ResolutionContext, Symbol}


type ShapeListener[-A] = A => ResolutionContext ?=> Unit

/** Equality policy chosen at the host's payload type, never by the collection. */
trait CandidateKey[A]:
  def apply(value: A)(using ResolutionContext): Any

object CandidateKey:
  given [A]: CandidateKey[A] with
    def apply(value: A)(using ResolutionContext): Any = value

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
  override def foreach[U](f: A => U): Unit =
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
  private[hkmc2] final class Data[A](key: CandidateKey[A]):
    private[hkmc2] var owner: NewResolverState | Null = null
    private[hkmc2] var completed = false
    def isOpenIn(state: NewResolverState): Bool = (owner eq state) && !completed
    // Even unused syntax owns a host. Reserving the default 16 slots in each
    // buffer wastes space across a cached unit. Most hosts have at most two
    // listeners, and interface exposure usually needs at most one observer.
    val listeners = new ArrayBuffer[ShapeListener[A]](2)
    val shapes: Candidates[A] = Candidates(key)
    // Observers belong to this pass and never travel to a copied graph. An
    // immutable snapshot lets a callback detach while others are being notified.
    private var observers = Vector.empty[ShapeListener[A]]
    def observe(listener: ShapeListener[A])(using state: ResolutionContext): () => Unit =
      val data = state.local(this)
      // Two registrations of the same listener have independent lifetimes.
      val registration: ShapeListener[A] = shape => listener(shape)
      data.observers :+= registration
      def detach(): Unit =
        val index = data.observers.indexWhere(_ eq registration)
        if index >= 0 then data.observers = data.observers.patch(index, Nil, 1)
      try data.replay(registration)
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
        result.listeners += (shape => (current: ResolutionContext) ?=>
          listener(shape)(using if origin == null then current else current.inGraph(origin.context)))
      result.shapes.copyFrom(shapes)
      result

    def publish(shape: A)(using state: ResolutionContext): Unit =
      val data = state.local(this)
      if data.shapes.add(shape) then data.notify(shape)
    def notify(shape: A)(using ResolutionContext): Unit =
      // Appended listeners receive this candidate through replay.
      val count = listeners.size
      val observed = observers
      var i = 0
      while i < count do
        listeners(i)(shape)
        i += 1
      observed.foreach[Unit](_(shape))
    def addListener(listener: ShapeListener[A])(using origin: ResolutionContext): Unit =
      origin.local(this).listeners +=
        (shape => (current: ResolutionContext) ?=> listener(shape)(using current.inGraph(origin)))
    def replay(listener: ShapeListener[A])(using state: ResolutionContext): Unit =
      val candidates = state.local(this).shapes
      // Apply the contextual listener, rather than discard a contextual thunk.
      candidates.foreach[Unit](shape => listener(shape))
    def subscribe(listener: ShapeListener[A])(using ResolutionContext): Unit =
      addListener(listener)
      replay(listener)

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

  private[hkmc2] def shapeListeners: ArrayBuffer[ShapeListener[A]] = originalData.listeners
  private[hkmc2] def inferenceHost(using state: ResolutionContext): Publisher.Data[A] = state.data(this)
  private[hkmc2] def addShapeListener(listener: ShapeListener[A])(using origin: ResolutionContext): Unit =
    inferenceHost.addListener(listener)

  private[hkmc2] def currentShapes(using state: ResolutionContext): Candidates[A] =
    state.data(this).shapes
  private[hkmc2] def shapes: Candidates[A] = originalData.shapes

  private[hkmc2] def notifyShapeListeners(shape: A)(using ResolutionContext): Unit =
    inferenceHost.notify(shape)

trait Host[A](using CandidateKey[A]) extends Publisher[A]:
  private[hkmc2] def subscribeToShapes(listener: ShapeListener[A])(using ResolutionContext): Unit =
    addShapeListener(listener)
    replayShapes(listener)
  private[hkmc2] def replayShapes(listener: ShapeListener[A])(using ResolutionContext): Unit =
    inferenceHost.replay(listener)
  def showDbg(using DebugPrinter): Str


