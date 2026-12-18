package hkmc2
package semantics

import scala.collection.mutable
import scala.collection.immutable.BitSet

import hkmc2.utils.*, shorthands.*
import TupleShape.Fixed
import TupleLayout.Arity


/** An immutable nondeterministic automaton over deferred tuple fields.
  * A pair of states denotes all finite paths between them. A labelled edge
  * consumes one position, an epsilon edge consumes none. Empty paths count.
  * Splitting a tuple restricts the endpoints, so the same graph has at most
  * n² distinct residuals, even when the language is infinite.
  */
private[semantics] object TupleAutomaton:
  // An opaque spread has a loop and an exit. Its loop can satisfy a position,
  // but its length alone cannot establish an arity error in either direction.
  private final case class Edge(from: Int, to: Int, field: Opt[Fixed], opaque: Bool)

  /** Build a graph in one orientation. Reversing all arcs and exchanging the
    * endpoints converts a prefix recursion into the corresponding suffix recursion. */
  final class Builder:
    val start = 0
    private var size = 1
    private val edges = Vector.newBuilder[Edge]
    def state(): Int =
      size += 1
      size - 1
    def connect(from: Int, to: Int, fields: Iterator[Fixed]): Unit =
      var current = from
      while fields.hasNext do
        val field = fields.next()
        val next = if fields.hasNext then state() else to
        edges += Edge(current, next, S(field), false)
        current = next
      if current != to then edges += Edge(current, to, N, false)

    /** Concatenate one operand. Give every occurrence fresh states so that
      * leaving a shared operand cannot jump to another occurrence's suffix. */
    def append(from: Int, layout: TupleLayout, transfer: Fixed => Fixed): Int = layout match
      case TupleLayout.Linear(segments) =>
        var current = from
        segments.foreach: segment =>
          val next = state()
          val field = S(transfer(segment.element))
          segment match
            case _: Fixed => edges += Edge(current, next, field, false)
            case _: TupleShape.Unknown =>
              edges += Edge(current, current, field, true)
              edges += Edge(current, next, N, true)
          current = next
        current
      case path: Paths =>
        val ids = mutable.Map.empty[Int, Int]
        def copy(id: Int): Int = ids.getOrElseUpdate(id, state())
        edges += Edge(from, copy(path.start), N, false)
        path.liveEdges.foreach: edge =>
          edges += Edge(copy(edge.from), copy(edge.to), edge.field.map(f => transfer(path.view(f))), edge.opaque)
        // Keep cycles at the operand's final state separate from later loops.
        val next = state()
        edges += Edge(copy(path.end), next, N, false)
        next
    def paths(end: Int): Paths = graph(false).paths(start, end)
    def graph(reverse: Bool): Graph =
      val arcs = edges.result()
      new Graph(size, if reverse then arcs.map(e => e.copy(from = e.to, to = e.from)) else arcs)

  final class Graph private[TupleAutomaton] (val size: Int, edges: Vector[Edge]):
    private[TupleAutomaton] val forward = new Direction(edges)
    private[TupleAutomaton] val backward = new Direction(edges.map(e => e.copy(from = e.to, to = e.from)))
    def paths(start: Int, end: Int): Paths = Paths(this, start, end, TypeSubstitution.empty)

  /** The same traversal serves both ends of a tuple. Consume a position by
    * passing through epsilon edges before the labelled edge. Stopping directly
    * after the label gives a single cut even across long epsilon chains. */
  private final class Direction(edges: Vector[Edge]):
    private val outgoing = edges.groupBy(_.from)
    def arcs(states: BitSet): Iterator[Edge] =
      states.iterator.flatMap(s => outgoing.getOrElse(s, Vector.empty))
    def closure(seeds: BitSet, follow: Edge => Bool): BitSet =
      val pending = mutable.ArrayDeque.from(seeds)
      val seen = mutable.BitSet.fromSpecific(seeds)
      while pending.nonEmpty do
        outgoing.getOrElse(pending.removeHead(), Vector.empty).foreach: edge =>
          if !seen(edge.to) && follow(edge) then
            seen += edge.to
            pending.append(edge.to)
      BitSet.fromSpecific(seen)
    def reachable(from: Int): BitSet = closure(BitSet(from), _ => true)
    // A slice can end inside an opaque repetition. Even the zero-edge
    // path at that cut has an unknown length, since the loop may repeat.
    def opaqueAt(state: Int): Bool = outgoing.getOrElse(state, Vector.empty).exists(e => e.opaque && e.field.nonEmpty)
    def epsilon(states: BitSet): BitSet = closure(states, _.field.isEmpty)
    def labels(states: BitSet): Iterator[Edge] = arcs(epsilon(states)).filter(_.field.nonEmpty)
    def step(states: BitSet): BitSet = BitSet.fromSpecific(labels(states).map(_.to))

  /** A nonempty language of paths. Identity includes the graph and both
    * endpoints, independent of the sequence of slices used to reach them. */
  final case class Paths(graph: Graph, start: Int, end: Int, instances: TypeSubstitution) extends TupleLayout:
    import graph.{forward, backward}
    // Instantiating a slice cannot change the graph's identity. Rebuilding it
    // here would create a fresh key on each trip around a generic rest call.
    def instantiate(outer: TypeSubstitution): Paths =
      if outer.isEmpty then this else copy(instances = outer.withOverrides(instances))
    private[TupleAutomaton] def view(field: Fixed): Fixed = field.instantiate(instances)
    private lazy val reachable = forward.reachable(start)
    private lazy val finishing = backward.reachable(end)
    private[TupleAutomaton] def liveEdges: Iterator[Edge] = forward.arcs(reachable).filter(e => finishing(e.to))
    def fields: Iterator[Fixed] = liveEdges.flatMap(_.field).distinct.map(view)

    def at(index: Int): Ls[Fixed] =
      var states = BitSet(start)
      var count = index
      if count <= graph.size then
        while count > 0 && states.nonEmpty do
          states = forward.step(states)
          count -= 1
      else
        // A numeric projection can be much larger than the source. Square
        // the one-step relation to skip 2^i positions without walking them.
        var relation = Vector.tabulate(graph.size)(i => forward.step(BitSet(i)))
        def advance(front: BitSet): BitSet = front.foldLeft(BitSet.empty)((acc, s) => acc | relation(s))
        while count > 0 && states.nonEmpty do
          if (count & 1) != 0 then states = advance(states)
          count >>>= 1
          if count != 0 then relation = relation.map(advance)
      forward.labels(states).filter(e => finishing(e.to)).flatMap(_.field).distinct.map(view).toList

    def accepts(arity: Arity): Bool =
      var states = BitSet(start)
      var count = 0
      val limit = if arity.hasRest then arity.required else arity.leading
      while count < limit && states.nonEmpty do
        if count >= arity.required && forward.epsilon(states)(end) then return true
        states = forward.step(states)
        count += 1
      if arity.hasRest then states.exists(finishing) else forward.epsilon(states)(end)

    def mismatch(arity: Arity): Opt[(Int, Bool)] =
      var states = BitSet(start)
      var count = 0
      while count < arity.required && states.nonEmpty do
        val closed = forward.closure(states, e => e.field.isEmpty && !e.opaque)
        if closed(end) && !forward.opaqueAt(end) then return S((count, false))
        states = BitSet.fromSpecific(forward.arcs(closed).filter(e => e.field.nonEmpty && !e.opaque).map(_.to))
        count += 1
      if arity.hasRest then N else
        // Ignore every opaque repetition when proving a lower bound. One
        // witness suffices even if a productive cycle yields infinitely many.
        states = BitSet(start)
        count = 0
        while count <= arity.leading && states.nonEmpty do
          states = BitSet.fromSpecific(forward.labels(states).filterNot(_.opaque).map(_.to))
          count += 1
        if states.exists(finishing) then S((count, true)) else N

    def assign(source: Term, arity: Arity)(fieldAt: (Int, Fixed) => Unit, restAt: TupleLayout => Unit): Unit =
      // At each position intersect reachable prefixes with suffixes that
      // can finish a match. For an exact length this excludes fields on
      // longer alternatives even if they occur at the same numeric index.
      def positions(dir: Direction, rev: Direction, from: Int, to: Int, count: Int, reserved: Int,
          slot: Int => Int): BitSet =
        if count == 0 then return BitSet(from)
        var suffix = if arity.hasRest then rev.reachable(to) else rev.epsilon(BitSet(to))
        val valid = mutable.ArrayBuffer(suffix)
        val limit = if arity.hasRest then arity.required else arity.leading
        var i = 1
        // All leading slots can be optional. In that case the reserved
        // suffix alone has length 'limit', even at the first optional slot.
        while i < limit || i <= reserved do
          val next = rev.epsilon(rev.step(suffix))
          suffix = if !arity.hasRest && i <= arity.leading - arity.required then next | suffix else next
          valid += suffix
          i += 1
        var front = BitSet(from)
        i = 0
        while i < count && front.nonEmpty do
          val targets = valid((limit - i - 1).max(reserved))
          dir.labels(front).filter(e => targets(e.to)).flatMap(_.field).distinct.foreach(f => fieldAt(slot(i), view(f)))
          front = dir.step(front)
          i += 1
        front
      val left = positions(forward, backward, start, end, arity.leading, arity.trailing, identity)
      if arity.hasRest then
        val right = positions(backward, forward, end, start, arity.trailing, arity.leadingRequired,
          i => arity.leading + arity.trailing - i)
        if arity.leadingRequired < arity.leading &&
            accepts(Arity(arity.required, arity.leading + arity.trailing - 1, false, 0)) then
          restAt(TupleLayout.Linear(Nil))
        left.foreach: u =>
          val possible = forward.reachable(u)
          right.foreach: v =>
            if possible(v) then restAt(copy(start = u, end = v))
