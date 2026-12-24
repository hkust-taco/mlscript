package hkmc2
package semantics

import scala.collection.mutable

import hkmc2.utils.*, shorthands.*


/** The spread history of a tuple producer, independent of its remaining
  * positions and element types. Each edge records the context in which the
  * producer spread a particular input. A slice inherits the entire history,
  * including edges whose fields it has consumed.
  *
  * The resolver interns nonempty histories by producer and direct edges.
  * Each edge identifies the input producer even for an empty history.
  * Edges compare canonical children by identity, so hashing and equality
  * never expand the paths through a shared subgraph.
  */
private[semantics] final class TupleProvenance(val edges: Ls[TupleProvenance.Edge])
    extends IdentityEquality:
  /** Did a spread bring an input or capture of this pattern into the tuple?
    * A fixed spread in a recursive pattern's base case can be independent of
    * the pattern. Only a path entering its boundary warrants widening.
    */
  def spreadsFrom(boundary: ResolutionBoundary)(using ResolutionContext): Bool =
    edges.nonEmpty && rctx.state.workspace.tupleSpreadDependencies.getOrElseUpdate((this, boundary),
      edges.exists(edge => edge.marks.hasEntry(boundary) || edge.input.spreadsFrom(boundary)))

  /** Whether the same producer already occurs as an input in this context.
    * Prefixing such an input repeatedly could generate unboundedly many
    * layouts. The marks distinguish separate uses of the same producer.
    */
  def containsSpread(source: Term, marks: Marks): Bool =
    // Single spreads form chains. Allocate a visited set only at a fork,
    // where multiple paths can lead to the same subgraph. The query is
    // local so a chain of n producers retains no quadratic reachability table.
    def matches(edge: TupleProvenance.Edge): Bool =
      (edge.source is source) && edge.marks == marks
    @scala.annotation.tailrec def chain(node: TupleProvenance): Bool = node.edges match
      case Nil => false
      case edge :: Nil => matches(edge) || chain(edge.input)
      case _ =>
        val seen = mutable.Set.empty[TupleProvenance]
        val work = mutable.ArrayDeque.empty[TupleProvenance]
        work.append(node)
        while work.nonEmpty do
          var rest = work.removeLast().edges
          while rest.nonEmpty do
            val edge = rest.head
            if matches(edge) then return true
            if edge.input.edges.nonEmpty && seen.add(edge.input) then work.append(edge.input)
            rest = rest.tail
        false
    chain(this)

private[semantics] object TupleProvenance:
  final case class Edge(source: Term, input: TupleProvenance, marks: Marks)
  val empty = new TupleProvenance(Nil)

  /** Extract direct spread edges from an ordinary tuple or inherit the
    * original history of a rest view. All leaves share the empty history.
    */
  def apply(source: Term, elements: Ls[TupleShape.Element])(using ResolutionContext): TupleProvenance =
    @scala.annotation.tailrec def first(rest: Ls[TupleShape.Element]): TupleProvenance = rest match
      case Nil => empty
      case TupleShape.Rest(origin, _) :: Nil => origin.provenance
      case (_: TupleShape.Segment) :: tail => first(tail)
      case (_: TupleShape.Spread) :: _ =>
        val edges = rest.collect:
          case TupleShape.Spread(input, marks) => Edge(input.source, input.provenance, marks)
        rctx.tupleProvenance(source, edges)
      case _ => lastWords("A rest view must describe the entire residual tuple")
    first(elements)
