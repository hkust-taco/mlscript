package hkmc2
package semantics

import hkmc2.utils.*, shorthands.*
import hkmc2.Message.MessageContext
import TupleShape.{Fixed, Segment}
import TupleLayout.Arity


/** The positions and possible lengths of a tuple. A projection, pattern or
  * call can locate its fields without reading their values. The resolver
  * subscribes to those fields under the caller's activation.
  * Layouts are immutable and can be keys of canonical rest views.
  */
private[semantics] sealed trait TupleLayout:
  /** Type inference constrains the fixed ends and the variable middle separately. */
  def segments: Ls[Segment]
  /** Every possible element, for iteration and interface exposure. */
  def fields: Iterator[Fixed]
  /** Visit fields up to the first position already covered by this consumer.
    * Use the same coverage only within one scope and substitution. */
  def visitFields(until: TupleLayout.Span => Int)(visit: Fixed => Unit): Unit = fields.foreach(visit)
  /** Possible fields at a zero-based index, ignoring shorter sequences. */
  def at(index: Int): Ls[Fixed]
  /** The minimum length, counting each fixed field once. */
  def known: Int
  /** Whether a spread can supply additional positions. */
  def variable: Bool
  /** Whether some possible length fits the parameters or pattern. */
  def accepts(arity: Arity): Bool =
    (variable || known >= arity.required) && (arity.hasRest || known <= arity.leading)
  /** Visit possible leading and trailing fields and residual layouts of matching
    * sequences. The rest occupies slot `arity.leading`, before the trailing slots. */
  def assign(source: Term, arity: Arity)(fieldAt: (Int, Fixed) => Unit, restAt: TupleLayout => Unit): Unit

private[semantics] object TupleLayout:
  /** The number of arguments a parameter list accepts, with `leading` parameters, of which
    * `leadingRequired` are required, and, if `hasRest`, a variadic parameter followed by `trailing` ones. */
  final case class Arity(leadingRequired: Int, leading: Int, hasRest: Bool, trailing: Int):
    require(hasRest || trailing == 0)
    def required: Int = leadingRequired + trailing
    def describe: Message =
      if hasRest then msg"at least ${required.toString} ${"argument".pluralized(required)}"
      else if required == leading then msg"${required.toString} ${"argument".pluralized(required)}"
      else msg"${required.toString} to ${leading.toString} arguments"
  object Arity:
    def apply(ps: ParamList): Arity = Arity(ps.leadingRequiredCount, ps.params.length, ps.variadic.nonEmpty, ps.trailingParams.length)
    def apply(ps: DeclaredParams): Arity = Arity(ps.leadingRequired, ps.params.length, ps.hasRest, ps.trailing.length)

  /** Share a fixed tuple's storage across slices and prefix reconstructions.
    * Other tuples retain one segment per field or variable-length spread.
    */
  def apply(tuple: TupleShape): TupleLayout = tuple.elements match
    case TupleShape.Rest(_, layout) :: Nil if tuple.instances.isEmpty => layout
    case _ => exact(tuple).getOrElse(Linear(flatten(tuple)))

  private def flatten(tuple: TupleShape): Ls[Segment] =
    // A spread crosses its own scope before the containing tuple's type
    // arguments apply. Keep a variable-length segment's element deferred.
    def adapt(segment: Segment, marks: Ls[Marks]): Segment =
      val element = segment.element
      val field = (if marks.isEmpty then element else element.withMarks(marks)).instantiate(tuple.instances)
      segment match
        case _: Fixed => field
        case TupleShape.Unknown(source, _) => TupleShape.Unknown(source, field)
    val result = List.newBuilder[Segment]
    def append(layout: TupleLayout, marks: Ls[Marks]): Unit =
      val parts = layout match
        case Linear(segments) => segments.iterator
        case run: Exact => run.fields
      parts.foreach(segment => result += adapt(segment, marks))
    tuple.elements.foreach:
      case segment: Segment =>
        result += (if tuple.instances.isEmpty then segment else adapt(segment, Nil))
      case TupleShape.Rest(_, layout) => append(layout, Nil)
      case TupleShape.Spread(shape, marks) => append(shape.layout, marks :: Nil)
    result.result()

  /** Shared storage for the fields of a canonical fixed tuple. Compare
    * blocks by identity so hashing a slice never reads the entire literal.
    */
  final class Block(val fields: Vector[TupleShape.Field])
  type Endpoint = (Block, Int, Ls[Marks])
  /** A nonempty interval of a fixed tuple. Slicing and spreading change
    * only its endpoints and the marks to apply when a field is read.
    */
  final case class Span(block: Block, start: Int, end: Int, marks: Ls[Marks]):
    /** Slices ending at the same position are nested. The consumer needs
      * only their leftmost start, even if it sees shorter slices first. */
    def endpoint: Endpoint = (block, end, marks)
    /** Reserve the newly reached prefix before any field can re-enter
      * this consumer. Return its exclusive upper bound in the block.
      */
    def claim(previous: Opt[Int])(record: Int => Unit): Int =
      val limit = previous.getOrElse(end)
      if start >= limit then start else
        record(start)
        limit
    def size: Int = end - start
    def at(i: Int): Fixed =
      val field = block.fields(start + i)
      if marks.isEmpty then field else field.withMarks(marks)

  /** A fixed prefix followed by a nonempty span. Consuming the prefix
    * recovers the original suffix regardless of which literal rebuilt it.
    * Only ordinary fields participate, so a nonempty residual has the
    * lexical support of its source. Typed and substituted fields use Linear.
    */
  final case class Exact(prefix: Ls[TupleShape.Field], span: Span) extends TupleLayout:
    private val leading = prefix.length
    val known: Int = leading + span.size
    def variable: Bool = false
    def segments: Ls[Segment] = fields.toList
    def fields: Iterator[Fixed] = prefix.iterator ++ Iterator.range(0, span.size).map(span.at)
    override def visitFields(until: Span => Int)(visit: Fixed => Unit): Unit =
      prefix.foreach(visit)
      val count = until(span) - span.start
      var i = 0
      while i < count do
        visit(span.at(i))
        i += 1
    private def field(i: Int): Fixed =
      if i < leading then prefix(i) else span.at(i - leading)
    def at(index: Int): Ls[Fixed] = if index >= 0 && index < known then field(index) :: Nil else Nil
    def assign(source: Term, arity: Arity)(fieldAt: (Int, Fixed) => Unit, restAt: TupleLayout => Unit): Unit =
      // Optional leading parameters must leave enough fields for the
      // required tail. An invalid call can also have too few arguments.
      val right = known - arity.trailing
      val left = arity.leading.min(right).max(0)
      def assignRange(start: Int, end: Int, offset: Int): Unit =
        var tail = if start < leading then prefix.drop(start) else Nil
        var i = start
        while i < end do
          val value = if i < leading then
            val next = tail.head
            tail = tail.tail
            next
          else span.at(i - leading)
          fieldAt(i + offset, value)
          i += 1
      assignRange(0, left, 0)
      if arity.hasRest then
        assignRange(right.max(arity.leadingRequired), known, arity.leading + 1 - right)
        if right <= left then restAt(Linear(Nil))
        else if right <= leading then restAt(Linear(prefix.slice(left, right)))
        else restAt(Exact(prefix.drop(left), span.copy(
          start = span.start + (left - leading).max(0), end = span.end - arity.trailing)))

  private def exact(tuple: TupleShape): Opt[Exact] =
    if tuple.instances.nonEmpty then N else
      def fields = tuple.elements.iterator.collect { case f: TupleShape.Field => f }
      tuple.elements.dropWhile(_.isInstanceOf[TupleShape.Field]) match
        case Nil if tuple.elements.nonEmpty =>
          val block = new Block(fields.toVector)
          S(Exact(Nil, Span(block, 0, block.fields.size, Nil)))
        case TupleShape.Spread(shape, marks) :: Nil => shape.layout match
          case Exact(inner, span) =>
            val outer = marks :: Nil
            val nested = inner.map(field => field.copy(marks = field.marks ::: outer))
            S(Exact(fields.toList ::: nested, span.copy(marks = span.marks ::: outer)))
          case _ => N
        case _ => N

  /** A list of fixed fields and spreads. Each unknown segment denotes
    * zero or more repetitions of its own field. */
  final case class Linear(segments: Ls[Segment]) extends TupleLayout:
    def fields: Iterator[Fixed] = segments.iterator.map(_.element)
    lazy val known: Int = segments.count(_.isInstanceOf[Fixed])
    lazy val variable: Bool = known != segments.length
    def at(index: Int): Ls[Fixed] =
      // An unknown-length segment can be empty. After reaching one, every
      // following field whose minimum position is at most `index` is possible.
      // Keep an exact prefix precise, and stop once fixed fields alone have
      // passed the index; later segments cannot move those fields backwards.
      def loop(rest: Ls[TupleShape.Segment], index: Int, uncertain: Bool): Ls[TupleShape.Fixed] = rest match
        case (field: TupleShape.Fixed) :: tail =>
          if index == 0 then field :: Nil
          else if uncertain then field :: loop(tail, index - 1, true)
          else loop(tail, index - 1, false)
        case (segment: TupleShape.Unknown) :: tail =>
          segment.element :: loop(tail, index, true)
        case Nil => Nil
      loop(segments, index, false)

    def assign(source: Term, arity: Arity)(fieldAt: (Int, Fixed) => Unit, restAt: TupleLayout => Unit): Unit =
      val Arity(leadingRequired, expectedCount, hasRest, trailing) = arity
      val knownCount = known
      val unknownCount = segments.length - knownCount
      val minExtra = (arity.required - knownCount).max(0)
      val extra = (expectedCount - knownCount).max(0)
      // Match leading positions from the left and trailing positions from the right.
      // A fixed field cannot cross the required parameters at the opposite end.
      // When all unknown segments precede it, they must supply any missing required
      // arguments. These bounds avoid enumerating spread lengths or their combinations.
      def assignPositions(segments: Ls[TupleShape.Segment], count: Int, reserved: Int, position: Int => Int): Unit =
        def assign(segment: TupleShape.Segment, positions: Range): Unit =
          positions.foreach: index =>
            fieldAt(position(index), segment.element)
        def loop(rest: Ls[TupleShape.Segment], before: Int, unknownBefore: Int): Unit = rest match
          case _ if before >= count => ()
          case Nil => ()
          case (field: TupleShape.Fixed) :: tail =>
            val unknownAfter = unknownCount - unknownBefore
            val after = knownCount - before - 1
            if unknownAfter > 0 || after >= reserved then
              val first = if unknownBefore > 0 && unknownAfter == 0 then before + minExtra else before
              val last = if unknownBefore == 0 then before
                else if hasRest then count - 1 else before + extra
              assign(field, first until (last + 1).min(count))
            loop(tail, before + 1, unknownBefore)
          case (unknown: TupleShape.Unknown) :: tail =>
            val end = if hasRest then count else (before + extra).min(count)
            assign(unknown, before until end)
            loop(tail, before, unknownBefore + 1)
        loop(segments, 0, 0)
      assignPositions(segments, expectedCount, trailing, identity)
      if trailing > 0 then
        assignPositions(segments.reverse, trailing, leadingRequired, index => expectedCount + trailing - index)
      if hasRest then
        // If consumption reaches an unknown segment, some subsequent fields
        // may have been consumed too. Widen their lengths, keeping every field's
        // deferred element flow. Replacing them with an opaque unknown would lose
        // member targets and ambiguities; retaining them as fixed fields would
        // invent a minimum length when the rest is spread into another call.
        def drop(xs: Ls[TupleShape.Segment], count: Int, approximate: Bool): Ls[TupleShape.Segment] =
          if count == 0 then xs
          else xs match
            case Nil => Nil
            case (_: TupleShape.Fixed) :: rest => drop(rest, count - 1, approximate)
            case (unknown: TupleShape.Unknown) :: Nil =>
              // Consuming a prefix changes the length, but not the element
              // shape, when there are no following fields to merge into it.
              if approximate then unknown :: Nil else Nil
            case (_: TupleShape.Unknown) :: rest =>
              val suffix = drop(rest, count, false)
              if approximate then
                xs.take(xs.length - suffix.length).map(segment => TupleShape.Unknown(source, segment.element)) ::: suffix
              else suffix
        val suffix = drop(segments, expectedCount, true)
        val remaining = if trailing == 0 then suffix else drop(suffix.reverse, trailing, true).reverse
        restAt(if remaining == segments then this else Linear(remaining))
