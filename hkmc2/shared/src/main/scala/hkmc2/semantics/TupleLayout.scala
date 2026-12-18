package hkmc2
package semantics

import hkmc2.utils.*, shorthands.*
import hkmc2.Message.MessageContext
import TupleShape.{Fixed, Segment}
import TupleLayout.Arity


/** A language of finite sequences of deferred tuple fields. A layout never
  * reads those fields. It locates the ones a projection, pattern or application
  * can observe, leaving the resolver to subscribe under the caller's activation.
  * Layouts are immutable and can be keys of canonical rest views.
  */
private[semantics] trait TupleLayout:
  /** Every field that can occur on a complete path, for iteration and exposure. */
  def fields: Iterator[Fixed]
  /** Possible fields at a zero-based index, ignoring shorter sequences. */
  def at(index: Int): Ls[Fixed]
  /** Whether at least one sequence can fill these positions. */
  def accepts(arity: Arity): Bool
  /** A statically incompatible length, with a flag indicating a lower bound.
    * A layout may also have compatible paths. An opaque spread never proves a shortfall.
    */
  def mismatch(arity: Arity): Opt[(Int, Bool)]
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

  /** Concatenate the operands of a literal. An entire recursive layout or a
    * slice reuses its graph. Only embedding it in a new context needs a copy. */
  def apply(tuple: TupleShape): TupleLayout = tuple.elements match
    case TupleShape.Regular(path) :: Nil => path.instantiate(tuple.instances)
    case TupleShape.Rest(_, path: TupleAutomaton.Paths) :: Nil => path.instantiate(tuple.instances)
    case TupleShape.Rest(_, layout) :: Nil if tuple.instances.isEmpty => layout
    case elements if elements.exists(needsGraph) =>
      val graph = new TupleAutomaton.Builder
      var end = graph.start
      elements.foreach: elem =>
        end = graph.append(end, operand(elem), transfer(elem, tuple.instances))
      graph.paths(end)
    case _ => Linear(flatten(tuple))

  private def operand(elem: TupleShape.Element): TupleLayout = elem match
    case segment: Segment => Linear(segment :: Nil)
    case TupleShape.Rest(_, layout) => layout
    case TupleShape.Regular(path) => path
    case TupleShape.Spread(shape, _) => shape.layout

  private def needsGraph(elem: TupleShape.Element): Bool = elem match
    case _: Segment => false
    case _ => operand(elem).isInstanceOf[TupleAutomaton.Paths]

  // A spread crosses its own scope before the containing tuple's type
  // arguments apply. Both representations must preserve that order.
  private def transfer(elem: TupleShape.Element, instances: TypeSubstitution)(field: Fixed): Fixed = elem match
    case TupleShape.Spread(_, marks) => field.withMarks(marks :: Nil).instantiate(instances)
    case _ => field.instantiate(instances)

  /** Parameter inference uses the fixed ends of a declared tuple and
    * constrains the remaining fields together. A type spread can refer to an
    * inferred recursive value. Treat that operand as variadic here, retaining
    * each element bound and the fixed declarations on either side of it. */
  def parameters(tuple: TupleShape): Ls[Segment] = tuple.layout match
    case Linear(segments) => segments
    case _ => flatten(tuple)

  private def flatten(tuple: TupleShape): Ls[Segment] =
    def adapt(elem: TupleShape.Element, segment: Segment): Segment =
      val field = transfer(elem, tuple.instances)(segment.element)
      segment match
        case _: Fixed => field
        case TupleShape.Unknown(source, _) => TupleShape.Unknown(source, field)
    tuple.elements.flatMap:
      case segment: Segment =>
        (if tuple.instances.isEmpty then segment else adapt(segment, segment)) :: Nil
      case elem => operand(elem) match
        case Linear(xs) => xs.map(adapt(elem, _))
        case path: TupleAutomaton.Paths =>
          path.fields.map(field => TupleShape.Unknown(tuple.source, transfer(elem, tuple.instances)(field))).toList

  /** Straight-line layouts retain the compact positional representation.
    * Each unknown segment denotes zero or more repetitions of its own field. */
  final case class Linear(segments: Ls[Segment]) extends TupleLayout:
    def fields: Iterator[Fixed] = segments.iterator.map(_.element)
    private lazy val known = segments.count(_.isInstanceOf[Fixed])
    private def variable = known != segments.length
    def accepts(arity: Arity): Bool =
      (variable || known >= arity.required) && (arity.hasRest || known <= arity.leading)
    def mismatch(arity: Arity): Opt[(Int, Bool)] =
      if accepts(arity) then N else S((known, variable))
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
        val remaining = drop(drop(segments, expectedCount, true).reverse, trailing, true).reverse
        restAt(if remaining == segments then this else Linear(remaining))
