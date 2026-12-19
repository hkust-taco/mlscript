package hkmc2
package semantics

import hkmc2.utils.*, shorthands.*
import hkmc2.Message.MessageContext


/** The number of arguments a parameter list accepts, with `leading` parameters, of which
  * `leadingRequired` are required, and, if `hasRest`, a variadic parameter followed by `trailing` ones. */
private[hkmc2] final case class TupleArity(leadingRequired: Int, leading: Int, hasRest: Bool, trailing: Int):
  require(hasRest || trailing == 0)
  def required: Int = leadingRequired + trailing
  def slots: Int = if hasRest then leading + trailing + 1 else leading
  def fixed: Bool = !hasRest && leadingRequired == leading
  /** Only required positions need an inhabitant for some call to be possible. */
  def requiredInputs[A](args: Ls[A]): Iterator[A] =
    if fixed then args.iterator else args.iterator.take(leadingRequired) ++ args.iterator.drop(leading + 1)
  def acceptsAll(other: TupleArity): Bool =
    required <= other.required && (hasRest || !other.hasRest && leading >= other.leading)
  def accepts(count: Int): Bool = count >= required && (hasRest || count <= leading)
  /** Reserve required trailing positions before assigning optional leading ones.
    * A resolver recovering from an invalid call may see fewer than required. */
  def leadingCount(count: Int): Int = leading.min(count - trailing).max(0)

  /** Visit each destination slot reachable by one tuple element. The counts
    * before and after the element vary independently. A trailing position
    * wins over an optional leading position if both would claim it. */
  def destinations(before: Int, maxBefore: Int, after: Int, maxAfter: Int)(visit: Int => Unit): Unit =
    if maxAfter >= trailing then
      var i = before
      while i < leading && i <= maxBefore do
        visit(i)
        i += 1
      if hasRest && maxBefore >= leading then visit(leading)
    var j = after
    while j < trailing && j <= maxAfter do
      visit(leading + trailing - j)
      j += 1

  /** Match a caller's entire interface to this one, including different
    * placements of the rest parameter. Visit each possible pairing once,
    * without enumerating arities or introducing an upper bound on a spread. */
  def align(source: TupleArity)(visit: (Int, Int) => Unit): Unit =
    require(acceptsAll(source))
    val unbounded = Int.MaxValue
    var i = 0
    while i < source.leading do
      val after = (source.leadingRequired - i - 1).max(0) + source.trailing
      val maxAfter = if source.hasRest then unbounded else source.leading - i - 1
      destinations(i, i, after, maxAfter)(visit(i, _))
      i += 1
    if source.hasRest then
      destinations(source.leading, unbounded, source.trailing, unbounded)(visit(source.leading, _))
      var j = 0
      while j < source.trailing do
        val after = source.trailing - j - 1
        destinations(source.leadingRequired + j, unbounded, after, after)(visit(source.leading + 1 + j, _))
        j += 1

  def describe: Message =
    if hasRest then msg"at least ${required.toString} ${"argument".pluralized(required)}"
    else if required == leading then msg"${required.toString} ${"argument".pluralized(required)}"
    else msg"${required.toString} to ${leading.toString} arguments"
private[hkmc2] object TupleArity:
  def fixed(size: Int): TupleArity = TupleArity(size, size, false, 0)
  def apply(ps: ParamList): TupleArity = TupleArity(ps.leadingRequiredCount, ps.params.length, ps.variadic.nonEmpty, ps.trailingParams.length)
  def apply(ps: DeclaredParams): TupleArity = TupleArity(ps.leadingRequired, ps.params.length, ps.hasRest, ps.trailing.length)
