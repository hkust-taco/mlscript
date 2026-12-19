package hkmc2
package semantics

import hkmc2.utils.*, shorthands.*
import hkmc2.Message.MessageContext


/** The number of arguments a parameter list accepts, with `leading` parameters, of which
  * `leadingRequired` are required, and, if `hasRest`, a variadic parameter followed by `trailing` ones. */
private[hkmc2] final case class TupleArity(leadingRequired: Int, leading: Int, hasRest: Bool, trailing: Int):
  require(hasRest || trailing == 0)
  def required: Int = leadingRequired + trailing
  def accepts(count: Int): Bool = count >= required && (hasRest || count <= leading)
  /** Reserve required trailing positions before assigning optional leading ones.
    * A resolver recovering from an invalid call may see fewer than required. */
  def leadingCount(count: Int): Int = leading.min(count - trailing).max(0)
  def describe: Message =
    if hasRest then msg"at least ${required.toString} ${"argument".pluralized(required)}"
    else if required == leading then msg"${required.toString} ${"argument".pluralized(required)}"
    else msg"${required.toString} to ${leading.toString} arguments"
private[hkmc2] object TupleArity:
  def fixed(size: Int): TupleArity = TupleArity(size, size, false, 0)
  def apply(ps: ParamList): TupleArity = TupleArity(ps.leadingRequiredCount, ps.params.length, ps.variadic.nonEmpty, ps.trailingParams.length)
  def apply(ps: DeclaredParams): TupleArity = TupleArity(ps.leadingRequired, ps.params.length, ps.hasRest, ps.trailing.length)
