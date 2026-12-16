package hkmc2
package semantics

import hkmc2.utils.*, shorthands.*
import hkmc2.Message.MessageContext

/** Ordering rules shared by parameter lists and positional tuple types.
  * Callers keep their own binding and recovery logic: even an invalid parameter
  * advances the order, so later parameters are checked against the written list.
  * Restrictions specific to declarations (such as contextual parameters) are
  * checked before asking this validator about an optional parameter's position.
  */
private[semantics] final case class ParameterOrder(seenOptional: Bool, seenVariadic: Bool):
  def checkFixed(optional: Bool, loc: Opt[Loc], tuple: Bool)(using Raise): Unit =
    if optional && seenVariadic then
      val message = if tuple then msg"An optional tuple element cannot follow a spread."
        else msg"Optional parameters cannot follow a variadic parameter."
      raise(ErrorReport(message -> loc :: Nil))
    else if !optional && seenOptional && !seenVariadic then
      val message = if tuple then msg"A required tuple element cannot follow an optional element before a spread."
        else msg"A required parameter cannot follow an optional parameter."
      raise(ErrorReport(message -> loc :: Nil))

  def checkVariadic(loc: Opt[Loc])(using Raise): Unit =
    if seenVariadic then
      raise(ErrorReport(msg"A parameter list cannot have more than one variadic parameter." -> loc :: Nil))

  def next(optional: Bool, variadic: Bool): ParameterOrder =
    ParameterOrder(seenOptional || optional, seenVariadic || variadic)

private[semantics] object ParameterOrder:
  val empty: ParameterOrder = ParameterOrder(false, false)
