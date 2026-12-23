package hkmc2
package semantics
package ups

import hkmc2.utils.*, shorthands.*
import Message.MessageContext, ucs.error

/** Thrown when pattern compilation exceeds the resource limit `limit` that
  * the configuration field `field` sets. Each compilation stage catches it at
  * its entry point and reports it with `report`, so that no partial matcher,
  * automaton or instantiation context is used after the limit was reached. */
private[ups] final case class PatternCompilationLimit(field: Str, limit: Int)
    extends RuntimeException with scala.util.control.NoStackTrace:
  def report(loc: Opt[Loc])(using Raise): Unit = error(
    msg"Pattern compilation exceeded `${field}` (${limit})." -> loc,
    msg"Simplify this pattern or increase the limit with `#config(${field}: ...)`." -> N,
    msg"This resource limit does not mean that the pattern's language is non-regular." -> N)

/** A bound on the work of one pattern compilation, which keeps the compile
  * time and the generated code of a pathological pattern in check. Work is
  * counted in deterministic units (graph visits, copied entries, table cells)
  * rather than in elapsed time, so a pattern either compiles on every machine
  * or on none. The compilation stages charge the work before they allocate.
  * Counts use Long so products of state and alphabet sizes cannot overflow.
  *
  * @param field the configuration field that sets `limit`, named in the error
  */
private[ups] class PatternCompilationWorkBudget(field: Str, limit: Int):
  private var remaining = limit.toLong

  /** Charge `amount` units of work. Throws `PatternCompilationLimit` when the
    * total exceeds the limit. */
  def spend(amount: Long): Unit =
    require(amount >= 0)
    if amount > remaining then
      throw PatternCompilationLimit(field, limit)
    remaining -= amount

  /** Structural hashing and tree traversals revisit shared argument subtrees.
    * Compute their unfolded size using identity memoization, saturating above
    * the limit so measuring an exponentially shared DAG is itself bounded.
    * Synonym bodies are charged separately when an operation unfolds them.
    */
  def visit(pattern: Pat): Unit = spend(treeSize(pattern))

  private val treeSizes = collection.mutable.Map.empty[Identity[Pat], Long]

  private def treeSize(pattern: Pat): Long = treeSizes.getOrElseUpdate(Identity(pattern), {
    import Pattern.*
    val children: Iterable[Pat] = pattern match
      case Concat(ps) => ps
      case And(ps) => ps
      case Or(ps) => ps
      case Not(p) => p :: Nil
      case Rename(p, _) => p :: Nil
      case Extract(p, _, _) => p :: Nil
      case Synonym(inst) => inst.arguments
      case ClassLike(arguments = args) => args.toList.flatMap(_.values)
      case MatchedClassLike(entries = fields) => fields.values
      case Record(entries = fields) => fields.values
      case Tuple(leading, spread, _) => leading ::: spread.toList.flatMap:
        (_, middle, trailing) => middle :: trailing
      case g: Guarded => g.pattern :: Nil
      case Test(p) => p :: Nil
      case _: (Literal | CharClass | Range | RuntimeCall) => Nil
    children.foldLeft(1L): (size, child) =>
      (size + treeSize(child)) min (limit.toLong + 1)
  })

/** The work budget of one instantiation or of one string automaton build,
  * set by `patternCompilationWorkLimit`. It also bounds the number of distinct
  * graph nodes: automaton states and instantiated pattern definitions.
  */
private[ups] final class PatternCompilationBudget(using Config)
    extends PatternCompilationWorkBudget("patternCompilationWorkLimit", config.patternCompilationWorkLimit):

  /** Charge a new automaton state, given the number of `existing` states.
    * Throws `PatternCompilationLimit` beyond `stringPatternStateLimit`. */
  def newState(existing: Int): Unit =
    if existing >= config.stringPatternStateLimit then
      throw PatternCompilationLimit("stringPatternStateLimit", config.stringPatternStateLimit)
    spend(1)

  /** Charge a new instantiation of a pattern definition with particular
    * pattern arguments, given the number of `existing` ones. Throws
    * `PatternCompilationLimit` beyond `patternSpecializationLimit`. */
  def newSpecialization(existing: Int): Unit =
    if existing >= config.patternSpecializationLimit then
      throw PatternCompilationLimit("patternSpecializationLimit", config.patternSpecializationLimit)
    spend(1)
