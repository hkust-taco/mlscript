package hkmc2
package typing
package logicsub

import hkmc2.utils.*, shorthands.*
import scala.collection.immutable.VectorMap

/** A call can return only if all its argument values exist. Required fields
  * in a product have the same property. The leaves are kept in a stable
  * order for residual disjunctions. Identity keys preserve DAG sharing
  * without structurally hashing a potentially large type for every use. */
private[logicsub] final class CallDomain private (private val factors: VectorMap[Identity[Type], Unit]):
  def types: Iterator[Type] = factors.keysIterator.map(_.value)
  def size: Int = factors.size
  def isEmpty: Bool = factors.isEmpty
  def nonEmpty: Bool = factors.nonEmpty
  def contains(t: Type): Bool = factors.contains(new Identity(t))

  def ++(other: CallDomain): CallDomain =
    if isEmpty then other else if other.isEmpty || (this eq other) then this else
      // Extend the larger persistent map. Identical shared prefixes cost
      // nothing and appending a single factor does not recopy the prefix.
      val (large, small) = if factors.size >= other.factors.size then (this, other) else (other, this)
      new CallDomain(small.factors.keysIterator.foldLeft(large.factors)((m, k) => m.updated(k, ())))

  def assuming(live: CallDomain): CallDomain =
    if isEmpty || live.isEmpty then this
    else if this eq live then CallDomain.always
    else new CallDomain(if live.factors.size < factors.size then factors.removedAll(live.factors.keysIterator)
      else factors.filterNot((t, _) => live.factors.contains(t)))

  /** Requires the postcondition whenever every factor is inhabited. */
  def guard(post: SubOr): SubOr =
    factors.keysIterator.toVector.foldRight(post)((t, rest) => SubOr(t.value, Bot, Some(rest :: Nil)))

private[logicsub] object CallDomain:
  val always = new CallDomain(VectorMap.empty)
  val never = new CallDomain(VectorMap(new Identity[Type](Bot) -> ()))
  def of(types: Iterator[Type]): CallDomain =
    val leaves = VectorMap.newBuilder[Identity[Type], Unit]
    foreachFactor(types)(t => leaves += new Identity(t) -> ())
    val factors = leaves.result()
    if factors.isEmpty then always else new CallDomain(factors)

  /** Visits each shared product once. A union stays intact because both
    * alternatives must be empty for the union to be empty. */
  def foreachFactor(types: Iterator[Type])(f: Type => Unit): Unit =
    val seen = java.util.Collections.newSetFromMap(new java.util.IdentityHashMap[Type, java.lang.Boolean])
    def visit(t: Type): Unit = if seen.add(t) then t.toBasic match
      case AliasName(name) => visit(name.body)
      case c: ClassLikeType => c.strictComponents.foreach(visit)
      case Top => ()
      case leaf => f(leaf)
    types.foreach(visit)
