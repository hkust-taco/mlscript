package hkmc2
package typing
package logicsub

import scala.collection.mutable
import hkmc2.utils.*, shorthands.*
import TypeSimplifier.*

/** Reconsider a variable whenever it loses an opposing use. Each instance
  * indexes one immutable signature and its in-scope variables. Substitution
  * edits the index until no comparison, Boolean operation or variable can
  * make progress. Only then do we rebuild the signature. */
private[logicsub] final class Polarity(view: Result, eligible: Set[InfVar]):
  private val pending = mutable.LinkedHashSet.empty[Variable]
  private val changed = mutable.LinkedHashSet.empty[Observer]
  private val index = mutable.HashMap.empty[InfVar, Variable]
  private val directBounds = mutable.HashMap.empty[(Content, Content), Comparison]
  private var modified = false

  private trait Observer:
    def update(): Unit

  // In T <: X the occurrence of X is negative, but can define its
  // least solution. Under a guard it always counts as an opposing use.
  private class Uses:
    val all = mutable.LinkedHashSet.empty[Slot]
    var defining = 0
    def unopposed: Bool = all.size == defining

  private class Variable(var name: InfVar):
    val pos = new Uses
    val neg = new Uses
    def uses(pol: Bool): Uses = if pol then pos else neg
    def size: Int = pos.all.size + neg.all.size
    def occurrences: Iterator[Slot] = pos.all.iterator ++ neg.all.iterator

    // Keep the name of the solution, but relink only the smaller
    // incidence list. A chain of aliases of a widely used variable
    // must not visit its whole neighbourhood on every substitution.
    def merge(target: Variable): Unit =
      val (keep, move) = if size > target.size then this -> target else target -> this
      require(keep ne move)
      keep.name = target.name
      move.occurrences.foreach: u =>
        u.content = keep
        keep.uses(u.pol).all += u
        u.observer.foreach(changed += _)
      keep.pos.defining += move.pos.defining
      keep.neg.defining += move.neg.defining
      move.pos.all.clear()
      move.neg.all.clear()
      pending -= move
      pending += keep

  // For the occurs check we only need to know which side of a comparison
  // contains a use. Inlining a compound moves that whole side into another
  // one. Path compression avoids walking growing types to find the root.
  private class Region:
    private var parent = this
    def root: Region =
      var r = this
      while r.parent ne r do r = r.parent
      var p = this
      while p.parent ne r do
        val next = p.parent
        p.parent = r
        p = next
      r
    def moveTo(destination: Region): Unit = root.parent = destination.root

  private type Content = Variable | Type | Operation | Embedded

  // A slot is one signed occurrence. A compound only moves into a single
  // use of the same polarity. Hence none of its descendants change sign.
  private class Slot(val pol: Bool, val observer: Opt[Observer], val region: Region):
    var content: Content = Bot
    def atom: Opt[Type] = content match
      case v: Variable => S(v.name)
      case t: Type => S(t)
      case _ => N
    // Complementary atoms can cancel under a union or intersection.
    // Probe at most one negation, regardless of the operand's depth.
    def literal: Opt[Type] = content match
      case op: Operation if op.args.tail.isEmpty => op.args.head.atom.map(complement)
      case _ => atom
    def shallow: Opt[Type] = content match
      case op: Operation => op.preview
      case _ => atom
    def comparison: Opt[Comparison] = observer.collect { case c: Comparison => c }
    def children: Iterator[Slot] = content match
      case op: Operation => op.args.iterator
      case p: Embedded => p.slots.iterator
      case _ => Iterator.empty

    def wake(): Unit = content match
      case v: Variable => pending += v
      case _ => ()

    def markDefinition(): Unit = content match
      case v: Variable =>
        v.uses(pol).defining += 1
        pending += v
      case _ => ()

    private def attach(next: Content): Unit =
      content = next
      next match
        case v: Variable =>
          val uses = v.uses(pol)
          uses.all += this
          if comparison.exists(_.plain) then uses.defining += 1
          pending += v
        case op: Operation => op.result = this
        case _ => ()

    def init(t: Type): Unit = t.toBasic match
      case v: InfVar if eligible(v) => attach(index.getOrElseUpdate(v, new Variable(v)))
      case a if atomic(a) => attach(if t.isInstanceOf[MissingType] then t else a)
      case Union(l, r) => operation(Op.Join, l :: r :: Nil)
      case Inter(l, r) => operation(Op.Meet, l :: r :: Nil)
      case Neg(a) => operation(Op.Complement, a :: Nil)
      case _ =>
        val parts = new Embedded(t, region)
        parts(pol)(t.toBasic)
        attach(parts)

    private def operation(op: Op, terms: Ls[Type]): Unit =
      val expression = new Operation(this, op)
      terms.lazyZip(expression.args).foreach((t, slot) => slot.init(t))
      attach(expression)
      changed += expression

    private def detach(): Unit =
      content match
        case v: Variable =>
          val uses = v.uses(pol)
          uses.all -= this
          if comparison.exists(_.plain) then uses.defining -= 1
          pending += v
        case _ => ()
      content = Bot

    def discard(): Unit = content match
      case _: Variable | _: Type => detach()
      case _ => discardTree()

    private def discardTree(): Unit =
      val work = mutable.ArrayDeque(this)
      while work.nonEmpty do
        val slot = work.removeLast()
        slot.content match
          case op: Operation => changed -= op
          case _ => ()
        work ++= slot.children
        slot.detach()

    def replace(next: Content): Unit =
      modified = true
      discard()
      attach(next)
      observer.foreach(changed += _)

    def take(other: Slot): Unit =
      require(pol == other.pol)
      val next = other.content
      other.detach()
      other.region.moveTo(region)
      replace(next)

    def combineWith(sources: Ls[Slot]): Unit =
      require(sources.nonEmpty)
      take(sources.head)
      sources.tail.foreach: other =>
        val op = new Operation(this, if pol then Op.Join else Op.Meet)
        op.args.head.take(this)
        op.args.last.take(other)
        attach(op)
        changed += op

  // Only Boolean operations and tests can discard a sibling when an
  // operand changes. For records, arrows, aliases and the interface we
  // need only the positions of their maximal Boolean or variable parts.
  private class Parts(region: Region) extends TypeTraverser:
    val slots = mutable.ArrayBuffer.empty[Slot]
    private val parts = new java.util.IdentityHashMap[Type, Slot]
    private val vars = mutable.HashMap.empty[InfVar, Slot]
    override protected def invariant(pol: Bool, t: Type): Unit =
      // An invariant use forbids both substitutions. Visiting the
      // variables once each way avoids doubling every nested argument.
      variables(_(pol)(t)).foreach: v =>
        apply(true)(v)
        apply(false)(v)
    override def apply(pol: Bool)(t: Type): Unit = t.toBasic match
      case AliasName(_) => super.apply(pol)(t)
      case _: InfVar | _: Union | _: Inter | _: Neg =>
        val slot = new Slot(pol, N, region)
        slot.init(t)
        t match
          case v: InfVar => vars(v) = slot
          case _ => parts.put(t, slot)
        slots += slot
      case _ => super.apply(pol)(t)

    def mapper(values: collection.Map[Slot, Type]): Rewrite = new Rewrite(Map.empty):
      override def apply(pol: Bool)(t: Type): Type = t match
        case v: InfVar if vars.contains(v) => values(vars(v))
        case _ =>
          val slot = parts.get(t)
          if slot != null then values(slot) else t.toBasic match
            // Inside an invariant argument we only indexed the variables.
            // Preserve its structure for the same reason as Operation.build.
            case Union(l, r) => Union(apply(pol)(l), apply(pol)(r))
            case Inter(l, r) => new Inter(apply(pol)(l), apply(pol)(r))
            case Neg(x) => Neg(apply(!pol)(x))
            case _ => super.apply(pol)(t)

  private class Embedded(val original: Type, region: Region) extends Parts(region)

  private enum Op:
    case Join, Meet, Complement

  private class Operation(var result: Slot, op: Op) extends Observer:
    val args = if op == Op.Complement then new Slot(!result.pol, S(this), result.region) :: Nil
      else new Slot(result.pol, S(this), result.region) :: new Slot(result.pol, S(this), result.region) :: Nil
    // The local laws in union/inter inspect direct members, e.g.
    // A | (A & B) = A and (A | B) | ¬A = ⊤. Publish only that
    // fragment. Deeper changes cannot affect the parent until a
    // child collapses, even on a long left-associated spine.
    def preview: Opt[Type] = op match
      case Op.Complement => args.head.atom.map(complement)
      case _ => for x <- args.head.literal; y <- args.last.literal yield
        if op == Op.Join then Union(x, y) else Inter(x, y)

    private var published = Option.empty[Type]
    private def publish(): Unit =
      val next = preview
      if published != next then
        published = next
        result.observer.foreach(changed += _)

    // Only update may drop an occurrence. A final round of structural
    // comparisons here could expose new one-sided variables after their
    // queues have drained. Reconstruct even a residual intersection
    // literally, since Inter.apply may discard a disjoint exclusion.
    def build(values: collection.Map[Slot, Type]): Type = op match
      case Op.Join => Union(values(args.head), values(args.last))
      case Op.Meet => new Inter(values(args.head), values(args.last))
      case Op.Complement => Neg(values(args.head))

    private def evaluate(x: Type, y: Type): Type = op match
      case Op.Join => union(x, y)
      case Op.Meet => inter(x, y)
      case Op.Complement => complement(x)

    def update(): Unit =
      val l = args.head
      val r = args.last
      val zero = if op == Op.Join then Bot else Top
      val full = if op == Op.Join then Top else Bot
      if op == Op.Complement then l.content match
        case inner: Operation if inner.args.tail.isEmpty => result.take(inner.args.head)
        case _ => l.atom.foreach: t =>
          if t === Bot || t === Top then result.replace(complement(t))
      else if l.atom.contains(full) || r.atom.contains(full) then result.replace(full)
      else if l.atom.contains(zero) then result.take(r)
      else if r.atom.contains(zero) then result.take(l)
      else for x <- l.shallow; y <- r.shallow do
        val value = evaluate(x, y)
        if value === x then result.take(l)
        else if value === y then result.take(r)
        else if atomic(value) then result.replace(value)
      if result.content eq this then publish()

  // A test owns the conjunction under its fallback. A true disjunct
  // releases all of it. A false head promotes its conjuncts only when
  // there is no enclosing alternative left.
  private class Comparison(clause: SubOr, parent: Opt[Comparison]) extends Observer:
    private var unconditional = false
    private var active = true
    private var skipped = false
    private var key = Option.empty[(Content, Content)]
    val left = new Slot(true, S(this), new Region)
    val right = new Slot(false, S(this), new Region)
    left.init(clause.x)
    right.init(clause.y)
    private val tail: Ls[Comparison] = clause.cs.fold(Ls.empty[Comparison])(_.map(new Comparison(_, S(this))))
    private var remaining = tail.size
    changed += this

    def plain: Bool = unconditional && active && !skipped && remaining == 0

    def side(pol: Bool): Slot = if pol then left else right

    private def direct(): Unit = if plain then
      left.markDefinition()
      right.markDefinition()
      changed += this

    def promote(): Unit = if active then
      unconditional = true
      if skipped then tail.foreach(_.promote()) else direct()

    private def retire(): Unit = if !skipped then
      modified = true
      key.foreach(directBounds.remove)
      left.discard()
      right.discard()
      skipped = true

    private def discard(): Unit = if active then
      retire()
      active = false
      if remaining > 0 then tail.foreach(_.discard())

    def satisfied(): Unit =
      discard()
      parent.foreach: p =>
        // An empty fallback is true, so the parent never becomes a definition.
        if p.remaining == 1 then p.satisfied() else p.remaining -= 1

    private def refuted(): Unit =
      retire()
      if remaining > 0 then
        if unconditional then tail.foreach(_.promote())
      else parent.foreach: p =>
        p.tail.foreach(_.discard())
        p.remaining = 0
        if p.skipped then p.refuted() else p.direct()

    // Two distinct definitions can become identical after unifying
    // their endpoints. Only atom pairs have bounded hashing cost.
    private def redundant(): Bool =
      key.foreach(directBounds.remove)
      val pair = left.content -> right.content
      val prior = directBounds.getOrElseUpdate(pair, this)
      key = Option.when(prior eq this)(pair)
      prior ne this

    def update(): Unit = if active && !skipped then
      val x = left.atom
      val y = right.atom
      if clause.cs.contains(Nil) || x.contains(Bot) || y.contains(Top) ||
          left.shallow.exists(a => right.shallow.exists(subtype(a, _))) then satisfied()
      else if x.contains(Top) && y.contains(Bot) || (x.exists(_.isInstanceOf[ClassLikeType]) &&
          (y.contains(Bot) || x.exists(a => y.exists(disjoint(a, _))))) then refuted()
      else if plain then
        if x.contains(Top) then force(right, Top)
        else if y.contains(Bot) then force(left, Bot)
        else if x.isDefined && y.isDefined then
          if redundant() then satisfied()
          else
            // Even with unchanged use counts, an operand reduced to
            // an atom can be copied at a shared use.
            left.wake()
            right.wake()

    def collect(f: Slot => Unit): Unit = if active then
      if !skipped then
        f(left)
        f(right)
      if remaining > 0 then tail.foreach(_.collect(f))

    def emit(values: collection.Map[Slot, Type], append: SubOr => Unit): Unit = if active then
      if skipped then
        if remaining == 0 then append(impossible)
        else tail.foreach(_.emit(values, append))
      else
        val suffix = Option.when(remaining > 0):
          val cs = List.newBuilder[SubOr]
          tail.foreach(_.emit(values, c => cs += c))
          cs.result()
        append(SubOr(values(left), values(right), suffix))

  private val interface = new Parts(new Region)
  visitInterface(view, interface)
  private val roots = view.bounds.map: bound =>
    val root = new Comparison(bound.c, N)
    root.promote()
    root

  private def force(slot: Slot, t: Type): Unit = slot.content match
    case v: Variable => v.occurrences.toList.foreach(_.replace(t))
    case _ => ()

  private def eliminate(v: Variable, positive: Bool): Bool =
    val uses = v.uses(positive).all
    val opposite = v.uses(!positive)
    if !opposite.unopposed then return false
    def source(u: Slot): Slot = u.comparison.get.side(positive)
    // A blocked variable may wake many times. Test both eligibility
    // and fan-out in constant time before walking its definitions.
    val atom = opposite.all.size match
      case 0 => S(if positive then Bot else Top)
      case 1 => source(opposite.all.head).atom
      case _ => N
    if atom.isEmpty && uses.size > 1 then return false

    val definitions = opposite.all.iterator.map(source).toList
    // A sole use inside its own definition has no observer. The greatest
    // type satisfies all its lowers, regardless of recursive references.
    val unused = uses.isEmpty || uses.size == 1 && definitions.exists(_.region.root eq uses.head.region.root)
    def remove(): Unit = definitions.foreach(_.comparison.get.satisfied())
    if unused then remove()
    else if atom.isEmpty then
      uses.head.combineWith(definitions)
      remove()
    else
      val value = definitions.headOption.fold[Content](atom.get)(_.content)
      remove()
      value match
        case w: Variable => v.merge(w)
        case t: Type => v.occurrences.toList.foreach(_.replace(t))
        case _ => die
    true

  /** Process one pending comparison, Boolean operation or variable.
    * Update the logical structure before deciding whether an occurrence
    * is an unconditional bound. */
  def step(): Bool =
    if changed.nonEmpty then
      val test = changed.head
      changed -= test
      test.update()
      true
    else if pending.nonEmpty then
      val v = pending.head
      pending -= v
      if v.size != 0 && !eliminate(v, true) then eliminate(v, false)
      true
    else false

  /** Materialize surviving terms once, visiting operands first. */
  def result(): Result =
    while step() do ()
    if !modified then return view
    val values = mutable.HashMap.empty[Slot, Type]
    val live = mutable.ArrayBuffer.from(interface.slots)
    roots.foreach(_.collect(s => live += s))
    SccAnalysis.sccsFrom((s: Slot) => s.children, live).foreach:
      case s :: Nil =>
        values(s) = s.content match
          case v: Variable => v.name
          case t: Type => t
          case op: Operation => op.build(values)
          case p: Embedded => p.mapper(values)(s.pol)(p.original)
      case _ => die
    val bounds = List.newBuilder[Bound]
    view.bounds.lazyZip(roots).foreach((b, root) => root.emit(values, c => bounds += b.copy(c = c)))
    rewriteInterface(view, interface.mapper(values), bounds.result())
