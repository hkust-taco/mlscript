package hkmc2
package typing
package logicsub

import hkmc2.utils.*, shorthands.*
import semantics.*, utils.*
import Message.MessageContext
import scala.collection.mutable.LinkedHashSet

/** Evaluation order within one typing run. A strict operand contributes its
  * effects under the incoming condition. Only the continuation requires the
  * operand to have produced a value. Lexical bindings share this context. */
private[logicsub] final class Evaluation:
  private var emitted = Vector.newBuilder[WhenInhabited[Type]]
  private var live = CallDomain.always
  private var prefix = CallDomain.always
  private var warned = false

  private val writes = scala.collection.mutable.HashSet.empty[Symbol]

  /** Record assignments before checking closures and guards. A write in a
    * nested closure affects the same location as a read in its parent.
    * A single initializing definition does not make a binding mutable. */
  def indexWrites(root: Term): Unit =
    val seen = scala.collection.mutable.HashSet.empty[Identity[Statement]]
    @scala.annotation.tailrec
    def statements(stats: Ls[Statement]): Unit = stats match
      case DefinitionGroups.Initializer(binding, rest) =>
        visit(binding.rhs)
        statements(rest)
      case first :: rest =>
        visit(first)
        statements(rest)
      case Nil => ()
    def visit(s: Statement): Unit = if seen.add(Identity(s)) then
      s match
        case Term.Assgn(lhs, _) => lhs.withoutCaptures match
          case r: (Term.SimpleRef | Term.MemberRef) => writes += r.sym
          case _ => ()
        case DefineVar(sym, _) => writes += sym
        case _ => ()
      s match
        case td: TermDefinition => td.body.foreach(visit)
        case cls: ClassLikeDef =>
          cls.ext.foreach(visit)
          visit(cls.body.blk)
        case Term.Blk(stats, result) =>
          statements(stats)
          visit(result)
        case Term.Rcd(_, stats) => statements(stats)
        case _ => s.subStatements.foreach(visit)
    visit(root)

  def reassigned(sym: Symbol): Bool = writes(sym)

  def inputs: CallDomain = live
  def reach: CallDomain = prefix
  def dead: Bool = prefix.contains(Bot)

  private var warnings = Option.empty[LinkedHashSet[Loc]]

  private def warn(loc: Loc)(using Raise): Unit = warnings match
    case S(pending) => pending += loc
    case N => raise(WarningReport(msg"This expression is unreachable." -> S(loc) :: Nil))

  /** An intersection can check the same body under several parameter types.
    * Warn only where every check excludes the same expression. */
  def checkAll[A](cases: Ls[A])(check: A => Unit)(using Raise): Unit =
    val outer = warnings
    val common = LinkedHashSet.empty[Loc]
    try
      cases.iterator.zipWithIndex.foreach: (c, index) =>
        val pending = LinkedHashSet.empty[Loc]
        warnings = S(pending)
        check(c)
        if index == 0 then common ++= pending else common.filterInPlace(pending)
    finally warnings = outer
    common.foreach(warn)

  /** A sequence of dead expressions merits a single warning on its first
    * source expression. The implicit end of a block has no source to warn on. */
  def unreachable(t: Term)(using Raise): Bool = checkDead(t)(warn)

  private def checkDead(t: Term)(report: Loc => Unit): Bool =
    if dead && !warned && !t.isInstanceOf[Term.OmittedResult] then
      t.toLoc.foreach: loc =>
        warned = true
        report(loc)
    dead

  /** A pattern split can repeat the same continuation on several paths.
    * A source expression merits a warning only if every path to it fails.
    * For example, a successful class test can leave a later field test
    * that takes the same fallback as a failed class test. */
  final class Branches:
    private val skipped = scala.collection.mutable.LinkedHashMap.empty[Loc, Bool]

    def reached(term: Term): Unit = term.toLoc.foreach(loc => skipped(loc) = false)

    def unreachable(term: Term): Bool =
      if !dead then reached(term)
      checkDead(term)(loc => skipped.getOrElseUpdate(loc, true))

    def report()(using Raise): Unit = skipped.foreach((loc, dead) => if dead then warn(loc))

  def emit(effect: WhenInhabited[Type]): Unit =
    if !dead && effect.value != Bot then
      emitted += WhenInhabited.result(prefix ++ effect.domain, effect.value)

  def stop(): Unit = prefix = CallDomain.never

  private def requirements(value: WhenInhabited[InfType]): CallDomain = value.value match
    case t: Type => value.domain ++ CallDomain.of(Iterator.single(t))
    case _ => value.domain

  private def empty(domain: CallDomain)(using ctx: InfCtx, cc: CCtx): Bool =
    domain.types.exists(t => cc.cache.facts.below(t, Bot))

  def mayReturn(value: WhenInhabited[InfType])(using InfCtx, CCtx): Bool =
    !dead && !empty(requirements(value))

  // A reference can denote an implicit getter call. Ordinary bindings already
  // hold values, including the refined subject of a successful pattern test.
  private def boundValue(origin: Term)(using ctx: InfCtx): Bool = origin.withoutCaptures match
    case r: (Term.SimpleRef | Term.MemberRef) =>
      ctx.get(r.sym).exists(_.isInstanceOf[WhenInhabited[?]])
    case _ => false

  /** Record a fresh result whose production follows from the current
    * inputs. A conditional result must keep its guard on every use. */
  def witness(v: InfVar): Unit =
    live = live ++ CallDomain.of(Iterator.single(v))

  def guaranteed(domain: CallDomain): Bool = domain.types.forall(live.contains)

  def guaranteed(value: WhenInhabited[InfType]): Bool = guaranteed(requirements(value))

  /** Extend the continuation with the conditions on a strict result.
    * Arguments supplied by the current invocation already have values.
    * A long prefix gets a shared witness so that subsequent obligations
    * and effects need not copy all preceding emptiness tests. */
  def returned(value: WhenInhabited[InfType], origin: Term)
      (using ctx: InfCtx, cc: CCtx, state: Elaborator.State, tl: TL, raise: Raise): Unit =
    if !dead then
      val required = requirements(value)
      if required.nonEmpty then
        if empty(required) then stop()
        else if !boundValue(origin) && !required.types.forall(t => prefix.contains(t) || live.contains(t)) then
          prefix = prefix ++ required.assuming(live)
          if prefix.size > 1 then
            val reached = InfVar(ctx.lvl, InfVarSymbol(TempSymbol(S(origin), N, "reach"), ""), false)
            ctx.constrain(prefix.guard(SubOr(Top, reached, N)))
            prefix = CallDomain.of(Iterator.single(reached))

  /** A subexpression exports the conditions on its result explicitly. Its
    * internal sequencing is local, but all effects occur in the caller. */
  def scoped[A](body: => A): A =
    val saved = prefix
    val previous = warned
    try body
    finally
      prefix = saved
      warned = previous

  /** Collect effects separately so a branch can join them under its own
    * pattern tests, including effects of a nonreturning arm. */
  def capture[A](body: => A): (A, Vector[WhenInhabited[Type]]) =
    val outer = emitted
    emitted = Vector.newBuilder[WhenInhabited[Type]]
    try
      val result = body
      (result, emitted.result())
    finally emitted = outer

  /** Check a declaration independently of the reachability of its first
    * use. Its strict body collects effects in its own evaluation. */
  def fresh[A](body: => A): A = scoped:
    prefix = CallDomain.always
    warned = false
    body

  /** Start a separate evaluation for a delayed body or a new checking scope. */
  def isolated[A](inputs: CallDomain)(body: => A): (A, Vector[WhenInhabited[Type]]) =
    val previous = live
    fresh:
      live = previous ++ inputs
      try capture(body)
      finally live = previous
