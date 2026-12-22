package hkmc2
package typing
package logicsub

import scala.collection.mutable
import hkmc2.utils.*, shorthands.*
import semantics.*, Term.SimpleRef
import utils.*

/** The joint condition on scrutinee values that reach a point in a split.
  * Conjunction keeps enclosing tests in scope. Disjunction joins failures
  * that lead to the same continuation. */
private[logicsub] enum MatchCtx:
  case Always, Never
  case Test(subject: MatchCtx.Subject, pattern: ClassLikeType, positive: Bool)
  case Both(left: MatchCtx, right: MatchCtx)
  case Either(left: MatchCtx, right: MatchCtx)

  def and(that: MatchCtx): MatchCtx = (this, that) match
    case (Never, _) | (_, Never) => Never
    case (Always, r) => r
    case (l, Always) => l
    case (l, r) if l === r => l
    case _ => Both(this, that)
  def or(that: MatchCtx): MatchCtx = (this, that) match
    case (Always, _) | (_, Always) => Always
    case (Never, r) => r
    case (l, Never) => l
    case (l, r) if l === r => l
    case _ => Either(this, that)

  lazy val tests: Vector[Test] = this match
    case t: Test => Vector.single(t)
    case Both(l, r) => l.tests ++ r.tests
    case Either(l, r) => l.tests ++ r.tests
    case Always | Never => Vector.empty

  // An observation on one side of a disjunction may have no value on
  // the other. Only unconditional tests can identify a stored field.
  private def conjuncts: Iterator[Test] = this match
    case t: Test => Iterator.single(t)
    case Both(l, r) => l.conjuncts ++ r.conjuncts
    case _ => Iterator.empty

  private lazy val subjects = tests.iterator.map(_.subject).toSet

  private def decide(s: MatchCtx.Subject, accepts: ClassLikeType => Bool): MatchCtx = this match
    case Test(`s`, p, pos) => if accepts(p) === pos then Always else Never
    case Both(l, r) => l.decide(s, accepts).and(r.decide(s, accepts))
    case Either(l, r) => l.decide(s, accepts).or(r.decide(s, accepts))
    case _ => this

  /** Partitions one scrutinee's domain and leaves the condition on the others
    * attached to each part. Class and literal tests inspect nominal tags, so
    * each value has a most specific matching tag or misses every test. */
  def partition(s: MatchCtx.Subject)(using ctx: InfCtx): Ls[(Type, MatchCtx)] =
    val patterns = tests.iterator.collect { case Test(`s`, p, _) => p }.distinct.toVector
    // Record tests check for the presence of their keys. Distinct rows
    // can overlap even when neither implies the other.
    def sub(p: ClassLikeType, q: ClassLikeType) = p.sym.isSubtagOf(q.sym) &&
      q.refinement.forall((label, _) => p.fieldsByLabel.contains(label))
    // If incomplete declarations leave two tests' overlap unknown, all paths
    // consistent with the other scrutinees must remain possible.
    if patterns.indices.exists(i => patterns.iterator.take(i).exists(q =>
        !sub(patterns(i), q) && !sub(q, patterns(i)) && !patterns(i).sym.isDisjointFrom(q.sym))) then
      // Keep the facts about this scrutinee and the facts about the
      // others separately. Dropping their correlation avoids enumerating
      // every subset of overlapping rows. In particular, a record test
      // after a class test must keep the class in the successful arm.
      def project(path: MatchCtx): (Type, MatchCtx) = path match
        case Test(`s`, p, pos) => (if pos then p else ~p) -> Always
        case Both(l, r) =>
          val (a, x) = project(l)
          val (b, y) = project(r)
          (a & b) -> x.and(y)
        case Either(l, r) =>
          val (a, x) = project(l)
          val (b, y) = project(r)
          (a | b) -> x.or(y)
        case Never => Bot -> Never
        case other => Top -> other
      return project(this) :: Nil
    val parts = mutable.LinkedHashMap.empty[MatchCtx, Type]
    def add(r: Type, rest: MatchCtx): Unit = if rest != Never then
      parts.update(rest, parts.getOrElse(rest, Bot) | r)
    for p <- patterns do
      val narrower = patterns.iterator.filter(q => q != p && sub(q, p)).foldLeft[Type](Bot)(_ | _)
      add(p & ~narrower, decide(s, sub(p, _)))
    add(~patterns.foldLeft[Type](Bot)(_ | _), decide(s, _ => false))
    parts.iterator.map((rest, r) => r -> rest).toList

private[logicsub] object MatchCtx:
  /** All tests on a binding use the same scrutinee and its original type. */
  final class Subject(val ref: SimpleRef, val tpe: Type)

  /** Interprets match conditions for a returning if and its nested arms. A shared reachability
    * variable receives Top when any alternative can reach a join. Guards on
    * that variable let each subsequent constraint use the whole disjunction
    * without distributing its fallback over every incoming path. */
  final class SplitTyping(using Elaborator.State, TL, Raise):
    private val subjects = mutable.HashMap.empty[Symbol, Subject]
    private case class FieldRead(root: Symbol, field: TermSymbol, qualifier: Opt[Symbol])
    private type Read = Symbol | FieldRead
    private val reads = mutable.HashMap.empty[Symbol, Read]
    // An alias of a successful pattern denotes the original scrutinee.
    // Keep its stable field tests available under either name.
    private val aliases = mutable.HashMap.empty[Symbol, Symbol]
    private def original(sym: Symbol): Symbol = aliases.getOrElse(sym, sym)

    /** Whether each object keeps the value of `field` for as long as it exists. A `val` member
      * does, including one that a foreign declaration gives its class: such a declaration uses
      * `fun` for a property that other code changes. A field of a record type gives no such
      * guarantee: a record type without `mut` also describes the records and the class instances
      * that other references can assign. */
    private def immutableStorage(field: TermSymbol): Bool = field match
      case record: RecordFieldSymbol => record.isImmutableStorage
      case _ => field.k == syntax.ImmutVal

    /** Repeated selections can share a test only when neither the receiver
      * nor its field can change. A getter may compute a different result on
      * every read, even if the receiver itself is immutable. */
    private def stable(term: Term)(using ctx: InfCtx, erasure: codegen.Erasure): Opt[Read] =
      term.withoutCaptures match
        case ref: Term.MemberRef if !ctx.evaluation.reassigned(ref.sym) &&
            ref.resolvedSym.flatMap(_.asTrm).exists(t => t.k == syntax.ImmutVal || t.k == syntax.Fun) =>
          ctx.completed(ref.sym).collect { case (_, _: WhenInhabited[?]) => ref.sym }
        case sel: Term.NewSel if !sel.hasDynamicTarget && sel.keyAccess.isEmpty && !sel.isErroneous =>
          (sel.prefix.withoutCaptures, sel.resolvedTargets) match
            case (SimpleRef(root), (field: TermSymbol) :: Nil) if !ctx.evaluation.reassigned(root) &&
                immutableStorage(field) => S(FieldRead(original(root), field, sel.cls.flatMap(_.resolvedSym)))
            case _ => N
        case _ => N

    def remember(name: Symbol, term: Term)(using ctx: InfCtx, erasure: codegen.Erasure): Unit =
      term.withoutCaptures match
        case SimpleRef(root) if !ctx.evaluation.reassigned(root) && !ctx.evaluation.reassigned(name) =>
          aliases(name) = original(root)
        case _ => stable(term).foreach(key => reads(name) = key)

    /** An extraction reads the field once. Only an immutable declaration
      * on the subject or a class it matched establishes that a later
      * selection must give the same value. A structural view alone may
      * describe a writable field. */
    def rememberField(name: Symbol, subject: Subject, label: FieldLabel, path: MatchCtx)(using ctx: InfCtx): Unit =
      val root = subject.ref.sym
      if !ctx.evaluation.reassigned(root) then
        val known = subject.tpe match
          case c: ClassLikeType => Iterator.single(c)
          case _ => Iterator.empty
        val tested = path.conjuncts.collect { case Test(`subject`, p, true) => p }
        (known ++ tested).flatMap(_.declaration(label)).find(d => immutableStorage(d._1)).foreach: (field, _) =>
          reads(name) = FieldRead(original(root), field, N)

    /** A split can have several unrelated tests of the same field. Only
      * observations on the path reaching this read justify a refinement. */
    private def observation(term: Term, arm: Arm)(using InfCtx, codegen.Erasure): Opt[Subject] =
      stable(term).flatMap: key =>
        arm.path.tests.reverseIterator.map(_.subject).find(s => reads.get(s.ref.sym).contains(key))

    def previous(term: Term, arm: Arm)(using InfCtx, codegen.Erasure): Opt[InfType] =
      observation(term, arm).flatMap(s => arm.binding(s.ref.sym))

    /** Return the result of a stable selection under the tests that reached
      * this arm. A short-circuited test may have skipped the original read,
      * whose bounds then cover only some of the incoming paths. Check the
      * selection on this arm too, before using its conditional refinements. */
    def select(term: Term.NewSel, arm: Arm)(read: => InfType)
        (using ctx: InfCtx, cc: CCtx, erasure: codegen.Erasure): InfType =
      observation(term, arm) match
        case N => read
        case S(s) if arm.path.conjuncts.exists(_.subject is s) => arm.binding(s.ref.sym).get
        case S(s) => read match
          case t: Type =>
            ctx.demand(SubOr(t, s.tpe, N))
            arm.binding(s.ref.sym).get
          case other => other

    // A caller can pass the whole receiver on the strength of a test of
    // one of its stable fields. Preserve that evidence on the receiver
    // even when the test used a temporary for the extracted value.
    private def fieldViews(path: MatchCtx)(using InfCtx): Map[Symbol, Type] =
      val fields = mutable.HashMap.empty[Symbol, Type]
      path.conjuncts.foreach: test =>
        reads.get(test.subject.ref.sym) match
          case S(FieldRead(root, field, _)) =>
            val ty = if test.positive then test.pattern else ~test.pattern
            val row = InfCtx.refinedObj((FieldLabel.of(field) -> ty) :: Nil)
            fields(root) = fields.get(root).fold[Type](row)(_ & row)
          case _ => ()
      fields.toMap

    // A join introduced inside a polymorphic definition belongs to that
    // definition's constraint store and must be instantiated with its scheme.
    private val guards = mutable.HashMap.empty[(InfCtx, MatchCtx), Opt[Ls[SubOr]]]

    def subject(ref: SimpleRef, tpe: => Type)(using ctx: InfCtx): Subject =
      if ctx.evaluation.reassigned(ref.sym) then Subject(ref, tpe)
      else subjects.getOrElseUpdate(ref.sym, Subject(ref, tpe))

    /** Returns emptiness checks whose disjunction proves that the arm is
      * unreachable, or None when the pattern tests already rule out the arm. */
    private def guard(path: MatchCtx)(using ctx: InfCtx, cc: CCtx): Opt[Ls[SubOr]] =
      guards.getOrElseUpdate(ctx -> path, path match
        case Always => S(Nil)
        case Never => N
        // A failed scrutinee excludes neither side of a pattern test.
        case Test(s, _, _) if s.tpe.toBasic === ctx.prim.recovery => S(Nil)
        case Test(s, p, pos) => S(SubOr(s.tpe, if pos then ~p else p, N) :: Nil)
        // Independent sets of scrutinees admit a joint assignment whenever
        // each side admits one. Shared scrutinees need a common refinement.
        case Both(l, r) if !l.subjects.exists(r.subjects) =>
          for
            a <- guard(l)
            b <- guard(r)
          yield a ::: b
        case _ =>
          val s = path.tests.head.subject
          val edges = path.partition(s).flatMap: (r, tail) =>
            guard(tail).map(rest => if r === Top || s.tpe.toBasic === ctx.prim.recovery then rest else SubOr(s.tpe, ~r, N) :: rest)
          edges match
            case Nil => N
            case edge :: Nil => S(edge)
            case alternatives =>
              val reached = InfVar(ctx.lvl, InfVarSymbol(TempSymbol(S(s.ref), N, "reach"), ""), false)
              alternatives.foreach(edge => ctx.constrain(edge.foldRight(SubOr(Top, reached, N))(_.or(_))))
              S(SubOr(reached, Bot, N) :: Nil)
      )

    /** A statically excluded arm needs no constraints or effects. */
    def impossible(path: MatchCtx)(using ctx: InfCtx, cc: CCtx): Bool =
      guard(path).forall(_.exists(c => cc.cache.facts.below(c.x, c.y)))

    private[MatchCtx] def constrain(path: MatchCtx, c: SubOr)(using ctx: InfCtx, cc: CCtx): Unit =
      guard(path).foreach(edge => ctx.constrain(edge.foldRight(c)(_.or(_))))

    def under(path: MatchCtx, lexical: InfCtx)(using CCtx): InfCtx =
      if path === Always then lexical else
        val active = Arm(this, path, lexical.arm)(using lexical.unguarded)
        new ThenCtx(lexical.unguarded, lexical, active):
          private lazy val views = fieldViews(path)(using lexical)
          override def get(sym: Symbol): Opt[Binding] =
            if evaluation.reassigned(sym) then super.get(sym)
            else
              val binding = active.binding(sym).map(WhenInhabited.always).orElse(super.get(sym))
              (binding, views.get(original(sym))) match
                case (S(WhenInhabited(domain, t: Type)), S(view)) => S(WhenInhabited(domain, t & view))
                case _ => binding

  /** The lexical refinements and guarded constraints of one arm. Nested splits
    * extend its path before computing reachability, so they can reuse facts
    * about the same runtime values even when several paths enter the arm. */
  final class Arm(val split: SplitTyping, val path: MatchCtx, outer: Opt[Arm])
      (using base: InfCtx, cc: CCtx, state: Elaborator.State, tl: TL, raise: Raise):
    private val bindings = mutable.HashMap.empty[Symbol, InfType]
    private val projections = mutable.HashMap.empty[InfVarSymbol, Subject]
    private def projection(v: InfVarSymbol): Opt[Subject] =
      projections.get(v).orElse(outer.flatMap(_.projection(v)))
    private def hasProjections: Bool = projections.nonEmpty || outer.exists(_.hasProjections)

    def binding(sym: Symbol): Opt[InfType] =
      path.tests.find(_.subject.ref.sym === sym).map: t =>
        val s = t.subject
        bindings.getOrElseUpdate(sym, path.partition(s) match
          case Nil => Bot
          case (r, _) :: Nil => s.tpe & r
          case alternatives =>
            // A lexical binding can capture the projection beyond this scope.
            // Its bounds retain the possible values after the arm has returned.
            val value = InfVar(base.lvl, InfVarSymbol(s.ref.sym, ""), false)
            alternatives.foreach: (r, rest) =>
              val bound = SubOr(s.tpe & r, value, N)
              split.constrain(rest, bound)
            projections += value.sym -> s
            value
        )

    /** Enforces a bound for each feasible combination of the scrutinees it uses.
      * The remaining condition guards the bound once across incoming paths. */
    def enforce(c: SubOr, target: InfCtx)(using cc: CCtx): Unit =
      val used = mutable.LinkedHashMap.empty[Subject, Set[InfVarSymbol]]
      object Scan extends TypeTraverser:
        override def apply(pol: Bool)(t: Type): Unit = t.toBasic match
          case v: InfVar => projection(v.sym).foreach: s =>
            used.update(s, used.getOrElse(s, Set.empty) + v.sym)
          case _ => super.apply(pol)(t)
      if hasProjections then Scan(c)

      def emit(path: MatchCtx, refs: Ls[(Subject, Set[InfVarSymbol])], c: SubOr): Unit = refs match
        case Nil => split.constrain(path, c)(using target, cc)
        case (s, vars) :: vs =>
          path.partition(s).foreach: (r, rest) =>
            object Replace extends TypeMap:
              override def apply(pol: Bool)(t: Type): Type = t.toBasic match
                case i: InfVar if vars.contains(i.sym) => s.tpe & r
                case _ => super.apply(pol)(t)
            val bound = Replace(c)
            emit(rest, vs, if r === Top then bound else SubOr(s.tpe, ~r, N).or(bound))
      emit(path, used.toList, c)
