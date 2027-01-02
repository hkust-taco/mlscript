package hkmc2
package typing
package logicsub

import scala.collection.mutable
import hkmc2.utils.*, shorthands.*
import semantics.{Elaborator, InfVarSymbol}

/** Simplifies inferred types together with the subtype obligations that give
  * their variables meaning. All rewrites operate on a snapshot. A bound in a
  * disjunction can disappear only when the remaining formula is equivalent. */
private[logicsub] object TypeSimplifier:
  /** The owner identifies bounds that instantiation copies with a quantified
    * variable. Other obligations must be replayed in the caller's context. */
  final case class Bound(c: SubOr, owner: Opt[InfVar])
  /** A callable class has a second, term-level name for its constructor.
    * Both lines share the same type and bounds. */
  final case class Heading(text: Str, overload: Opt[Str])
  /** A member introduces its own quantifiers and obligations. Its free
    * variables participate in the enclosing signature's polarity analysis.
    * A writable field exposes the same type in both directions. */
  final case class Member(heading: Heading, getter: Bool, writable: Bool, signature: Result)
  final case class Result(body: InfType, bounds: Ls[Bound], members: Ls[Member]):
    def literalBounds: DisplayBounds = DisplayBounds(bounds.map(_.c), Map.empty)

  // False inside a disjunction. The solver diagnoses an unconditional failure.
  private[logicsub] val impossible = SubOr(Top, Bot, N)

  private def plainTag(t: ClassLikeType): Bool = t.args.isEmpty && t.refinement.isEmpty

  // These are sufficient local proofs. In particular, a variable can denote
  // bottom, so distinct heads in two tests on a variable do not prove failure.
  private[logicsub] def subtype(x: Type, y: Type): Bool = x === y || x === Bot || y === Top || ((x, y) match
    case (a: ClassLikeType, b: ClassLikeType) if plainTag(b) =>
      a.sym.isSubtagOf(b.sym)
    case (a: ClassLikeType, Neg(b: ClassLikeType)) => a.sym.isDisjointFrom(b.sym)
    case (Union(a, b), Union(c, d)) if a === d && b === c => true
    case (Inter(l, r), _) => l === y || r === y
    case (_, Union(l, r)) => x === l || x === r
    case _ => false)

  private[logicsub] def disjoint(x: Type, y: Type): Bool = (x, y) match
    case (a: ClassLikeType, b: ClassLikeType) => a.sym.isDisjointFrom(b.sym)
    case (Neg(a), b) => subtype(b, a)
    case (a, Neg(b)) => subtype(a, b)
    case _ => false

  private[logicsub] def union(x: Type, y: Type): Type =
    if subtype(x, y) then y else if subtype(y, x) then x
    else (x, y) match
      case (Neg(a), b) if subtype(a, b) => Top
      case (a, Neg(b)) if subtype(b, a) => Top
      case _ => Union(x, y)

  private[logicsub] def inter(x: Type, y: Type): Type =
    if subtype(x, y) then x else if subtype(y, x) then y
    else if disjoint(x, y) then Bot else Inter(x, y)

  /** Rewrites the conjuncts of upper bounds and intersects them. An exclusion
    * removes matching union members and continues to restrict the survivors. */
  private def intersectBounds(types: Iterator[Type])(rewrite: Type => Type): Type =
    if !types.hasNext then return Top
    val first = types.next()
    if !types.hasNext && !first.toBasic.isInstanceOf[Inter] then return rewrite(first)
    val positive = mutable.LinkedHashSet.empty[Type]
    val negative = mutable.LinkedHashSet.empty[Type]
    val excluded = mutable.HashSet.empty[Type]
    // Flatten a shared intersection once, even if several parents contain it.
    val seen = java.util.Collections.newSetFromMap(new java.util.IdentityHashMap[Type, java.lang.Boolean])
    def exclude(t: Type): Unit = t.toBasic match
      case Union(l, r) =>
        exclude(l)
        exclude(r)
      case t => excluded += t
    def collect(t: Type): Unit = if seen.add(t) then t.toBasic match
      case Inter(l, r) =>
        collect(l)
        collect(r)
      case atom => rewrite(atom) match
        case neg @ Neg(n) => if negative.add(neg) then exclude(n)
        case other => positive += other
    collect(first)
    types.foreach(collect)
    def prune(t: Type): Type = t.toBasic match
      case Union(l, r) => union(prune(l), prune(r))
      case t => if excluded(t) then Bot else t
    val terms = if excluded.isEmpty then positive.iterator else positive.iterator.map(prune)
    (terms ++ negative.iterator).foldLeft[Type](Top)(inter)

  /** Conjoins bounds with the same subject and fallback using
    * (X <: A ∨ K) ∧ (X <: B ∨ K) ≡ X <: A & B ∨ K. */
  private def mergeUpperBounds(bounds: Ls[Bound]): Ls[Bound] = bounds match
    case Nil | _ :: Nil => bounds
    case _ =>
      // An owner determines where instantiation will find this obligation.
      def key(b: Bound) = (b.c.x, b.c.cs, b.owner)
      val groups = bounds.groupMap(key)(_.c.y)
      // Keep independent bounds when their meet is a residual intersection.
      // The solver's DNF for an intersection of unions can take exponential space.
      val merged = groups.iterator.collect { case (k, ys @ (_ :: _ :: _)) =>
        k -> intersectBounds(ys.iterator)(identity)
      }.filterNot(_._2.isInstanceOf[Inter]).toMap
      if merged.isEmpty then bounds else
        val emitted = mutable.HashSet.empty[(Type, Opt[Ls[SubOr]], Opt[InfVar])]
        bounds.flatMap: b =>
          val k = key(b)
          merged.get(k) match
            case None => b :: Nil
            case Some(y) if emitted.add(k) => b.copy(c = b.c.copy(y = y)) :: Nil
            case _ => Nil

  private[logicsub] def complement(t: Type): Type = t match
    case Top => Bot
    case Bot => Top
    case Neg(v) => v
    case v => Neg(v)

  private[logicsub] class Rewrite(sub: collection.Map[InfVar, Type]) extends TypeMap:
    override def applyArg(pol: Bool)(a: TypeArg): TypeArg = a match
      case t: Type => apply(pol)(t)
      case Wildcard(in, out) if in eq out =>
        // Substitution is independent of polarity. Preserve the shared operand.
        val t = apply(pol)(in)
        Wildcard(t, t)
      case w: Wildcard => super.applyArg(pol)(w)
    override def apply(pol: Bool)(t: Type): Type = t.toBasic match
      case AliasName(name) => name.mapped(this, pol)
      case v: InfVar => sub.getOrElse(v, v)
      case Union(l, r) => union(apply(pol)(l), apply(pol)(r))
      case i: Inter => intersectBounds(Iterator.single(i))(apply(pol))
      case Neg(n) => complement(apply(!pol)(n))
      case Top if t.isInstanceOf[MissingType] => t // Preserve the declaration behind a missing type.
      case other => super.apply(pol)(other)
    def body(t: InfType): InfType = t match
      case w: WhenInhabited[InfType] => WhenInhabited.mapped(w, apply(true), body(w.value))
      case t: Type => apply(true)(t)
      case f: PolyFunType => f.copy(args = f.args.map(body), ret = body(f.ret), eff = apply(true)(f.eff))
      case p: PolyType => p // Nested quantifiers have their own scope.

  private def visitBody(t: InfType, pol: Bool, scan: TypeTraverser, nested: PolyType => Unit): Unit = t match
    case w: WhenInhabited[InfType] =>
      w.domain.types.foreach(scan(pol))
      visitBody(w.value, pol, scan, nested)
    case t: Type => scan(pol)(t)
    case PolyFunType(args, ret, eff, _) =>
      args.foreach(visitBody(_, !pol, scan, nested))
      visitBody(ret, pol, scan, nested)
      scan(pol)(eff)
    case p: PolyType => nested(p)

  // An enclosing substitution sees all the uses in the interface at once.
  // Member constraints count as uses, never as defining bounds for the
  // enclosing variables. They need only hold under the member's binder.
  private[logicsub] def visitInterface(view: Result, scan: TypeTraverser): Unit =
    visitBody(view.body, true, scan, _ => ())
    def visit(m: Member): Unit =
      val ty = m.signature.body match
        case p: PolyType => p.body
        case t => t
      visitBody(ty, true, scan, _ => ())
      if m.writable then visitBody(ty, false, scan, _ => ())
      m.signature.bounds.foreach(b => scan(b.c))
      m.signature.members.foreach(visit)
    view.members.foreach(visit)

  private[logicsub] def variables(f: TypeTraverser => Unit): Set[InfVar] =
    val vs = Set.newBuilder[InfVar]
    object Scan extends TypeTraverser:
      private val seen = java.util.Collections.newSetFromMap(new java.util.IdentityHashMap[Type, java.lang.Boolean])
      private val clauses = java.util.Collections.newSetFromMap(new java.util.IdentityHashMap[SubOr, java.lang.Boolean])
      override def apply(c: SubOr): Unit = if clauses.add(c) then super.apply(c)
      override protected def invariant(pol: Bool, t: Type): Unit = apply(pol)(t)
      override def apply(pol: Bool)(t: Type): Unit = if seen.add(t) then t.toBasic match
        case AliasName(_) => super.apply(pol)(t)
        case v: InfVar => vs += v
        case _ => super.apply(pol)(t)
    f(Scan)
    vs.result()

  /** Prunes independently satisfied members of a subtype comparison. Residual
    * members share the original fallback. Only unconditional facts whose two
    * endpoints survive pruning can justify a rewrite of another bound. */
  private class MemberCoverage(facts: Ls[(Type, Type)]):
    private val stable = facts.filterNot((x, y) => x.isInstanceOf[Union] || y.isInstanceOf[Inter])
    private val upper = stable.groupMap(_._1)(_._2)
    private val lower = stable.groupMap(_._2)(_._1)

    private def members(t: Type, union: Bool): Ls[Type] =
      val seen = java.util.Collections.newSetFromMap(new java.util.IdentityHashMap[Type, java.lang.Boolean])
      val parts = List.newBuilder[Type]
      def collect(t: Type): Unit = if seen.add(t) then t match
        case Union(l, r) if union =>
          collect(l)
          collect(r)
        case Inter(l, r) if !union =>
          collect(l)
          collect(r)
        case atom => parts += atom
      collect(t)
      parts.result()

    private case class Witnesses(terms: Set[Type], tags: Set[ClsTag])
    private val supers = new java.util.IdentityHashMap[Type, Witnesses]
    private val subs = new java.util.IdentityHashMap[Type, Witnesses]

    // A lower intersection is below each conjunct. An upper union admits
    // each disjunct. Index witnesses so two wide unions can match members
    // without comparing every disjunct of one with every disjunct of the other.
    private def witnesses(t: Type, upwards: Bool): Witnesses =
      val cache = if upwards then supers else subs
      cache.computeIfAbsent(t, root =>
        val parts = members(root, union = !upwards)
        val terms = Set.newBuilder[Type]
        val tags = Set.newBuilder[ClsTag]
        parts.foreach: part =>
          terms += part
          part match
            case a: ClassLikeType if upwards =>
              tags += a.sym
              terms += InfCtx.mkTag(a.sym)
              a.sym.ancestors.foreach(p => terms += InfCtx.mkTag(p))
            case Neg(a: ClassLikeType) if !upwards => tags += a.sym
            case _ => ()
        Witnesses(terms.result(), tags.result()))

    private def proves(x: Type, y: Type): Bool =
      if subtype(x, y) then true
      else if x.isInstanceOf[Inter] || y.isInstanceOf[Union] then
        val xs = witnesses(x, true)
        val ys = witnesses(y, false)
        val common = if xs.terms.size <= ys.terms.size then xs.terms.exists(ys.terms)
          else ys.terms.exists(xs.terms)
        common || xs.tags.exists(a => ys.tags.exists(a.isDisjointFrom))
      else false

    def prune(lhs: Type, rhs: Type): (Type, Type) =
      case class Member(tpe: Type, bounds: Ls[Type])
      def established(l: Member, r: Member): Bool =
        proves(l.tpe, r.tpe) || l.bounds.exists(proves(_, r.tpe)) || r.bounds.exists(proves(l.tpe, _))
      // Look up each member's facts once. In particular, a wide upper union
      // should not be rehashed for every disjunct of a wide lower union.
      val ls = members(lhs, true).map(t => Member(t, upper.getOrElse(t, Nil)))
      val rs = members(rhs, false).map(t => Member(t, lower.getOrElse(t, Nil)))
      val keepL = if lhs.isInstanceOf[Union] then ls.filterNot(l => rs.forall(established(l, _))) else ls
      val keepR = if rhs.isInstanceOf[Inter] then rs.filterNot(r => keepL.forall(established(_, r))) else rs
      val x = if keepL eq ls then lhs else keepL.iterator.map(_.tpe).reduceOption[Type](Union.apply).getOrElse(Bot)
      val y = if keepR eq rs then rhs else keepR.iterator.map(_.tpe).reduceOption[Type](Inter.apply).getOrElse(Top)
      x -> y

  /** Simplifies A ∨ (B₁ ∧ … ∧ Bₙ). In the fallback we know A failed.
    * Only unconditional bounds from the enclosing conjunction supply facts
    * about other branches. No distribution or search is needed. */
  private def simplifyGuards(bounds: Ls[Bound])(using ctx: InfCtx): Ls[Bound] =
    val facts = bounds.iterator.collect { case Bound(SubOr(x, y, None), _) => x -> y }.toList
    val upper = facts.groupMap(_._1)(_._2)
    val lower = facts.groupMap(_._2)(_._1)
    lazy val coverage = new MemberCoverage(facts)
    val structural = new StructuralFacts
    type Failed = Map[Type, Ls[Type]]
    def go(original: SubOr, failed: Failed, nested: Bool): Ls[SubOr] =
      // Substitution can put a product in a previously variable emptiness
      // test. Attach its inherited conjunction once, at the end of the chain.
      val c = (original.x, original.y) match
        case (p: ClassLikeType, Bot) =>
          ConstraintSolver.emptyAlternatives(p.strictComponents) match
            case Nil => original.copy(x = Top)
            case arms => arms.init.foldRight(arms.last.copy(cs = original.cs))(_.or(_))
        case _ => original
      val SubOr(lhs, rhs, suffix) = c
      val (x, y) = if lhs.isInstanceOf[Union] || rhs.isInstanceOf[Inter] then coverage.prune(lhs, rhs)
        else lhs -> rhs
      // A top-level fact cannot justify removing itself.
      val implied = (nested || suffix.isDefined) && (
        upper.get(x).exists(_.exists(subtype(_, y))) || lower.get(y).exists(_.exists(subtype(x, _))))
      val boolCovered = x match
        case b: ClassLikeType if ctx.prim.isBool(b) => ctx.prim.boolCases.forall(structural.below(_, y))
        case _ => false
      if structural.below(x, Bot) || subtype(x, y) || boolCovered || implied then Nil
      else
        // Failure of A <: P witnesses a value in A & ¬P. A strict
        // call on that refined argument therefore needs no emptiness guard.
        // Compare complements structurally without distributing negation.
        def overlap(a: Type, b: Type): Bool = failed.get(a).exists(_.exists: excluded =>
          (excluded.toBasic, b.toBasic) match
            case (Neg(included), _) => structural.below(included, b)
            case (_, Neg(n)) => structural.below(n, excluded)
            case _ => false)
        val refuted = failed.get(x).exists(_.exists(subtype(y, _))) || ((x, y) match
          case (Inter(a, b), Bot) => overlap(a, b) || overlap(b, a)
          case (Top, Bot) => true
          case (a: ClassLikeType, Bot) => plainTag(a)
          case (a: ClassLikeType, b: ClassLikeType) => plainTag(a) && disjoint(a, b)
          case _ => false)
        suffix match
          case None => (if refuted then impossible else SubOr(x, y, N)) :: Nil
          case Some(cs) =>
            val next = failed.updated(x, y :: failed.getOrElse(x, Nil))
            val tail = cs match
              case k :: Nil => go(k, next, true)
              case ks => mergeUpperBounds(ks.flatMap(go(_, next, true)).distinct.map(Bound(_, None))).map(_.c)
            if tail.contains(impossible) then (if refuted then impossible else SubOr(x, y, N)) :: Nil
            else if refuted || tail.isEmpty then tail
            else SubOr(x, y, Some(tail)) :: Nil
    mergeUpperBounds(bounds.flatMap(b => go(b.c, Map.empty, false).map(c => b.copy(c = c))).distinct)

  private def rewrite(view: Result, sub: collection.Map[InfVar, Type], removed: SubOr => Bool)(using ctx: InfCtx): Result =
    val f = Rewrite(sub)
    val bounds = view.bounds.iterator.filterNot(b => removed(b.c)).map(b => b.copy(c = f(b.c))).toList
    if sub.isEmpty then Result(f.body(view.body), simplifyGuards(bounds), view.members)
    else rewriteInterface(view, f, simplifyGuards(bounds))

  private[logicsub] def rewriteInterface(view: Result, f: Rewrite, bounds: Ls[Bound]): Result =
    def rewriteMember(m: Member): Member =
      val s = m.signature
      val ty = s.body match
        case p: PolyType => p.copy(body = f.body(p.body))
        case t => f.body(t)
      val clauses = s.bounds.map(b => b.copy(c = f(b.c)))
      m.copy(signature = Result(ty, clauses, s.members.map(rewriteMember)))
    Result(f.body(view.body), bounds, view.members.map(rewriteMember))

  /** Checks whether an independent direct bound covers this member of a
    * proposed substitution. A lower bound needs a supertype witness, an
    * upper bound a subtype witness. Failure leaves the use in place. */
  private def coveredMember(t: Type, witnesses: collection.Set[Identity[Type]], source: InfVar, positive: Bool): Bool =
    if t != source && witnesses.contains(new Identity(t)) then true else
      // Bound all candidate probes and recursive component comparisons together.
      // A wide target or a deeply shared argument must not turn use counting
      // into a search of every pair of subterms. Boolean terms are opaque.
      var remaining = 32
      def below(a: Type, b: Type): Bool =
        if remaining == 0 then false else
          remaining -= 1
          (a eq b) || ((a, b) match
            case (Bot, _) | (_, Top) => true
            case (x: InfVar, y: InfVar) => x.sym === y.sym
            case (x: ClassLikeType, y: ClassLikeType) => x.belowClass(y)(below)
            case _ => false)
      witnesses.iterator.takeWhile(_ => remaining > 0).map(_.value).exists(w =>
        w != source && (if positive then below(t, w) else below(w, t)))

  // An applied alias looks like an InfVar, but copying it can duplicate
  // all the occurrences in its environment.
  private[logicsub] def atomic(t: Type): Bool = t match
    case AliasName(name) => name.bindings.isEmpty
    case _: InfVar | Bot | Top => true
    case t: ClassLikeType => plainTag(t)
    case _ => false

  /** Discharge inaccessible components and combine propagated bounds in
    * dependency order. Changes of polarity introduced by these rewrites
    * then propagate through the remaining uses until none can be erased. */
  private def projectPolarities(view: Result, eligible: Set[InfVar])(using InfCtx): Result =
    if eligible.isEmpty then return view
    val initial = eligible.intersect(live(view))
    if initial.isEmpty then return view
    val lower = eliminate(view, initial, true)
    val afterLower = if lower eq view then initial else initial.intersect(live(lower))
    if afterLower.isEmpty then return lower
    val upper = eliminate(lower, afterLower, false)
    val remaining = if upper eq lower then afterLower else afterLower.intersect(live(upper))
    if remaining.isEmpty then upper else new Polarity(upper, remaining).result()

  /** Eliminates one polarity at a time. For a positive variable the least
    * solution is its union of lower bounds, provided every other occurrence
    * prefers a smaller type. The dual uses the intersection of upper bounds.
    * An operand inside a fallback is a use, never a defining bound. */
  private def eliminate(view: Result, eligible: Set[InfVar], positive: Bool)(using ctx: InfCtx): Result =
    val (sub, remove) = solutions(view.bounds, eligible, positive)(visitInterface(view, _))
    if sub.isEmpty then view else rewrite(view, sub, remove)

  /** Find the substitutions and the obligations discharged by them.
    * The caller supplies every use of a variable in the interface,
    * including those in methods whose binders have a nested scope. */
  private def solutions(bounds: Ls[Bound], eligible: Set[InfVar], positive: Bool)(observe: TypeTraverser => Unit)
      : (collection.Map[InfVar, Type], SubOr => Bool) =
    val blocked = mutable.HashSet.empty[InfVar]
    val uses = mutable.HashMap.empty[InfVar, Int]
    val defs = mutable.LinkedHashMap.empty[InfVar, mutable.LinkedHashSet[Type]]
    val pending = mutable.ArrayDeque.empty[InfVar]
    def reached(v: InfVar): Bool = blocked(v) || uses.contains(v)
    def use(v: InfVar, pol: Bool): Unit = if eligible(v) then
      if !reached(v) then pending.append(v)
      if pol != positive then blocked += v
      else uses.update(v, uses.getOrElse(v, 0) + 1)
    object Scan extends TypeTraverser:
      override protected def invariant(pol: Bool, t: Type): Unit =
        variables(_(pol)(t)).foreach(use(_, !positive))
      override def apply(pol: Bool)(t: Type): Unit = t.toBasic match
        case AliasName(_) => super.apply(pol)(t)
        case v: InfVar => use(v, pol)
        case _ => super.apply(pol)(t)
    observe(Scan)
    def definition(c: SubOr): Opt[(InfVar, Type)] =
      val (v, t) = if positive then (c.y, c.x) else (c.x, c.y)
      v match
        case v: InfVar if c.cs.isEmpty && eligible(v) => Some(v -> t)
        case _ => None
    bounds.foreach: b =>
      definition(b.c) match
        case Some((v, t)) => defs.getOrElseUpdate(v, mutable.LinkedHashSet.empty) += t
        case None => Scan(b.c)

    // Count uses from the body and residual obligations, following definitions
    // only when their target is reachable. A previous selection may have left
    // X <: oldResult in the graph. Counting that edge as a second use of X
    // prevents inlining X into the result of the current selection.
    while pending.nonEmpty do
      defs.get(pending.removeHead()).foreach(_.foreach(Scan(positive)))

    val sub = mutable.HashMap.empty[InfVar, Type]
    lazy val dependents = defs.iterator.filter((v, _) => reached(v)).flatMap: (v, bounds) =>
      bounds.iterator.collect { case u: InfVar => u -> v }
    .toList.groupMap(_._1)(_._2)
    // Unreachable definitions admit the simultaneous solution ⊤ for lower
    // bounds or ⊥ for upper bounds, including in a recursive component.
    // ⊤ <: V and V <: ⊥ fix V even in invariant and shared positions.
    // Propagate each equality through unconditional bounds in its direction.
    val extremum = if positive then Top else Bot
    val fixed = mutable.ArrayDeque.empty[InfVar]
    defs.foreach: (v, bounds) =>
      if !reached(v) then sub += v -> extremum
      else if bounds(extremum) then fixed.append(v)
    while fixed.nonEmpty do
      val v = fixed.removeHead()
      if !sub.contains(v) then
        sub += v -> extremum
        dependents.get(v).foreach(fixed ++= _)

    val candidates = eligible -- blocked -- sub.keysIterator
    val deps = candidates.iterator.map: v =>
      v -> variables(scan => defs.get(v).foreach(_.foreach(scan(positive)))).intersect(candidates)
    .toMap
    val f = Rewrite(sub)
    val discharged = mutable.HashMap.empty[InfVar, InfVar]
    // Index each queried target once. Structural hashing here would traverse
    // a shared type as a tree before the bounded component check even starts.
    val witnessSets = mutable.HashMap.empty[InfVar, mutable.LinkedHashSet[Identity[Type]]]
    def covers(target: InfVar, source: InfVar): Bool =
      val witnesses = witnessSets.getOrElseUpdate(target,
        mutable.LinkedHashSet.from(defs(target).iterator.map(new Identity(_))))
      defs(source).forall(coveredMember(_, witnesses, source, positive))
    def dischargedEdge(t: Type, target: InfVar): Bool = t match
      case v: InfVar => discharged.get(v).contains(target)
      case _ => false
    // Propagation can record both T <: X <: Y and T <: Y. When forming Y's
    // solution keep X alone for these two operands, even if X itself is about
    // to be inlined. The dual removes redundant conjuncts of upper bounds.
    // Probe a bounded number of variables per operand in wide definitions.
    def operands(target: InfVar): Iterator[Type] =
      def direct = defs.get(target).iterator.flatMap(_.iterator).filterNot(dischargedEdge(_, target))
      if !defs.get(target).exists(_.size > 1) then return direct
      var witnesses = List.empty[InfVar]
      direct.collect { case v: InfVar if defs.contains(v) => v }.take(16).foreach: v =>
        // A witness can subsume an earlier one. Keep at least one member
        // of a cycle, so that two operands cannot remove one another.
        if !witnesses.exists(w => defs(w)(v)) then
          witnesses = v :: witnesses.filterNot(defs(v)(_))
      direct.filterNot(t => witnesses.exists(w => w != t && defs(w)(t)))
    // Process dependencies first. A compound replacement may move into one
    // use. Keeping a variable at a fan-out prevents a shared DAG expanding
    // exponentially in the printed type or a stored scheme.
    SccAnalysis.sccsFrom(deps, candidates).foreach:
      case v :: Nil if !deps(v)(v) =>
        val ts = operands(v)
        val replacement = if positive then ts.map(f(positive)).foldLeft[Type](Bot)(union)
          else intersectBounds(ts)(f(positive))
        val count = uses.getOrElse(v, 0)
        if atomic(replacement) || count <= 1 then sub += v -> replacement
        else if count == 2 then dependents.get(v) match
          // Substituting at the ordinary use costs one copy. The edge costs
          // none if its target independently covers every defining member.
          // Omit it from both the target's substitution and the retained bounds.
          case Some(w :: Nil) if covers(w, v) =>
            sub += v -> replacement
            discharged += v -> w
          case _ => ()
      case _ => () // A structural recursive bound has no finite unfolding here.
    sub -> ((c: SubOr) => definition(c).exists((v, t) => sub.contains(v) || dischargedEdge(t, v)))

  /** Resolve immutable field results that have a least solution in the
    * complete class signature. An initializer such as id(x) can leave
    * its only defining edge on the constructor parameter x. A method's
    * local obligations count as uses, never as class-level definitions. */
  def fieldSolutions(ctor: PolyType, fields: Set[InfVar], methods: Iterator[InfType])
      (using ctx: InfCtx): collection.Map[InfVar, Type] =
    if fields.isEmpty then return Map.empty
    val raw = Result(ctor.body, ownedBounds(ctor.tvs, ctor.xbds), Nil)
    val normalized = rewrite(raw, Map.empty, _ => false)
    val (sub, _) = solutions(normalized.bounds, fields, positive = true): scan =>
      // A nested forall can refer to a class variable in either
      // polarity. Keep it opaque as in ordinary scheme simplification.
      def protect(p: PolyType): Unit =
        memberSnapshot(p)(v => scan(false)(v))
        ()
      visitBody(ctor.body, true, scan, protect)
      methods.foreach: method =>
        val body = method match
          case p: PolyType => p.body
          case t => t
        visitBody(body, true, scan, protect)
        memberSnapshot(method)(_ => ()).bounds.foreach(b => scan(b.c))
    sub

  /** Read-only premises for simplifying a guarded RHS. Failure of X <: T makes
    * the RHS of (X <: S) ∨ B available whenever S <: T. Each conjunction
    * indexes its own guards and bounds, so B can retain nested alternatives. */
  private[logicsub] final class GuardAssumptions(below: (Type, Type) => Bool):
    private val budget = 16
    private val cache = new java.util.IdentityHashMap[Ls[SubOr], Conjunction]
    private def shared(cs: Ls[SubOr]): Conjunction = cache.computeIfAbsent(cs, new Conjunction(_))

    final class Conjunction(clauses: Ls[SubOr]):
      private lazy val direct = clauses.filter(_.cs.isEmpty)
      private lazy val lower = direct.groupMap(_.y)(_.x)
      private lazy val upper = direct.groupMap(_.x)(_.y)
      def bounds(t: Type, fromBelow: Bool): Iterator[Type] =
        (if fromBelow then lower else upper).get(t).iterator.flatten

      private def fallbacks(group: Ls[SubOr]): Ls[Conjunction] = group match
        case c :: Nil => shared(c.cs.get) :: Nil
        case many =>
          // Give individual bounds under an identical guard one endpoint
          // index. Keep branching fallbacks shared with their other guards.
          val (singles, blocks) = many.map(_.cs.get).partition(_.lengthIs == 1)
          val parts = blocks.map(shared)
          if singles.isEmpty then parts else new Conjunction(singles.map(_.head)) :: parts

      private lazy val bySubject = clauses.filter(_.cs.isDefined).groupBy(_.x).view
        .mapValues(_.groupBy(_.y).view.mapValues(fallbacks).toMap).toMap

      /** Returns premises available after the test fails. Callers exclude
        * the group being solved and any earlier group they have rewritten. */
      def consequences(test: SubOr, available: Type => Bool): Iterator[Conjunction] =
        bySubject.get(test.x).iterator.flatMap: limits =>
          // Probe exact heads and union members by key even in a crowded
          // bucket. Bound the remaining structural comparisons per subject.
          val keys = test.y.toBasic match
            case Union(l, r) => Iterator(test.y, l, r)
            case _ => Iterator.single(test.y)
          (keys ++ limits.keysIterator.take(budget)).distinct
            .filter(s => available(s) && limits.contains(s) && below(s, test.y))
            .flatMap(limits).take(budget)

    type Path = Ls[Conjunction]
    def enter(path: Path, test: SubOr, siblings: Iterator[Conjunction]): Path =
      // Only a failed inner guard can activate a guarded premise inside B.
      // Bound the number of shared conjunctions consulted at each node; a
      // skipped premise leaves an obligation in place.
      (siblings ++ path.iterator.flatMap(_.consequences(test, _ => true)) ++ path.iterator)
        .distinct.take(budget).toList

    def bounds(path: Path, t: Type, lower: Bool): Iterator[Type] =
      path.iterator.flatMap(_.bounds(t, lower)).take(budget)

  /** Simplifies the consequences of subtype guards in one conjunction.
    * If the consequences contradict one another, their common guard must hold.
    * An inconclusive comparison stays under the same guards. */
  private def solveGuarded(view: Result, eligible: Set[InfVar])(using ctx: InfCtx): Result =
    if !view.bounds.exists(_.c.cs.isDefined) then return view
    val visible = variables(visitInterface(view, _))
    val facts = new StructuralFacts

    def round(bounds: Ls[Bound]): Ls[Bound] =
      val assumptions = new GuardAssumptions(facts.below)
      import assumptions.Path
      def guard(c: SubOr) = (c.x, c.y)
      if !bounds.exists(_.c.cs.isDefined) then return bounds
      val plain = bounds.filter(_.c.cs.isEmpty)
      val uppers = plain.groupBy(_.c.x)
      val lowers = plain.groupMap(_.c.y)(_.c.x)
      val uses = mutable.HashMap.empty[InfVar, Int]
      val mentioned = new java.util.IdentityHashMap[Bound, Set[InfVar]]
      bounds.foreach: b =>
        val vs = variables(_(b.c))
        vs.foreach(v => uses.update(v, uses.getOrElse(v, 0) + 1))
        mentioned.put(b, vs)

      def refutes(x: Type, y: Type): Bool = x.toBasic match
        case Top => facts.below(y, Bot)
        case a: ClassLikeType if plainTag(a) => facts.apart(a, y)
        case _ => false

      // Several paths can reach the same fallback graph. Descend through each
      // nested guard at most once per round. Another path keeps its original
      // clauses, so a deduction that used a sibling never escapes its scope.
      val visited = java.util.Collections.newSetFromMap(new java.util.IdentityHashMap[SubOr, java.lang.Boolean])

      def established(path: Path, c: SubOr): Bool = path.nonEmpty && (
        assumptions.bounds(path, c.x, lower = false).exists(facts.below(_, c.y)) ||
        assumptions.bounds(path, c.y, lower = true).exists(facts.below(c.x, _)))

      def contradicted(path: Path, c: SubOr): Bool = path.nonEmpty && (
        assumptions.bounds(path, c.x, lower = true).exists(refutes(_, c.y)) ||
        assumptions.bounds(path, c.y, lower = false).exists(refutes(c.x, _)))

      def consequences(cs: Ls[SubOr]): Ls[SubOr] = cs match
        case only :: Nil => only.cs.get // Reuse the suffix without hashing it at each prefix.
        case _ => cs.iterator.flatMap(_.cs.get).distinct.toList

      def group(bs: Ls[Bound], nested: Bool, live: Path): Ls[Bound] =
        if nested && !bs.forall(b => visited.add(b.c)) then return bs
        var path = live
        val head = bs.head
        // Peel only shared leading tests. Keep a branching conjunction intact:
        // distributing it over an enclosing disjunction can enumerate paths.
        var prefix = head.c :: Nil
        var removedGuard = false
        var tail = consequences(bs.map(_.c))
        while tail.nonEmpty && tail.forall(c =>
            c.cs.isDefined && c.x === tail.head.x && c.y === tail.head.y) &&
            (!nested || tail.forall(visited.add)) do
          val g = tail.head
          if established(path, g) then return Nil
          if contradicted(path, g) then removedGuard = true else prefix = g :: prefix
          path = assumptions.enter(path, g, Iterator.empty)
          tail = consequences(tail)
        def conditional(post: Opt[Ls[SubOr]]): Bound =
          val inner = prefix.head.copy(cs = post)
          head.copy(c = prefix.tail.foldLeft(inner)((c, g) => g.copy(cs = Some(c :: Nil))))
        val children = if tail.exists(_.cs.isDefined) then
          groups(tail.map(Bound(_, None)), nested = true, path).map(_.c)
        else tail
        val normalized = children.iterator.flatMap(c => ConstraintSolver.guardedComponents(c, facts))
          .filterNot(established(path, _)).toList
        val direct = normalized.filter(_.cs.isEmpty)
        val localUpper = direct.groupMap(_.x)(_.y)
        val localLower = direct.groupMap(_.y)(_.x)
        // Independent ambient bounds can refute a live alternative, but an
        // unknown endpoint has no inhabitant witness of its own. Limit the
        // search per comparison and keep every inconclusive comparison.
        def disproved(c: SubOr): Bool =
          val ls = Iterator.single(c.x) ++ lowers.get(c.x).iterator.flatten ++
            localLower.get(c.x).iterator.flatten ++ assumptions.bounds(path, c.x, lower = true)
          ls.take(16).exists: l =>
            val us = Iterator.single(c.y) ++ uppers.get(c.y).iterator.flatten.map(_.c.y) ++
              localUpper.get(c.y).iterator.flatten ++ assumptions.bounds(path, c.y, lower = false)
            us.take(16).exists(refutes(l, _))
        if direct.exists(disproved) then return conditional(None) :: Nil

        // Only the outer snapshot indexes all uses of each variable. Inside a
        // fallback its siblings elsewhere in the graph may also constrain it.
        if nested then
          if normalized.isEmpty then return Nil
          if !removedGuard && normalized === tail then return bs
          return conditional(Some(normalized)) :: Nil

        // The same private variable may occur in several clauses. Count
        // distinct roots, so another prefix or a capture prevents projection.
        val counts = mutable.HashMap.empty[InfVar, Int]
        def count(b: Bound): Unit = mentioned.get(b).foreach(v => counts.update(v, counts.getOrElse(v, 0) + 1))
        bs.foreach(count)
        val guardVars = variables: scan =>
          prefix.foreach: g =>
            scan(true)(g.x)
            scan(false)(g.y)
        def privateHere(v: InfVar) = eligible(v) && !visible(v) && !guardVars(v) && uses(v) === counts(v)
        val local = counts.keysIterator.filter(privateHere).toSet

        val reduced = simplifyGuards(normalized.map(Bound(_, None)))
        val body = Result(Top, reduced, Nil)
        val projected = projectPolarities(body, local)
        val residual = projected.bounds.map(_.c)
        if residual.isEmpty then return Nil
        if residual.contains(impossible) then return conditional(None) :: Nil

        // Hoisting also has to preserve solutions where the domain is empty.
        // In that case all unconditional D <: T constraints are vacuous. A
        // private variable occurring only there and in this group can take
        // bottom as a witness without changing any observable type or bound.
        // Only a single emptiness guard guarantees that these ambient
        // bounds are vacuous on every bypassed path.
        if prefix.forall(_.y === Bot) then
          if prefix.tail.isEmpty then uppers.get(head.c.x).foreach(_.foreach(count))
          val witness = counts.keysIterator.filter(privateHere).toSet
          def holds(c: SubOr): Bool = facts.below(c.x, c.y) || (c.x match
            case v: InfVar if witness(v) => true
            case _ => c.cs.exists(_.forall(holds)))
          if witness.nonEmpty && residual.forall(holds) then return residual.map(Bound(_, None))
        if !removedGuard && residual === tail then bs
        else conditional(Some(residual)) :: Nil

      def groups(scope: Ls[Bound], nested: Bool, path: Path): Ls[Bound] =
        val guarded = scope.filter(_.c.cs.isDefined)
        val byGuard = guarded.groupBy(b => guard(b.c))
        lazy val siblings = new assumptions.Conjunction(guarded.map(_.c))
        val rewritten = mutable.HashSet.empty[(Type, Type)]
        val changes = guarded.iterator.map(b => guard(b.c)).distinct.flatMap: g =>
          val bs = byGuard(g)
          val head = bs.head.c
          val solved =
            if established(path, head) then Nil
            else if contradicted(path, head) then consequences(bs.map(_.c)).map(Bound(_, None))
            else
              val sources = if byGuard.size == 1 then Iterator.empty else
                siblings.consequences(head, y => y != head.y && !rewritten((head.x, y)))
              group(bs, nested, assumptions.enter(path, head, sources))
          Option.when(solved ne bs):
            // Later groups cannot borrow an original premise after rewriting
            // it. Equivalent guards would otherwise erase each other's proofs.
            rewritten += g
            g -> solved
        .toMap
        if changes.isEmpty then scope else
          val emitted = mutable.HashSet.empty[(Type, Type)]
          scope.flatMap: b =>
            if b.c.cs.isEmpty then b :: Nil else
              val g = guard(b.c)
              changes.get(g) match
                case Some(result) => if emitted.add(g) then result else Nil
                case None => b :: Nil

      groups(bounds, nested = false, Nil)

    var current = view.bounds
    var i = 0
    while i < 16 do
      val next = round(current)
      if next === current then return view.copy(bounds = current)
      current = simplifyGuards(next)
      i += 1
    view.copy(bounds = current)

  private def simplify(raw: Result, eligible: Set[InfVar])(using ctx: InfCtx): Result =
    val clean = rewrite(raw, Map.empty, _ => false)
    // Mutual unconditional subtype edges prove equality, even for variables
    // that occur in both polarities. A guarded edge gives no such equality.
    val edges = clean.bounds.iterator.collect:
      case Bound(SubOr(a: InfVar, b: InfVar, None), _) if eligible(a) && eligible(b) && a.lvl === b.lvl => a -> b
    .toList.groupMap(_._1)(_._2)
    val aliases = SccAnalysis.sccsFrom((v: InfVar) => edges.getOrElse(v, Nil), edges.keys)
      .iterator.flatMap: group =>
        val repr = group.minBy(_.sym.uid)
        group.iterator.filterNot(_ === repr).map(_ -> repr)
    .toMap
    val merged = if aliases.isEmpty then clean else rewrite(clean, aliases, _ => false)
    val local = eligible -- aliases.keys
    val compact = projectPolarities(merged, local)
    val solved = solveGuarded(compact, local)
    val result = if solved.bounds === compact.bounds then compact else projectPolarities(solved, local)
    // Error recovery can retain both 1 <: v and v <: Str after reporting the
    // failed check. Keep the conflicting bounds as evidence for that error.
    if result.bounds.exists(_.c === impossible) then raw else result

  /** Checks inferred parameter domains at the end of their own function body.
    * Only unconditional upper bounds can establish emptiness. Guarded bounds
    * may contribute if their live alternative is provably inconsistent. */
  def emptyParameters(params: Ls[InfVar])(using ctx: InfCtx): Set[InfVar] =
    val direct = params.flatMap(v => ctx.varSt.get(v.sym).iterator.flatMap(_.upperBounds.iterator))
    val uppers = if direct.exists(_.cs.isDefined) then
      val raw = snapshot(InfCtx.tupTy(params))
      solveGuarded(rewrite(raw, Map.empty, _ => false), Set.empty).bounds.map(_.c)
    else direct
    val limits = uppers.iterator.filter(_.cs.isEmpty).toList.groupMap(_.x)(_.y)
    val facts = new StructuralFacts
    params.iterator.filter(v => limits.get(v).exists(ts =>
      facts.below(intersectBounds(ts.iterator)(identity), Bot))).toSet

  private def live(view: Result): Set[InfVar] = variables: scan =>
    visitInterface(view, scan)
    view.bounds.foreach(b => scan(b.c))

  private def bind(p: PolyType, view: Result, used: Set[InfVar]): InfType =
    val tvs = p.tvs.filter(used)
    val outer = p.outer.filter(used)
    if tvs.isEmpty && outer.isEmpty then view.body
    else PolyType(tvs, outer, Nil, view.body)

  /** The simplified type and obligations shared by the literal and projected
    * displays. Projection can inline joins and remove their quantifiers. */
  final class DisplayResult private[TypeSimplifier](result: Result, binders: Opt[(PolyType, Set[InfVar])],
      possibleJoins: Set[InfVar], local: Bool):
    def members: Ls[Member] = result.members
    /** Keep member constraints in their original scope. Factoring and
      * projecting joins must wait for the enclosing substitution. */
    def component: Result =
      result.copy(body = binders.fold(result.body)((p, used) => bind(p, result, used)))
    /** Expand storage only for the source-level display. Inspection must
      * retain the original row variables and their subtype obligations. */
    def projectStorage(using InfCtx): DisplayResult =
      if !DisplayStorage.needed(result) then this else
        // Keep even an empty binder. Otherwise the second simplification
        // could eliminate free variables supplied by the enclosing class.
        val body = binders.fold(result.body)((p, _) => p.copy(xbds = Nil, body = result.body))
        val expanded = DisplayStorage.project(result.copy(body = body))
        // Splitting a row introduces endpoints at its original binder.
        // Simplify them there before considering outer variables.
        def componentView(m: Member): Member =
          val s = m.signature
          if !s.body.isInstanceOf[PolyType] && s.members.isEmpty then m
          else m.copy(signature = forMember(s.copy(members = s.members.map(componentView))).component)
        simplifyDisplay(expanded.copy(members = expanded.members.map(componentView)), local)

    def view(projectBounds: Bool): (InfType, DisplayBounds) =
      if !projectBounds then component.body -> result.literalBounds
      else project(result, binders, possibleJoins)

  private def project(result: Result, binders: Opt[(PolyType, Set[InfVar])],
      possibleJoins: Set[InfVar]): (InfType, DisplayBounds) =
    val visible = variables(visitInterface(result, _))
    val bounds = DisplayBounds.project(result.bounds.iterator.map(_.c), possibleJoins -- visible)
    val body = binders.fold(result.body)((p, used) => bind(p, result, used -- bounds.joins.keys))
    body -> bounds

  /** Factor a member after its enclosing signature has been simplified.
    * Only a join bound by this member can disappear into a local guard. */
  def memberView(result: Result, projected: Bool): (InfType, DisplayBounds) =
    if !projected then result.body -> result.literalBounds
    else result.body match
      case p: PolyType =>
        val local = p.tvs.toSet
        project(result.copy(body = p.body), S(p -> (local ++ p.outer)), local.filterNot(_.isSkolem))
      case _ => project(result, N, Set.empty)

  private class Snapshot(using InfCtx) extends BoundTraverser:
    private val bounds = mutable.LinkedHashSet.empty[SubOr]
    override def visitBound(c: SubOr): Unit = if bounds.add(c) then super.visitBound(c)
    def collect(t: InfType, members: Ls[Member]): Result =
      visitType(t)
      Result(t, bounds.iterator.map(Bound(_, None)).toList, members)

  /** Collects the bounds of an inferred type without changing the live
    * constraint graph. The raw view also serves debug printing. */
  def snapshot(t: InfType)(using InfCtx): Result = new Snapshot().collect(t, Nil)

  /** A constructor and its members use the same free variables. Collect
    * the enclosing bounds once, including occurrences confined to a member.
    * The members already carry their own scoped obligations. */
  def interface(ctor: PolyType, members: Ls[Member])(using InfCtx): Result =
    val collector = new Snapshot
    foreachFree(members)(collector.visitType)
    collector.collect(ctor, members)

  /** Visit each variable supplied by the enclosing declaration once,
    * including those used only in member constraints. */
  def foreachFree(members: Ls[Member])(f: InfVar => Unit)(using InfCtx): Unit =
    // Never consult a member's local store a second time. Those variables
    // bind in the member, and the displayed clauses may already be simpler.
    object Free extends BoundTraverser:
      private val locals = mutable.HashSet.empty[InfVar]
      def observe(m: Member): Unit =
        val s = m.signature
        s.body match
          case p: PolyType =>
            locals ++= p.tvs
            locals ++= p.outer
            visitBody(p.body, true, this, _ => ())
          case t => visitBody(t, true, this, _ => ())
        s.bounds.foreach(b => visitBound(b.c))
        s.members.foreach(observe)
      override def visitVariable(v: InfVar): Unit =
        if !locals(v) then f(v)
    members.foreach(Free.observe)

  /** Collect a member's own obligations, stopping at its free variables.
    * These belong to the surrounding signature. Following them here would
    * copy bounds into every method and follow recursive receivers back
    * into their signatures. */
  def memberSnapshot(t: InfType)(free: InfVar => Unit)(using InfCtx): Result =
    object Local extends Snapshot:
      private val bound = mutable.HashSet.empty[InfVar]
      override def visitType(t: InfType): Unit =
        t match
          case p: PolyType =>
            bound ++= p.tvs
            bound ++= p.outer
          case _ => ()
        super.visitType(t)
      override def visitVariable(v: InfVar): Unit =
        if bound(v) then super.visitVariable(v) else free(v)
    Local.collect(t, Nil)

  /** Simplify a complete displayed interface down to level zero. Only
    * rigid variables and the scopes of nested binders are opaque. */
  def forDisplay(raw: Result)(using InfCtx): DisplayResult =
    simplifyDisplay(raw, local = false)

  /** A component of a larger signature can eliminate its own binders.
    * Its free variables need the polarities of the other components. */
  def forMember(raw: Result)(using InfCtx): DisplayResult =
    simplifyDisplay(raw, local = true)

  private def simplifyDisplay(raw: Result, local: Bool)(using ctx: InfCtx): DisplayResult =
    val body = raw.body match
      case p: PolyType => p.body
      case t => t
    val view = raw.copy(body = body)
    // A nested scheme may capture variables from this type at either polarity.
    // Keep its whole reachable graph opaque to elimination in this scope.
    val protectedVars = mutable.HashSet.empty[InfVar]
    val innerBounds = mutable.HashSet.empty[SubOr]
    object Protect extends BoundTraverser:
      override def visitBound(c: SubOr): Unit = if innerBounds.add(c) then super.visitBound(c)
      override def visitVariable(v: InfVar): Unit =
        protectedVars += v
        super.visitVariable(v)
    def nested(t: InfType): Unit = t match
      case w: WhenInhabited[InfType] => nested(w.value)
      case p: PolyType => Protect.visitType(p)
      case PolyFunType(args, ret, _, _) =>
        args.foreach(nested)
        nested(ret)
      case _: Type => ()
    nested(body)
    def protectMember(m: Member): Unit =
      m.signature.body match
        case p: PolyType =>
          protectedVars ++= p.tvs
          protectedVars ++= p.outer
          nested(p.body)
        case t => nested(t)
      m.signature.members.foreach(protectMember)
    view.members.foreach(protectMember)
    val candidates = if !local then live(view) else raw.body match
      case p: PolyType => p.tvs.toSet
      case _ => Set.empty[InfVar]
    val eligible = candidates.filterNot(v => v.lvl <= 0 || v.isSkolem || protectedVars(v))
    // A nested forall's bounds cannot justify erasing guards outside its binder.
    val (inner, outer) = raw.bounds.partition(b => innerBounds(b.c))
    val scoped = simplify(view.copy(bounds = outer), eligible)
    val result = scoped.copy(bounds = scoped.bounds ::: inner)
    val binders = raw.body match
      case p: PolyType => Some(p -> (live(result) ++ protectedVars))
      case _ => None
    new DisplayResult(result, binders, eligible, local)

  private def ownedBounds(tvs: Ls[InfVar], extruded: Ls[SubOr])(using ctx: InfCtx): Ls[Bound] =
    val bounds = tvs.flatMap: v =>
      ctx.varSt.get(v.sym).toList.flatMap: st =>
        st.lowerBounds.map(t => Bound(SubOr(t, v, N), Some(v))) :::
          st.upperBounds.iterator.map(Bound(_, Some(v))).toList
    bounds ::: extruded.map(Bound(_, None))

  /** Returns the original quantified signature and a private simplified scheme
    * for calls. Only quantified flexible variables are eligible for elimination.
    * Captured variables retain their enclosing bindings and levels. */
  def scheme(body: Type, tvs: Ls[InfVar], outer: Opt[InfVar], extruded: Ls[SubOr])
      (using ctx: InfCtx, state: Elaborator.State): InferredSignature =
    require(tvs.forall(!_.isSkolem))
    val raw = Result(body, ownedBounds(tvs, extruded), Nil)
    val view = simplify(raw, tvs.toSet)
    val used = live(view)
    val vars = tvs.filter(used)
    val fresh = vars.iterator.map: v =>
      val copy = InfVar(v.lvl, InfVarSymbol(v.sym.origin, v.sym.hint), v.isSkolem)
      if ctx.varSt.get(v.sym).exists(_.location) then
        ctx.varSt.getOrElseUpdate(copy.sym, new InfVarState).location = true
      v -> copy
    .toMap
    val rename = Rewrite(fresh)
    val extra = List.newBuilder[SubOr]
    // A rewrite can remove the endpoint that originally owned a bound.
    // Replay such obligations on instantiation, like the extruded constraints.
    view.bounds.reverseIterator.foreach: b =>
      val c = rename(b.c)
      b.owner.flatMap(fresh.get) match
        case Some(v) if c.x === v =>
          val st = ctx.varSt.getOrElseUpdate(v.sym, new InfVarState)
          // The scheme is frozen. Each instantiation registers its own guarded bounds.
          st.upperBounds.prepend(c)
        case Some(v) if c.y === v && c.cs.isEmpty =>
          val st = ctx.varSt.getOrElseUpdate(v.sym, new InfVarState)
          st.lowerBounds = c.x :: st.lowerBounds
        case _ => extra += c
    val stored = PolyType(vars.map(fresh), outer.filter(used), extra.result().reverse, rename.body(view.body))
    InferredSignature(PolyType(tvs, outer, extruded, body), stored, fresh)
