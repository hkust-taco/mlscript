package hkmc2
package typing
package logicsub

import scala.collection.mutable
import syntax.*
import semantics.*
import Message.MessageContext
import hkmc2.utils.*, shorthands.*
import utils.*
import utils.Scope

/** Records visits, reported failures and unconditional fallback selections for one root constraint
  * and its recursive propagation. A visit includes the continuation because
  * the same failed comparison can require different obligations there.
  * A selected fallback is keyed by its owning scope so later conjuncts in
  * this propagation can skip installing redundant parents in that scope.
  * A fresh `CCtx.init` starts every set empty. */
final class Cache:
  val visited = mutable.HashSet.empty[(KCtx, (Type, Type))]
  /** The outermost comparisons whose failure the checker reported (see `InfCtx.err`). */
  private[logicsub] val reported = mutable.HashSet.empty[(Type, Type)]
  private[logicsub] val facts = new StructuralFacts
  private val forced = mutable.HashSet.empty[(ConstraintScope, Ls[SubOr])]

  def discharged(scope: ConstraintScope, suffix: Ls[SubOr]): Bool = forced.contains(scope -> suffix)

  def discharge(scope: ConstraintScope, suffix: Ls[SubOr]): Unit =
    if forced.add(scope -> suffix) then scope.discharge(suffix)

/** Supply the public read contract of a nominal method for a structural
  * constraint. The view has the type arguments of the declaring class. */
private[logicsub] trait MethodProjection:
  def read(view: ClassLikeType, owner: BaseTypeSymbol, symbol: TermSymbol)
    (using InfCtx, CCtx): Opt[Readable]

case class CCtx(cache: Cache, parents: Ls[(Type, Type)], origin: Term, exp: Opt[InfType],
    missing: Opt[MissingType], overrideSite: Opt[(TermDefinition, TermDefinition)])(using scope: Scope, val methods: MethodProjection):
  /** A written type must be consistent independently of reachability or
    * any failed comparison at its use site. */
  def annotation(site: Term): CCtx = CCtx.init(site, N)

  /** A failed override concerns two declarations, including when the
    * solver discovers the failure several bounds away from the comparison. */
  def diagnostic(message: => Message): Ls[Message -> Opt[Loc]] = overrideSite match
    case S((child, base)) =>
      msg"Member '${child.tsym.nme}' does not satisfy the inherited type." -> child.headerLoc ::
        msg"The inherited member is declared here." -> base.signatureHeader.headerLoc :: Nil
    case N => message -> origin.toLoc :: Nil

  /** Record the source of the current input before normalization. A new
    * comparison starts its own evidence, so a failed guard or a different
    * argument of the same call cannot lend its location to the error. */
  def enter(input: Type, normalized: (Type, Type))(using KCtx): CCtx =
    val nested = nest(normalized)
    input match
      case m: MissingType => nested.copy(missing = S(m))
      case _ if missing.nonEmpty => nested.copy(missing = N)
      case _ => nested
  def err(using ctx: KCtx)(using TL, Raise) = 
    given CCtx = this
    ctx.err(parents, origin, exp)
  def cached(sub: (Type, Type))(using ctx: KCtx): Bool = cache.visited.contains(ctx -> sub)
  def nest(sub: (Type, Type))(using ctx: KCtx): CCtx =
    cache.visited += ctx -> sub
    copy(parents = parents match
      case `sub` :: _ => parents
      case _ =>  sub :: parents
    )
object CCtx:
  inline def init(origin: Term, exp: Opt[InfType])(using Scope, MethodProjection) =
    CCtx(new Cache, Nil, origin, exp, N, N)

object ConstraintSolver:
  private def log(msg: => Any)(using tl: TL) = tl.log(msg, false)

  /** Enforces the obligations on captured values when leaving an explicit signature or binder scope.
    * Only types expressible in the enclosing scope can constrain its variables.
    * Each disjunction crosses the boundary as a whole, including its guards. */
  def extrudeChecked(inner: InfCtx, outer: InfCtx)(using Elaborator.State, CCtx, TL, Raise): Unit =
    extrudeScoped(inner, outer, _ => ())(_ => ())

  /** Close a scope and report each rigid variable whose positive occurrence
    * would have to be widened in a value exported to the enclosing level.
    * Call onProxy once per fresh outer variable, before propagating
    * bounds through the link to the inner variable. */
  def extrudeScoped(inner: InfCtx, outer: InfCtx, onProxy: InfVar => Unit)(exported: InfVar => Unit)
      (using Elaborator.State, CCtx, TL, Raise): Unit =
    require(inner.lvl === outer.lvl + 1)
    val pending = inner.constraintScope.extruded
    if pending.iterator.hasNext then
      object Extrude extends VariableMap(polarized = true):
        private val variables = mutable.HashMap.empty[(InfVarSymbol, Bool), Type]

        override def apply(pol: Bool)(t: Type): Type =
          if t.lvl <= outer.lvl then t else super.apply(pol)(t)

        protected def variable(v: InfVar, pol: Bool): Type =
          val key = v.sym -> pol
          variables.getOrElse(key, {
            if v.isSkolem then
              // Strengthen X <: Y by widening X and narrowing Y. A cycle
              // through a declared bound alone gives no further information.
              if pol then exported(v)
              val limit: Type = if pol then Top else Bot
              variables.update(key, limit)
              val result = inner.skolemBounds(v, pol).foldLeft(limit): (acc, bound) =>
                val t = apply(pol)(bound)
                if pol then acc & t else acc | t
              variables.update(key, result)
              result
            else
              // A directed link transfers existing bounds and any learned
              // through other links. Install it once per variable and direction
              // so recursive bounds share the same enclosing variable.
              val proxy = InfVar(outer.lvl, InfVarSymbol(InstSymbol(v.sym), v.sym.hint), false)
              onProxy(proxy)
              variables.update(key, proxy)
              inner.unguarded.constrain(if pol then SubOr(v, proxy, N) else SubOr(proxy, v, N))
              proxy
          })

      // The stored clauses already include any enclosing branch condition.
      pending.drain(c => outer.unguarded.constrain(Extrude(c)))

  /** A product is empty if any required component is empty. Descend through
    * nested products before building the disjunction, since an unselected
    * alternative can survive in the inferred scheme. Shared subproducts
    * contribute their leaves once. Unions stay intact: both sides of a
    * union must be empty for the union to be empty. */
  private[logicsub] def emptyAlternatives(components: Iterator[Type]): Ls[SubOr] =
    val leaves = List.newBuilder[SubOr]
    CallDomain.foreachFactor(components)(t => leaves += SubOr(t, Bot, N))
    leaves.result()

  private def requireAlternative(choices: Ls[SubOr])(using ctx: KCtx, cctx: CCtx, tl: TL, raise: Raise): Unit =
    choices.reduceRightOption(_.or(_)) match
      case Some(c) => ctx.constrain(c)
      case None => cctx.err

  private def isArrow(t: ClassLikeType)(using ctx: KCtx): Bool =
    t.sym === ctx.prim.fnSym && t.refinement.isEmpty && (t.args match
      case Wildcard(_, Top) :: Wildcard(Bot, _) :: Wildcard(Bot, _) :: Nil => true
      case _ => false)

  private def bareFunction(t: ClassLikeType)(using ctx: KCtx): Bool =
    t.sym === ctx.prim.fnSym && t.refinement.isEmpty && t.hasUnrestrictedArguments

  /** Decomposes a union of record alternatives against a known product row.
    * Each alternative may have one outstanding field comparison after fields
    * already guaranteed by the row have been removed. More than one such field
    * in the same alternative must stay correlated in the general union rule. */
  private def recordAlternatives(x: ClassLikeType, alternatives: Ls[Type])
      (using ctx: KCtx, cctx: CCtx): Opt[Ls[SubOr]] =
    if x.args.nonEmpty || x.refinement.exists(f => !f._2.strict) then return None
    val matches = mutable.LinkedHashMap.empty[FieldLabel, Type]
    val rows = alternatives.iterator
    while rows.hasNext do rows.next().toBasic match
      case y: ClassLikeType if x.sym.isDisjointFrom(y.sym) => ()
      case y: ClassLikeType if y.args.isEmpty && x.sym.isSubtagOf(y.sym) =>
        // The single-field split is covariant. Keep a write obligation
        // with its read in the general union rule.
        if y.refinement.exists(_._2.write.isDefined) then return None
        if y.refinement.forall(f => x.fieldsByLabel.contains(f._1)) then
          val fields = y.refinement.iterator.map((l, t) => l -> t.read)
            .filterNot((l, t) => cctx.cache.facts.below(x.fieldsByLabel(l).read, t))
          if !fields.hasNext then return Some(SubOr(Bot, Top, N) :: Nil)
          val (label, field) = fields.next()
          if fields.hasNext then return None
          matches.get(label) match
            // The normal form has one exposed variable slot per side. Let
            // the discriminator rule handle joins outside Lean's safe fold.
            case Some(prev) if prev.hasSpineVariable && !field.closedPattern ||
                field.hasSpineVariable && !prev.closedPattern => return None
            case prev => matches.update(label, prev.fold(field)(_ | field))
      case _ => return None
    val choices = matches.iterator.map((l, t) => SubOr(x.fieldsByLabel(l).read, t, N)).toList
    // A general comparison can produce a lower bound on a variable. The graph
    // can store this as the final obligation. Earlier alternatives must be
    // checkable under a suffix, including after later instantiation.
    val (guards, general) = choices.partition(m => m.y.closedPattern || m.x.lvl === 0 && m.y.lvl === 0)
    if general.lengthCompare(1) > 0 then None else
      val unmatched = x.refinement.iterator.collect { case (l, t) if !matches.contains(l) => t.read }
      Some(emptyAlternatives(unmatched) ::: guards ::: general)

  private def arrowPost(arrow: ClassLikeType, target: ClassLikeType): Ls[SubOr] =
    arrow.args.tail.lazyZip(target.args.tail).map((a, b) => SubOr(a.posPart, b.posPart, N))

  /** The input accepted by this implementation at the target callback's
    * width. Only an explicitly droppable suffix can be ignored. Giving its
    * positions type Any preserves the complete argument tuple for overload
    * discrimination and the guards on results and effects. */
  private def callbackInput(impl: ClassLikeType, target: ClassLikeType)(using ctx: KCtx): Type =
    val domain = impl.args.head.negPart
    (impl.ov, target.ov) match
      case (S(src), S(dst)) if src.params.droppable.nonEmpty || dst.params.droppable.nonEmpty =>
        if !src.implements(dst) then Bot
        else if src.params.arity == dst.params.arity then domain
        else domain match
          case TupleType(fields) =>
            ctx.prim.tupTy(fields.map(_._2).padTo(dst.params.arity.leading, Top))
          case _ => Bot
      case _ => domain

  // D-Fun. Coverage and domain comparisons apply even if the result is never
  // observed. A result or effect comparison applies only on that arrow's domain.
  private def constrainArrows(arrows: Ls[ClassLikeType], target: ClassLikeType)
      (using ctx: KCtx, cctx: CCtx, tl: TL, raise: Raise): Unit =
    val in = target.args.head.negPart
    val cases = arrows.flatMap: arrow =>
      val domain = callbackInput(arrow, target)
      Option.unless(cctx.cache.facts.below(domain, Bot)):
        (if arrows.tail.isEmpty then Top else domain.discriminator, domain, arrow)
    if cases.isEmpty || arrows.tail.nonEmpty then
      ctx.constrain(SubOr(in, cases.iterator.map(_._1).foldLeft[Type](Bot)(_ | _), N))
    cases.foreach: (pattern, domain, arrow) =>
      ctx.constrain(SubOr(in & pattern, domain, N))
      ctx.constrain(SubOr(in, ~pattern, Some(arrowPost(arrow, target))))

  /** Decomposes compatible record tags into obligations on their fields and
    * type arguments. An empty required source component satisfies the entire
    * comparison. The source retains its own refinements, and `srcArgs` gives
    * its arguments viewed at the target tag. */
  private def recordObligations(src: ClassLikeType, srcArgs: Ls[TypeArg], dst: ClassLikeType, facts: StructuralFacts)
      (lookup: (FieldLabel, FieldType) => Opt[FieldType])(using ctx: KCtx): Opt[Ls[SubOr]] =
    // A missing argument is unrestricted. Only target slots require a check.
    val args = srcArgs.padTo(dst.args.length, Wildcard.empty)
    val slots = args.lazyZip(dst.args).flatMap(ctx.subArg)
    // Lookup can instantiate a method scheme. Use that same instance for
    // both the result and the effect and perform only one lookup per key.
    val fields = List.newBuilder[SubOr]
    val required = dst.refinement.iterator
    while required.hasNext do
      val (l, y) = required.next()
      lookup(l, y) match
        case S(x) if x.provides(y) =>
          fields += SubOr(x.read, y.read, N)
          y.write.foreach(in => fields += SubOr(in, x.write.get, N))
          if !x.strict then fields += SubOr(x.readEffect, y.readEffect, N)
        case _ => return N
    val post = (slots.iterator ++ fields.result()).filterNot(c => facts.below(c.x, c.y)).toList
    if post.isEmpty then return S(Nil)
    // For a single comparison the compared field's own emptiness already
    // implies the comparison. This is the common record-projection case.
    val empty = emptyAlternatives(src.strictComponents)
    if empty.isEmpty then return S(post)
    val guards = post match
      case k :: Nil =>
        val own = CallDomain.of(Iterator.single(k.x))
        empty.filterNot(c => own.contains(c.x))
      case _ => empty
    S(guards match
      case Nil => post
      case first :: Nil =>
        val (own, rest) = post.partition(_.x === first.x)
        if rest.isEmpty then own else first.copy(cs = Some(rest)) :: own
      // Attach the entire conjunction once. Copying the sibling tests onto
      // individual field comparisons would use quadratic space for a wide row.
      case _ => guards.foldRight(post)((test, rest) => test.copy(cs = Some(rest)) :: Nil))

  /** Exposes component bounds whose conjunction is equivalent to a guarded
    * comparison. Opaque or overlapping overloads remain a single comparison.
    * Unary argument products have identical labels, so their field types can
    * serve directly as the domains in the arrow rule. */
  private[logicsub] def guardedComponents(c: SubOr, facts: StructuralFacts)(using ctx: InfCtx): Ls[SubOr] =
    def unary(fn: ClassLikeType): Opt[Type] = fn.args.head.negPart.toBasic match
      case TupleType((_, in) :: Nil) if fn.ov.forall(_.params.droppable.isEmpty) => Some(in)
      case _ => None
    if c.cs.isDefined then return c :: Nil
    if facts.below(c.x, c.y) then return Nil
    (c.x.toBasic, c.y.toBasic) match
      case (src: ClassLikeType, dst: ClassLikeType) if isArrow(src) && isArrow(dst) =>
        val in = dst.args.head.negPart
        SubOr(in, callbackInput(src, dst), N) :: SubOr(in, Bot, Some(arrowPost(src, dst))) :: Nil
      case (src: ClassLikeType, dst: ClassLikeType) if src.sym === dst.sym && src.sym != ctx.prim.fnSym =>
        recordObligations(src, src.args, dst, facts)((l, _) => src.fieldsByLabel.get(l)).getOrElse(c :: Nil)
      case (_, dst: ClassLikeType) if isArrow(dst) && unary(dst).isDefined =>
        val in = unary(dst).get
        val seen = java.util.Collections.newSetFromMap(new java.util.IdentityHashMap[Type, java.lang.Boolean])
        val branches = List.newBuilder[(Type, ClassLikeType)]
        def collect(t: Type): Bool = !seen.add(t) || (t.toBasic match
          case Inter(l, r) => collect(l) && collect(r)
          case a: ClassLikeType if isArrow(a) => unary(a).exists: domain =>
            branches += domain -> a
            true
          case _ => false)
        if !collect(c.x) then return c :: Nil
        val cases = branches.result()
        // This shortcut uses the same domain for coverage and for guarding
        // the result. It only applies when the domain is itself a runtime
        // pattern. Joining (A & Str) and (B & Int) would otherwise create an
        // ill-formed negative union. Leave general domains to constrainArrows,
        // which checks coverage on discriminators and each input separately.
        // For disjoint domains the covering branch is unique. For
        // overlapping domains only the meet of their results is required.
        // Bound the pairwise disjointness check on unusually wide overloads.
        if cases.lengthCompare(16) > 0 || !cases.forall(_._1.closedPattern) then return c :: Nil
        if !cases.tails.forall {
            case (d, _) :: rest => rest.forall(r => facts.apart(d, r._1))
            case Nil => true
          } then return c :: Nil
        val coverage = SubOr(in, cases.iterator.map(_._1).reduceLeft[Type](Union.apply), N)
        coverage :: cases.map((d, a) => SubOr(in, Neg(d), Some(arrowPost(a, dst))))
      case _ => c :: Nil

  private def unknownBound(t: Type, source: Type): Opt[SubOr] = t.toBasic match
    case v: InfVar if !v.isSkolem => S(SubOr(source, v, N))
    case _ => N

  /** Propagate a dynamic value or a failed type through calls and projections.
    * The requested output can be a fresh variable whose empty set of lower
    * bounds would otherwise suggest that evaluating the operation never returns.
    * A declared result and the call's effect carry their own information. */
  private def unknownOutputs(target: ClassLikeType, source: Type)(using ctx: KCtx, cc: CCtx, tl: TL, raise: Raise): Unit =
    if isArrow(target) then
      unknownBound(target.args(1).posPart, source).foreach: result =>
        ctx.constrain(SubOr(target.args.head.negPart, Bot, S(result :: Nil)))
    else if target.sym === ctx.prim.objSym then
      target.refinement.foreach((_, field) => unknownBound(field.read, source).foreach(ctx.constrain))

  private def constrainConj(conj: Conj)(using ctx: KCtx, cctx:CCtx)(using TL, Raise): Unit =
  tl.trace(s"Constraining ${conj.showDbg}"):
    conj match
      // Dynamic types and failed annotations impose no upper bound. Each can
      // flow into an inferred lower bound, so identity and branch joins
      // preserve it. Discharge only the comparisons that depend on it.
      // In a guard it cannot prove the continuation unreachable.
      case Conj(i = positive, u = negative, v2 = target)
          if negative.v.contains(ctx.prim.recovery) || negative.v.contains(ctx.prim.dynamic) ||
            target.isEmpty && (positive.v.contains(ctx.prim.recovery) || positive.v.contains(ctx.prim.dynamic)) =>
        val source = if positive.v.contains(ctx.prim.dynamic) then ctx.prim.dynamic else ctx.prim.recovery
        ctx match
          // Only a standalone emptiness test should force its fallback.
          // An invalid operand cannot select every case of an overload.
          case _: SuffixCtx if conj.toBasic === source => cctx.err
          case SuffixCtx(suffix, cont: InfCtx) =>
            // Neither return type of an overload is justified by a failed
            // input. Mark the dependent outputs, excluding empty contributions
            // such as pure effects. Only a final fallback can provide a
            // lower bound. Other alternatives may discharge a nested one.
            suffix.foreach:
              case SubOr(x, y, N) if x.toBasic != Bot => unknownBound(y, source).foreach(cont.constrain)
              case _ => ()
          case _: SuffixCtx => ()
          case _ => negative.v match
            case requested :: Nil if positive.v.contains(source) => unknownOutputs(requested, source)
            case _ => ()
      // Split the finite Bool tag when a literal exclusion distinguishes its
      // inhabitants. Plain bounds on variables can keep the compact Bool tag.
      case Conj(i = NF.Inter(b :: Nil), u = excluded) if ctx.prim.isBool(b) &&
          excluded.v.exists(_.sym.isStrictSubtagOf(b.sym)) =>
        ctx.prim.boolCases.foreach: lit =>
          if !excluded.v.exists(cctx.cache.facts.below(lit, _)) then
            val i = NF.Inter(lit :: Nil)
            constrainConj(conj.copy(i = i, u = excluded.restrictTo(i, conj.i)))
      case Conj(i = NF.Inter(f :: _), u = excluded) if f.sym === ctx.prim.fnSym &&
          excluded.v.exists(y => bareFunction(y) || isArrow(y) && cctx.cache.facts.below(y.args.head.negPart, Bot)) => ()
      // An empty positive row discharges the entire comparison, including a
      // variable on either side. No bound on that variable is needed.
      case Conj(i = NF.Inter(x :: Nil), u = excluded) if cctx.cache.facts.below(x, Bot) ||
          excluded.v.exists(y => y.args.isEmpty && cctx.cache.facts.below(x, y)) => ()
      case Conj(v1 = S(v), v2 = S(w)) if w.lvl > v.lvl =>
        val rest = conj.copy(v2 = N).withinLevel(w.lvl)
        val nc = rest.toDnf // always cache the normal form to avoid unexpected cache misses
        log(s"New bound: ${v.showDbg} >: ${nc.showDbg}")
        cctx.nest(nc -> w.toDnf) givenIn:
          ctx.addlb(nc, w)
      case Conj(v1 = S(v)) =>
        val rest = conj.copy(v1 = N).withinLevel(v.lvl)
        val nc = (~rest).toDnf // always cache the normal form to avoid unexpected cache misses
        log(s"New bound: ${v.showDbg} <: ${nc.showDbg}")
        cctx.nest(v.toDnf -> nc) givenIn:
          ctx.addub(v, nc, N)
      case Conj(v2 = S(v)) =>
        val rest = conj.copy(v2 = N).withinLevel(v.lvl)
        val c = rest.toDnf // always cache the normal form to avoid unexpected cache misses
        log(s"New bound: ${v.showDbg} :> ${c.showDbg}")
        cctx.nest(c -> v.toDnf) givenIn:
          // A later upper bound can fail after this comparison has ended.
          // Keep the declaration on the inferred lower bound, while the
          // normalized pair above remains the solver's visit key.
          val lower = cctx.missing match
            case S(m) if c == Disj.top => m
            case _ => c
          ctx.addlb(lower, v)
      case Conj(NF.Inter(xs @ (first :: rest)), excluded, N, N, _, _) if rest.exists(_.sym != first.sym) =>
        // Each nominal factor holds on the same value. Combine their views at
        // the requested declaration before comparing slots. A constraint on
        // Parent[Y,X] cannot be transferred to the child's slots by position.
        def requireEmpty() = requireAlternative(emptyAlternatives(xs.iterator.flatMap(_.strictComponents)))
        if !excluded.v.exists(y => xs.exists(cctx.cache.facts.below(_, y))) then excluded.v match
          case y :: Nil =>
            val views = xs.flatMap(_.atAncestor(y.sym, checkingHeader = false))
            if views.exists(_.ov.isDefined) then
              // Each overload promises its result only within its own input
              // domain. Intersecting their result slots would lose that guard.
              if isArrow(y) && views.forall(v => isArrow(v) || bareFunction(v)) then
                constrainArrows(views.filterNot(bareFunction), y)
              else requireEmpty()
            else views.reduceOption(_.intersectView(_)) match
              case Some(v) =>
                // Only factors below the requested tag contribute arguments.
                // All factors describe fields on the same value. Collect
                // those before projection, which loses both the declarations
                // of subclasses and refinements on a less specific tag.
                val fields = y.refinement.flatMap: (label, target) =>
                  xs.iterator.flatMap(_.field(label, target)).reduceOption(_.meet(_)).map(label -> _)
                val source = if fields.isEmpty then v else
                  v.copy(refinement = fields ::: v.refinement.filterNot(f => y.fieldsByLabel.contains(f._1)))
                recordObligations(source, v.args, y, cctx.cache.facts)((l, _) => source.fieldsByLabel.get(l)) match
                  case S(obligations) => obligations.foreach(ctx.constrain)
                  case N => requireEmpty()
              case _ => requireEmpty()
          case _ => requireEmpty()
      case Conj(NF.Inter(x :: Nil), NF.Union(Nil), N,N,_,_) =>
        requireAlternative(emptyAlternatives(x.strictComponents))
      case Conj(NF.Inter(xs @ (_ :: _)), NF.Union(y :: Nil), N,N,_,_)
          if isArrow(y) && xs.forall(x => isArrow(x) || bareFunction(x)) =>
        constrainArrows(xs.filterNot(bareFunction), y)
      case Conj(NF.Inter(x :: Nil), NF.Union(y :: Nil), N,N,_,_) =>
        // The target may be Object. Only the original source knows the
        // declarations of the class fields that satisfy this row.
        val post = x.atAncestor(y.sym, checkingHeader = false).flatMap: src =>
          recordObligations(x, src.args, y, cctx.cache.facts)(x.field)
        post match
          case S(obligations) => obligations.foreach(ctx.constrain)
          case N => requireAlternative(emptyAlternatives(x.strictComponents))
      case Conj(NF.Inter(xs @ (x :: _)), NF.Union(y :: Nil), N,N,_,_) =>
        if x.sym === y.sym && x.ov.exists(ov => y.args.isDefinedAt(ov.index) && xs.forall(_.args.isDefinedAt(ov.index))) then
          val k = x.ov.get.index
          val u = xs.map(_.args(k).negPart.discriminator)
          val w = u.reduce[Type](_|_)
          val in = y.args(k)
          ctx.constrain(SubOr(in.negPart, w, N))
          u.lazyZip(xs).foreach: (p, c) =>
            val d = SubOr(in.negPart, ~p, N)
            val r = y.copy(args = y.args.updated(k, Wildcard(p & in.negPart, in.posPart)))
            val s = SubOr(c, r, N)
            ctx.constrain(d.or(s))
        else cctx.err
      case Conj(k @ NF.Inter(x :: xs), NF.Union(ys @ (_ :: _)), N,N,ws,zs) =>
        val choices = if xs.isEmpty && x.refinement.nonEmpty && ys.exists(_.refinement.nonEmpty)
          then recordAlternatives(x, ys) else None
        choices match
          case Some(cs) => requireAlternative(cs)
          case None =>
            def h(y: ClassLikeType) =
              val wildcards = y.args.map(_ => Wildcard.empty)
              require(y.args.length === y.congr.length)
              val args = y.args.iterator.zip(y.congr).zipWithIndex.collect:
                case ((arg, true), i) =>
                  y.copy(args = wildcards.updated(i, Wildcard.out(~arg.posPart)), refinement = Nil)
              // A key already known to be present cannot fail a presence test.
              val fields = y.refinement.iterator.collect:
                case (label, ty) if !ty.presence =>
                  y.copy(args = wildcards, refinement = (label, ~ty.read) :: Nil)
              (args ++ fields).toList
            // A value with this tag cannot inhabit unrelated union alternatives.
            // Keeping them can send the identical conjunction back into this rule.
            val (ps,t) = ys.filter(y => x.sym.isSubtagOf(y.sym)).partition(_.partialpattern)
            val qs = ps.filter: p =>
              p.refinement.forall((l, f) => x.fieldsByLabel.get(l).exists(_.provides(f)))
            val ks = qs.foldLeft(Ls(k)): (ks, y) =>
              val excluded = h(y)
              ks.flatMap(k => excluded.flatMap(c => k.merge(NF.Inter(c :: Nil))))
            if t.length === ys.length then cctx.err
            else ks.foreach(k => constrainConj(Conj(k, NF.Union(t),N,N,ws,zs)))
      case _ =>
        // The caller may be trying this constraint as one alternative of a guard.
        // Report the subtype error only after its fallbacks have failed.
        cctx.err

  /** Add the declared consequences of the rigid atoms in this conjunction.
    * A positive occurrence implies every upper bound; a negative occurrence
    * excludes every lower bound. Keep the atoms themselves so dependent bounds
    * can cancel their opposites. Each branch expands a cyclic bound once. */
  private def constrainRigid(c: Conj, positive: Set[InfVar], negative: Set[InfVar])
      (using ctx: KCtx, cc: CCtx, tl: TL, raise: Raise): Unit =
    val pos = c.ps.filterNot(positive)
    val neg = c.ns.filterNot(negative)
    val implied = pos.iterator.flatMap(ctx.skolemBounds(_, true)) ++
      neg.iterator.flatMap(v => ctx.skolemBounds(v, false).map(~_))
    if !implied.hasNext then constrainConj(c)
    else
      val seenPos = positive ++ pos
      val seenNeg = negative ++ neg
      implied.foldLeft[Type](Top)(_ & _).toDnf.cs.foreach: extra =>
        c.merge(extra).foreach(constrainRigid(_, seenPos, seenNeg))

  def constrainImpl(lhs: Type, rhs: Type)
      (using ctx: KCtx, cctx:CCtx)(using TL, Raise)
      : Unit =
    val p = lhs.toDnf -> rhs.toDnf
    if cctx.cached(p) then log(s"Cached!")
    else tl.trace(s"CONSTRAINT ${lhs.showDbg} <: ${rhs.showDbg}"):
      cctx.enter(lhs, p) givenIn:
        (lhs & ~rhs).toDnf.cs.foreach: c =>
          if c.ps.isEmpty && c.ns.isEmpty then constrainConj(c)
          else constrainRigid(c, Set.empty, Set.empty)

  def constrain(lhs: Type, rhs: Type)(using ctx: KCtx, cctx:CCtx)(using TL, Raise): Unit =
    val alternatives = rhs.disjuncts.toList
    val (ps, ts) = alternatives.partition(_.partialpattern)
    if ts.lengthCompare(1) > 0 && cctx.cache.facts.below(lhs, rhs) then ()
    else if ts.lengthCompare(1) > 0 then
      val p = lhs.toDnf -> rhs
      if cctx.cached(p) then log(s"Cached!")
      else tl.trace(s"CONSTRAINT ${lhs.showDbg} <: ${rhs.showDbg}"):
        cctx.enter(lhs, p) givenIn:
          val choices = lhs.toBasic match
            case x: ClassLikeType if x.refinement.nonEmpty => recordAlternatives(x, alternatives)
            case _ => None
          choices match
            case Some(cs) => requireAlternative(cs)
            case None =>
              val u = ps.foldLeft(lhs)((x, y) => x & ~y)
              val qs = ts.map(_.discriminator)
              constrainImpl(u, qs.reduce(_ | _))
              qs.lazyZip(ts).foreach((q, y) => constrainImpl(q & u, y))
    else
      constrainImpl(lhs, rhs)
