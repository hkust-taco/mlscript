package hkmc2
package semantics
package ups

import hkmc2.utils.*, shorthands.*
import scala.annotation.tailrec
import syntax.Tree, Tree.{BoolLit, Ident, IntLit, UnitLit}
import Elaborator.{Ctx, State, ctx}, utils.TL
import Message.MessageContext
import ucs.{FlatPattern, TermSynthesizer, error, warn, safeRef}
import semantics.Pattern as SP
import Pattern.*, Context.*
import Compiler.ResultMode
import codegen.{ErasedType, PrimitiveType}

object FixedPointCompiler:
  /** An explicit match asks for specialization. A definition marked
    * `@refocus` requires the context machine in its own whole-value matcher.
    */
  enum Request:
    case Automatic, Explicit
    case Refocus(annotation: Annot)

  /** The definition that a machine implements, with the location that the diagnostics
    * about this machine point to: the body of the definition or an explicit use of it.
    */
  private final case class Origin(definition: PatternSymbol, loc: Opt[Loc]):
    /** Whether the definition accepts a matcher that searches from the root of the value
      * for each step (see `PatternDef.unfocusedAnnotation`). */
    def unfocused(using Ctx): Bool = definition.defn.exists(_.unfocusedAnnotation.isDefined)
    /** Whether the definition can take `@unfocused`, which is an error next to
      * `@naiveMatching` and `@refocus` (see `SplitCompiler.wholeMatcher`). */
    def canBeUnfocused(using Ctx): Bool =
      definition.defn.exists(d => !d.naiveMatching && d.refocusAnnotation.isEmpty)

  /** The fields exposed by a class pattern or a tuple of a known length. */
  final case class Shape(head: Opt[ClassLikeHead], arity: Int)

  /** One layer of a descent. The hole is the child to visit, possibly
    * through further layers. Every other field test preserves its input.
    */
  final case class Descent(shape: Shape, holeIndex: Int, sides: Ls[(Int, Pat)], inner: Opt[Descent]):
    def layers: Iterator[Descent] = Iterator.single(this) ++ inner.iterator.flatMap(_.layers)
    def failures: Int = sides.size + inner.fold(0)(d => 1 + d.failures)

  /** Descent alternatives that share a shape, in source order. */
  final case class Frame(index: Int, shape: Shape, alts: Ls[Descent]):
    def paramCount: Int = shape.arity

  /** A step tries the leading rules, descends through a frame, then tries
    * the trailing rules if the recursive search failed. A positive bound
    * counts how many enclosing descents to revisit after each rewrite.
    */
  private final case class Traversal(before: Pat, frames: Ls[Frame], bound: Int, after: Opt[Trailing])

  /** The rules after the last recursive alternative of a step. The machine tries them
    * on a value once the search inside this value has failed.
    *
    * After one of these rules rewrites a value, the next search can reach values that
    * were searched without success before the rewrite, because the result of the rule
    * usually keeps a part of its input. The machine keeps a list of such values, most
    * recent first. Before it searches a value, it compares this value with the first
    * `recall` entries of the list, and it does not search a value that it finds there.
    * If the next search misses a previous path of failures, the JavaScript machine
    * can switch to remembering failures across paths for the rest of this match.
    */
  private final case class Trailing(rules: Pat, recall: Int)

  /** The compiled fixed-point matcher. The `unapply` body is assembled by
    * `Lowering` as: evaluate `prelude`, run `loop` as a `while` form (the loop
    * exits when no branch of the split matches), then return `result`. */
  final case class Machine(params: ParamList, prelude: Ls[Statement], loop: Split, result: Term)

  /** A flat step tests the root alone. A recursive step either searches
    * from the root each time or resumes at the last rewrite.
    */
  enum Search:
    case Flat, Refocus
    case Restart(reasons: Opt[Rejection])

  /** Reuse the instantiated patterns and validated context across match sites.
    * Each site assembles its own machine so local functions have fresh symbols.
    */
  final case class Plan(search: Search, build: FixedPointCompiler => Machine)

  /** One link of an indirect recursion cycle: the definition it comes from,
    * its steps, its trailing alternatives, and whether they end in a
    * wildcard. */
  private type Link = (PatternSymbol, Ls[Ls[SP]], Ls[SP], Bool)

  /** What `compile` makes of a pattern: `N` when it is not fixed-point shaped
    * at all, so the regular compilation should take over; `L` with the reason
    * when the shape is recognized but rejected before any machine is built,
    * which `unsupported` reports at the pattern that asked for it; `R(N)` when
    * a build was attempted and gave up, having reported its own diagnostic
    * with its own locations; and `R(S(_))` when it succeeded. */
  private type Attempt[A] = Opt[Message \/ Opt[A]]

  /** Why a fixed-point definition cannot be machine-compiled, or why its machine
    * restarts at the root after each step, as the bits to append to the diagnostic.
    * A rejection can name several patterns that are not adjacent in the source,
    * and a `Loc` is a single contiguous range, so each gets a bit of its own
    * rather than one message over a location spanning everything in between. */
  type Rejection = Ls[(Message, Opt[Loc])]

  /** The outcome of `compile` on a fixed-point-shaped pattern. */
  enum Outcome:
    /** The machine plan, paired with the output sub-pattern of the
      * match-site shorthand (`x is @compile S(q)`). A compiled machine is
      * always a *complete* implementation of the pattern: a failed run means
      * the match failed, never that something else should be tried. This is
      * what keeps `@compile` from performing any rewriting step twice. */
    case Compiled(plan: Plan, outputPattern: Opt[SP])
    /** The pattern is fixed-point shaped but not supported by the machine
      * compilation; an explicit request gets a warning and the caller should use the
      * naive backtracking translation. */
    case Unsupported

  // `find` searches downwards. On failure, `fallback` tries any trailing
  // rules. `up` rebuilds the parent on exhaustion or bounded return.
  // With trailing rules, `find` first looks for the focus among the values
  // on which the whole step failed, and goes to `up` when it finds it there.
  // `done` matches no branch of the loop split, so the loop exits.
  private val ModeFind = 0
  private val ModeUp = 1
  private val ModeDone = 2
  private val ModeFallback = 3

/** Compiles "fixed-point" pattern definitions — patterns that pipe their own
  * output back into themselves through a chain pattern, such as
  *
  * {{{
  * pattern Steps = Step as Steps | _
  * }}}
  *
  * — into an iterative matcher that does *not* restart the redex search from
  * the root of the scrutinee after every rewriting step.
  *
  * Note that `as` binds tighter than `|`, so the definition above reads
  * `(Step as Steps) | _`: the `Step as Steps` alternative iterates the step
  * until no further step is possible, and the trailing `_` keeps the result.
  * Since the alternatives are left-biased and `_` is total, the matcher
  * always succeeds, outputting the normal form of the scrutinee — which is
  * the scrutinee itself when not even one rewriting step applies.
  *
  * The recognized shape is `pattern S = P as S | a1 | ... | ak | _`, read as
  * `(P as S) | a1 | ... | ak | _` — the middle alternatives `a1 ... ak` are
  * optional and, since the recursive alternative fails exactly when `P`
  * cannot step, are matched once against the final normal form — where `P`
  * instantiates (possibly through synonyms) to a self-recursive "evaluation
  * context" disjunction. For immediate refocusing the alternatives are, in order:
  *
  *   1. *redex alternatives*: patterns that do not mention the recursive
  *      context (typically transform patterns rewriting a focused subterm); and
  *   2. *descent alternatives*: constructor patterns with exactly one direct
  *      argument holding the recursive context occurrence (the hole), all
  *      other arguments being transform-free side conditions.
  *
  * Bounded return also accepts prefix rules between disjoint descents and
  * fallback rules after the last descent. See `prefixBound`. A machine with
  * fallback rules checks for recent failures of the whole step before
  * searching a value again. See `Trailing`.
  *
  * Such a definition denotes normalization of the scrutinee with respect to
  * the rewrite rules (1) under the strategy (2). The naive compilation
  * re-decomposes the whole term after each contraction, costing O(steps ×
  * redex depth). Instead, we compile the definition to a small abstract
  * machine in the style of Danvy and Nielsen's *refocusing* transformation
  * ("Refocusing in Reduction Semantics", BRICS RS-04-26): the machine keeps
  * the current decomposition as explicit state — a focused subterm plus a
  * stack of one-hole frames — and resumes the search at the rewrite site.
  *
  * Soundness rests on the locality of rewriting: facts established away from
  * the focus (a sibling is a `Value`, an ancestor's head constructor) persist
  * across a contraction at the focus, because the side conditions are
  * transform-free. After popping back into a frame the machine re-tests only
  * what a contraction below could have changed: whether the rebuilt node is
  * now itself a redex, and which descent alternatives become enabled.
  * With immediate refocusing, per-frame flags let the machine skip subtrees
  * it has exhausted. This keeps traversal work proportional to the initial
  * term size plus the sizes of the contracta. With bounded return, a
  * fallback rule can make the next search visit different positions in
  * an unchanged suffix. Repeating these searches can take quadratic time
  * unless the machine remembers failures across paths.
  *
  * Refocusing must preserve the first rewrite chosen by a root-first search.
  * Each frame retained across a rewrite must keep selecting the same child.
  * For prefix rules, pop the bounded number of frames whose choices can
  * change before resuming. A rewrite could enable a rule at an ancestor or an
  * earlier descent into a sibling. Check this even for a total definition,
  * where both orders can succeed with different results.
  *
  * A trailing wildcard is not required: `pattern S = P as S | a` is also a
  * fixed point. Its naive meaning, however, is subtler than "normalize, then
  * match `a`" — the alternatives are disjuncts of the whole chains rather
  * than of their tails, so `a` is tried against *every* intermediate result,
  * latest first. The machine only ever produces the normal form, so it
  * implements such a definition only when no intermediate could have matched
  * `a` anyway; `unmatchedIntermediates` decides that and rejects the machine
  * compilation otherwise. Rejecting is the point: compiling a machine and
  * retrying a failed run naively — which is what this used to do — performs
  * every rewriting step twice, and for a definition whose own `unapply`
  * embeds the machine, the retry re-enters it once per step, for a quadratic
  * number of contractions. Both are observable as soon as a transformation
  * has side effects.
  *
  * Named whole-value matchers use the machine by default and warn when
  * they cannot refocus a recursive context. The machine is then a loop
  * without a context stack, which matches the whole step against the root
  * of each result. An explicit `@compile` also requests diagnostics for
  * unsupported flat loops. A definition marked `@refocus` must produce a
  * plan that retains the context stack, and one marked `@unfocused`
  * accepts a plan without it, which silences the warning.
  */
class FixedPointCompiler(splitCompiler: SplitCompiler, request: FixedPointCompiler.Request, budget: PatternCompilationWorkBudget)(using codegen.Erasure)(using tl: TL)(using State, Ctx, Raise, Config) extends TermSynthesizer:
  import FixedPointCompiler.*, tl.*

  private def explicit: Bool = request == Request.Explicit

  /** Report a fixed-point pattern that keeps its ordinary translation because no machine
    * implements it. A step that searches for the place to rewrite (`contextual`) loses the
    * chance to refocus, which is reported unless its definition is marked `@unfocused`.
    */
  private def reject(contextual: Bool, origin: Origin, reasons: Rejection): Unit =
    if contextual && !origin.unfocused then cannotRefocus(origin, reasons)
    else notCompiled(origin.loc, reasons)

  /** Report a fixed-point pattern that keeps its ordinary translation to the requests that
    * asked for a machine. The default compilation of a definition stays silent.
    */
  private def notCompiled(loc: Opt[Loc], reasons: Rejection): Unit = request match
    case Request.Refocus(annotation) =>
      error(msg"Cannot refocus this pattern." -> annotation.toLoc :: reasons*)
    case Request.Explicit =>
      warn(msg"This fixed-point pattern is not supported by pattern compilation." -> loc ::
        reasons ::: (msg"Falling back to the naive translation." -> N) :: Nil*)
    case Request.Automatic => ()

  /** Report that the matcher of a searching step restarts at the root of the value after
    * each step. `@refocus` makes this an error and `@unfocused` accepts it silently.
    */
  private def cannotRefocus(origin: Origin, reasons: Rejection): Unit = request match
    case Request.Refocus(annotation) =>
      error(msg"Cannot refocus this pattern." -> annotation.toLoc :: reasons*)
    case Request.Automatic | Request.Explicit =>
      if !origin.unfocused then
        warn(msg"Cannot refocus this pattern. Matching will restart at the root after each step." -> origin.loc ::
          reasons ::: unfocusedHint(origin)*)

  /** The note that tells how to silence a warning about a matcher that cannot refocus.
    * It is empty for an explicit `@compile` of a definition that cannot take `@unfocused`.
    */
  private def unfocusedHint(origin: Origin): Rejection =
    if origin.canBeUnfocused then
      (msg"Annotate `${origin.definition.nme}` with `@unfocused` to accept restarting at the root." -> N) :: Nil
    else Nil

  // A cached plan carries the reasons for restarting, but the location of the
  // diagnostic belongs to each use. The order of definitions and explicit requests
  // must not matter. A reason can have a location of its own, which lies in a
  // definition: only a plan with no pattern arguments is cached.
  private def compiled(plan: Plan, origin: Origin, output: Opt[SP]): Opt[Outcome] =
    plan.search match
      case Search.Restart(S(reasons)) => cannotRefocus(origin, reasons)
      case Search.Restart(N) if !request.isInstanceOf[Request.Refocus] && !origin.unfocused =>
        warn(msg"This loop cannot refocus. Each iteration searches from the root." -> origin.loc :: unfocusedHint(origin)*)
      case _ => ()
    S(Outcome.Compiled(plan, output))

  private def needsDirect(steps: Ls[Ls[SP]], rest: Ls[SP]): Bool =
    def check(p: SP) = PatternAnalysis.needsDirect(p, summon[codegen.Erasure].requiresDirectMatch, Nil, allowRootCall = false)
    steps.exists(_.exists(check)) || rest.exists(check)

  /** Find the method that will run an already validated machine, if any.
    * Limit reuse to a local self-recursive definition with no opt-out.
    * All plans share the same checks on steps and trailing alternatives.
    */
  def reusableMethod(pattern: SP): Opt[(Term, PatternSymbol)] = pattern match
    case SP.Constructor(target, _) if splitCompiler.newResolution =>
      // Lowering can visit the call before the definition. The presence
      // of a cached plan only proves that some specialization succeeded.
      target.resolvedSym.flatMap(_.asPat).filter: name =>
        name.defn.exists: d =>
          d.patternParams.isEmpty && !d.naiveMatching && PatternAnalysis.localPattern(name) && recognizeShape(d.pattern).exists:
            (tail, _, _, _) => tail is name
      .map(target -> _)
    case _ => N

  /** The plan that `build` makes for a use that selects the pattern `defn` from
    * `instance`. In the steps and final alternatives of the definition, `this` stands
    * for the value of `instance`, which the machine evaluates once, before its loop.
    * The pattern arguments of the use keep their own `this`: they can read the instance
    * around the use, which can belong to the same class.
    */
  private def onInstance(defn: PatternDef, instance: Term, steps: Ls[Ls[SP]], rest: Ls[SP])
      (build: (Ls[Ls[SP]], Ls[SP]) => Opt[Plan]): Opt[Plan] =
    val self = TempSymbol(N, initErasedType = N, "receiver")
    val ref = self.safeRef
    val subst = new SymbolSubst:
      override def receiverFor(symbol: ThisSymbol): Opt[Term] =
        if defn.owner.contains(symbol) then S(ref)
        else
          // `compile` builds a machine at a use that selects an instance only for a member
          // of an object that a path names (see `PatternAnalysis.localPattern`). The owners
          // around this object are modules, which `SplitCompiler.portableBody` has named
          // by their paths. A `this` of another enclosing owner would read the instance
          // around the use.
          softAssert(!defn.enclosing.exists(_ is symbol),
            s"The machine of pattern '${defn.sym.nme}' would read '${symbol.nme}' at the use")
          N
    val copy = Cloner(subst)
    build(steps.map(_.map(copy.pattern)), rest.map(copy.pattern)).map: plan =>
      Plan(plan.search, compiler =>
        val machine = plan.build(compiler)
        machine.copy(prelude = LetDecl(self, Nil)(N) :: DefineVar(self, instance)(N) :: machine.prelude))

  /** Try to compile the given pattern into a fixed-point
    * machine. Two shapes are recognized:
    *
    *   - A reference to a pattern definition whose body is fixed-point
    *     shaped, used at a match site: `x is @compile S` (also with the
    *     output-matching shorthand, `x is @compile S(q)`).
    *   - The fixed-point body itself, when the annotation is placed on a
    *     definition's right-hand side: `pattern S = @compile (P as S | _)`.
    *     The `unapply` translation then reaches this method with the body.
    *
    * Returns `N` when the pattern is not fixed-point shaped — in which case
    * the caller should proceed with the regular efficient compilation. */
  def compile(pattern: SP): Opt[Outcome] = stripAnnotations(pattern) match
    case SP.Constructor(target, arguments) if explicit =>
      target.resolvedSym.flatMap(_.asPat).flatMap: patternSymbol =>
        patternSymbol.defn match
          case S(defn) if defn.extractionParams.isEmpty &&
              (defn.patternParams.isEmpty || PatternAnalysis.localPattern(patternSymbol)) =>
            val args = defn.useArguments(arguments) match
              case PatternDef.UseArguments.Accepted(ps, outputs) =>
                S((defn.patternParams.lazyZip(ps).map((p, arg) => p -> arg), outputs.flatMap(_.headOption)))
              case _ => N
            args.flatMap: (bindings, outputPattern) =>
              val origin = Origin(patternSymbol, pattern.toLoc)
              val receiver = Instantiator.enclosing(patternSymbol, target, splitCompiler)
              // A plan specialized for the arguments or receiver of one use
              // cannot be shared with another use. A call to the definition's
              // own matcher already passes the receiver.
              val share = bindings.isEmpty && ((receiver is Instantiator.Enclosing.Own) ||
                reusableMethod(pattern).isDefined)
              val cached = if share then patternSymbol.fixedPointPlan else N
              cached match
                case S(plan) => compiled(plan, origin, outputPattern)
                case N =>
                  val plan: Attempt[Plan] =
                    recognizeShape(stripAnnotations(splitCompiler.portableBody(defn))).map:
                      (tailSymbol, steps, rest, requireProgress) =>
                        if tailSymbol is patternSymbol then R(scoped("ucs:fixpoint"):
                          def build(steps: Ls[Ls[SP]], rest: Ls[SP]) =
                            compileMachine(steps, rest, requireProgress, origin, bindings)
                          receiver match
                            case Instantiator.Enclosing.Selected(instance) if !share =>
                              onInstance(defn, instance, steps, rest)(build)
                            case Instantiator.Enclosing.Computed(instance) if !share =>
                              onInstance(defn, instance, steps, rest)(build)
                            case Instantiator.Enclosing.Unknown if !share => N
                            case _ => build(steps, rest))
                        // A cycle through other definitions needs the receiver of every
                        // link. Keep the call when it starts on another instance.
                        else if !(receiver is Instantiator.Enclosing.Own) then R(N)
                        else recognizeCycle(patternSymbol).map: links =>
                          scoped("ucs:fixpoint")(compileAlternatingMachine(links, origin))
                  plan match
                    case S(R(S(plan))) =>
                      if share then patternSymbol.fixedPointPlan = S(plan)
                      compiled(plan, origin, outputPattern)
                    // Keep the call if we lack a receiver or analysis has already
                    // reported why it cannot build a machine.
                    case S(R(N)) => S(Outcome.Unsupported)
                    case S(L(reason)) => unsupported(reason, pattern.toLoc)
                    case N => N
          case _ => N
    case body: (SP.Chain | SP.Composition) =>
      // The body-annotated form. The body must belong to the very definition
      // its self-references refer to — `(P as Other) | _` with a foreign
      // `Other` is not a fixed point. The `eq` check suffices because the
      // `unapply` translation passes the definition's own body node down to
      // here.
      def isOwnBody(patternSymbol: PatternSymbol): Bool =
        patternSymbol.defn.exists(defn =>
          (stripAnnotations(defn.pattern) eq body) &&
            defn.extractionParams.isEmpty)
      val plan: Attempt[(PatternSymbol, Plan)] = recognizeShape(body).map:
        case (patternSymbol, steps, rest, requireProgress) if isOwnBody(patternSymbol) =>
          R(scoped("ucs:fixpoint")(compileMachine(steps, rest, requireProgress, Origin(patternSymbol, body.toLoc), Nil))
            .map((patternSymbol, _)))
        case (tailSymbol, _, _, _) =>
          // The body may be a link of an indirect recursion cycle; its tail
          // then refers to the next link rather than the definition itself.
          // Locate the definition the body belongs to in the cycle and
          // rotate its link to the front.
          recognizeCycle(tailSymbol).flatMap: links =>
            links.indexWhere((symbol, _, _, _) =>
              symbol.defn.exists(defn => stripAnnotations(defn.pattern) eq body)) match
              case -1 => L(
                msg"`@compile` has to be placed on the whole body of a definition " +
                  msg"taking part in the recursion through `${tailSymbol.nme}`.")
              case index =>
                val rotated = links.drop(index) ::: links.take(index)
                val owner = rotated.head._1
                R(scoped("ucs:fixpoint")(compileAlternatingMachine(rotated, Origin(owner, body.toLoc)))
                  .map((owner, _)))
      plan match
        case S(R(S((owner, plan)))) =>
          if owner.defn.exists(_.patternParams.isEmpty) then owner.fixedPointPlan = S(plan)
          compiled(plan, Origin(owner, body.toLoc), N)
        case S(R(N)) => S(Outcome.Unsupported)
        case S(L(reason)) => unsupported(reason, body.toLoc)
        case N => N
    case _ => N

  /** Report a fixed-point-shaped pattern the machine compilation rejected
    * before it got as far as building anything, and route the caller to the
    * naive translation, which handles all such shapes. Rejections found during
    * the build report themselves, with their own locations. */
  private def unsupported(reason: Message, loc: Opt[Loc]): Opt[Outcome] =
    notCompiled(loc, reason -> N :: Nil)
    S(Outcome.Unsupported)

  // Look through the annotations of a whole body to recognize its shape.
  // `SplitCompiler` validates them where it translates the body, and only
  // `@compile` requests a machine there (see `requestsCompilation`). Preserve
  // nested annotations so a use site and the definition check the same steps.
  private def stripAnnotations(pattern: SP): SP = pattern match
    case SP.Annotated(body, _) => body
    case _ => pattern

  /** Flatten nested disjunctions into the list of their alternatives. */
  private def disjuncts(pattern: SP): Ls[SP] = pattern match
    case SP.Composition(true, left, right) => disjuncts(left) ::: disjuncts(right)
    case stripped => stripped :: Nil

  /** The given disjunction with the annotations of its alternatives removed. `recognizeCycle`
    * reads the shape of the result to tell a definition that annotates a recursive alternative
    * from one that never recurses, which lets it explain the rejection. A machine is never built
    * from the result.
    */
  private def withoutAlternativeAnnotations(pattern: SP): SP = pattern match
    case SP.Composition(true, left, right) =>
      SP.Composition(true, withoutAlternativeAnnotations(left), withoutAlternativeAnnotations(right))
    case SP.Annotated(alternative, _) => alternative
    case _ => pattern

  /** Classify the alternatives following the recursive ones into the middle
    * alternatives and the optional trailing wildcard, or say why they cannot
    * be. */
  private def classifyRest(rest: Ls[SP]): Message \/ (Ls[SP], Bool) =
    if rest.isEmpty then
      L(msg"It has only recursive alternatives, so a match can never finish.")
    else
      val catchAll = rest.last.isInstanceOf[SP.Wildcard]
      val middles = if catchAll then rest.init else rest
      // Reject non-trailing wildcards (they make later alternatives
      // unreachable) and chains (recursive alternatives must be leading).
      if middles.exists(_.isInstanceOf[SP.Wildcard]) then
        L(msg"A wildcard alternative makes the alternatives after it unreachable.")
      else if middles.exists(_.isInstanceOf[SP.Chain]) then
        L(msg"Its recursive alternatives must come before its other alternatives.")
      else R((middles, catchAll))

  /** Recognize a fixed-point shape, discovering the pattern symbol `S` the
    * recursive alternatives refer to (the definition itself, or the next link
    * of an indirect recursion cycle). Two shapes are recognized, differing
    * only in whether a first step is required — `as` binds tighter than `|`,
    * so the grouping (and hence which shape it is) follows from the
    * parentheses:
    *
    *   - `(P1 as S) | ... | (Pn as S) | rest` — the *zero-or-more* shape
    *     (written `P1 as S | ... | Pn as S | rest`): the steps `P1 ... Pn` are
    *     tried in order at each iteration, and since the trailing alternatives
    *     `rest` are disjuncts of the whole chains rather than of their tails,
    *     zero steps are allowed — `rest` then processes the original
    *     scrutinee.
    *   - `P as (S | rest)` — the *one-or-more* shape: the chain requires the
    *     first `P` step, so a run with zero steps is a match failure. The
    *     parentheses around `S | rest` are what distinguish it.
    *
    * Return the symbol, the steps, the trailing alternatives (to be validated
    * with `classifyRest`), and whether at least one step is required.
    *
    * A step is returned as the list of its own alternatives, and the steps are
    * kept apart rather than merged into one disjunction: instantiation maps
    * `|` to the flattening `or` combinator, which loses both the grouping the
    * rejection checks depend on and the source pattern their diagnostics point
    * at. The grouping matters because only *distinct* steps branch the naive
    * search — a step written as a disjunction commits to the first of its
    * alternatives that applies (see `unmatchedIntermediates`). */
  private def recognizeShape(pattern: SP): Opt[(PatternSymbol, Ls[Ls[SP]], Ls[SP], Bool)] =
    // A loop drops the tail call, so it must preserve the receiver as
    // well as every argument. Inside an object, `O.P` can select a different
    // instance than `this.P` when a subclass inherits the pattern.
    object Tail:
      def unapply(p: SP): Opt[PatternSymbol] = p match
        case SP.Constructor(target, args) =>
          target.resolvedSym.flatMap(_.asPat).filter: name =>
            (explicit || PatternAnalysis.localPattern(name)) &&
            (Instantiator.enclosing(name, target, splitCompiler) is Instantiator.Enclosing.Own) && (args match
              case N => name.defn.forall(_.patternParams.isEmpty)
              case S(actuals) => name.defn.exists: d =>
                d.patternParams.nonEmpty && actuals.size == d.patternParams.size &&
                  d.patternParams.lazyZip(actuals).forall:
                    case (param, SP.Constructor(arg, N)) => arg.resolvedSym.contains(param.sym)
                    case _ => false)
        case _ => N
    pattern match
      case SP.Chain(stepPattern, tail) => disjuncts(tail) match
        case Tail(name) :: rest => S((name, disjuncts(stepPattern) :: Nil, rest, true))
        case _ => N
      case composition: SP.Composition => disjuncts(composition) match
        case SP.Chain(_, Tail(symbol)) :: _ =>
          val (selfChains, rest) = disjuncts(composition).span:
            case SP.Chain(_, Tail(other)) => other is symbol
            case _ => false
          val steps = selfChains.collect { case SP.Chain(step, _) => step }
          S((symbol, steps.map(disjuncts), rest, false))
        case _ => N
      case _ => N

  /** Recognize an indirect recursion cycle of fixed-point definitions
    * starting from `start`: each body is `(step as Next) | rest` where
    * `Next` refers to the following definition, and the last one refers back
    * to `start`. The semantics is left-biased alternation: the steps fire in
    * cycle order, and whenever a step fails, the failing link's alternatives
    * process the current term — the original scrutinee when even the first
    * step fails. Returns the links in cycle order, beginning with `start`'s
    * own.
    *
    * One-or-more links (`step as (Next | rest)`) are rejected: they fail
    * outright when their step does not apply, whereas `assembleAlternating`
    * has no notion of required progress and would let the failing link's
    * alternatives process the term regardless. */
  private def recognizeCycle(start: PatternSymbol): Message \/ Ls[Link] =
    @tailrec def walk(current: PatternSymbol, acc: Ls[Link]): Message \/ Ls[Link] =
      val linkOpt = current.defn match
        case S(defn) if defn.patternParams.isEmpty && defn.extractionParams.isEmpty =>
          recognizeShape(stripAnnotations(splitCompiler.portableBody(defn))) match
            case S((next, steps, rest, requireProgress)) =>
              classifyRest(rest).flatMap: (middles, catchAll) =>
                if requireProgress then L(
                  msg"`${current.nme}` does not match unless its first pattern does, " +
                    msg"which is not supported for mutually recursive definitions.")
                else R((next, (current, steps, middles, catchAll)))
            // `recognizeShape` does not read an annotated alternative, so an annotation
            // on a recursive chain makes the definition look like one that never recurses.
            case N if recognizeShape(withoutAlternativeAnnotations(stripAnnotations(defn.pattern))).isDefined => L(
              msg"`${current.nme}` annotates one of its alternatives. " +
                msg"Place `@compile` on its whole body instead.")
            case N => L(
              msg"`${current.nme}` does not recurse back, so this pattern applies once rather than repeatedly.")
        case _ => L(
          msg"The recursion goes through `${current.nme}`, which is not a parameterless pattern definition.")
      linkOpt match
        case R((next, link)) =>
          if next is start then R((link :: acc).reverse)
          else if (next is current) || acc.exists(_._1 is next) then
            L(msg"The recursion goes through `${current.nme}` but never comes back to `${start.nme}`.")
          else walk(next, link :: acc)
        case L(reason) => L(reason)
    walk(start, Nil) match
      // Cycles of length one are the direct shape, handled in `compile`.
      case R(_ :: Nil) => L(
        msg"`${start.nme}` is recursive and must be compiled as a whole" +
          msg" (rather than just part of it).")
      case recognized => recognized

  /** Does `pattern` mention the given instantiation anywhere? Used to locate
    * the recursive occurrences of the context pattern (the "holes"). */
  private def mentions(pattern: Pat, target: Instantiation): Bool =
    budget.visit(pattern)
    pattern match
    case Synonym(inst) => (inst == target) || inst.arguments.exists(mentions(_, target))
    case ClassLike(arguments = arguments) => arguments.exists(_.valuesIterator.exists(mentions(_, target)))
    case MatchedClassLike(entries = entries) => entries.valuesIterator.exists(mentions(_, target))
    case Record(entries = entries) => entries.valuesIterator.exists(mentions(_, target))
    case Tuple(leading, spread, _) => leading.exists(mentions(_, target)) || spread.exists:
      case (_, middle, trailing) => mentions(middle, target) || trailing.exists(mentions(_, target))
    case And(patterns) => patterns.exists(mentions(_, target))
    case Or(patterns) => patterns.exists(mentions(_, target))
    case Not(pattern) => mentions(pattern, target)
    case Rename(pattern, _) => mentions(pattern, target)
    case Extract(pattern, _, _) => mentions(pattern, target)
    case guarded: Guarded => mentions(guarded.pattern, target)
    case Test(pattern) => mentions(pattern, target)
    case Concat(ps) => ps.exists(mentions(_, target))
    case Literal(_) | _: Range | _: CharClass | RuntimeCall(_) => false

  /** The post pattern processes the final normal form; the definition's
    * trailing wildcard, when present, makes it total. */
  private def postPattern(middles: Ls[Pat], catchAll: Bool): Opt[Pat] =
    if catchAll then
      if middles.isEmpty then N else S(Or(middles :+ Wildcard))
    else S(Or(middles))

  /** A fixed-point definition's two halves — its steps, of which there is
    * always at least one, each given as its own alternatives, and its trailing
    * alternatives — with every source pattern paired with its instantiation.
    * The rejection checks work on the instantiated patterns, while their
    * diagnostics point at the source ones: instantiated patterns are rebuilt
    * nodes, most of which carry no location, and a synonym's is its definition
    * rather than its use. */
  private case class Halves(steps: Ls[Ls[(SP, Pat)]], alternatives: Ls[(SP, Pat)], catchAll: Bool):
    /** The pattern the machine takes its rewriting steps with. */
    val entry: Pat = steps.iterator.flatten.map(_._2).reduceLeft(_ or _)
    /** The pattern processing the final normal form. */
    val post: Opt[Pat] = postPattern(alternatives.map(_._2), catchAll)

  /** Split `items` into consecutive runs of the given sizes. */
  private def regroup[A](sizes: Ls[Int], items: Ls[A]): Ls[Ls[A]] = sizes match
    case Nil => Nil
    case size :: rest =>
      val (group, remaining) = items.splitAt(size)
      group :: regroup(rest, remaining)

  /** Instantiate the halves of each definition, sharing one `Instantiator`
    * across all groups so shared higher-order definitions get one instance. */
  private def instantiateHalves(groups: Ls[(Ls[Ls[SP]], Ls[SP], Bool)], bindings: Ls[(Param, SP)]): (Ls[Halves], Context) =
    val (instantiated, context) = new Instantiator(splitCompiler, stringPosition = false, expand = N).fixedPoint(
      groups.map((steps, middles, _) => steps.flatten ::: middles), bindings)
    val halves = instantiated.zip(groups).map: (patterns, group) =>
      val (steps, middles, catchAll) = group
      val sizes = steps.map(_.size)
      val (stepPatterns, middlePatterns) = patterns.splitAt(sizes.sum)
      val stepGroups = steps.zip(regroup(sizes, stepPatterns)).map((sources, instantiated) =>
        sources.zip(instantiated))
      Halves(stepGroups, middles.zip(middlePatterns), catchAll)
    (halves, context)

  /** Whether the single post-pattern test the machine performs — against the
    * final normal form — accounts for the whole naive search, and if it does
    * not, the rejection to report.
    *
    * The naive translation of `P as S | a` tries `a` against *every*
    * intermediate result, latest first: it returns `a(x_k)` for the largest
    * `k` such that `a` matches, where `x_0` is the scrutinee, `x_{i+1}` is the
    * result of one `P` step on `x_i`, and `x_n` is the normal form. The
    * machine, on the other hand, only ever produces `x_n`. Two things can
    * therefore go missing, and both are checked here.
    *
    *  1. The strict intermediates `x_k` (`k < n`). Each of them is in the
    *     domain of `P` — that is precisely why a further step was taken from
    *     it — so it is enough that `P` and `a` cannot match the same value.
    *     That is the common case: a step peels a wrapper that `a` rejects.
    *
    *  2. With several recursive alternatives, `P1 as S | ... | Pm as S | a`,
    *     the naive search is a *tree* rather than a chain: `Chain` hands the
    *     enclosing alternative to both of its halves, so when the whole
    *     subtree under `P1` fails, `P2` is retried on the very same term, and
    *     the leaves it leads to are candidates for `a` too. The machine
    *     follows the leftmost path only, so we additionally require the steps
    *     to be mutually exclusive, which collapses the tree back into that
    *     path.
    *
    *     Only *distinct* alternatives branch this way. A single step written
    *     as a disjunction, `(P1 | P2) as S | a`, receives the continuation as
    *     a whole: it commits to the first of its alternatives that applies and
    *     does not reconsider when the rest of the chain fails, so it stays a
    *     chain and needs no mutual exclusion of its own. That is why the steps
    *     arrive here grouped, and are compared group by group. Both readings
    *     are pinned in `RecursionAlternatives.mls`.
    *
    * When either check fails we give up rather than compile a machine and
    * retry a failed run naively: that retry would perform every rewriting
    * step a second time, which is not merely wasteful but observable, since
    * transformations may have side effects. */
  private def unmatchedIntermediates(halves: Halves)(using Context): Opt[Rejection] =
    // Two disjunctions overlap exactly when two of their alternatives do, so
    // taking them apart loses no precision and lets the diagnostics name the
    // two patterns actually in conflict.
    def overlapping(left: Ls[(SP, Pat)], right: Ls[(SP, Pat)]): Opt[(SP, SP)] =
      (for
        (leftSource, leftPattern) <- left.iterator
        (rightSource, rightPattern) <- right.iterator
        if leftPattern.mayOverlap(rightPattern, budget)
      yield (leftSource, rightSource)).nextOption()
    val overlappingSteps = halves.steps.tails.flatMap:
      case first :: rest => rest.iterator.flatMap(overlapping(first, _))
      case Nil => Iterator.empty
    .nextOption()
    overlappingSteps match
      case S((step, other)) =>
        val ol = other.toLoc
        val sl = step.toLoc orElse ol
        S:
          msg"Some recursive alternatives can rewrite the same term in more than one way${
            if sl.isEmpty then msg"" else msg", including this one"}" -> step.toLoc ::
          (if ol.isEmpty then Nil else
            msg"and this one." -> other.toLoc :: Nil)
      // Every alternative of every step is checked against the trailing
      // alternatives: a strict intermediate is one some step produced, whichever.
      case N => overlapping(halves.steps.flatten, halves.alternatives).map: (step, alternative) =>
        msg"A term this pattern can still rewrite" -> step.toLoc ::
        msg"can also be matched by a trailing alternative." -> alternative.toLoc :: Nil

  // A step can require ordinary matching before instantiation, or be one
  // of several steps in a flat loop. Follow named forwarding definitions
  // for the warning only. A checked guarantee always uses the actual plan.
  private def recursiveStep(steps: Ls[Ls[SP]]): Bool =
    enum Step:
      case Flat, Recursive
      case Forward(index: Int)
    // Summarize each definition once. Expanding both calls in a chain of
    // definitions like F(P) = G(G(P)) can otherwise take exponential time.
    val summaries = collection.mutable.HashMap.empty[PatternSymbol, Step]
    def summarize(d: PatternDef): Step = summaries.getOrElse(d.sym, {
      summaries(d.sym) = Step.Flat // A forwarding cycle alone proves no recursion through a child.
      val step =
        if d.pattern.subTerms.exists(_.resolvedSym.flatMap(_.asPat).contains(d.sym)) then Step.Recursive
        else loop(d.pattern, d.patternParams)
      summaries(d.sym) = step
      step
    })
    @tailrec def loop(p: SP, params: Ls[Param]): Step = p match
      case SP.Constructor(target, args) => target.resolvedSym match
        case S(sym: VarSymbol) =>
          val index = params.indexWhere(_.sym is sym)
          if index < 0 then Step.Flat else Step.Forward(index)
        case sym => sym.flatMap(_.asPat).flatMap(_.defn) match
          case S(d) => summarize(d) match
            case Step.Forward(index) => d.useArguments(args) match
              case PatternDef.UseArguments.Accepted(patterns, _) => loop(patterns(index), params)
              case _ => Step.Flat
            case step => step
          case N => Step.Flat
      case SP.Annotated(inner, _) => loop(inner, params)
      case _ => Step.Flat
    steps.exists(_.exists(loop(_, Nil) == Step.Recursive))
  
  private def flatPlan(contextual: Bool)(build: FixedPointCompiler => Machine): Plan =
    Plan(if contextual then Search.Restart(N) else Search.Flat, build)

  private def compileMachine(steps: Ls[Ls[SP]], rest: Ls[SP],
      requireProgress: Bool, origin: Origin, bindings: Ls[(Param, SP)]): Opt[Plan] =
    val (middles, catchAll) = classifyRest(rest) match
      case R(result) => result
      case L(reason) =>
        reject(recursiveStep(steps), origin, reason -> N :: Nil)
        return N
    def unsupported(p: SP) = PatternAnalysis.needsDirect(p, summon[codegen.Erasure].requiresDirectMatch, Nil, allowRootCall = true)
    if needsDirect(steps, middles) || bindings.exists((_, p) => unsupported(p)) then
      reject(recursiveStep(steps), origin, msg"A step or trailing alternative requires ordinary matching." -> N :: Nil)
      return N
    val (halves, context) = instantiateHalves((steps, middles, catchAll) :: Nil, bindings)
    val definition = halves.head
    val entry = definition.entry
    val post = definition.post
    given Context = context
    // Walk through synonym definitions until we find a self-recursive one:
    // that instantiation is the evaluation context.
    @tailrec def chase(pattern: Pat, visited: Set[Instantiation]): Opt[(Instantiation, Pat)] =
      pattern match
        case Synonym(inst) if !visited.contains(inst) =>
          val body = inst.body
          if mentions(body, inst) then S((inst, body)) else chase(body, visited + inst)
        case _ => N
    // A total post pattern — which the definition's trailing wildcard, when
    // present, guarantees — always accepts the machine's own normal form, so
    // no intermediate is ever consulted.
    val missing = if post.forall(_.isTotal(budget)) then N else unmatchedIntermediates(definition)
    missing match
      case S(rejection) =>
        reject(recursiveStep(steps), origin, rejection)
        N
      case N => chase(entry, Set.empty) match
        case N =>
          // The step pattern is not built from a recursive context. The fixed
          // point degenerates to a flat contraction loop: keep applying the
          // step pattern to its own output until it fails.
          log(dbg"No recursive context; compiling a flat contraction loop.")
          S(flatPlan(recursiveStep(steps))(_.assemble(Traversal(entry, Nil, 0, N), post, requireProgress)(using context)))
        case S((ctxInst, body)) =>
          log(dbg"Recursive context: ${ctxInst.showDbg}")
          val alternatives = body match
            case Or(alternatives) => alternatives
            case pattern => pattern :: Nil
          classify(ctxInst, alternatives) match
            case R(search) =>
              val kind = if search.frames.nonEmpty then Search.Refocus else Search.Flat
              S(Plan(kind, _.assemble(search, post, requireProgress)(using context)))
            // Even without a context stack the checks above suffice for a loop. It
            // matches the whole step against the root of each result, which searches the
            // value in the same order as ordinary matching does.
            case L(reasons) => request match
              case _: Request.Refocus =>
                cannotRefocus(origin, reasons)
                N
              case Request.Automatic | Request.Explicit =>
                S(Plan(Search.Restart(S(reasons)), _.assemble(Traversal(entry, Nil, 0, N), post, requireProgress)(using context)))

  /** Can rewriting one child enable an earlier descent into another child?
    * In `Pair(Step, _) | Pair(_, Step)` the left child stays exhausted while
    * the right one changes. In `Pair(Step, 1) | Pair(_, Step)` reaching 1 on
    * the right can give the left child priority before the right is done.
    */
  private def canSwitchChild(descents: Ls[Descent], hole: Synonym)(using Context): Bool =
    descents.tails.exists:
      case first :: rest => rest.exists: later =>
        first.shape == later.shape && first.sides.exists: (index, side) =>
          // A nested path can change its enclosing field even when the
          // field itself is never a valid input to the step.
          index == later.holeIndex && (later.inner.isDefined || side.mayOverlap(hole, budget))
      case _ => false

  /** Find two descents through different classes that one value may match, such as a class and
    * its subclass. The machine reads the fields of the first of its classes that the focus is an
    * instance of and tries the descents through that class alone. The ordinary matcher also tries
    * the descents through the other class, in source order.
    */
  private def sharedInstances(descents: Ls[Pat])(using Context): Opt[(ClassLikeHead, ClassLikeHead)] =
    descents.tails.collectFirst(Function.unlift:
      case (first @ ClassLike(head = head)) :: rest => rest.collectFirst:
        case later @ ClassLike(head = other) if other != head && first.mayOverlap(later, budget) => (head, other)
      case _ => N)

  /** The patterns for the fields of `p`, in order, when `p` is a pattern on the class of
    * `shape` that gives a pattern for each field.
    */
  private def cellFields(p: Pat, shape: Shape): Opt[Vector[Pat]] = p match
    case ClassLike(head, S(arguments), _) if shape.head.contains(head) && arguments.size == shape.arity =>
      S(arguments.valuesIterator.toVector)
    case _ => N

  /** How many of the values most recently searched without success the machine compares
    * with a value before it searches this value (see `Trailing`). The `descents` all go
    * into the same field of the same class.
    *
    * Take a trailing rule that reads k cells along this field and rewrites a value. The
    * search inside this value had failed, at one place for each descent it made. The
    * parts of the value that the rule can name are what follows each of its k cells. A
    * search of the result enters such a part directly or by a descent that started in a
    * new cell. The place where it enters lies at most k + n - 1 cells inside the old
    * value, where n is the largest number of cells that a descent crosses. The failed
    * search made at most as many descents to get there, since each crosses a cell or more.
    *
    * A rule that is not a pattern on the class counts as reading one cell. The count is
    * no condition of correctness: a larger number costs comparisons, and a smaller one
    * lets the machine search some values again. Only positions where the whole step
    * failed can give a hit. A two-cell descent followed by a rule that removes one
    * cell can miss every such position. The machine can also search again when the
    * result of a rule takes a deeper part of its input by a call, or when leading rules
    * rewrite the result and read further cells before the search goes into it.
    */
  private def recall(rules: Ls[Pat], descents: Ls[Descent])(using Context): Int =
    val first = descents.head
    // Several alternatives can name the same next specialization at each level.
    // Counting every path to it would take exponential work. Charge each body
    // on first expansion and reuse its estimate across all the trailing rules.
    lazy val depths = collection.mutable.HashMap.empty[Instantiation, Int]
    def measure(p: Pat): Int =
      budget.visit(p)
      cells(p)
    def cells(p: Pat): Int = p match
      case Rename(inner, _) => cells(inner)
      case Extract(pattern = inner) => cells(inner)
      case guarded: Guarded => cells(guarded.pattern)
      case Or(alternatives) => alternatives.foldLeft(0)((most, alternative) => most.max(cells(alternative)))
      case Synonym(inst) => depths.get(inst) match
        case S(depth) => depth
        case N =>
          // Stop a recursive path at its first back edge. Underestimating
          // the depth can only cause a missed cache hit.
          depths(inst) = 0
          val depth = measure(inst.body)
          depths(inst) = depth
          depth
      case _ => cellFields(p, first.shape).fold(0)(fields => 1 + cells(fields(first.holeIndex)))
    val read = rules.foldLeft(1)((most, rule) => most.max(measure(rule)))
    val crossed = descents.foldLeft(1)((most, descent) => most.max(descent.layers.size))
    read + crossed - 1

  /** Bound how many enclosing descents a prefix rewrite must revisit. The alternatives
    * follow one field of the same constructor. A rule reading k cells cannot see
    * a change behind k unchanged cells. Every descent consumes at least one,
    * so returning k - 1 descents suffices even when their lengths differ.
    * A rule can also test the value after its k cells with a pattern that matches
    * no cell, such as the end of a list. It then sees a change of that one value
    * more, and returning k descents suffices.
    * The caller excludes trailing rules, which run only on failure.
    *
    * `L` holds the notes that tell why the input tests establish no bound or no unique
    * path. They complete the reason for which the loop cannot continue at the rewrite.
    * There is none when the descents do not follow one field of one data class: no
    * change to the rules would then make a bounded return apply.
    */
  private def prefixBound(alternatives: Ls[Pat], descents: Ls[Descent], step: Instantiation)
      (using Context): Rejection \/ Int =
    def refused(cause: Message, loc: Opt[Loc]): Left[Rejection, Nothing] =
      L((msg"The loop cannot go back a fixed distance towards the root instead, because ${cause}" -> loc) :: Nil)
    val first = descents.head
    val field = first.holeIndex
    val shape = first.shape
    // The class of the cells and the name of its field that the descents follow.
    val (head, next) = (for
      head <- shape.head
      definition <- head.symbol.asCls.flatMap(_.defn)
      if definition.isData.nonEmpty
      parameter <- definition.paramsOpt.flatMap(_.params.lift(field))
      if !descents.exists(_.layers.exists(d => d.shape != shape || d.holeIndex != field))
    yield (head, parameter.sym.nme)) match
      case S(found) => found
      case N => return L(Nil)
    val cls = head.symbol.nme
    if alternatives.forall(mentions(_, step)) then
      return refused(msg"no rule comes before the last recursive alternative.", N)
    def fields(p: Pat): Opt[Vector[Pat]] = cellFields(p, shape)
    // A name for the input of a rule does not take part in its tests. A guard
    // that reads this name does, which `depths` rejects.
    @tailrec def unnamed(p: Pat): Pat = p match
      case Rename(inner, _) => unnamed(inner)
      case _ => p
    def compatible(path: Descent, cell: Vector[Pat]): Bool =
      path.sides.forall((i, side) => side.mayOverlap(cell(i), budget))
    val anyCell = ClassLike(head, N, rebuild = false)
    // For each suffix of a rule's input, count the longest sequence of
    // descents that leaves at least one tested cell. Compute each suffix
    // once, even when several paths could reach it. Testing the first
    // cell alone can overestimate the bound, which only costs more visits.
    def depths(p: Pat, guard: Opt[Guarded]): Rejection \/ Ls[Int] = p match
      // A guard may inspect any binding off the path, but a binding of
      // the suffix itself could expose an arbitrarily distant change.
      // The name of a value that is no cell exposes a change of that value only.
      case Rename(inner, name) => guard.filter(_.inputs.contains(name)) match
        case S(Guarded(guard = condition)) if inner.mayOverlap(anyCell, budget) =>
          val loc = condition.toLoc
          refused(msg"${if loc.isEmpty then "a" else "this"} guard reads `${name.nme
            }`, whose value a step at any depth can change.", loc)
        case _ => depths(inner, guard)
      case And(Nil) => R(Nil)
      case _ => fields(p) match
        case S(cell) => depths(cell(field), guard).map: rest =>
          val depth = descents.foldLeft(0): (n, path) =>
            rest.drop(path.layers.size - 1) match
              case below :: _ if compatible(path, cell) => n.max(1 + below)
              case _ => n
          depth :: rest
        // A pattern that matches no cell tests a single value more. While a cell
        // stands there, the pattern fails whatever a rewrite below builds. Only a
        // rewrite of that value itself can make the pattern match, so the value
        // counts as a tested cell with no tested suffix.
        case N if !p.mayOverlap(anyCell, budget) => R(0 :: Nil)
        case N => refused(msg"the number of `${cls}` objects that a rule reads is not known.", N)
    // A failed descent need not try another path, and a rule can move
    // before an earlier descent, only when an unchanged field distinguishes
    // them. Comparing the recursive holes themselves would not prove this.
    // `paths` holds the descents of the recursive alternatives that remain.
    @tailrec def check(alternatives: Ls[Pat], paths: Ls[Descent], earlier: Ls[Descent], bound: Int)
        : Rejection \/ Int = alternatives match
      case Nil => R(bound)
      case alt :: rest =>
        val path = if mentions(alt, step) then paths.headOption else N
        val test = alt match
          case Extract(pattern = p) => p
          case p => p
        val (input, guard) = test match
          case guarded: Guarded => (guarded.pattern, S(guarded))
          case p => (p, N)
        fields(unnamed(input)) match
          case S(cell) if earlier.exists(compatible(_, cell)) =>
            val both = if path.isEmpty then "a rule and a recursive alternative before it" else "two recursive alternatives"
            refused(msg"${both} may accept the same values for every field of their outermost `${cls}` other than `${next}`.", N)
          case S(_) => path match
            case S(path) => check(rest, paths.tail, path :: earlier, bound)
            case N => depths(input, guard) match
              case R(depth :: _) => check(rest, paths, earlier, bound.max(depth))
              case R(Nil) => check(rest, paths, earlier, bound)
              case L(notes) => L(notes)
          case N =>
            softAssert(path.isEmpty, "A descent through the class of its frame has the fields of this class")
            // This includes a rule given by the name of a pattern and a rule on
            // a disjunction: the tests above read the fields of one written cell.
            refused(msg"a rule before the last recursive alternative is not written as a single `${cls}` pattern.", N)
    check(alternatives, descents, Nil, 1)

  /** Choose where to restart after a rewrite, or explain why the matcher
    * must repeat the entire search from the root.
    */
  private def classify(ctxInst: Instantiation, alternatives: Ls[Pat])(using Context)
      : Rejection \/ Traversal =
    def no(reason: Message): Left[Rejection, Nothing] = L((reason -> N) :: Nil)
    val (redexAlternatives, descentAlternatives) =
      alternatives.partition(pattern => !mentions(pattern, ctxInst))
    // Instantiated patterns can combine nodes from several source files.
    // Anchor diagnostics at the definition or use requesting the machine.
    def layer(shape: Shape, fields: Ls[Pat]): Message \/ Descent =
      val entries = fields.zipWithIndex
      entries.filter((p, _) => mentions(p, ctxInst)) match
        case (child, index) :: Nil =>
          val sides = entries.collect:
            case (p, i) if i != index && p != Wildcard => i -> p
          if !sides.forall((_, side) => side.preservesOriginalScrutinee(budget)) then
            L(msg"Side patterns of a context alternative must be transform-free.")
          else child match
            case Synonym(inst) if inst == ctxInst => R(Descent(shape, index, sides, N))
            case _ => parse(child).map(d => Descent(shape, index, sides, S(d)))
        case _ => L(msg"Each descent must contain exactly one recursive occurrence of the step.")
    def parse(pattern: Pat): Message \/ Descent = pattern match
      case ClassLike(head, S(arguments), _) =>
        val arity = head.symbol.asCls.flatMap(_.defn).flatMap(_.paramsOpt).fold(0)(_.params.size)
        if arity != arguments.size then
          L(msg"Cannot rebuild `${head.symbol.nme}` because not all of its parameters are accessible.")
        else layer(Shape(S(head), arity), arguments.valuesIterator.toList)
      case Tuple(fields, N, _) => layer(Shape(N, fields.size), fields)
      case _ => L(msg"A descent must use class patterns or fixed-length tuples.")
    if redexAlternatives.isEmpty then
      // Without a redex alternative no rewriting step can ever fire: the
      // naive pattern never matches, and a machine — whose redex matcher
      // would degenerate to a catch-all — would search forever.
      no(msg"The recursive context has no redex alternative, so no rewriting step can apply.")
    else
      val (errors, flat) = descentAlternatives.partitionMap(parse)
      def combine(rules: Ls[Pat]): Pat = rules match
        case single :: Nil => single
        case multiple => Or(multiple)
      def bounded(reason: Message): Rejection \/ Traversal =
        if flat.isEmpty then no(reason)
        else
          // A rule following every descent never competes with a successful
          // child step. Leave it on the way up, outside the return bound.
          val end = alternatives.lastIndexWhere(mentions(_, ctxInst)) + 1
          val (prefix, after) = alternatives.splitAt(end)
          val before = redexAlternatives.dropRight(after.size)
          prefixBound(prefix, flat, ctxInst) match
            case R(n) => R(Traversal(combine(before), Frame(0, flat.head.shape, flat) :: Nil,
              n, Option.when(after.nonEmpty)(Trailing(combine(after), recall(after, flat)))))
            case L(notes) => L((reason -> N) :: notes)
      if errors.nonEmpty then no(errors.head)
      else if alternatives.iterator.take(redexAlternatives.size).exists(mentions(_, ctxInst)) then
        bounded(msg"Cannot prove that refocusing preserves the priority of a rule after a recursive alternative.")
      // Compare the two choices together so all descents share the same pair cache.
      else if descentAlternatives.nonEmpty && Or(redexAlternatives).mayOverlap(Or(descentAlternatives), budget) then
        bounded(msg"A parent and its child may both admit a rewrite.")
      // Each exhausted bit belongs to an outer field. It can stand for
      // several alternatives only if they all visit exactly the same path.
      else if flat.exists(a => flat.exists(b => a.shape == b.shape && a.holeIndex == b.holeIndex &&
          a.inner != b.inner)) then
        bounded(msg"Two descents through the same field follow different paths.")
      else if flat.exists(_.shape.head.isEmpty) && flat.exists(_.shape.head.exists(h => !h.excludesTuples)) then
        no(msg"A value may match both a class descent and a tuple descent.")
      else if canSwitchChild(flat, Synonym(ctxInst)) then
        no(msg"Rewriting one child may give another child priority.")
      else sharedInstances(descentAlternatives) match
        case S((head, other)) => no(
          msg"A value may match the recursive alternatives through both `${head.symbol.nme}` and `${other.symbol.nme}`.")
        case N =>
          // Group the alternatives by their head constructor, preserving both
          // the first-occurrence order of constructors and the relative order
          // of alternatives sharing a constructor. The latter is what the
          // machine's phase scan replays.
          val groups = flat.groupBy(_.shape)
          val order = flat.map(_.shape).distinct
          val classes = order.iterator.zipWithIndex.map: (shape, index) =>
            Frame(index, shape, groups(shape))
          .toList
          R(Traversal(combine(redexAlternatives), classes, 0, N))

  private def setStmt(symbol: LocalVarSymbol, value: Term): Statement =
    Term.Assgn(symbol.safeRef, value)

  /** A leaf of a loop split: execute the state updates; the `while` form
    * then re-enters the loop from the top. */
  private def perform(stmts: Statement*): Split =
    Split.Else(Term.Blk(stmts.toList, Term.OmittedResult()))

  private def intPattern(value: Int): FlatPattern = FlatPattern.Lit(IntLit(BigInt(value)))

  private def callMatcher(matcher: Compiler.Matcher, argument: Term, label: Str): Term =
    internalCall(matcher.ref, tup(fld(argument)), label)

  /** Run `make` with a thunk producing the `rest` split. When the thunk is
    * invoked more than once, `rest` is bound as a join point and every
    * invocation yields only a `UseSplit` reference, so the generated split
    * tree stays linear in the number of alternatives. */
  private def join(rest: Split, uses: Int)(make: (() => Split) => Split): Split =
    if uses > 1 then
      val symbol = new SplitSymbol(rest, "alt")
      Split.LetSplit(symbol, make(() => Split.UseSplit(symbol)))
    else make(() => rest)

  /** Compile a single contraction. Consume the winning result immediately,
    * forcing it once if the matcher suspended speculative work.
    */
  private class Step(pattern: Pat)(using Context):
    private val (mode, (matcher, definitions)) = splitCompiler.buildMatcher(pattern, ResultMode.Eager, budget)
    def implementations: Ls[TermDefinition] = definitions
    def apply(input: Term, success: TempSymbol => Split, failure: Split): Split =
      tempLet("stepResult", callMatcher(matcher, input, "step result")): result =>
        if mode is ResultMode.Eager then onEagerMatch(result, success(result), failure)
        else
          val output = TempSymbol(N, initErasedType = N, "contractum")
          onMatch(result, output, N, tempLet("rewritten", force(output.safeRef))(success), failure)

  /** Compile an indirect recursion cycle. Each link contributes its steps and
    * its trailing alternatives, turned into a post pattern as in
    * `compileMachine`. */
  private def compileAlternatingMachine(links: Ls[Link], origin: Origin): Opt[Plan] =
    lazy val contextual = links.exists(link => recursiveStep(link._2))
    if links.exists((name, steps, rest, _) =>
      (!explicit && name.defn.exists(_.naiveMatching)) || needsDirect(steps, rest)) then
      reject(contextual, origin, msg"A pattern in this cycle requires ordinary matching." -> N :: Nil)
      return N
    val (halves, context) =
      instantiateHalves(links.map((_, steps, middles, catchAll) => (steps, middles, catchAll)), Nil)
    val compiled = halves.map(link => (link.entry, link.post))
    given Context = context
    // The naive translation of a cycle tries link `i`'s alternatives against
    // every intermediate reached after `i` steps, latest first; the machine
    // only ever reaches the last one and consults the link whose step failed.
    // The two agree either because the machine cannot fail — every link's
    // alternatives are total — or, as in `compileMachine`, because no link's
    // alternatives can match a term that link's own step can still rewrite.
    // A mixture of the two is not enough: a partial link can fail on the final
    // term while a total link would have accepted an earlier intermediate,
    // which is why a total link is reported here rather than skipped.
    def isTotal(post: Opt[Pat]): Bool = post.forall(_.isTotal(budget))
    // A total link is at fault as a whole rather than through one of its
    // patterns — its alternatives are just the wildcard — so the declaration
    // it comes from is what the diagnostic points at.
    def declarationOf(symbol: PatternSymbol): Opt[Loc] = symbol.defn.flatMap(_.pattern.toLoc)
    def plan = flatPlan(contextual)(_.assembleAlternating(compiled)(using context))
    if halves.forall(link => isTotal(link.post)) then S(plan)
    else
      val zipped = halves.zip(links)
      val offending = zipped.iterator.collectFirst:
        Function.unlift: (link, source) =>
          val (symbol, _, _, _) = source
          if isTotal(link.post) then
            // Not every link is total, or we would not be here.
            zipped.collectFirst:
              case (other, (otherSymbol, _, _, _)) if !isTotal(other.post) =>
                msg"One of its recursive parts accepts any term" -> declarationOf(symbol) ::
                msg"while another can fail." -> declarationOf(otherSymbol) :: Nil
          else unmatchedIntermediates(link)
      offending match
        case S(rejection) =>
          reject(contextual, origin, rejection)
          N
        case N => S(plan)
  
  /** Assemble the flat alternation loop for an indirect recursion cycle: in
    * phase `i`, step `i` is applied to the current term; on success the
    * machine moves to the next phase in the cycle, and on failure it records
    * the failing phase and exits. The failing link's alternatives then process
    * the current term — which is the original scrutinee when the very first
    * step fails, so zero steps are allowed, exactly as for the direct shape.
    * When those alternatives don't match either, the run fails and so does the
    * match: `compileAlternatingMachine` only assembles a machine for cycles
    * whose earlier intermediates could not have matched anyway. */
  private def assembleAlternating(links: Ls[(Pat, Opt[Pat])])(using Context): Machine =
    // Like in `assemble`, every matcher gets its own compiler instance
    // because the matcher memoization is instance-bound.
    val matchers = links.map: (step, post) =>
      val stepMatcher = new Step(step)
      val postMatcherOpt = post.map: postPattern =>
        val postCompiler = new Compiler(splitCompiler, budget)
        postCompiler.buildMatcher(postPattern, ResultMode.Full)
      (stepMatcher, postMatcherOpt)

    val inputSymbol = VarSymbol(Ident("input"), erasedType = N, mut = false)
    val phaseSymbol = TempSymbol(N, initErasedType = N, "phase")
    val focusSymbol = TempSymbol(N, initErasedType = N, "focus")
    // The phase whose step failed, selecting the link whose alternatives
    // process the final term. Since the loop only ever exits through a step
    // failure, it is always set before `result` runs.
    val failPhaseSymbol = TempSymbol(N, initErasedType = N, "failPhase")
    val size = links.size

    val loop = matchers.iterator.zipWithIndex.foldRight(Split.End: Split):
      case (((stepMatcher, _), index), rest) =>
        Branch(phaseSymbol.safeRef, intPattern(index),
          stepMatcher(focusSymbol.safeRef,
            output => perform(
              setStmt(focusSymbol, output.safeRef),
              setStmt(phaseSymbol, int((index + 1) % size))),
            // Record the failing phase and exit. No phase matches `size`.
            perform(
              setStmt(failPhaseSymbol, int(index)),
              setStmt(phaseSymbol, int(size))))
        ) ~: rest

    val result = Term.SynthIf(
      matchers.iterator.zipWithIndex.foldRight(Split.Else(Term.Lit(BoolLit(false))): Split):
        case (((_, postMatcherOpt), index), rest) =>
          val success = postMatcherOpt match
            case S((postMatcher, _)) =>
              callMatcher(postMatcher, focusSymbol.safeRef, "post-processed result")
            case N => thunk(focusSymbol.safeRef)
          Branch(failPhaseSymbol.safeRef, intPattern(index), Split.Else(success)) ~: rest)

    val matcherDefinitions =
      matchers.iterator.flatMap((step, postMatcherOpt) =>
        step.implementations.iterator ++ postMatcherOpt.iterator.flatMap(_._2)
      )
    val prelude =
      (matcherDefinitions ++ Iterator(
        LetDecl(phaseSymbol, Nil)(N), DefineVar(phaseSymbol, int(0))(N),
        LetDecl(focusSymbol, Nil)(N), DefineVar(focusSymbol, inputSymbol.safeRef)(N),
        LetDecl(failPhaseSymbol, Nil)(N), DefineVar(failPhaseSymbol, int(-1))(N))).toList

    Machine(paramList(param(inputSymbol)), prelude, loop, result)

  /** Assemble the machine: matcher functions for the redex and the side
    * conditions (reusing the non-backtracking `ups.Compiler`), the state
    * variables, and the `find`/`up` transition split executed in a loop. */
  private def assemble(search: Traversal, post: Opt[Pat], requireProgress: Bool)(using Context): Machine =
    val Traversal(redexPattern, classes, bound, after) = search
    val matchRedex = new Step(redexPattern)
    val fallback = after.map(trailing => new Step(trailing.rules))
    lazy val remaining = TempSymbol(N, initErasedType = N, "remaining")
    // Side conditions only need Booleans, even when a guard needs local bindings.
    val sideCompiler = new Compiler(splitCompiler, budget)
    // Intermediate layers of a nested descent only rebuild their node on
    // return. Running the step there would try rules at the wrong depth.
    val wrappers = classes.iterator.flatMap(_.alts.iterator.flatMap(_.layers.drop(1)))
      .toList.distinct.iterator.zipWithIndex.map: (layer, i) =>
        layer -> Frame(classes.size + i, layer.shape, layer :: Nil)
    .toMap
    val frames = classes ::: wrappers.valuesIterator.toList.sortBy(_.index)
    val compiledSides =
      frames.iterator.flatMap(_.alts.iterator.flatMap(_.sides.iterator.map(_._2)))
        .distinct.map: side =>
          side -> sideCompiler.buildMatcher(side, ResultMode.MatchOnly)
        .toArray
    val sideMatchers = compiledSides.iterator
      .map:
        case (side, (matcher, _)) => side -> matcher
      .toMap
    // The post matcher processes the final normal form using the same
    // result convention, including failure for a partial post pattern.
    val postMatcherOpt = post.map: postPattern =>
      val postCompiler = new Compiler(splitCompiler, budget)
      val (postMatcher, postImpls) = postCompiler.buildMatcher(postPattern, ResultMode.Full)
      (postMatcher, postImpls)

    log(dbg"Frames: ${frames.mkString(", ")}")

    // ---- Machine state ----
    val inputSymbol = VarSymbol(Ident("input"), erasedType = N, mut = false)
    val modeSymbol = TempSymbol(N, initErasedType = N, "mode")
    val focusSymbol = TempSymbol(N, initErasedType = N, "focus")
    val stackSymbol = TempSymbol(N, initErasedType = N, "stack")
    val resultSymbol = TempSymbol(N, initErasedType = N, "finalResult")
    // Whether at least one contraction has fired. Only the one-or-more shape
    // (`P as (S | _)`) tracks it: it requires the first step to succeed, so a
    // run with zero contractions is a match failure.
    val progressedSymbol = TempSymbol(N, initErasedType = S(ErasedType.Bool), "progressed")
    // The values on which the whole step failed, most recent first, as a linked
    // list of records with the value in `v` and the earlier entries in `t`.
    // Only a machine with trailing rules keeps it (see `Trailing`). Each entry
    // after the first is the value that the search of the previous one went into.
    lazy val searchedSymbol = TempSymbol(N, initErasedType = N, "searched")
    // An exhausted search that missed the previous path can start visiting
    // the same suffixes in alternation. Keep subsequent failures by identity
    // across paths. Weak keys let the old prefixes die after each rewrite.
    val canIndex = fallback.isDefined && config.target != CompilationTarget.Wasm
    lazy val failedSuffixes = TempSymbol(N, initErasedType = N, "failedSuffixes")
    def indexed(op: Str): Term =
      internalCall(sel(failedSuffixes.safeRef, op), tup(fld(focusSymbol.safeRef)), op)
    def isNull(x: Term.SimpleRef, yes: Split, no: Split): Split =
      Branch(x, FlatPattern.Lit(UnitLit(true)), yes) ~: no

    def bool(value: Bool): Term = Term.Lit(BoolLit(value))
    def markProgress: Ls[Statement] =
      if requireProgress then setStmt(progressedSymbol, bool(true)) :: Nil else Nil
    def decompose(cls: Frame, node: Term.SimpleRef, failure: Split)(use: Ls[TempSymbol] => Split): Split =
      val fields = List.tabulate(cls.paramCount)(i => TempSymbol(N, initErasedType = N, s"scrut$i"))
      cls.shape.head match
        case S(head) =>
          val pattern = FlatPattern.ClassLike(Compiler.preservedReference(head.constructor),
            head.symbol, S(fields.map(_ -> N)), false)(Tree.Dummy)
          Branch(node, pattern, use(fields)) ~: failure
        case N => makeTupleBranch(node, fields, use(fields), failure, N)
    def rebuild(cls: Frame, child: Int => Term): Term =
      val fields = tup(List.tabulate(cls.paramCount)(child))
      cls.shape.head match
        case S(head) => `new`(Compiler.preservedReference(head.constructor), fields :: Nil, s"rebuilt ${head.symbol.nme}")
        case N => fields

    // ---- Context frames ----
    // A frame is a record reifying a one-hole context layer: the constructor
    // (as an integer tag), the current children, one inertness flag per child
    // position (true when that subtree is known to be strategy-normal), the
    // node the frame decomposes (so plugging an unchanged child back can
    // reuse it instead of allocating), the hole position we descended into,
    // and the rest of the stack.
    def childField(index: Int) = s"c$index"
    def inertField(index: Int) = s"i$index"
    def mkFrame(cls: Frame, hole: Int, child: Int => Term, inert: Int => Term, node: Term, tail: Term): Term =
      budget.spend(2L * cls.paramCount + 1)
      Term.Rcd(true,
        RcdField(str("tag"), int(cls.index)) ::
        List.tabulate(cls.paramCount)(index => RcdField(str(childField(index)), child(index))) :::
        List.tabulate(cls.paramCount)(index => RcdField(str(inertField(index)), inert(index))) :::
        RcdField(str("n"), node) ::
        RcdField(str("h"), int(hole)) ::
        RcdField(str("t"), tail) :: Nil)

    /** Chain the side-condition tests of one alternative. `failure` is
      * invoked at every failure point; callers bind it as a join point (see
      * `join`) when that would otherwise duplicate the remaining chain. */
    def sideChecks(sides: Ls[(Int, Pat)], child: Int => Term, success: Split, failure: () => Split): Split =
      sides match
        case Nil => success
        case (index, side) :: rest =>
          budget.visit(side)
          val okSymbol = TempSymbol(N, initErasedType = N, "sideOk")
          Split.Let(okSymbol, callMatcher(sideMatchers(side), child(index), "side condition"),
            Branch(okSymbol.safeRef, sideChecks(rest, child, success, failure)) ~: failure())

    // ---- `find` mode: search the focus downwards for a redex ----
    // A failed search tries trailing rules at the current node before
    // returning to its parent. A rewrite bypasses those rules entirely.
    // `goUp` runs when no recursive alternative applies to the focus. The
    // search went into no child of the focus, so the list of the values
    // searched without success starts again from the focus. Keeping the
    // previous list after it would let the list grow with each search that
    // ends at a new place.
    def goUp(): Split =
      def retry = setStmt(modeSymbol, int(ModeFallback))
      def clear = setStmt(searchedSymbol, `null`)
      if fallback.isEmpty then perform(setStmt(modeSymbol, int(ModeUp)))
      else if !canIndex then perform(clear, retry)
      else
        // A single failure can be the terminal value alone. Switch only
        // when discarding a path that included an actual descent. The list
        // stays empty after the switch, so this allocates at most once.
        isNull(searchedSymbol.safeRef, perform(retry),
          tempLet("earlier", sel(searchedSymbol.safeRef, "t")): tail =>
            val empty = `new`(ref(ctx.builtins.WeakSet), tup() :: Nil, "failed suffixes")
            isNull(tail.safeRef, perform(clear, retry), perform(setStmt(failedSuffixes, empty), clear, retry)))
    def descend(alt: Descent, child: Int => Term.SimpleRef, frame: Term, failure: () => Split)
        (enter: (Term, Term.SimpleRef) => Split): Split =
      val node = child(alt.holeIndex)
      val next = alt.inner match
        case N => enter(frame, node)
        case S(inner) =>
          val wrapper = wrappers(inner)
          decompose(wrapper, node, failure()): fields =>
            def field(i: Int) = fields(i).safeRef
            val stack = mkFrame(wrapper, inner.holeIndex, field, _ => bool(false), node, frame)
            descend(inner, field, stack, failure)(enter)
      sideChecks(alt.sides, child, next, failure)
    def findDescend(cls: Frame, children: Ls[TempSymbol], exhausted: Split): Split =
      cls.alts.foldRight(exhausted): (alt, rest) =>
        def child(i: Int) = children(i).safeRef
        val frame = mkFrame(cls, alt.holeIndex, child, _ => bool(false), focusSymbol.safeRef, stackSymbol.safeRef)
        join(rest, alt.failures): failure =>
          descend(alt, child, frame, failure): (stack, target) =>
            perform(setStmt(stackSymbol, stack), setStmt(focusSymbol, target))
    // A competing rule can gain priority before this child is exhausted.
    // Rebuild the affected prefix before trying any rule.
    def contracted(value: TempSymbol): Split =
      val rewind = if bound == 0 then Nil else
        setStmt(remaining, int(bound)) :: setStmt(modeSymbol, int(ModeUp)) :: Nil
      perform((setStmt(focusSymbol, value.safeRef) :: rewind ::: markProgress)*)
    // The whole step failed on each value of the list, and it fails again on
    // the same value wherever a rewrite puts it. Finding the focus in the list
    // has the outcome of a search that fails and of trailing rules that fail:
    // the machine goes up with the focus unchanged. The entries after the one
    // found are the values searched without success inside the focus, so they
    // stay. The entries before it are not inside the focus and are dropped.
    def recalled(count: Int, search: Split): Split =
      budget.spend(count)
      join(search, count + (if canIndex then 2 else 1)): missing =>
        def compare(entry: Term.SimpleRef, left: Int): Split =
          val sameSymbol = TempSymbol(N, initErasedType = S(ErasedType.Bool), "same")
          val found = perform(setStmt(searchedSymbol, entry), setStmt(modeSymbol, int(ModeUp)))
          val further = if left == 1 then missing() else
            val nextSymbol = TempSymbol(N, initErasedType = N, "earlier")
            Split.Let(nextSymbol, sel(entry, "t"), compare(nextSymbol.safeRef, left - 1))
          Branch(entry, FlatPattern.Lit(UnitLit(true)), missing()) ~:
            Split.Let(sameSymbol, sameMatchValue(focusSymbol.safeRef, sel(entry, "v")),
              Branch(sameSymbol.safeRef, found) ~: further)
        val recent = compare(searchedSymbol.safeRef, count)
        if !canIndex then recent else
          val hit = plainTest(indexed("has"))(perform(setStmt(modeSymbol, int(ModeUp))))
          isNull(failedSuffixes.safeRef, recent, hit ~~: missing())
    val findSplit =
      // Both a failed class test and a failed descent end the path.
      // Share the decision to switch caches across these exits.
      def choose(exhausted: () => Split): Split =
        classes.foldRight(exhausted()): (cls, rest) =>
          decompose(cls, focusSymbol.safeRef, rest)(findDescend(cls, _, exhausted()))
      val classChain = if canIndex then join(goUp(), 2)(choose) else choose(goUp)
      val search = matchRedex(focusSymbol.safeRef, contracted, classChain)
      after.fold(search)(trailing => recalled(trailing.recall, search))

    // ---- `up` mode: plug the focus into the topmost frame ----
    // Bounded return needs only the trailing rules on exhaustion.
    // Other machines re-test whether the rebuilt node is a redex (the
    // hole alternative would fire first on a naive restart) and which
    // descent alternatives become enabled.
    // Positions marked inert are skipped — their subtrees were exhausted by
    // earlier descents and cannot have changed since.
    def upHole(cls: Frame, hole: Int, children: Ls[TempSymbol], inerts: Ls[TempSymbol], nodeSym: TempSymbol, tailSym: TempSymbol): Split =
      def child(index: Int): Term.SimpleRef =
        if index == hole then focusSymbol.safeRef else children(index).safeRef
      def inert(index: Int): Term =
        if index == hole then bool(true) else inerts(index).safeRef
      val rebuiltSymbol = TempSymbol(N, initErasedType = N, "rebuilt")
      def pop(next: Statement*): Split = perform((
        setStmt(stackSymbol, tailSym.safeRef) ::
        setStmt(focusSymbol, rebuiltSymbol.safeRef) :: next.toList)*)
      // Intermediate layers only rebuild. Count whole descents so a
      // return never stops at a node where the step was not applied.
      def rewind: Split =
        val resume = pop(setStmt(remaining, int(0)), setStmt(modeSymbol, int(ModeFind)))
        val more = if bound == 1 then resume else
          val decrement = app(State.builtinOpsMap("-").safeRef,
            tup(fld(remaining.safeRef), fld(int(1))), "remaining descents")
          Branch(remaining.safeRef, intPattern(1), resume) ~: pop(setStmt(remaining, decrement))
        val exhausted = if fallback.isEmpty then pop() else pop(setStmt(modeSymbol, int(ModeFallback)))
        Branch(remaining.safeRef, intPattern(0), exhausted) ~: more
      lazy val altChain = cls.alts.foldRight(pop()): (alt, rest) =>
        // The position we just returned from is inert by construction.
        if alt.holeIndex == hole then rest
        else
          val frame = mkFrame(cls, alt.holeIndex, child, inert, rebuiltSymbol.safeRef, tailSym.safeRef)
          join(rest, alt.failures + 1): failure =>
            val move = descend(alt, child, frame, failure): (stack, target) =>
              perform(setStmt(stackSymbol, stack), setStmt(focusSymbol, target), setStmt(modeSymbol, int(ModeFind)))
            Branch(inerts(alt.holeIndex).safeRef, FlatPattern.Lit(BoolLit(false)), move) ~: failure()
      // Plugging preserves identity: when no contraction happened below the
      // frame, the focus is still the very child we descended into, and the
      // frame's node can be reused instead of allocating a rebuilt copy.
      val unchangedSymbol = TempSymbol(N, initErasedType = S(ErasedType.Bool), "unchanged")
      Split.Let(unchangedSymbol, sameMatchValue(focusSymbol.safeRef, children(hole).safeRef),
        Split.Let(rebuiltSymbol,
          Term.SynthIf(
            Branch(unchangedSymbol.safeRef, Split.Else(nodeSym.safeRef)) ~:
            Split.Else(rebuild(cls, child))),
          if cls.index >= classes.size then pop()
          else if bound > 0 then rewind
          else matchRedex(rebuiltSymbol.safeRef,
            contractum => perform((
              setStmt(stackSymbol, tailSym.safeRef) ::
              setStmt(focusSymbol, contractum.safeRef) ::
              setStmt(modeSymbol, int(ModeFind)) :: markProgress)*),
            altChain)))
    def upClass(cls: Frame): Split =
      budget.spend(2L * cls.paramCount + 1)
      val children = List.tabulate(cls.paramCount)(index => TempSymbol(N, initErasedType = N, s"frameChild$index"))
      val inerts = List.tabulate(cls.paramCount)(index => TempSymbol(N, initErasedType = N, s"frameInert$index"))
      val nodeSym = TempSymbol(N, initErasedType = N, "frameNode")
      val tailSym = TempSymbol(N, initErasedType = N, "frameTail")
      val core = cls.alts.map(_.holeIndex).distinct match
        case only :: Nil => upHole(cls, only, children, inerts, nodeSym, tailSym)
        case multiple =>
          val holeSymbol = TempSymbol(N, initErasedType = N, "frameHole")
          Split.Let(holeSymbol, sel(stackSymbol.safeRef, "h"),
            multiple.init.foldRight(upHole(cls, multiple.last, children, inerts, nodeSym, tailSym)): (hole, rest) =>
              Branch(holeSymbol.safeRef, intPattern(hole),
                upHole(cls, hole, children, inerts, nodeSym, tailSym)) ~: rest)
      val withTail = Split.Let(tailSym, sel(stackSymbol.safeRef, "t"), core)
      val withNode = Split.Let(nodeSym, sel(stackSymbol.safeRef, "n"), withTail)
      val withInerts = inerts.iterator.zipWithIndex.foldRight(withNode):
        case ((symbol, index), rest) =>
          Split.Let(symbol, sel(stackSymbol.safeRef, inertField(index)), rest)
      children.iterator.zipWithIndex.foldRight(withInerts):
        case ((symbol, index), rest) =>
          Split.Let(symbol, sel(stackSymbol.safeRef, childField(index)), rest)
    val upSplit =
      // Reaching the root during a bounded return resumes the search there.
      // Otherwise the focus is exhausted and the whole scrutinee is normal.
      val done = perform(
        setStmt(resultSymbol, focusSymbol.safeRef),
        setStmt(modeSymbol, int(ModeDone)))
      val frameDispatch = frames match
        case Nil => Split.End // No frames are ever pushed.
        case only :: Nil => upClass(only)
        case multiple =>
          val tagSymbol = TempSymbol(N, initErasedType = N, "frameTag")
          Split.Let(tagSymbol, sel(stackSymbol.safeRef, "tag"),
            multiple.init.foldRight(upClass(multiple.last)): (cls, rest) =>
              Branch(tagSymbol.safeRef, intPattern(cls.index), upClass(cls)) ~: rest)
      val atRoot = if bound == 0 then done else
        Branch(remaining.safeRef, intPattern(0), done) ~:
          perform(setStmt(remaining, int(0)), setStmt(modeSymbol, int(ModeFind)))
      Branch(stackSymbol.safeRef, FlatPattern.Lit(UnitLit(true)), atRoot) ~: frameDispatch

    // When the mode is `ModeDone`, no branch matches and the loop exits.
    val onFailure = fallback match
      case N => Split.End
      case S(step) =>
        // The search inside the focus failed and so do the trailing rules:
        // the whole step fails on the focus. The entry is a mutable record,
        // as the frames are, because an immutable one is frozen when it is made.
        val entry = Term.Rcd(true,
          RcdField(str("v"), focusSymbol.safeRef) :: RcdField(str("t"), searchedSymbol.safeRef) :: Nil)
        def up = setStmt(modeSymbol, int(ModeUp))
        val recent = perform(setStmt(searchedSymbol, entry), up)
        val failure = if !canIndex then recent else
          // A trailing rule can fail on a primitive too. Only list cells
          // can start another descent, and they are valid weak keys.
          val head = classes.headOption.flatMap(_.shape.head)
            .getOrElse(lastWords("Bounded return requires a data class"))
          val cell = FlatPattern.ClassLike(Compiler.preservedReference(head.constructor),
            head.symbol, N, false)(Tree.Dummy)
          isNull(failedSuffixes.safeRef, recent,
            Branch(focusSymbol.safeRef, cell, perform(indexed("add"), up)) ~: perform(up))
        val next = step(focusSymbol.safeRef, contracted, failure)
        Branch(modeSymbol.safeRef, intPattern(ModeFallback), next) ~: Split.End
    val loop =
      Branch(modeSymbol.safeRef, intPattern(ModeFind), findSplit) ~:
      Branch(modeSymbol.safeRef, intPattern(ModeUp), upSplit) ~:
      onFailure

    val matcherDefinitions =
      matchRedex.implementations.iterator ++ fallback.iterator.flatMap(_.implementations) ++
        compiledSides.iterator.flatMap(_._2._2) ++ postMatcherOpt.iterator.flatMap(_._2)
    val prelude =
      (matcherDefinitions ++ Iterator(
        LetDecl(modeSymbol, Nil)(N), DefineVar(modeSymbol, int(ModeFind))(N),
        LetDecl(focusSymbol, Nil)(N), DefineVar(focusSymbol, inputSymbol.safeRef)(N),
        LetDecl(stackSymbol, Nil)(N), DefineVar(stackSymbol, `null`)(N),
        LetDecl(resultSymbol, Nil)(N), DefineVar(resultSymbol, `null`)(N))
      ++ (if bound > 0 then Iterator(LetDecl(remaining, Nil)(N), DefineVar(remaining, int(0))(N)) else Iterator.empty)
      ++ (if fallback.isDefined then
        Iterator(LetDecl(searchedSymbol, Nil)(N), DefineVar(searchedSymbol, `null`)(N))
      else Iterator.empty)
      ++ (if canIndex then
        Iterator(LetDecl(failedSuffixes, Nil)(N), DefineVar(failedSuffixes, `null`)(N))
      else Iterator.empty)
      ++ (if requireProgress then
        Iterator(LetDecl(progressedSymbol, Nil)(N), DefineVar(progressedSymbol, bool(false))(N))
      else Iterator.empty)).toList

    // Succeed with the normal form, post-processed by the trailing
    // alternatives when present. In the one-or-more shape the first step is
    // required, so a run with zero contractions fails instead; in the
    // zero-or-more shape, zero contractions are fine and the trailing
    // alternatives process the original scrutinee.
    val success = postMatcherOpt match
      case S((postMatcher, _)) =>
        callMatcher(postMatcher, resultSymbol.safeRef, "post-processed result")
      case N => thunk(resultSymbol.safeRef)
    val result = Term.SynthIf(
      if requireProgress then
        Branch(progressedSymbol.safeRef, Split.Else(success)) ~:
        Split.Else(Term.Lit(BoolLit(false)))
      else Split.Else(success))

    Machine(paramList(param(inputSymbol)), prelude, loop, result)
