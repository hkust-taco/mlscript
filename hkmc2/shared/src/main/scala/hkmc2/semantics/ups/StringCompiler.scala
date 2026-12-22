package hkmc2
package semantics
package ups

import hkmc2.utils.*, shorthands.*

import syntax.Tree, Tree.StrLit
import Elaborator.{Ctx, State, ctx}, utils.TL
import Message.MessageContext, ucs.{error, safeRef, TermSynthesizer}
import Pattern.*

import collection.immutable.BitSet
import collection.mutable.{Buffer, Map as MutMap, LinkedHashMap, Set as MutSet}

/** Compiles the string fragment of patterns — sequential compositions (`~`),
  * character classes, string literals, alternations, bindings, transforms, and
  * (mutually) tail-recursive pattern references — into a finite automaton that
  * the JS backend can specialize or the runtime engine `Runtime.StrPat` can execute.
  *
  * ## Semantics implemented
  *
  * Recognition is relational: a concatenation matches if *some* split of the
  * scrutinee matches, regardless of how greedy sub-patterns are. Among all
  * successful parses, the committed one (which determines bindings, transform
  * applications, and outputs) is the parse that a recursive-descent matcher
  * with unlimited backtracking would find first, trying alternatives from left
  * to right ("leftmost-greedy by alternation order"). Each transform runs
  * at most once, when the committed parse needs its value.
  *
  * ## Execution scheme
  *
  * We follow the two-pass scheme of Frisch and Cardelli ("Greedy Regular
  * Expression Matching", ICALP 2004):
  *
  *  1. A *backward* pass runs the determinized reverse automaton from the end
  *     of the input, recording for each position the set of NFA states that
  *     can still reach acceptance by consuming the remaining suffix.
  *  2. A *forward* pass walks the prioritized NFA deterministically: at every
  *     choice point it takes the first branch that the backward pass proved
  *     viable. This committed walk records slices, bindings and suspended
  *     transform calls. Accessing an output forces its dependencies.
  *
  * Recognition alone (`ResultMode.MatchOnly`-style call sites) only needs the
  * backward automaton, run in a rolling fashion with no allocation.
  *
  * ## Recursion
  *
  * After instantiation, pattern definitions form a grammar whose nonterminals
  * are `Pattern.Instantiation`s. A strongly connected component of that
  * grammar can be compiled to a finite automaton iff every reference to a
  * member of the same SCC sits in *tail position* of its defining body (the
  * grammar is right-linear modulo non-recursive content, cf. Mohri and
  * Nederhof's "strongly regular" grammars). Such references become plain
  * ε-transitions (tail calls compile to gotos). Self-embedding references are
  * rejected with a compile-time error and nothing is compiled.
  *
  * Value operations that syntactically follow a tail call (e.g. the binding
  * and transform in `((L as h) ~ (Tail as t)) => [h, ...t]`) cannot run on the
  * transition itself — the automaton never "returns". They are recorded as
  * deferred frames (`Op.Defer`) carrying the values they capture, and executed
  * innermost-first when the recursive component is finally exited
  * (`Op.Enter`/`Op.Exit` bracket the component).
  */
object StringCompiler:

  /** Measurement hook for table-size experiments. When a sink is installed
    * (the JVM test runner does so when the `HKMC2_STRPAT_STATS` environment
    * variable names an output file), each selected program in its packed form
    * (including programs later specialized to JS) is reported as a `file,blockLine,kind,length` line.
    * A no-op otherwise. Shared code must not touch the file system directly:
    * this file also compiles under Scala.js, hence the pluggable sink.
    */
  object TableStats:
    private var sink: Opt[Str => Unit] = N
    def install(f: Str => Unit): Unit = sink = S(f)
    def record(loc: Opt[Loc], kind: Str, table: Str): Unit = sink.foreach: f =>
      val position = loc match
        case S(loc) => s"${loc.origin.fileName},${loc.origin.startLineNum}"
        case N => "?,0"
      f(s"$position,$kind,${table.length}")

  /** An inclusive range of UTF-16 code units. Matching is code-unit-based,
    * mirroring the previous runtime helpers (`Str.get`/`startsWith`). */
  type CharRange = (Int, Int)

  val MaxUnit: Int = 0xFFFF

  val AnyChar: Ls[CharRange] = (0, MaxUnit) :: Nil

  /** Value operations attached to ε-transitions. Executed only on the
    * committed forward walk. The value stack discipline is: evaluating a
    * pattern with `needValue` pushes exactly one value (its output).
    */
  enum Op:
    /** Push the current input position onto the mark stack. */
    case Mark
    /** Pop a mark; push the input slice from it to the current position. */
    case Slice
    /** Pop two values; push their string concatenation. */
    case Add
    /** Pop one value. */
    case Drop
    /** Store the top of the value stack (without popping) into a binding slot. */
    case Bind(slot: Int)
    /** Suspend an action on the current slot values and push its result thunk. */
    case Call(actionId: Int, argSlots: Ls[Int])
    /** Pop arguments in source order; push the result of a generated value plan. */
    case Apply(actionId: Int, argCount: Int)
    /** Push a sentinel delimiting a recursive component's deferred frames. */
    case Enter
    /** Pop and execute deferred frames down to the sentinel, innermost first. */
    case Exit
    /** Record the ops to run at `Exit` time, capturing the listed slots now. */
    case Defer(ops: Ls[Op], captured: Ls[Int])
    /** Record the current position as the start of the remaining string. */
    case Rem

  /** Whether the automaton must consume the entire scrutinee or only a
    * prefix of it (for `unapplyStringPrefix`). */
  enum Mode:
    case Whole, Prefix

  enum Edge:
    case Chr(ranges: Ls[CharRange], target: Int)
    case Eps(target: Int, ops: Ls[Op])

  /** Reverse DFA over UTF-16 intervals. Transitions are in state-major order. */
  final case class Scan(bounds: Vector[Int], transitions: IndexedSeq[Int], seed: Int)

  /** An immutable automaton for code generation. The packed equivalent allows
    * the backend to decline specialization without repeating construction.
    */
  sealed trait Program:
    def scan: Scan
    def table: Str

  final case class Matcher(scan: Scan, starts: Str, table: Str) extends Program
  final case class Parser(
      scan: Scan, viable: Vector[Set[Int]], states: Vector[Vector[Edge]],
      start: Int, accept: Int, slots: Int, mode: Mode, limit: Opt[Int], table: Str,
  ) extends Program

  /** The result of compiling one string region.
    *
    * @param parser full automaton for producing values and bindings
    * @param matcher minimized reverse scan for recognition alone
    * @param actions transform closures and generated value plans, in `actionId` order
    * @param visibleSlots the root-visible bindings and their slot indices, in
    *        the order the caller should destructure them
    * @param hasTransforms true when the program contains user transformations
    * @param pure true when the region carries no value operations at all, so
    *        recognition suffices and a whole-match output is the scrutinee
    */
  final case class Compiled(
      parser: Parser,
      matcher: Matcher,
      actions: Ls[Term],
      visibleSlots: Ls[(VarSymbol, Int)],
      pure: Bool,
      hasTransforms: Bool,
  ):
    /** Recognition alone suffices for a predicate or an identity output without captures. */
    def recognitionSuffices(valueNeeded: Bool): Bool = pure || !valueNeeded

class StringCompiler(budget: PatternCompilationBudget)(using context: Context)(using codegen.Erasure)(using tl: TL)(using Ctx, State, Raise, Config) extends TermSynthesizer:
  import StringCompiler.*, tl.*

  // ------------------------------------------------------------------------
  // Grammar analysis
  // ------------------------------------------------------------------------

  /** Bodies of all instantiations reachable from the region root. */
  private val bodies = LinkedHashMap.empty[Instantiation, Pat]

  /** Walk all sub-patterns in string position. Arguments of dead (non-string)
    * nodes are not traversed: they can never match within a string region. */
  private def stringPositions(pattern: Pat)(f: Pat => Unit): Unit =
    f(pattern)
    pattern match
      case Concat(ps) => ps.foreach(stringPositions(_)(f))
      case Or(ps) => ps.foreach(stringPositions(_)(f))
      case And(ps) => ps.foreach(stringPositions(_)(f))
      case Not(p) => stringPositions(p)(f)
      case Rename(p, _) => stringPositions(p)(f)
      case Extract(p, _, _) => stringPositions(p)(f)
      case _: (Literal | Range | Guarded | Test | Parameter | CharClass | ClassLike | MatchedClassLike | Record | Tuple | Synonym) => ()

  private def collectBodies(pattern: Pat): Unit =
    stringPositions(pattern):
      case Synonym(inst) =>
        if !bodies.contains(inst) then
          bodies += inst -> context.get(inst)
          collectBodies(bodies(inst))
      case _ => ()

  private def references(pattern: Pat): Ls[Instantiation] =
    val buffer = Buffer.empty[Instantiation]
    stringPositions(pattern):
      case Synonym(inst) => buffer += inst
      case _ => ()
    buffer.toList

  /** Strongly connected components of the nonterminal reference graph,
    * computed with Tarjan's algorithm. `sccOf` maps each instantiation to its
    * component id; `recursiveSccs` contains components that are actually
    * recursive (more than one member, or a self-loop). */
  private val sccOf = MutMap.empty[Instantiation, Int]
  private val recursiveSccs = MutSet.empty[Int]
  private val impureSccs = MutSet.empty[Int]

  private def computeSccs(): Unit =
    val indices = MutMap.empty[Instantiation, Int]
    val lowLinks = MutMap.empty[Instantiation, Int]
    val onStack = MutSet.empty[Instantiation]
    val stack = Buffer.empty[Instantiation]
    var nextIndex = 0
    var nextScc = 0
    def strongConnect(v: Instantiation): Unit =
      indices(v) = nextIndex
      lowLinks(v) = nextIndex
      nextIndex += 1
      val first = stack.size
      stack += v
      onStack += v
      references(bodies(v)).foreach: w =>
        if !indices.contains(w) then
          strongConnect(w)
          lowLinks(v) = lowLinks(v) min lowLinks(w)
        else if onStack contains w then
          lowLinks(v) = lowLinks(v) min indices(w)
      if lowLinks(v) == indices(v) then
        val sccId = nextScc
        nextScc += 1
        // Tarjan finishes callees before callers. At a component root,
        // the stack suffix starting at v contains exactly its members.
        // Assign their IDs before inspecting any body. Internal references
        // then contribute no new impurity, and all external answers are final.
        val members = first until stack.size
        members.foreach(i => sccOf(stack(i)) = sccId)
        if members.exists(i => !isPureDeep(bodies(stack(i)))) then impureSccs += sccId
        // A single-member component is recursive only if it references itself.
        if members.size > 1 || references(bodies(v)).contains(v) then recursiveSccs += sccId
        while stack.size > first do onStack -= stack.remove(stack.size - 1)
    bodies.keysIterator.foreach: inst =>
      if !indices.contains(inst) then strongConnect(inst)

  /** Check that every reference to a member of the same (recursive) SCC is in
    * tail position of the body it occurs in: nothing may be consumed after it.
    * References may still sit under alternations and under binding/transform
    * wrappers (whose pending operations are deferred at run time).
    *
    * On failure, the offending reference is pinned in an error message and
    * compilation of the whole region is abandoned.
    */
  private def checkTailPositions(): Unit =
    def check(owner: Instantiation, pattern: Pat, tail: Bool): Unit = pattern match
      case Synonym(inst) =>
        if sccOf.get(inst) == sccOf.get(owner) && !tail then
          failed = true
          error(
            msg"This recursive use of pattern `${inst.symbol.nme}` is not in tail position." -> inst.toLoc,
            msg"Only self references at the end of a string sequence can be compiled to a finite string matcher." -> N,
            msg"The recursion involves this pattern." -> owner.toLoc)
      case Concat(ps) => ps match
        case Nil => ()
        case _ =>
          ps.init.foreach(check(owner, _, false))
          check(owner, ps.last, tail)
      case Or(ps) => ps.foreach(check(owner, _, tail))
      case Rename(p, _) => check(owner, p, tail)
      case Extract(p, _, _) => check(owner, p, tail)
      case And(ps) => ps.foreach(check(owner, _, false))
      case Not(p) => check(owner, p, false)
      case _: (Literal | Range | Guarded | Test | Parameter | CharClass | ClassLike | MatchedClassLike | Record | Tuple) => ()
    bodies.foreach: (inst, body) =>
      if sccOf.get(inst).exists(recursiveSccs.contains) then
        check(inst, body, true)

  /** Purity excludes bindings and transforms, transitively through references.
    * Pure patterns can still construct values, notably conjunction tuples;
    * only `canReuseSlice` justifies eliding that value computation. */
  private def isPureDeep(pattern: Pat): Bool =
    // Following back edges speculatively can cache an incorrect answer
    // before a later alternative reveals a transform. Reopening each path
    // instead takes exponential time when alternatives share a recursive
    // successor. Consult the component answer without unfolding references.
    budget.spend(1)
    pattern match
      case _: (Rename[?] | Extract[?]) => false
      case Concat(ps) => ps.forall(isPureDeep)
      case Or(ps) => ps.forall(isPureDeep)
      case And(ps) => ps.forall(isPureDeep)
      case Not(p) => isPureDeep(p)
      case Synonym(inst) => !impureSccs.contains(sccOf(inst))
      case _: (Literal | Range | Guarded | Test | Parameter | CharClass | MatchedClassLike | ClassLike | Record | Tuple) => true

  private def canReuseSlice(pattern: Pat): Bool =
    isPureDeep(pattern) && pattern.preservesOriginalScrutinee(budget)

  // ------------------------------------------------------------------------
  // NFA construction
  // ------------------------------------------------------------------------

  private val states = Buffer.empty[Buffer[Edge]]

  private def newState(): Int =
    budget.newState(states.size)
    states += Buffer.empty
    states.size - 1

  private def addChr(from: Int, ranges: Ls[CharRange], target: Int): Unit =
    budget.spend(1L + ranges.size)
    states(from) += Edge.Chr(ranges, target)

  private def addEps(from: Int, target: Int, ops: Ls[Op]): Unit =
    budget.spend(1L + ops.size)
    if ops.nonEmpty then anyOps = true
    states(from) += Edge.Eps(target, ops)

  /** The binding slots allocated to each variable, in allocation order.
    * Every slot belongs to exactly one variable. */
  private val slots = LinkedHashMap.empty[VarSymbol, Buffer[Int]]

  private var slotCount = 0

  /** The slot into which the `Rename` nodes of one reader bind `symbol`: the
    * first slot of that variable outside `busy`, allocated on demand.
    * A reader is an `Extract` node or the region root.
    *
    * All copies of a definition body bind the variable symbols of that
    * definition, so two readers of one symbol can be active at the same time.
    * With `pattern Wrap(pattern X) = ((Letter as h) ~ X ~ "!") => h`, the
    * pattern `Wrap(Wrap(""))` binds the inner `h` after the outer `h` and
    * before the outer transform call. `busy` holds the slots whose values the
    * enclosing readers have yet to read (see `Bindings.liveBefore`). Binding
    * into one of them would pass the inner value to the outer transform.
    * Readers that are never active together share a slot.
    */
  private def bindingSlot(symbol: VarSymbol, busy: BitSet): Int =
    val candidates = slots.getOrElseUpdate(symbol, Buffer.empty)
    candidates.find(!busy.contains(_)).getOrElse:
      val slot = slotCount
      slotCount += 1
      candidates += slot
      slot

  /** Transform closures and generated value plans, in `actionId` order. */
  private val actions = Buffer.empty[Term]

  /** User transform terms compare by identity. Generated value plans also
    * occupy `actions`, so transform indices must be recorded explicitly. */
  private val actionIds = MutMap.empty[Term, Int]

  private def addAction(action: Term): Int =
    val id = actions.size
    actions += action
    id

  private var failed = false
  private var anyOps = false

  private def fail(messages: (Message, Opt[Loc])*): Unit =
    failed = true
    error(messages*)

  /** The runtime parser cannot suspend at an action call. Reject handler
    * syntax and explicitly effectful calls in the transform and in statically
    * selected helper bodies. An unannotated function is not evidence of an
    * effect: unknown/indirect calls remain protected by the runtime guard.
    * Terms compare by identity, so recursive helper calls close this worklist
    * without storing analysis state on their shared symbols.
    */
  private def checkTransformEffects(transform: Term): Unit =
    val pending = Buffer(transform)
    val visited = MutSet.empty[Term]
    var rejected = false
    def reject(message: Message, loc: Opt[Loc], notes: (Message, Opt[Loc])*): Unit =
      rejected = true
      val contextNote =
        if loc == transform.toLoc then Nil
        else (msg"While compiling this string pattern transform." -> transform.toLoc) :: Nil
      fail((message -> loc) +: (notes ++ contextNote)*)
    @annotation.tailrec
    def applicationHead(term: Term, argumentLists: Int): (Term, Int) = term.expanded match
      case Term.App(callee, _) => applicationHead(callee, argumentLists + 1)
      case Term.TyApp(callee, _) => applicationHead(callee, argumentLists)
      case Term.Capture(base, _) => applicationHead(base, argumentLists)
      case callee => (callee, argumentLists)
    while pending.nonEmpty && !rejected do
      val term = pending.remove(pending.size - 1)
      if visited.add(term) then
        budget.spend(1)
        term match
          case _: Term.Handle =>
            reject(msg"Effect handlers are not supported inside compiled string pattern transforms.", term.toLoc)
          case Term.Annotated(annotation: Annot.RaiseEffects, _) =>
            reject(msg"Explicitly effectful expressions are not supported inside compiled string pattern transforms.", annotation.toLoc)
          case call: Term.App =>
            val (callee, argumentLists) = applicationHead(call, 0)
            val target = callee.resolvedSym.flatMap(_.asTrm)
            val effectIntrinsic = target.exists: symbol =>
              (symbol is ctx.builtins.handlers.await) ||
              ctx.builtins.runtime.suspend.asTrm.contains(symbol) ||
              ctx.builtins.runtime.handle_suspension.asTrm.contains(symbol)
            if effectIntrinsic then
              reject(msg"Effect operations are not supported inside compiled string pattern transforms.", call.toLoc)
            else target.flatMap(_.defn).filter: definition =>
              // A partial application creates a function value; it does not
              // execute the curried definition's body inside the parser.
              (definition.k is syntax.Fun) && argumentLists >= definition.params.size
            .foreach: definition =>
              definition.annotations.collectFirst:
                case annotation: Annot.RaiseEffects => annotation
              match
                case S(_) =>
                  reject(msg"Effectful function calls are not supported inside compiled string pattern transforms.", call.toLoc,
                    msg"Function `${definition.tsym.nme}` can raise effects." -> definition.headerLoc)
                case N => definition.body.foreach(pending += _)
          case _ =>
            // Source getters execute their body on reference, without an App.
            // Val initializers and ordinary function values do not.
            term.resolvedSym.flatMap(_.asTrm).flatMap(_.defn).filter: definition =>
              (definition.k is syntax.Fun) && definition.params.isEmpty
            .flatMap(_.body).foreach(pending += _)
        if !rejected then pending ++= term.subTerms.reverseIterator

  /** The slots whose incoming values `ops` read: those passed to a `Call`
    * that no earlier `Bind` of `ops` has written.
    *
    * A deferred frame must capture these values when it is created, since
    * later iterations overwrite the global slots before the frame runs. For
    * operations that run in place, these are the slots that the fragment
    * preceding them must leave intact (see `Bindings.liveBefore`).
    */
  private def slotsReadBy(ops: Ls[Op]): Ls[Int] =
    val written = MutSet.empty[Int]
    val read = Buffer.empty[Int]
    ops.foreach:
      case Op.Bind(slot) => written += slot
      case Op.Call(_, argSlots) =>
        argSlots.foreach: slot =>
          if !written.contains(slot) && !read.contains(slot) then read += slot
      case Op.Defer(_, _) => lastWords("nested deferred operations")
      case _ => ()
    read.toList

  /** The binding slots in effect for the fragment that `build` constructs.
    *
    * @param slots the slot of each variable of the nearest enclosing reader,
    *   which is an `Extract` node, or the region root for the root-visible
    *   variables. A `Rename` binds its variable into that slot. A reference
    *   exports no variables, so a referenced body starts without slots.
    *   A `Rename` of any other variable has no reader.
    * @param live the slots whose values are read after the fragment and its
    *   pending exit operations have run: the root-visible slots, and the
    *   slots read by the transform call of an enclosing `Extract` whose
    *   sequence consumes more input after the fragment. A reader nested in
    *   the fragment must bind into other slots.
    */
  private final case class Bindings(slots: Map[VarSymbol, Int], live: BitSet):
    /** The slots whose values are read once the fragment has completed,
      * either by its pending `exitOps` or later. */
    def liveBefore(exitOps: Ls[Op]): BitSet = live ++ slotsReadBy(exitOps)

  /** When building the body of a recursive SCC copy, references to members of
    * the same SCC resolve to the copy's entry states. */
  private final case class SccContext(sccId: Int, entries: Map[Instantiation, Int], pure: Bool)

  /** Build the NFA fragment for `pattern`.
    *
    * Completion protocol: every path through the fragment either reaches
    * `cont` via ε-edges that carry the pattern's value operations (pushing
    * exactly one value if `needValue`) followed by `exitOps`, or jumps to a
    * same-SCC entry with those pending operations packaged in a deferred
    * frame.
    */
  private def build(pattern: Pat, cont: Int, needValue: Bool, exitOps: Ls[Op], scc: Opt[SccContext], bindings: Bindings): Int =
    budget.spend(1)
    // Only identity-producing, binding/transform-free subtrees can replace
    // their value computation with a slice of the consumed input.
    if (needValue || exitOps.nonEmpty) && canReuseSlice(pattern) then
      val sliceOps = if needValue then Op.Slice :: exitOps else exitOps
      val exit = newState()
      addEps(exit, cont, sliceOps)
      val inner = build(pattern, exit, false, Nil, scc, bindings)
      if needValue then
        val entry = newState()
        addEps(entry, inner, Op.Mark :: Nil)
        entry
      else inner
    else pattern match
      case Literal(StrLit(value)) =>
        // The value ops (if any) were handled by the pure-subtree shortcut.
        softAssert(!needValue && exitOps.isEmpty, "literal with pending value operations")
        value.foldRight(cont): (unit, next) =>
          val entry = newState()
          addChr(entry, (unit.toInt, unit.toInt) :: Nil, next)
          entry
      case Range(_, StrLit(lo), StrLit(hi), inclusive) =>
        // General matchers retain BMP ranges for head dispatch and disjointness checks.
        val end = hi.head.toInt - (if inclusive then 0 else 1)
        if end < lo.head.toInt then newState()
        else build(CharClass(lo.head.toInt, end), cont, needValue, exitOps, scc, bindings)
      case CharClass(lo, hi) =>
        softAssert(!needValue && exitOps.isEmpty, "character class with pending value operations")
        val entry = newState()
        addChr(entry, (lo, hi) :: Nil, cont)
        entry
      case And(Nil) =>
        // The wildcard in string position matches any string, preferring to
        // consume as much as possible (the consuming edge comes first).
        softAssert(!needValue && exitOps.isEmpty, "wildcard with pending value operations")
        val entry = newState()
        addChr(entry, AnyChar, entry)
        addEps(entry, cont, Nil)
        entry
      case ClassLike(head, arguments, _) if head.symbol is ctx.builtins.Str =>
        // `Str` with arguments is reported and degraded to `Never` by
        // `Instantiator`, so only the bare form arrives here: it literally
        // means all strings, like a wildcard. (The naive translation used to
        // consume exactly one character here, which made `Str ~ "!"`
        // unmatchable against "ab!".)
        softAssert(arguments.isEmpty,
          "`Str` with arguments must have been rejected during instantiation")
        softAssert(!needValue && exitOps.isEmpty, "Str with pending value operations")
        val entry = newState()
        addChr(entry, AnyChar, entry)
        addEps(entry, cont, Nil)
        entry
      case Or(Nil) => newState() // `Never` matches nothing: a dead state.
      case Or(patterns) =>
        val entry = newState()
        patterns.foreach: p =>
          addEps(entry, build(p, cont, needValue, exitOps, scc, bindings), Nil)
        entry
      case Concat(patterns) => patterns match
        case Nil =>
          // An empty sequence matches the empty string. The pure-subtree
          // shortcut has already handled any pending value operations.
          val entry = newState()
          addEps(entry, cont, Nil)
          entry
        case _ =>
          // The pending exit operations run once the last element has
          // completed. The slots they read hold values that every earlier
          // element must leave intact while the later elements consume input.
          val earlier = Bindings(bindings.slots, bindings.liveBefore(exitOps))
          if needValue then
            // Each element contributes its value; concatenate left to right.
            // Elements after the first are followed by an `Add`, and the last
            // one additionally carries the pending exit operations.
            def go(patterns: Ls[Pat], first: Bool): Int = patterns match
              case last :: Nil =>
                val ops = if first then exitOps else Op.Add :: exitOps
                build(last, cont, true, ops, scc, bindings)
              case p :: rest =>
                val next = go(rest, false)
                build(p, next, true, if first then Nil else Op.Add :: Nil, scc, earlier)
              case Nil => lastWords("unreachable: empty concatenation")
            go(patterns, true)
          else
            def go(patterns: Ls[Pat]): Int = patterns match
              case last :: Nil => build(last, cont, false, exitOps, scc, bindings)
              case p :: rest => build(p, go(rest), false, Nil, scc, earlier)
              case Nil => lastWords("unreachable: empty concatenation")
            go(patterns)
      case And(patterns) =>
        // The driver selects the common span and runs the only permitted
        // binding/transform-bearing conjunct. Pure constraints run in lockstep
        // as DFAs and gate completion. Their values are constructed separately
        // over the committed span, retaining each branch's own alternatives
        // and tuple grouping; recognition purity does not imply slice output.
        val (impure, pureConjuncts) = patterns.partition(p => !isPureDeep(p))
        if impure.sizeIs >= 2 then
          fail(msg"Conjunctions where more than one branch carries bindings or transformations are not supported within string patterns." -> pattern.diagnosticLoc)
          newState()
        else
          val driver = impure.headOption.getOrElse(patterns.head)
          val driverIndex = if impure.isEmpty then 0 else patterns.indexWhere(_ eq driver)
          val constraints = if impure.isEmpty then patterns.tail else pureConjuncts
          // Completion edges into `driverAccept` carry the conjunction's
          // pending operations; the product retargets them to states that
          // exit to the continuation exactly when every constraint accepts.
          val driverAccept = newState()
          val completion =
            if needValue then Op.Slice :: Op.Apply(conjunctionAction(patterns, driverIndex), 2) :: exitOps
            else exitOps
          val driverEntry = build(driver, driverAccept, needValue, completion, scc, bindings)
          val dfas = constraints.map: constraint =>
            val accept = newState()
            val entry = build(constraint, accept, needValue = false, Nil, scc, bindings)
            determinizeFragment(entry, accept)
          val productIds = LinkedHashMap.empty[(Int, Ls[Int]), Int]
          val worklist = Buffer.empty[(Int, Ls[Int])]
          def productState(key: (Int, Ls[Int])): Int =
            productIds.getOrElseUpdate(key, {
              worklist += key
              newState()
            })
          val entry = productState((driverEntry, dfas.map(_ => 0)))
          while worklist.nonEmpty do
            val key = worklist.remove(worklist.size - 1)
            val (driverState, constraintStates) = key
            val source = productIds(key)
            if driverState == driverAccept then
              if constraintStates.iterator.zip(dfas).forall(dfas => dfas._2.accepting(dfas._1)) then
                addEps(source, cont, Nil)
            else states(driverState).foreach:
              case Edge.Eps(target, ops) =>
                addEps(source, productState((target, constraintStates)), ops)
              case Edge.Chr(ranges, target) =>
                // Split the ranges wherever some constraint changes class,
                // so that each product edge advances every DFA
                // deterministically. The pieces of one driver edge are
                // disjoint, so their relative order does not affect the
                // committed parse.
                val byTarget = LinkedHashMap.empty[Int, Buffer[CharRange]]
                ranges.foreach: (lo, hi) =>
                  var unit = lo
                  while unit <= hi do
                    var segmentEnd = hi
                    val advanced = constraintStates.iterator.zip(dfas).map: (state, dfa) =>
                      val classId = dfa.classAt(unit)
                      segmentEnd = segmentEnd min dfa.classRanges(classId)._2
                      dfa.step(state, classId)
                    .toList
                    val segments = byTarget.getOrElseUpdate(productState((target, advanced)), Buffer.empty)
                    segments.lastOption match
                      case S((plo, phi)) if phi + 1 == unit =>
                        segments(segments.size - 1) = (plo, segmentEnd)
                      case _ => segments += ((unit, segmentEnd))
                    unit = segmentEnd + 1
                byTarget.foreach: (productTarget, segments) =>
                  addChr(source, segments.toList, productTarget)
          if needValue then
            val markedEntry = newState()
            addEps(markedEntry, entry, Op.Mark :: Nil)
            markedEntry
          else entry
      case Not(p) =>
        if !isPureDeep(p) then
          // Bindings and transforms inside a negation could never be
          // observed (a negation succeeds precisely when its pattern does
          // not match), so requiring purity loses no expressiveness.
          fail(msg"Negations of patterns with bindings or transformations are not supported within string patterns." -> pattern.diagnosticLoc)
          newState()
        else
          // `Not` of a pure pattern is itself pure, so the pure-subtree
          // shortcut above has already handled any demanded value.
          softAssert(!needValue && exitOps.isEmpty, "negation with pending value operations")
          // Build the negated pattern as a self-contained fragment (same-SCC
          // references inside it are rejected by the tail-position check, so
          // it never jumps out), forward-determinize it, and embed the
          // complement: a state may exit to the continuation exactly when
          // its subset does not accept the fragment — the consumed slice is
          // then not in the negated language. Consuming edges come first:
          // like the wildcard, the complement consumes greedily.
          val subAccept = newState()
          val subEntry = build(p, subAccept, needValue = false, Nil, scc, bindings)
          val dfa = determinizeFragment(subEntry, subAccept)
          val embedded = Array.fill(dfa.stateCount)(newState())
          for state <- 0 until dfa.stateCount do
            dfa.outEdges(state).foreach: (ranges, target) =>
              addChr(embedded(state), ranges, embedded(target))
            if !dfa.accepting(state) then addEps(embedded(state), cont, Nil)
          embedded(0)
      case Rename(p, symbol) =>
        // An alias written in a pattern argument has no reader unless a
        // transform of that argument reads it: the variable is confined to
        // the argument, whose instantiation sits in the body of the
        // parametric definition. Its value goes to a slot that no pending
        // reader uses.
        val slot = bindings.slots.getOrElse(symbol, bindingSlot(symbol, bindings.liveBefore(exitOps)))
        val ops = Op.Bind(slot) :: (if needValue then exitOps else Op.Drop :: exitOps)
        build(p, cont, true, ops, scc, bindings)
      case Extract(p, correspondence, term) =>
        // References can inline a definition several times. Intern the
        // action within this region and clone its parameters together with
        // its body so independently generated regions have distinct binders.
        val actionId = actionIds.getOrElseUpdate(term, {
          checkTransformEffects(term)
          val params = correspondence.map((_, parameter) => Param.simple(parameter))
          addAction(Term.erasedLambda(PlainParamList(params)(N), term, N).mkClone)
        })
        // This transform reads its variables after `p` has completed. Until
        // then, `p` runs between the bindings of the enclosing readers and
        // the operations that read them, so it binds into other slots.
        val busy = bindings.liveBefore(exitOps)
        val slots = correspondence.iterator.map((symbol, _) => symbol -> bindingSlot(symbol, busy)).toMap
        val argSlots = correspondence.map((symbol, _) => slots(symbol))
        val ops = Op.Call(actionId, argSlots) :: (if needValue then exitOps else Op.Drop :: exitOps)
        build(p, cont, false, ops, scc, Bindings(slots, bindings.live))
      case Synonym(inst) => scc match
        case S(sccContext) if sccOf.get(inst).contains(sccContext.sccId) =>
          // A tail call within the current SCC copy compiles to a goto. Any
          // pending operations run when the component is exited.
          val entry = sccContext.entries.getOrElse(inst, lastWords("missing SCC entry"))
          val valueAdjust =
            // Impure SCC copies canonically produce a value; drop it if this
            // reference does not want one.
            if !sccContext.pure && !needValue then Op.Drop :: Nil else Nil
          softAssert(!(sccContext.pure && (needValue || exitOps.nonEmpty)),
            "value operations inside a pure recursive component")
          val pending = valueAdjust ::: exitOps
          val gotoState = newState()
          if pending.isEmpty then addEps(gotoState, entry, Nil)
          else addEps(gotoState, entry, Op.Defer(pending, slotsReadBy(pending)) :: Nil)
          gotoState
        case _ => buildReference(inst, cont, needValue, exitOps, bindings.live)
      case _: (Guarded | Test | Parameter) =>
        fail(msg"This test is not supported within string patterns." -> pattern.diagnosticLoc)
        newState()
      case _: (Range | Literal | ClassLike | MatchedClassLike | Record | Tuple) =>
        // Non-string patterns can never match within a string region. This
        // mirrors the naive translation, which silently rejected them.
        newState()

  /** Build a reference to an instantiation from outside its SCC. `live` holds
    * the slots that the referenced body must leave intact beyond the pending
    * `exitOps` (see `Bindings.live`). */
  private def buildReference(inst: Instantiation, cont: Int, needValue: Bool, exitOps: Ls[Op], live: BitSet): Int =
    val sccId = sccOf.getOrElse(inst, lastWords("missing SCC id"))
    if !recursiveSccs.contains(sccId) then
      // Non-recursive definitions are inlined at the reference.
      build(bodies(inst), cont, needValue, exitOps, N, Bindings(Map.empty, live))
    else if isPureDeep(Synonym(inst)) && !needValue && exitOps.isEmpty then
      // Pure recursive components carry no operations; their bodies are
      // recognition-only and tail calls are plain gotos.
      softAssert(!needValue && exitOps.isEmpty,
        "the pure-subtree shortcut should have handled value operations")
      buildSccCopy(inst, sccId, cont, pure = true, live)
    else
      // Value-producing recursive components: bracket the copy with Enter/Exit so that
      // frames deferred at internal tail calls unwind exactly here. The
      // pending operations of this reference itself must be deferred too, as
      // the outermost frame of the activation: they may read slots bound
      // before the recursion (e.g. `head` in
      // `(S as head) ~ "," ~ (CommaSep(S) as tail) => head :: tail`
      // when this occurrence sits outside the recursive component), and the
      // recursion overwrites those slots — so their values are captured now
      // and the operations run after all inner frames have unwound.
      // The capture covers every slot that the pending operations read, so
      // the component can bind into those slots. It cannot bind into `live`
      // ones: their readers run outside the deferred frame, on the global
      // slot values that the component leaves behind.
      val exitState = newState()
      addEps(exitState, cont, Op.Exit :: Nil)
      val copyEntry = buildSccCopy(inst, sccId, exitState, pure = false, live)
      val entry = newState()
      val pending = (if needValue then Nil else Op.Drop :: Nil) ::: exitOps
      val entryOps = Op.Enter ::
        (if pending.isEmpty then Nil else Op.Defer(pending, slotsReadBy(pending)) :: Nil)
      addEps(entry, copyEntry, entryOps)
      entry

  /** Materialize one copy of a recursive SCC, returning the entry state of
    * `inst`. All members share the continuation: since internal references
    * are tail calls, completing any member's body completes the component.
    * `live` holds the slots that the copy must leave intact (see `Bindings.live`).
    * Successive iterations of the copy bind into the same slots: every
    * internal reference defers the operations pending around it together
    * with the slot values that they read. */
  private def buildSccCopy(inst: Instantiation, sccId: Int, cont: Int, pure: Bool, live: BitSet): Int =
    val members = bodies.keysIterator.filter(sccOf.get(_).contains(sccId)).toList
    val entries = members.map(_ -> newState()).toMap
    val sccContext = SccContext(sccId, entries, pure)
    members.foreach: member =>
      val bodyEntry = build(bodies(member), cont, needValue = !pure, Nil, S(sccContext), Bindings(Map.empty, live))
      addEps(entries(member), bodyEntry, Nil)
    entries(inst)

  /** Construct the conjunction tuple from the driver's value and the common
    * input slice. Identity constraints reuse that slice; other pure constraints
    * use their own whole-match value plans, so alternatives can choose outputs
    * of different shapes. They have no user transforms to repeat. The tail
    * check forbids same-component recursion through conjunctions, hence these
    * nested compilations descend into proper subpatterns or lower components.
    */
  private def conjunctionAction(patterns: Ls[Pat], driverIndex: Int): Int =
    val driver = VarSymbol(Tree.Ident("driverValue"), erasedType = N, mut = false)
    val input = VarSymbol(Tree.Ident("conjunctionInput"), erasedType = S(codegen.ErasedType.Str), mut = false)
    val values = patterns.zipWithIndex.map: (pattern, index) =>
      if index == driverIndex then driver.safeRef
      else if canReuseSlice(pattern) then input.safeRef
      else
        softAssert(isPureDeep(pattern), "conjunction value constraint must be pure")
        // Nested value plans belong to this compilation and share its work
        // budget; otherwise a tree of conjunctions could reset the limit.
        new StringCompiler(budget).compileWithinBudget(pattern, Mode.Whole) match
          case N =>
            failed = true
            Term.Error()
          case S(compiled) =>
            softAssert(!compiled.hasTransforms && compiled.visibleSlots.isEmpty,
              "pure conjunction constraint unexpectedly has transforms or bindings")
            val parsed = parseString(compiled, input.safeRef, pattern.diagnosticLoc)
            // Recognition has already proved this exact span satisfies the
            // constraint, so its whole parse must succeed.
            val result = TempSymbol(N, initErasedType = N, "conjunctParse")
            Term.SynthIf(Split.Let(result, parsed,
              Branch(result.safeRef, ucs.FlatPattern.Tuple(1, true),
                Split.Else(force(callTupleGet(result.safeRef, 0, "conjunct output")))) ~:
                Split.Else(Term.Throw(str("Conjunction value parse failed after recognition (this is a compiler bug).")))))
    addAction(Term.erasedLambda(paramList(param(driver), param(input)), tup(values), N))

  // ------------------------------------------------------------------------
  // Fragment determinization (for complement and product)
  // ------------------------------------------------------------------------

  /** A forward-determinized copy of a pure sub-automaton, complete over the
    * whole alphabet (the empty subset acts as the sink state). State 0 is
    * the start state. `classRanges` partitions the alphabet into contiguous
    * ranges behaving identically within the fragment.
    */
  private final case class FragmentDfa(
      classRanges: Vector[CharRange],
      transitions: Buffer[Int],
      accepting: Buffer[Bool],
  ):
    def stateCount: Int = accepting.size
    def classCount: Int = classRanges.size
    /** The class containing the given code unit. */
    def classAt(unit: Int): Int =
      budget.spend(classRanges.size)
      var classId = 0
      while classId + 1 < classRanges.size && unit > classRanges(classId)._2 do
        classId += 1
      classId
    /** The state reached from `state` by consuming a unit of class `classId`. */
    def step(state: Int, classId: Int): Int =
      transitions(state * classCount + classId)
    /** The outgoing character edges of a state, one per distinct target,
      * with the ranges of consecutive same-target classes merged. */
    def outEdges(state: Int): Ls[(Ls[CharRange], Int)] =
      val byTarget = LinkedHashMap.empty[Int, Buffer[CharRange]]
      classRanges.iterator.zipWithIndex.foreach: (range, classId) =>
        val target = transitions(state * classCount + classId)
        val ranges = byTarget.getOrElseUpdate(target, Buffer.empty)
        ranges.lastOption match
          case S((lo, hi)) if hi + 1 == range._1 =>
            ranges(ranges.size - 1) = (lo, range._2)
          case _ => ranges += range
      byTarget.iterator.map((target, ranges) => (ranges.toList, target)).toList

  /** Forward-determinize the sub-automaton reachable from `entry`, whose
    * every path ends at `accept` and whose ε-edges carry no operations
    * (the caller guarantees the fragment is pure). The subset construction
    * runs over alphabet classes local to the fragment.
    */
  private def determinizeFragment(entry: Int, accept: Int): FragmentDfa =
    // The reachable fragment states, for computing local alphabet classes.
    val reachable = MutSet(entry)
    val pendingStates = Buffer(entry)
    while pendingStates.nonEmpty do
      val state = pendingStates.remove(pendingStates.size - 1)
      budget.spend(1L + states(state).size)
      states(state).foreach: edge =>
        val target = edgeTarget(edge)
        if reachable.add(target) then pendingStates += target
    val points = MutSet.empty[Int]
    reachable.foreach: state =>
      states(state).foreach:
        case Edge.Chr(ranges, _) =>
          ranges.foreach: (lo, hi) =>
            points += lo
            if hi < MaxUnit then points += hi + 1
        case Edge.Eps(_, ops) =>
          softAssert(ops.isEmpty, "operations inside a determinized fragment")
    val bounds = points.toList.sorted
    val classRanges = (0 :: bounds).zip(bounds.map(_ - 1) ::: MaxUnit :: Nil).toVector
    def close(seed: Set[Int]): Set[Int] =
      val result = MutSet.from(seed)
      val worklist = Buffer.from(seed)
      while worklist.nonEmpty do
        val state = worklist.remove(worklist.size - 1)
        budget.spend(1L + states(state).size)
        states(state).foreach:
          case Edge.Eps(target, _) =>
            if result.add(target) then worklist += target
          case _ => ()
      result.toSet
    val ids = LinkedHashMap.empty[Set[Int], Int]
    val pendingSets = Buffer.empty[Set[Int]]
    def idOf(set: Set[Int]): Int = ids.getOrElseUpdate(set, {
      budget.newState(ids.size)
      budget.spend(set.size.toLong + classRanges.size)
      pendingSets += set
      ids.size
    })
    idOf(close(Set(entry)))
    val transitions = Buffer.empty[Int]
    val accepting = Buffer.empty[Bool]
    // Subsets are processed in discovery order, which is id order, so the
    // transition rows are appended in order.
    var nextSet = 0
    while nextSet < pendingSets.size do
      val set = pendingSets(nextSet)
      nextSet += 1
      accepting += set.contains(accept)
      classRanges.foreach: (representative, _) =>
        val moved = set.iterator.flatMap: state =>
          budget.spend(1L + states(state).size)
          states(state).iterator.collect:
            case Edge.Chr(ranges, target) if rangesContain(ranges, representative) => target
        .toSet
        transitions += idOf(close(moved))
    FragmentDfa(classRanges, transitions, accepting)

  // ------------------------------------------------------------------------
  // NFA reduction
  // ------------------------------------------------------------------------

  private def edgeTarget(edge: Edge): Int = edge match
    case Edge.Chr(_, target) => target
    case Edge.Eps(target, _) => target

  private def retarget(edge: Edge, target: Int): Edge = edge match
    case Edge.Chr(ranges, _) => Edge.Chr(ranges, target)
    case Edge.Eps(_, ops) => Edge.Eps(target, ops)

  /** Rewrite the target of every edge through `f`; returns whether any
    * edge changed. */
  private def retargetAll(edges: Buffer[Edge])(f: Int => Int): Bool =
    budget.spend(edges.size)
    var changed = false
    var i = 0
    while i < edges.size do
      val edge = edges(i)
      val target = edgeTarget(edge)
      val mapped = f(target)
      if mapped != target then
        edges(i) = retarget(edge, mapped)
        changed = true
      i += 1
    changed

  /** Shrink the NFA in place before encoding; returns the renumbered
    * (start, accept) pair. Four semantics-preserving reductions run to a
    * fixed point, then unreachable states are pruned:
    *
    *  1. Edges into states that cannot reach `accept` are dropped. No path
    *     through them completes for any input, so neither recognition nor
    *     the committed parse changes (the forward walk would refuse them
    *     via the viability oracle anyway, at run-time cost).
    *  2. States whose entire content is a single operation-free ε-edge are
    *     contracted: in-edges are redirected to the ε-target. No choice
    *     point and no operation is involved, so priorities are unaffected.
    *  3. States whose entire content is a single op-carrying ε-edge are
    *     fused into their ε-predecessors: an ε-edge into such a state
    *     absorbs the state's operations after its own. The operations move
    *     across no character edge (so positions read by Mark/Slice/Rem are
    *     unchanged) and no choice point (a single edge offers no
    *     alternative), and viability of the fused state and its target
    *     coincide, so the committed parse and all effects are preserved.
    *     Character edges cannot carry operations, so in-edges consuming a
    *     character keep the state alive instead.
    *  4. States with identical ordered edge lists are merged: they have
    *     identical futures, including alternation priorities. The accept
    *     state is never merged away (acceptance is not visible in edges).
    *
    * The construction above is deliberately generous with ε-plumbing, and
    * cross-SCC references are inlined per reference, so this typically
    * removes a quarter of the states. Size matters twice: the encoded NFA
    * section shrinks linearly and the viability matrix — one bit per
    * (reverse state, NFA state) pair — shrinks with the state count.
    */
  private def reduceStates(start: Int, accept: Int): (Int, Int) =
    var entry = start
    def dropDeadEdges(): Bool =
      val live = new Array[Bool](states.size)
      val preds = Array.fill(states.size)(Buffer.empty[Int])
      states.iterator.zipWithIndex.foreach: (edges, source) =>
        edges.foreach(edge => preds(edgeTarget(edge)) += source)
      val worklist = Buffer(accept)
      live(accept) = true
      while worklist.nonEmpty do
        val state = worklist.remove(worklist.size - 1)
        preds(state).foreach: source =>
          if !live(source) then
            live(source) = true
            worklist += source
      var changed = false
      states.foreach: edges =>
        val kept = edges.filter(edge => live(edgeTarget(edge)))
        if kept.size != edges.size then
          changed = true
          edges.clear()
          edges ++= kept
      changed
    def contractTrivial(): Bool =
      val next = Array.fill(states.size)(-1)
      states.iterator.zipWithIndex.foreach: (edges, source) =>
        if source != accept && edges.size == 1 then edges(0) match
          case Edge.Eps(target, Nil) if target != source => next(source) = target
          case _ => ()
      // Follow chains of trivial states; the path set guards against cycles
      // (an all-trivial ε-cycle is dead and gets dismantled by the other
      // reductions, but resolution must not hang on it meanwhile).
      def resolve(state: Int): Int =
        val path = MutSet.empty[Int]
        var cur = state
        while next(cur) != -1 && path.add(cur) do
          budget.spend(1)
          cur = next(cur)
        cur
      var changed = false
      states.foreach: edges =>
        changed |= retargetAll(edges)(resolve)
      val resolvedEntry = resolve(entry)
      if resolvedEntry != entry then
        entry = resolvedEntry
        changed = true
      changed
    def fuseOpsChains(): Bool =
      // The single op-carrying ε-edge of each fusible state. A fusible chain
      // that closes into a cycle consists of states with no other way out,
      // which therefore cannot reach `accept`; edges into them are removed
      // by `dropDeadEdges`, so `resolve` only needs to terminate on them.
      val fused = Array.fill[Opt[(Int, Ls[Op])]](states.size)(N)
      states.iterator.zipWithIndex.foreach: (edges, state) =>
        if state != accept && edges.size == 1 then edges(0) match
          case Edge.Eps(target, ops) if ops.nonEmpty && target != state =>
            fused(state) = S((target, ops))
          case _ => ()
      def resolve(target: Int, ops: Ls[Op]): Opt[(Int, Ls[Op])] =
        val path = MutSet.empty[Int]
        var cur = target
        var acc = ops
        var dead = false
        while !dead && fused(cur).isDefined do
          if path.add(cur) then
            val (next, moreOps) = fused(cur).getOrElse(lastWords("unreachable"))
            budget.spend(1L + acc.size + moreOps.size)
            acc = acc ::: moreOps
            cur = next
          else dead = true
        if dead then N else S((cur, acc))
      var changed = false
      states.foreach: edges =>
        var i = 0
        while i < edges.size do
          edges(i) match
            case Edge.Eps(target, ops) if fused(target).isDefined =>
              resolve(target, ops) match
                case S((newTarget, newOps)) =>
                  edges(i) = Edge.Eps(newTarget, newOps)
                  changed = true
                case N => () // dead ε-cycle: dropDeadEdges removes this edge
            case _ => ()
          i += 1
      changed
    def mergeIdentical(): Bool =
      val representative = MutMap.empty[(Bool, Ls[Edge]), Int]
      val rep = Array.tabulate(states.size)(identity)
      states.iterator.zipWithIndex.foreach: (edges, state) =>
        val key = (state == accept, edges.toList)
        representative.get(key) match
          case S(canonical) => rep(state) = canonical
          case N => representative(key) = state
      var changed = false
      states.foreach: edges =>
        changed |= retargetAll(edges)(rep(_))
      if rep(entry) != entry then
        entry = rep(entry)
        changed = true
      changed
    var changed = true
    while changed do
      budget.spend(states.size.toLong + states.iterator.map(_.size.toLong).sum)
      changed = false
      changed |= dropDeadEdges()
      changed |= contractTrivial()
      changed |= fuseOpsChains()
      changed |= mergeIdentical()
    // Prune states unreachable from the entry and renumber the survivors.
    // The accept state is kept even if unreachable (a never-matching region):
    // the encoding refers to it. It seeds the worklist rather than being
    // force-kept afterwards, so the kept set is closed under edges by
    // construction — were the accept state ever given outgoing edges, a
    // force-kept accept would silently retarget them through the
    // zero-initialized `renumber` slots of their dropped targets.
    val keep = new Array[Bool](states.size)
    keep(entry) = true
    keep(accept) = true
    val worklist = Buffer(entry, accept)
    while worklist.nonEmpty do
      val state = worklist.remove(worklist.size - 1)
      states(state).foreach: edge =>
        val target = edgeTarget(edge)
        if !keep(target) then
          keep(target) = true
          worklist += target
    val renumber = new Array[Int](states.size)
    var nextId = 0
    states.indices.foreach: state =>
      if keep(state) then
        renumber(state) = nextId
        nextId += 1
    val compacted = Buffer.empty[Buffer[Edge]]
    states.iterator.zipWithIndex.foreach: (edges, state) =>
      if keep(state) then
        retargetAll(edges)(renumber(_))
        compacted += edges
    states.clear()
    states ++= compacted
    (renumber(entry), renumber(accept))

  /** Bound the number of UTF-16 units a prefix may consume before the
    * remainder. Return no bound if a cycle prevents a topological order,
    * including an ε-cycle that might consume nothing.
    */
  private def prefixLimit(start: Int, accept: Int): Opt[Int] =
    budget.spend(states.size.toLong + states.iterator.map(_.size.toLong).sum)
    // Only the synthetic padding loop can enter accept. Reduction drops
    // that loop entirely if no path can match.
    val padding = states.indexWhere(_.exists(edge => edgeTarget(edge) == accept))
    if padding < 0 then return S(0)
    val incoming = new Array[Int](states.size)
    states.indices.foreach: source =>
      if source != padding then
        states(source).foreach(edge => incoming(edgeTarget(edge)) += 1)
    softAssert(incoming(accept) == 0, "prefix path bypasses the remainder boundary")
    // Reduction kept only reachable states (apart from accept). Wait for
    // every predecessor before finalizing a shared suffix's longest distance.
    val length = new Array[Int](states.size)
    val ready = Buffer.empty[Int]
    if incoming(start) == 0 then ready += start
    while ready.nonEmpty do
      val source = ready.remove(ready.size - 1)
      if source == padding then return S(length(source))
      states(source).foreach: edge =>
        val target = edgeTarget(edge)
        val distance = edge match
          case _: Edge.Chr => length(source) + 1
          case _: Edge.Eps => length(source)
        length(target) = length(target).max(distance)
        incoming(target) -= 1
        if incoming(target) == 0 then ready += target
    N

  // ------------------------------------------------------------------------
  // Reverse determinization (the viability oracle)
  // ------------------------------------------------------------------------

  /** Split the alphabet into equivalence classes: within a class, all
    * character edges behave identically. Returns the ordered upper boundaries;
    * `classOf(u)` is the number of boundaries that are ≤ u.
    *
    * A boundary at 0 is dropped: class 0 would then be `[0, 0)`, i.e. empty,
    * so it would cost a column in every reverse-transition row and a bit per
    * state in the viability matrix while `classOf` could never return it. */
  private def computeBounds(): Ls[Int] =
    val points = MutSet.empty[Int]
    states.foreach: edges =>
      edges.foreach:
        case Edge.Chr(ranges, _) =>
          ranges.foreach: (lo, hi) =>
            if lo > 0 then points += lo
            if hi < MaxUnit then points += hi + 1
        case _ => ()
    points.toList.sorted

  private def classCount(bounds: Ls[Int]): Int = bounds.size + 1

  /** A representative code unit for each class. */
  private def classRepresentative(bounds: Ls[Int], classId: Int): Int =
    if classId == 0 then 0 else bounds(classId - 1)

  private def rangesContain(ranges: Ls[CharRange], unit: Int): Bool =
    budget.spend(ranges.size)
    ranges.exists((lo, hi) => lo <= unit && unit <= hi)

  /** Subset-construct the determinized *reverse* automaton. State `R_i` of a
    * run over positions n..0 is the set of NFA states that can reach the
    * accept state by consuming `input[i..n)`. The forward walk then only
    * follows transitions into states proved viable by this oracle.
    *
    * @return (transition table by [revState * nClasses + class], the subset
    *         of NFA states denoted by each reverse state in id order, seed
    *         state id)
    */
  private def reverseDeterminize(accept: Int, bounds: Ls[Int]): (Buffer[Int], Ls[Set[Int]], Int) =
    val stateCount = states.size
    val classes = classCount(bounds)
    budget.spend(stateCount.toLong + classes)
    // Reverse ε-adjacency: epsPre(t) lists the sources of ε-edges into t.
    val epsPre = Array.fill(stateCount)(Buffer.empty[Int])
    // Reverse char-adjacency per class: chrPre(c)(t) lists sources of
    // class-c character edges into t.
    val chrPre = Array.fill(classes)(MutMap.empty[Int, Buffer[Int]])
    states.iterator.zipWithIndex.foreach: (edges, source) =>
      edges.foreach:
        case Edge.Eps(target, _) => epsPre(target) += source
        case Edge.Chr(ranges, target) =>
          budget.spend(classes)
          var classId = 0
          while classId < classes do
            if rangesContain(ranges, classRepresentative(bounds, classId)) then
              chrPre(classId).getOrElseUpdate(target, Buffer.empty) += source
            classId += 1
    def close(seed: Set[Int]): Set[Int] =
      val worklist = Buffer.from(seed)
      val result = MutSet.from(seed)
      while worklist.nonEmpty do
        val state = worklist.remove(worklist.size - 1)
        budget.spend(1L + epsPre(state).size)
        epsPre(state).foreach: source =>
          if result.add(source) then worklist += source
      result.toSet
    val ids = LinkedHashMap.empty[Set[Int], Int]
    val worklist = Buffer.empty[Set[Int]]
    def idOf(set: Set[Int]): Int = ids.getOrElseUpdate(set, {
      budget.newState(ids.size)
      // Reserve both the transition row and its eventual viability row.
      budget.spend(set.size.toLong + classes + stateCount)
      worklist += set
      ids.size
    })
    val seed = close(Set(accept))
    val seedId = idOf(seed)
    val transitions = Buffer.empty[Int]
    var nextSet = 0
    while nextSet < worklist.size do
      val set = worklist(nextSet)
      nextSet += 1
      val id = ids(set)
      // Rows may be discovered out of order; grow the table as needed.
      while transitions.size < (id + 1) * classes do transitions += 0
      var classId = 0
      while classId < classes do
        val pre = chrPre(classId)
        val next = close(set.iterator.flatMap: t =>
          val predecessors = pre.get(t)
          budget.spend(1L + predecessors.fold(0)(_.size))
          predecessors.iterator.flatMap(_.iterator)
        .toSet)
        transitions(id * classes + classId) = idOf(next)
        classId += 1
    (transitions, ids.keysIterator.toList, seedId)

  /** Minimize the reverse DFA for recognition-only use (Moore's partition
    * refinement). Recognition observes exactly one bit per reverse state:
    * whether its subset contains the NFA start state (the whole-match
    * acceptance test), so states are merged when that bit and their
    * transition behaviors coincide.
    *
    * The *parsing* table cannot use this: there, every reverse state is
    * observed through its full viability row, and subset construction never
    * produces two states with the same row — the parsing reverse DFA is
    * already minimal for its observable.
    *
    * @return (quotient transitions, per-state start-membership, seed id)
    */
  private def minimizeRecognition(
      transitions: Buffer[Int],
      revSets: Ls[Set[Int]],
      seedId: Int,
      classes: Int,
      start: Int,
  ): (IndexedSeq[Int], Str, Int) =
    val stateCount = revSets.size
    val accepts = revSets.iterator.map(_ contains start).toArray
    // Initial partition by the acceptance bit; refine by transition signature
    // until stable. Block ids are assigned by first occurrence in state
    // order, keeping the output deterministic.
    var block = Array.tabulate(stateCount)(s => if accepts(s) then 1 else 0)
    var blockCount = 2
    var stable = false
    while !stable do
      budget.spend(stateCount.toLong * (1L + classes))
      val ids = LinkedHashMap.empty[(Int, Ls[Int]), Int]
      val next = new Array[Int](stateCount)
      for s <- 0 until stateCount do
        val signature = (block(s),
          (0 until classes).iterator.map(c => block(transitions(s * classes + c))).toList)
        next(s) = ids.getOrElseUpdate(signature, ids.size)
      stable = ids.size == blockCount
      blockCount = ids.size
      block = next
    val representative = new Array[Int](blockCount)
    for s <- (stateCount - 1) to 0 by -1 do representative(block(s)) = s
    val quotient =
      for b <- 0 until blockCount; c <- 0 until classes
      yield block(transitions(representative(b) * classes + c))
    val starts = (0 until blockCount).iterator.map: b =>
      if accepts(representative(b)) then '1' else '0'
    .mkString
    (quotient, starts, block(seedId))

  // ------------------------------------------------------------------------
  // Encoding
  // ------------------------------------------------------------------------

  private def encodeOps(ops: Ls[Op], pool: Buffer[Ls[Int]]): Int =
    budget.spend(ops.size)
    val encoded = ops.flatMap:
      case Op.Mark => 0 :: Nil
      case Op.Slice => 1 :: Nil
      case Op.Add => 2 :: Nil
      case Op.Drop => 3 :: Nil
      case Op.Bind(slot) => 4 :: slot :: Nil
      case Op.Call(actionId, argSlots) => 5 :: actionId :: argSlots.size :: argSlots
      case Op.Apply(actionId, argCount) => 10 :: actionId :: argCount :: Nil
      case Op.Enter => 6 :: Nil
      case Op.Exit => 7 :: Nil
      case Op.Rem => 8 :: Nil
      case Op.Defer(deferred, captured) =>
        9 :: encodeOps(deferred, pool) :: captured.size :: captured
    budget.spend(encoded.size.toLong * (1L + pool.size))
    pool.indexOf(encoded) match
      case -1 =>
        pool += encoded
        pool.size - 1
      case index => index

  /** The alphabet for packed sections, using the standard Base64 characters —
    * they need no escaping in string literals and do not clash with the `;`
    * section separator. Bit-packed sections use six bits per character,
    * highest bit first. Integer sections use a variable-length encoding in
    * the style of source maps: five value bits per character, least
    * significant group first, with the sixth bit flagging continuation. */
  private val packAlphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

  private def packInts(values: IterableOnce[Int]): Str =
    val packed = new StringBuilder
    values.iterator.foreach: value =>
      softAssert(value >= 0, "packed integers must be non-negative")
      var v = value
      var done = false
      while !done do
        budget.spend(1)
        val digit = v % 32
        v /= 32
        if v > 0 then packed += packAlphabet.charAt(digit + 32)
        else
          packed += packAlphabet.charAt(digit)
          done = true
    packed.result()

  private def packBits(bits: Iterator[Bool]): Str =
    val packed = new StringBuilder
    var value = 0
    var count = 0
    bits.foreach: bit =>
      value = value * 2 + (if bit then 1 else 0)
      count += 1
      if count == 6 then
        packed += packAlphabet.charAt(value)
        value = 0
        count = 0
    if count > 0 then
      while count < 6 do
        value = value * 2
        count += 1
      packed += packAlphabet.charAt(value)
    packed.result()

  /** Encode the program as semicolon-separated sections. Integer sections
    * are variable-length packed (see `packInts`); the viability section is
    * bit-packed (see `packBits`). The full parsing table:
    *
    *  0. header: stateCount, start, accept, slotCount, classCount,
    *     revStateCount, seedRevState, optional maximum prefix length
    *  1. class boundaries (classCount - 1 integers)
    *  2. NFA: per state: edgeCount, then per edge either
    *     0, target, rangeCount, lo, hi, ... (character edge) or
    *     1, target, opsId + 1 (ε-edge, 0 when it carries no operations)
    *  3. operation pool: entryCount, then per entry: length, integers
    *  4. reverse transitions (revStateCount * classCount integers)
    *  5. viability: one bit per (revState, state) pair, row-major,
    *     bit-packed six per character (see `packAlphabet`)
    *
    * Recognition needs only the reverse scan, so its packed form is smaller:
    *
    *  0. header: classCount, seedRevState
    *  1. class boundaries
    *  2. reverse transitions (minimized, see `minimizeRecognition`)
    *  3. one '0'/'1' character per reverse state: whether its subset
    *     contains the start state (the whole-match acceptance test)
    *
    * The `ucs:string-compiler` scope logs the automaton and reverse DFA
    * in a readable form. When the JS backend chooses a packed table it
    * shares one lazy field per distinct encoding in the module. Neither
    * encoding includes the transformation closures supplied by the caller.
    *
    * @return the full parser and recognition-only matcher, each with its packed table
    */
  private def encode(start: Int, accept: Int, mode: Mode): (Parser, Matcher) =
    val bounds = computeBounds()
    val (revTransitions, revSets, seedId) = reverseDeterminize(accept, bounds)
    val classes = classCount(bounds)
    logAutomaton(start, accept, bounds, revTransitions, revSets, seedId)
    val opsPool = Buffer.empty[Ls[Int]]
    val nfa = Buffer.empty[Int]
    states.foreach: edges =>
      nfa += edges.size
      edges.foreach:
        case Edge.Chr(ranges, target) =>
          nfa += 0
          nfa += target
          nfa += ranges.size
          ranges.foreach: (lo, hi) =>
            nfa += lo
            nfa += hi
        case Edge.Eps(target, ops) =>
          nfa += 1
          nfa += target
          nfa += (if ops.isEmpty then 0 else encodeOps(ops, opsPool) + 1)
    val opsSection = Buffer.empty[Int]
    opsSection += opsPool.size
    opsPool.foreach: entry =>
      opsSection += entry.size
      opsSection ++= entry
    val stateCount = states.size
    val viability = packBits:
      revSets.iterator.flatMap: set =>
        (0 until stateCount).iterator.map(set.contains)
    val limit = mode match
      case Mode.Whole => N
      case Mode.Prefix => prefixLimit(start, accept)
    val header = stateCount :: start :: accept :: slotCount :: classes ::
      revSets.size :: seedId :: limit.toList
    val table = Iterator(
      packInts(header),
      packInts(bounds),
      packInts(nfa),
      packInts(opsSection),
      packInts(revTransitions),
      viability,
    ).mkString(";")
    // Recognition observes less of the reverse DFA than parsing does, so the
    // recognition-only table gets a smaller, minimized copy of it.
    val (minTransitions, minStarts, minSeedId) =
      minimizeRecognition(revTransitions, revSets, seedId, classes, start)
    val matchTable = Iterator(
      packInts(classes :: minSeedId :: Nil),
      packInts(bounds),
      packInts(minTransitions),
      minStarts,
    ).mkString(";")
    val boundaries = bounds.toVector
    val parser = Parser(Scan(boundaries, revTransitions.toVector, seedId), revSets.toVector,
      states.iterator.map(_.toVector).toVector, start, accept, slotCount, mode, limit, table)
    val matcher = Matcher(Scan(boundaries, minTransitions, minSeedId), minStarts, matchTable)
    (parser, matcher)

  /** Log the automaton and its reverse DFA in a readable form. With packed
    * tables, this dump is the debugging surface the comma-separated encoding
    * used to provide. */
  private def logAutomaton(
      start: Int, accept: Int, bounds: Ls[Int],
      revTransitions: Buffer[Int], revSets: Ls[Set[Int]], seedId: Int,
  ): Unit =
    def showChar(unit: Int): Str =
      if unit >= 0x21 && unit <= 0x7E then s"'${unit.toChar}'" else s"u+${unit.toHexString}"
    def showOps(ops: Ls[Op]): Str = ops.iterator.map:
      case Op.Defer(deferred, captured) =>
        s"Defer(${showOps(deferred)} | cap ${captured.mkString(",")})"
      case op => op.toString
    .mkString(" [", "; ", "]")
    log:
      val classes = classCount(bounds)
      val lines = Buffer.empty[Str]
      lines += s"NFA: start $start, accept $accept, $slotCount slots"
      states.iterator.zipWithIndex.foreach: (edges, state) =>
        val shown = edges.iterator.map:
          case Edge.Chr(ranges, target) =>
            val rangesText = ranges.iterator.map: (lo, hi) =>
              if lo == hi then showChar(lo) else s"${showChar(lo)}..${showChar(hi)}"
            .mkString(", ")
            s"$rangesText -> $target"
          case Edge.Eps(target, ops) =>
            s"eps -> $target${if ops.isEmpty then "" else showOps(ops)}"
        .mkString("; ")
        lines += s"  $state: $shown"
      lines += s"Reverse DFA: seed $seedId, ${revSets.size} states over $classes classes"
      revSets.iterator.zipWithIndex.foreach: (set, id) =>
        val row = (0 until classes).iterator.map(c => revTransitions(id * classes + c)).mkString(" ")
        lines += s"  $id {${set.toList.sorted.mkString(",")}}: $row"
      lines.mkString("\n")

  // ------------------------------------------------------------------------
  // Entry point
  // ------------------------------------------------------------------------

  /** Compile a string region rooted at `root`. Returns `N` when the region
    * cannot be compiled (an error has been reported and the caller should
    * compile nothing). */
  def compile(root: Pat, mode: Mode, siteLoc: Opt[Loc]): Opt[Compiled] = scoped("ucs:string-compiler"):
    try compileWithinBudget(root, mode)
    catch case limit: PatternCompilationLimit =>
      limit.report(siteLoc.orElse(root.diagnosticLoc))
      N

  private def compileWithinBudget(root: Pat, mode: Mode): Opt[Compiled] =
    collectBodies(root)
    computeSccs()
    checkTailPositions()
    if failed then N else
      val rootIsPure = canReuseSlice(root)
      // Pre-allocate slots for the root-visible bindings so the caller can
      // rely on their presence even if some binding branches are dead.
      val visible = root.symbols.map(symbol => symbol -> bindingSlot(symbol, BitSet.empty))
      // The caller reads these slots when the match is complete, so they stay
      // live throughout the region.
      val bindings = Bindings(visible.toMap, BitSet.fromSpecific(visible.iterator.map(_._2)))
      val accept = newState()
      val entry = mode match
        case Mode.Whole =>
          build(root, accept, needValue = !rootIsPure, Nil, N, bindings)
        case Mode.Prefix =>
          // The reverse scan treats a prefix as `root ~ lazy-Σ*`. Only
          // the trailing star can reach accept, and its first edge exits.
          // The forward walk can therefore take that exit immediately
          // after recording the boundary, regardless of the remaining input.
          val star = newState()
          addEps(star, accept, Nil)
          addChr(star, AnyChar, star)
          val boundary = newState()
          addEps(boundary, star, Op.Rem :: Nil)
          build(root, boundary, needValue = true, Nil, N, bindings)
      if failed then N else
        val builtCount = states.size
        val (reducedEntry, reducedAccept) = reduceStates(entry, accept)
        log(s"String region: ${states.size} states (built $builtCount), " +
          s"$slotCount slots, ${actions.size} actions")
        val (parser, matcher) = encode(reducedEntry, reducedAccept, mode)
        log(s"Encoded table (${parser.table.length} characters): ${parser.table}")
        log(s"Encoded match table (${matcher.table.length} characters): ${matcher.table}")
        S(Compiled(parser, matcher, actions.toList, visible,
          pure = !anyOps && slotCount == 0 && actions.isEmpty,
          hasTransforms = actionIds.nonEmpty))
