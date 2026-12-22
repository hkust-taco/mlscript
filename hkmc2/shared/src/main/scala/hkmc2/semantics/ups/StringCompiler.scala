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
  * This class analyzes the recursion among the referenced definitions and
  * translates patterns to automaton states, value operations and binding
  * slots. `StringAutomatonBuilder` holds the automaton and the algorithms that
  * do not depend on patterns: determinization, state reduction and table
  * encoding.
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

  /** An inclusive range of UTF-16 code units. Matching works on code units,
    * like the string operations of element-by-element matching
    * (`Str.get`/`startsWith`). */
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

  /** A transition of the prioritized NFA. The edges of a state are ordered:
    * the forward walk takes the first one that the backward pass found viable.
    */
  enum Edge:
    /** Consume one code unit within `ranges` and move to `target`. */
    case Chr(ranges: Ls[CharRange], target: Int)
    /** Move to `target` without consuming input. The committed walk runs `ops`. */
    case Eps(target: Int, ops: Ls[Op])

  /** The determinized reverse automaton that the backward pass runs from the
    * end of the input.
    *
    * @param bounds the upper bounds of the code-unit intervals that the
    *   automaton distinguishes, in increasing order; an interval is a class
    * @param transitions the next state for each state and class, in
    *   state-major order
    * @param seed the state before any input is read
    */
  final case class Scan(bounds: Vector[Int], transitions: IndexedSeq[Int], seed: Int)

  /** An immutable automaton for code generation. The packed equivalent allows
    * the backend to decline specialization without repeating construction.
    */
  sealed trait Program:
    def scan: Scan
    def table: Str

  /** The automaton that decides whether the whole input matches, without
    * producing values. Its `scan` is minimized for that single question.
    *
    * @param starts one character per state of `scan`: '1' when the whole
    *   input matches if the backward pass ends in that state
    * @param table the packed form that `Runtime.StrPat` decodes
    */
  final case class Matcher(scan: Scan, starts: Str, table: Str) extends Program

  /** The automaton that produces the output and bindings of a match.
    *
    * @param viable for each state of `scan`, the NFA states that can reach
    *   `accept` on the input that the backward pass has read
    * @param states the ordered edges of each NFA state
    * @param start the NFA state where the forward walk begins
    * @param accept the NFA state where a match is complete
    * @param slots the number of binding slots that the operations use
    * @param limit in `Mode.Prefix`, a bound on the number of code units that
    *   a prefix can consume, when one exists
    * @param table the packed form that `Runtime.StrPat` decodes
    */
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

  /** The automaton of this region. `build` adds its states and edges. */
  private val automaton = new StringAutomatonBuilder(budget)
  import automaton.{states, newState, addChr, addEps, determinizeFragment}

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
        // `Instantiator`, so only the bare form arrives here. It means all
        // strings, like a wildcard: `Str ~ "!"` matches "ab!". A `Str` that
        // consumed exactly one character would reject that input.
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
        // Non-string patterns can never match within a string region.
        // Element-by-element matching rejects them without a diagnostic too.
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
        val (reducedEntry, reducedAccept) = automaton.reduceStates(entry, accept)
        log(s"String region: ${states.size} states (built $builtCount), " +
          s"$slotCount slots, ${actions.size} actions")
        val (parser, matcher) = automaton.encode(reducedEntry, reducedAccept, mode, slotCount)
        log(s"Encoded table (${parser.table.length} characters): ${parser.table}")
        log(s"Encoded match table (${matcher.table.length} characters): ${matcher.table}")
        S(Compiled(parser, matcher, actions.toList, visible,
          pure = !automaton.anyOps && slotCount == 0 && actions.isEmpty,
          hasTransforms = actionIds.nonEmpty))
