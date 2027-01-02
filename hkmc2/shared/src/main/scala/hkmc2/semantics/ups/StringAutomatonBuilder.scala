package hkmc2
package semantics
package ups

import hkmc2.utils.*, shorthands.*

import utils.TL
import StringCompiler.*

import collection.mutable.{Buffer, Map as MutMap, LinkedHashMap, Set as MutSet}

/** The automaton that `StringCompiler` builds for one string region, together
  * with the algorithms that turn it into the tables of a
  * `StringCompiler.Parser` and of a `StringCompiler.Matcher`.
  *
  * `StringCompiler` translates patterns to states and edges with `newState`,
  * `addChr` and `addEps`. This class knows nothing about patterns:
  *
  *  - `determinizeFragment` determinizes a part of the automaton, which the
  *    translation of conjunctions and negations embeds back into it;
  *  - `reduceStates` removes and merges redundant states;
  *  - `encode` determinizes the reversed automaton that the backward pass
  *    runs, minimizes a copy of it for recognition, and packs both automata
  *    into the table format that `Runtime.StrPat` decodes.
  *
  * Every operation charges its work to `budget` and throws
  * `PatternCompilationLimit` when the budget runs out.
  */
private[ups] final class StringAutomatonBuilder(budget: PatternCompilationBudget)(using tl: TL)(using Raise):
  import tl.*

  /** The ordered outgoing edges of each state. */
  val states = Buffer.empty[Buffer[Edge]]

  private var hasOps = false

  /** Whether some edge carries value operations. Without any, a match
    * computes nothing beyond recognition. */
  def anyOps: Bool = hasOps

  /** Add a state without edges and return its index. */
  def newState(): Int =
    budget.newState(states.size)
    states += Buffer.empty
    states.size - 1

  /** Add an edge that consumes one code unit within `ranges`. It has lower
    * priority than the edges that `from` already has. */
  def addChr(from: Int, ranges: Ls[CharRange], target: Int): Unit =
    budget.spend(1L + ranges.size)
    states(from) += Edge.Chr(ranges, target)

  /** Add an edge that consumes no input and runs `ops`. It has lower
    * priority than the edges that `from` already has. */
  def addEps(from: Int, target: Int, ops: Ls[Op]): Unit =
    budget.spend(1L + ops.size)
    if ops.nonEmpty then hasOps = true
    states(from) += Edge.Eps(target, ops)

  // ------------------------------------------------------------------------
  // Fragment determinization (for complement and product)
  // ------------------------------------------------------------------------

  /** A forward-determinized copy of a pure sub-automaton, complete over the
    * whole alphabet (the empty subset acts as the sink state). State 0 is
    * the start state. `classRanges` partitions the alphabet into contiguous
    * ranges behaving identically within the fragment.
    */
  final case class FragmentDfa(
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
  def determinizeFragment(entry: Int, accept: Int): FragmentDfa =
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
  def reduceStates(start: Int, accept: Int): (Int, Int) =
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
  def encode(start: Int, accept: Int, mode: Mode, slotCount: Int): (Parser, Matcher) =
    val bounds = computeBounds()
    val (revTransitions, revSets, seedId) = reverseDeterminize(accept, bounds)
    val classes = classCount(bounds)
    logAutomaton(start, accept, slotCount, bounds, revTransitions, revSets, seedId)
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

  /** Log the automaton and its reverse DFA in a readable form. The packed
    * tables that `encode` produces are not legible, so this dump is the way
    * to inspect a compiled region. */
  private def logAutomaton(
      start: Int, accept: Int, slotCount: Int, bounds: Ls[Int],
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
