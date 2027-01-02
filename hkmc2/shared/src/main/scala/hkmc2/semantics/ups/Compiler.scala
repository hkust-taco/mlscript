package hkmc2
package semantics
package ups


import hkmc2.utils.*, shorthands.*

import syntax.{Keyword, LetBind, SpreadKind, Tree}, Tree.{BoolLit, DecLit, Ident, IntLit, StrLit, UnitLit}
import Term.{Blk, Rcd, SynthIf}
import Pattern.{Instantiation, Head}
import Elaborator.{Ctx, State, ctx}, utils.TL
import codegen.{ErasedFuncSignature, ErasedResult, ErasedType, ErasedValueType}
import ucs.{TermSynthesizer, FlatPattern, safeRef}
import Message.MessageContext, ucs.error

import collection.mutable.{Queue, Map as MutMap}, collection.immutable.{Set, Map}

/** The compiler for pattern definitions. It compiles instantiated patterns into
  * a few matcher functions. Each matcher function matches a set of patterns
  * and returns their results together, sharing the tests on each field.
  */
class Compiler(splitCompiler: SplitCompiler, budget: PatternCompilationWorkBudget)(using Context)(using codegen.Erasure)(using tl: TL)(using Ctx, State, Raise, Config) extends TermSynthesizer:
  import Compiler.*, tl.*
  import Pattern.*

  /** One field's shared matcher results. Selecting a label decides the match
    * without forcing a suspended output or any exported bindings.
    */
  private final class MatcherResult(name: Ident, requests: Ls[Pat], val present: Bool)(using ResultMode):
    // A sole alias can bind the field output in the caller. Its local
    // symbol would otherwise specialize a recursive callee at every use.
    // Keep the original requests when stripping aliases would merge two
    // tests of the same field, which could share their guards or effects.
    private def unalias(p: Pat): Pat = p match
      case Rename(inner, _) if inner.symbols.isEmpty => inner
      case _ => p
    private val canLift = requests.tail.isEmpty || requests.iterator.map(unalias).distinct.size == requests.size
    def matched(p: Pat): Pat = if canLift then unalias(p) else p
    private val patterns = if canLift then requests.map(unalias) else requests
    private val labels = patterns.iterator.map(_.label).toSet
    val testOnly = isMatchOnly
    private val packed = packLabels(labels)
    // The field can hold a thunk even when the matcher itself returns a Boolean.
    private val single = labels.sizeCompare(1) === 0
    private val delayedTest = single && orderedLabels(labels.head)
    val symbol = VarSymbol(name, if delayedTest then N else resultType(packed, single), mut = false)

    /** Read the result for one label, forcing an ordered test on demand. */
    def select(label: Label): Term =
      if packed then
        val bit = 1 << label
        // Remainder by twice the bit value discards every higher bit.
        val low = app(State.builtinOpsMap("%").safeRef, tup(fld(symbol.safeRef), fld(int(bit * 2))), "low bits")
        app(State.builtinOpsMap(">=").safeRef, tup(fld(low), fld(int(bit))), "label matched")
      else
        val value = if single then symbol.safeRef else entry(symbol.safeRef, label.asFieldName)
        if orderedLabels(label) then force(value) else value
    /** Produce the default failure value for this matcher result with the same
      * shape that a successful submatcher call would have produced.
      */
    def default: Term =
      def failure(label: Label): Term =
        val empty = failureValue
        if orderedLabels(label) then thunk(empty) else empty
      if packed then int(0)
      else if single then failure(labels.head)
      else Rcd(true, labels.toList.sorted.map: label =>
        RcdField(str(label.asFieldName), failure(label)))

    /** Keep structural tests shared. A multi-label matcher delays each
      * ordered test separately so selecting a sibling cannot run it.
      * A single-label matcher also serves direct calls, so delay its
      * speculative call here, leaving its direct return value intact.
      */
    def matchField(input: LocalVarSymbol): Term =
      // An alias and the enclosing reconstruction can both read this output.
      val shared = requests.tail.nonEmpty || (patterns.head isnt requests.head)
      val matcher = buildMultiMatcher(patterns.iterator)(using fieldMode(shared))
      val call = internalCall(matcher.ref, tup(fld(input.safeRef)), "result")
      if delayedTest then delayed(call) else call
  
  // Eager Boolean labels can share one integer. Use the label itself as
  // the bit index so readers need no remapping table. The modulus for
  // the highest bit must fit a positive Int. Ordered tests need thunks.
  private def packable(labels: Iterator[Label])(using ResultMode): Bool =
    isMatchOnly && labels.forall(l => l < 30 && !orderedLabels(l))

  private def packLabels(labels: Set[Label])(using ResultMode): Bool =
    labels.sizeCompare(1) > 0 && packable(labels.iterator)

  // Only a single predicate returns a Boolean. Multiple predicates share
  // an integer mask or return a record of separately selectable results.
  private def resultType(packed: Bool, single: Bool)(using ResultMode): Opt[ErasedValueType] =
    if packed then S(ErasedType.Int)
    else if single && isMatchOnly then S(ErasedType.Bool)
    else N

  private def bool(value: Bool): Term = Term.Lit(BoolLit(value))
  
  private def isMatchOnly(using mode: ResultMode): Bool = mode is ResultMode.MatchOnly
  
  private def eager(using mode: ResultMode): Bool = mode is ResultMode.Eager

  private def failureValue(using ResultMode): Term =
    if eager then State.patternHelpers.noStep.safeRef else bool(false)

  // Only generated matcher code reads these records. The source program
  // receives the values of individual bindings, so the JS backend can
  // skip freezing the record without changing any user-visible value.
  private def makeBindings(fields: Ls[RcdField | RcdSpread]): Term =
    if fields.isEmpty then `null` else Rcd(mut = true, fields)

  // Only reconstruction consumes a field's whole output. Count requests
  // before deduplicating labels: both sides of Box(P) & Box(P) read P.
  // An exported alias can also share the output with a guard or caller.
  private def fieldMode(shared: Bool)(using mode: ResultMode): ResultMode =
    if isMatchOnly || eager then mode
    else if shared then ResultMode.Full else ResultMode.Once

  private def needsCache(aliases: Ls[VarSymbol])(using mode: ResultMode): Bool =
    aliases.nonEmpty || (mode is ResultMode.Full)

  private def buildOutput(body: Term, aliases: Ls[VarSymbol])(using ResultMode): Term =
    if eager then body
    else if needsCache(aliases) then delayed(body) else thunk(body)

  // The matcher parameter already holds the input. Sharing the function that
  // wraps it avoids lifting a separate copy of `() => input` at each success.
  private def preservedInput(scrutinee: LocalVarSymbol)(using ResultMode): Term =
    if eager then scrutinee.safeRef
    else internalCall(State.patternHelpers.suspendInput.safeRef, tup(fld(scrutinee.safeRef)), "suspend pattern input")
  
  extension (label: Label)
    /** This decides the the field name of each label in the match record. */
    def asFieldName: Str = s"p_$label"
  
  extension (pattern: Pat)
    /** Get or create a label for the pattern. */
    def label: Label =
      budget.visit(pattern)
      labelMap.getOrElseUpdate(pattern, {
        val label = labelMap.size
        if pattern.symbols.nonEmpty then bindingLabels += label
        if pattern.needsControl(summon[Context].orderedTests) then orderedLabels += label
        label
      })
  
  extension (head: Head)
    /** Create a flat pattern that can be used in the UCS expressions. */
    def toFlatPattern(arguments: Opt[Ls[(LocalVarSymbol, Opt[Loc])]]): FlatPattern = head match
      case lit: syntax.Literal => FlatPattern.Lit(lit)
      case head: ClassLikeHead =>
        FlatPattern.ClassLike(Compiler.preservedReference(head.constructor), head.symbol, arguments, false)(Tree.Dummy)
    def showDbg: Str = head match
      case lit: syntax.Literal => lit.idStr
      case head: ClassLikeHead => head.symbol.nme
  
  extension (patterns: Ls[(Label, ExPat)])
    /** Specialize a set of patterns. Also display them in the debug log. */
    def specializePatterns(head: Opt[Head], matchedClasses: Set[ClassLikeHead]): Ls[(Label, SpPat)] =
      log(dbg"Specialized patterns of ${head.fold("the case without tags")(_.showDbg)}:")
      patterns.map: (label, pattern) =>
        budget.visit(pattern)
        val spec = pattern.specialize(head, matchedClasses)
        budget.visit(spec)
        val simp = spec.simplify
        log(dbg"• Label $label")
        log(dbg"  ‣ Expanded: ${spec.showDbg}")
        log(dbg"  ‣ Simplified: ${simp.showDbg}")
        (label, simp)
  
  private val labelMap: MutMap[Pat, Label] = MutMap()
  // A caller chooses the result layout before specialization can discard
  // alternatives. Keep that decision with the original label.
  private val bindingLabels = collection.mutable.BitSet.empty
  private val orderedLabels = collection.mutable.BitSet.empty
  
  private val multiMatchers: MutMap[(ResultMode, Set[Label]), Matcher] = MutMap.empty
  
  
  // A Boolean matcher can call a value-producing matcher to supply a
  // guard's bindings. Each request carries its own calling convention.
  // Labels are unordered for sharing, but emission follows the order of
  // the first request, including its fields and transformations.
  private val buildQueue: Queue[(Matcher, Ls[Pat], ResultMode)] = Queue.empty
  
  /** Build a matcher for one entry pattern, returning only newly generated
    * functions. Callers compiling several entry points with this compiler
    * must collect all returned implementations.
    */
  def buildMatcher(pattern: Pat, resultMode: ResultMode): MatcherGroup = scoped("ucs:compiler"):
    given ResultMode = resultMode
    val entryPoint = buildMultiMatcher(Iterator.single(pattern))
    val implementations = List.newBuilder[TermDefinition]
    while buildQueue.nonEmpty do
      budget.spend(1)
      val (matcher, patterns, mode) = buildQueue.dequeue()
      val body = buildMultiMatcherBody(patterns, matcher.input)(using mode)
      implementations += matcher.define(body)
    entryPoint -> implementations.result()
  
  /** Reuse or schedule a multi-matcher and return its callable symbol.
    * `buildMatcher` drains the queue and returns the generated functions. */
  def buildMultiMatcher(patterns: Iterator[Pat])(using mode: ResultMode): Matcher =
    val distinctPatterns = patterns.tapEach(budget.visit).distinct.toList
    val labels = distinctPatterns.iterator.map(_.label).toSet
    val key = mode -> labels
    multiMatchers.getOrElseUpdate(key, {
      val tpe = resultType(packLabels(labels), single = labels.sizeCompare(1) === 0)
      val f = Matcher(makeMultiMatcherName(distinctPatterns), tpe)
      buildQueue.enqueue((f, distinctPatterns, mode))
      f
    })
  
  /** Build the body of a multi-matcher function. The memoization is done by
   *  `buildMultiMatcher`. */
  private def buildMultiMatcherBody(patterns: Ls[Pat], scrutinee: VarSymbol)(using ResultMode): Term = trace(
    pre = s"buildMultiMatcherBody: ${
      patterns.iterator.map: pattern =>
        s"${pattern.showDbg} => ${labelMap(pattern)}"
      .mkString("{", ", ", "}")}"
  ):
    val expanded = patterns.map(p => (p.label, p.expand(Set.empty, budget)))
    // A recursive sequence must keep its enclosing transformations inside
    // the automaton. Otherwise the outer activation reads slots overwritten
    // by its recursive call. Dispatch strings once before all other heads.
    val strings = expanded.exists: (_, p) =>
      p.components.exists:
        case _: (Concat | CharClass) => true
        case _ => false
    // In (P ~ "," ~ List(P)) | P the same argument also occurs outside
    // the sequence. Keep both uses in one automaton if P can match only
    // strings. Other calls must stay separate, even for the same name.
    lazy val stringCalls =
      val calls = MutMap.empty[Identity[RuntimeCall], Bool]
      val seen = collection.mutable.Set.empty[Instantiation]
      def visit(p: Pat): Unit = p.components.foreach:
        case Concat(parts) => parts.foreach(visit)
        case Synonym(i) if seen.add(i) =>
          val body = summon[Context].get(i)
          budget.visit(body)
          visit(body)
        case call @ RuntimeCall(ctor: semantics.Pattern.Constructor) =>
          calls.getOrElseUpdate(Identity(call), StringRegion.stringOnlyAlternatives(ctor))
        case _ => ()
      expanded.foreach: (_, p) =>
        p.components.foreach:
          case sequence: Concat => visit(sequence)
          case _ => ()
      calls.withDefaultValue(false)
    val expandedPatterns = if !strings then expanded else expanded.map: (label, p) =>
      val other: ExPat = p.map:
        case _: (Concat | CharClass) | Literal(_: StrLit) => Never
        case call: RuntimeCall if stringCalls(Identity(call)) => Never
        case r: Range if r.domain.symbol is ctx.builtins.Str => Never
        case c: ClassLike if c.head.symbol is ctx.builtins.Str => Never
        case other => other
      label -> other.simplify
    val heads = expandedPatterns.iterator.flatMap((_, p) => p.heads).distinct.toList
    // A value can satisfy several heads, for example 1, Int and Num.
    // Dispatch on the most specific one and retain every predicate implied
    // by that test. Order the alternatives within a branch as in the source.
    val classes = heads.collect { case cls: ClassLikeHead => cls -> cls.toFlatPattern(N) }
    def impliedClasses(head: Head, test: FlatPattern): Set[ClassLikeHead] =
      classes.iterator.collect:
        case (cls, other) if cls == head || ucs.Normalization.compareCasePattern(test, other) => cls
      .toSet
    // Under single inheritance, each strictly more specific class matches
    // at least one more class head. Keep the sort stable for unrelated heads.
    val orderedClasses = classes.map((cls, test) => cls -> impliedClasses(cls, test)).sortBy(-_._2.size)
    // Dispatch on literals in source order before their more general classes.
    val literals = heads.iterator.collect:
      case lit: syntax.Literal => lit -> (if classes.isEmpty then Set.empty else impliedClasses(lit, FlatPattern.Lit(lit)))
    val ordered: Iterator[(Head, Set[ClassLikeHead])] = literals ++ orderedClasses
    // Allocate branches in dispatch order before the default, but accumulate
    // them in reverse order so they can be prepended to the default below.
    val branches = ordered.foldLeft(Ls.empty[Branch]): (branches, entry) =>
      val (head, matchedClasses) = entry
      val specialized = expandedPatterns.specializePatterns(S(head), matchedClasses)
      lazy val empty = (N: Opt[Ls[(LocalVarSymbol, Option[Loc])]], Map.empty[Ident, LocalVarSymbol])
      val (classFieldArguments, classFields) = head match
        case head: ClassLikeHead => head.symbol match
          case symbol: ClassSymbol => symbol.defn.getOrElse(lastWords(s"Missing definition for symbol `${symbol.nme}`.")).paramsOpt match
            case N => empty
            case S(params) =>
              val empty: (Ls[(LocalVarSymbol, Opt[Loc])], Map[Ident, LocalVarSymbol]) = (Nil, Map.empty)
              val (arguments, fields) = params.params.foldLeft(empty): (acc, param) =>
                val (argAcc, fieldAcc) = acc
                val fieldSymbol = TempSymbol(N, initErasedType = N, param.sym.nme)
                ((fieldSymbol, param.toLoc) :: argAcc, fieldAcc + (param.sym.id -> fieldSymbol))
              (S(arguments.reverse), fields)
          case _: ModuleOrObjectSymbol => empty
        case _: syntax.Literal => empty
      val consequent = Split.Else(multiMatcherBranch(specialized, scrutinee, classFields))
      Branch(scrutinee.safeRef, head.toFlatPattern(classFieldArguments), consequent) :: branches
    // Assemble the default branch.
    val default =
      val specialized = expandedPatterns.specializePatterns(N, Set.empty)
      Split.Else(multiMatcherBranch(specialized, scrutinee, Map.empty))
    // Make a split that tries all branches in order.
    val ordinary = branches.foldLeft(default: Split)((tail, branch) => branch ~: tail)
    val topmostSplit = if !strings then ordinary else
      val test = FlatPattern.ClassLike(ref(ctx.builtins.Str), ctx.builtins.Str, N, false)(Tree.Dummy)
      val stringPatterns = expanded.map: (label, p) =>
        val projected: SpPat = p.map:
          case region: (Concat | CharClass) => region
          case lit @ Literal(_: StrLit) => Concat(lit :: Nil)
          case c: ClassLike if c.head.symbol is ctx.builtins.Str => Wildcard
          case r: Range if r.domain.symbol is ctx.builtins.Str => r
          case call: RuntimeCall if stringCalls(Identity(call)) => Concat(call :: Nil)
          case other: (Guarded | RuntimeCall | Test) => other
          case _ => Never
        val fragment = projected.simplify
        // A singleton concatenation is transparent to values. Keep
        // ordered tests in the general matcher, outside the automaton.
        val region = if fragment == Never || fragment.components.exists:
            case _: (Guarded | RuntimeCall | Test) => true
            case _ => false
          then fragment else Concat(fragment :: Nil)
        label -> region
      val accepted = Split.Else(multiMatcherBranch(stringPatterns, scrutinee, Map.empty))
      Branch(scrutinee.safeRef, test, accepted) ~: ordinary
    log(dbg"Multi-matcher body:\n${topmostSplit.prettyPrint}")
    SynthIf(topmostSplit)
  
  // A constructor branch already provides its parameters. A wildcard
  // or a bare variable can use that input without a matcher result.
  // Structural fields without such a guarantee need a presence test.
  private def usesInput(pattern: Pat): Bool = pattern match
    case Wildcard | Rename(Wildcard, _) => true
    case _ => false

  def multiMatcherBranch(
      patterns: Ls[(Label, SpPat)],
      scrutinee: LocalVarSymbol,
      knownFields: Map[Ident, LocalVarSymbol]
  )(using ResultMode): Blk = trace(
    pre = s"multiMatcherBranch: scrutinee = ${scrutinee} | patterns = ${
      patterns.iterator.map: (label, pattern) =>
        s"${pattern.showDbg} => ${label}"
      .mkString("{", ", ", "}")}"
  ):
    val fields = patterns.iterator.flatMap((_, p) => p.fields).distinct.toList
    log(dbg"fields: ${fields.iterator.map(_.name).mkString("{", ", ", "}")}")
    val subPatternsByField = fields.flatMap: field =>
      patterns.foreach((_, pattern) => budget.visit(pattern))
      val requests = patterns.iterator.flatMap((_, p) => p.collectSubPatterns(field))
      val tests = if knownFields.contains(field) then requests.filterNot(usesInput) else requests
      val subPatterns = tests.toList
      Option.when(subPatterns.nonEmpty)(field -> subPatterns)
    // All requests for a field share one result layout. When no enclosing
    // structure rebuilds or exports bindings, only the tests can be observed.
    val namedMode =
      if isMatchOnly || subPatternsByField.nonEmpty && patterns.forall(_._2.testsFieldsOnly) then ResultMode.MatchOnly
      else summon[ResultMode]
    val named = Map.from(subPatternsByField.iterator.map: (field, subPatterns) =>
      field -> MatcherResult(field, subPatterns, knownFields.contains(field))(using namedMode))
    // Let bindings that bind the sub-scrutinee to the result of each matcher.
    val namedBindings = subPatternsByField.foldLeft(Ls.empty[Statement]): (statements, entry) =>
      val (field, subPatterns) = entry
      val subScrutinee = named(field)
      log(dbg"subPattern for field ${field.name}: ${
        subPatterns.iterator.map(_.showDbg).mkString("{", ", ", "}")}")
      val result = knownFields.get(field) match
        case S(fieldSymbol) => subScrutinee.matchField(fieldSymbol)
        case N =>
          // Check the presence of the field, and call the matcher if it exists.
          val fieldSymbol = TempSymbol(N, initErasedType = N, field.name)
          val fieldTest = FlatPattern.Record((field -> fieldSymbol) :: Nil)
          val consequent = Split.Else(subScrutinee.matchField(fieldSymbol))
          val branch = Branch(scrutinee.safeRef, fieldTest, consequent)
          SynthIf(branch ~: Split.Else(subScrutinee.default))
      DefineVar(subScrutinee.symbol, result)(N) :: LetDecl(subScrutinee.symbol, Nil)(N) :: statements
    val (bindings, subScrutinees) =
      matchTuples(patterns.iterator.flatMap((_, p) => p.tuples), scrutinee, namedBindings, named, knownFields)
    // For each pattern, we compile a split and bind the result to a variable.
    // An eager predicate contributes its own bit or zero to a packed result.
    val packed = patterns.tail.nonEmpty && packable(patterns.iterator.map(_._1))
    val z = (bindings, Nil: Ls[(Label, Term)])
    val (statements, resultTerms) = patterns.foldLeft(z):
      case ((stmts, results), (label, pattern)) =>
        softAssert(!eager || (!bindingLabels(label) && !orderedLabels(label)),
          "An eager field matcher cannot export bindings or run ordered tests")
        val suspendTest = patterns.tail.nonEmpty && orderedLabels(label)
        val tpe = if suspendTest then N else resultType(packed, single = true)
        val symbol = TempSymbol(N, initErasedType = tpe, label.asFieldName + "$")
        val makeSplit = completePattern(pattern, scrutinee, subScrutinees, Nil)
        val split = makeSplit(
          // Only exported aliases require a wrapper. These records and the
          // multi-label records never escape into user code, so avoid freezing them.
          makeConsequent = (output, bindings) => Split.Else:
            if packed then int(1 << label)
            else if isMatchOnly then bool(true)
            else if !bindingLabels(label) then output.use
            else Rcd(true, RcdField(str("output"), output.use) ::
              RcdField(str("bindings"), bindings.use) :: Nil),
          alternative = Split.Else(if packed then int(0) else failureValue))
        val test = if suspendTest then delayed(SynthIf(split)) else SynthIf(split)
        (DefineVar(symbol, test)(N) :: LetDecl(symbol, Nil)(N) :: stmts, (label, symbol.safeRef) :: results)
    // Materialize the matcher's final return value. Singleton matchers return
    // their only field directly. In a packed result each bit occurs once.
    val resultTerm = resultTerms match
      case (_, term) :: Nil => term
      case terms if packed => terms.iterator.map(_._2).reduceLeft: (a, b) =>
        app(State.builtinOpsMap("+").safeRef, tup(fld(a), fld(b)), "matched labels")
      case terms => Rcd(true, terms.reverseIterator.map: (label, term) =>
          RcdField(str(label.asFieldName), term)
        .toList)
    Blk(statements.reverse, resultTerm)
  
  import Pattern.*
  
  /** Represent things that can be used as expressions in consequents. */
  type Usable = LocalVarSymbol | Term
  
  extension (usable: Usable)
    def use: Term = usable match
      case symbol: LocalVarSymbol => symbol.safeRef
      case term: Term => term
  
  /** The bindings can be a `Term` or a `TempSymbol`. */
  type MakeConsequent = (output: Usable, bindings: Usable) => Split
  
  /** A function that makes a split in matcher functions. The first argument
   *  is the function that makes the innermost split. The second argument is the
   *  alternative split. Note that the alternative is not a fallback.
   */
  type MakeSplit = (makeConsequent: MakeConsequent, alternative: Split) => Split
  
  /** The results of matching the scrutinee's elements against the tuple alternatives of one
    * length. `matches` holds whether the scrutinee is a tuple of that length. `elements` has,
    * for each position, the result of the matcher that all these alternatives share. Each
    * element holds its matcher's failure value when `matches` is false: a scrutinee of another
    * shape has none of its elements read or transformed.
    */
  private final case class TupleResults(matches: VarSymbol, elements: Ls[MatcherResult])
  /** The sub-matcher results that the alternatives of one multi-matcher branch share: `named`
    * has one result for each class parameter or record field that an alternative tests, and
    * `tuples` has the fixed-length alternatives by arity. Spread alternatives
    * share a slot only for identical tests on the same part of the input.
    */
  private final case class FieldResults(
      originals: Map[Ident, LocalVarSymbol],
      named: Map[Ident, MatcherResult],
      tuples: Map[Int, TupleResults],
      spreadSlots: Map[(TuplePart, Label), TempSymbol]
  ):
    def component(field: Ident, pattern: Pat): Component =
      originals.get(field) match
        case S(input) if usesInput(pattern) => Original(input, pattern.symbols.headOption)
        case _ => named(field) -> pattern

  private enum TuplePart:
    case Element(index: Int)
    // A pattern can distinguish an array from a view of the same elements.
    // Only share a slice match between spreads of the same kind.
    case Slice(kind: SpreadKind, leading: Int, trailing: Int)

  /** List the inputs to the component matchers in source order. Negative
    * indices count back from the end, independently of the slice length.
    * A wildcard accepts any slice. Omit it unless the matcher rebuilds the
    * tuple, since computing the slice can take linear time.
    */
  private def testedParts(
      leading: Ls[Pat], kind: SpreadKind, middle: Pat, trailing: Ls[Pat], rebuild: Bool
  )(using ResultMode): Iterator[(TuplePart, Pat)] =
    val end = trailing.size
    val before = leading.iterator.zipWithIndex.map((p, i) => TuplePart.Element(i) -> p)
    val after = trailing.iterator.zipWithIndex.map((p, i) => TuplePart.Element(i - end) -> p)
    if skipsMiddle(middle, rebuild) then before ++ after
    else before ++ Iterator.single(TuplePart.Slice(kind, leading.size, end) -> middle) ++ after

  private def skipsMiddle(middle: Pat, rebuild: Bool)(using ResultMode): Bool = middle match
    case And(Nil) => isMatchOnly || !rebuild
    case _ => false

  /** Prepare tuple matchers and return their bindings in reverse emission order.
    * Fixed-length alternatives share a matcher per position and arity. With
    * spreads, different splits of the same input can overlap. Defer their
    * tests until the alternative reaches them, sharing repeated results.
    */
  private def matchTuples(
      tuples: Iterator[Tuple],
      scrutinee: LocalVarSymbol,
      bindings: Ls[Statement],
      named: Map[Ident, MatcherResult],
      originals: Map[Ident, LocalVarSymbol]
  )(using ResultMode): (Ls[Statement], FieldResults) =
    if !tuples.hasNext then return bindings -> FieldResults(originals, named, Map.empty, Map.empty)
    // Keep the first occurrence order of both arities and alternatives.
    val groups = collection.mutable.LinkedHashMap.empty[Int, collection.mutable.ListBuffer[Tuple]]
    lazy val seen = collection.mutable.HashSet.empty[(TuplePart, Label)]
    var spreadSlots = Map.empty[(TuplePart, Label), TempSymbol]
    var statements = bindings
    def bind(symbol: LocalVarSymbol, value: Term): Unit =
      statements = DefineVar(symbol, value)(N) :: LetDecl(symbol, Nil)(N) :: statements
    tuples.foreach:
      case tuple @ Tuple(leading, N, _) =>
        groups.getOrElseUpdate(leading.size, collection.mutable.ListBuffer.empty) += tuple
      case Tuple(leading, S((kind, middle, trailing)), rebuild) =>
        testedParts(leading, kind, middle, trailing, rebuild).foreach: (part, pattern) =>
          val key = part -> pattern.label
          // Two alternatives such as [...P, 0] and [...P, 1] may both
          // need P on the same slice. Repeating that recursive descent
          // on failure at every depth can take exponential time.
          if !seen.add(key) && !spreadSlots.contains(key) then
            val slot = TempSymbol(N, initErasedType = N, "tupleMatch")
            spreadSlots = spreadSlots.updated(key, slot)
            bind(slot, `null`)
    val results = groups.iterator.map: (size, group) =>
      // Check even the empty tuple. A numeric record field cannot establish
      // that the input is an indexable collection of the required length.
      val matches = VarSymbol(Ident(s"tupleOfSize$size"), erasedType = S(codegen.ErasedType.Bool), mut = false)
      val shape = FlatPattern.Tuple(size, false).withLoc(group.head.toLoc)
      bind(matches, SynthIf(Branch(scrutinee.safeRef, shape, Split.Else(bool(true))) ~: Split.Else(bool(false))))
      val columns = group.iterator.map(_.leading).toList.transpose
      val elements = columns.iterator.zipWithIndex.map: (patterns, index) =>
        val element = MatcherResult(Ident(s"element$index"), patterns, present = true)
        // Reading the element or running its transforms on a mismatched
        // tuple can throw or produce effects from an impossible alternative.
        val success = tempLet("element", callTupleGet(scrutinee.safeRef, index, s"tuple element $index")): input =>
          Split.Else(element.matchField(input))
        bind(element.symbol, SynthIf(Branch(matches.safeRef, success) ~: Split.Else(element.default)))
        element
      .toList
      size -> TupleResults(matches, elements)
    .toMap
    statements -> FieldResults(originals, named, results, spreadSlots)

  /** A component can supply the original field directly, select its label
    * from a precomputed result, or run a matcher when control reaches it.
    */
  private type Component = Original | (MatcherResult | Term, Pat)
  private final case class Original(input: LocalVarSymbol, alias: Opt[VarSymbol])

  private def selectedResult(field: MatcherResult | Term, pattern: Pat): (Pat, Term) = field match
    case field: MatcherResult =>
      val matched = field.matched(pattern)
      matched -> field.select(matched.label)
    case call: Term => pattern -> call

  /** Match one element or the whole middle slice after the enclosing shape
    * and all preceding components have matched. A recursive matcher may
    * diverge on a slice belonging to an unchosen alternative.
    */
  private def spreadResult(
      scrutinee: LocalVarSymbol, part: TuplePart, pattern: Pat, results: FieldResults
  )(using ResultMode): Term =
    val input = part match
      case TuplePart.Element(index) => callTupleGet(scrutinee.safeRef, index, s"tuple element $index")
      case TuplePart.Slice(kind, left, right) => callTupleSlice(scrutinee.safeRef, kind, left, right)
    val shared = results.spreadSlots.get(part -> pattern.label)
    val matcher = buildMultiMatcher(Iterator.single(pattern))(using fieldMode(shared.nonEmpty))
    val call = internalCall(matcher.ref, tup(fld(input)), "tuple component match")
    shared match
      case N => call
      case S(slot) =>
        // Both success and failure are non-null in each result mode. Keep
        // the slot local to this invocation, including for recursive calls.
        val compute = Blk(Term.Assgn(slot.safeRef, call) :: Nil, slot.safeRef)
        SynthIf(Branch(slot.safeRef, FlatPattern.Lit(UnitLit(true)), Split.Else(compute)) ~: Split.Else(slot.safeRef))

  /** In match-only mode, all selected field results must be true. */
  private def testFields(
      scrutinee: LocalVarSymbol,
      fields: Iterator[Component]
  )(using ResultMode): MakeSplit =
    val acceptAll: MakeSplit = (makeConsequent, _) => makeConsequent(scrutinee, rcd())
    fields.foldRight(acceptAll):
      case (_: Original, makeInnerSplit) => makeInnerSplit
      case ((field, pattern), makeInnerSplit) =>
        val (matched, target) = selectedResult(field, pattern)
        val label = matched.label
        val resultSymbol = TempSymbol(N, initErasedType = N, s"result$label$$")
        (makeConsequent, alternative) =>
          Split.Let(resultSymbol, target,
            Branch(resultSymbol.safeRef,
              makeInnerSplit(makeConsequent, Split.End)) ~: alternative)

  // Every successful alternative supplies the exported names. Its record
  // can also contain bindings local to that arm, such as a guard's inputs.
  // Keep the exports with the record so a field copy reads only those names.
  private final case class BindingGroup(record: LocalVarSymbol, exports: Ls[VarSymbol])
  private type Binding = RcdField | BindingGroup

  /** Combine field bindings in source order followed by the enclosing aliases.
    * The component list accumulates in reverse as the matcher visits fields.
    */
  private def mergeBindings(reversed: Ls[Binding], aliases: Ls[RcdField]): Term = reversed match
    case BindingGroup(record, _) :: Nil if aliases.isEmpty => record.safeRef
    case _ =>
      val fields = reversed.foldLeft(aliases: Ls[RcdField | RcdSpread]):
        case (tail, field: RcdField) => field :: tail
        case (tail, BindingGroup(record, exports)) =>
          // Bound the code per spread. Expanding a growing set of names
          // at every level of a nested match can generate quadratic code.
          if exports.lengthCompare(4) > 0 then
            RcdSpread(record.safeRef) :: tail
          else exports.foldRight(tail): (symbol, rest) =>
            // Copy each thunk without forcing an unused transformation.
            RcdField(str(symbol.name), entry(record.safeRef, symbol.name)) :: rest
      makeBindings(fields)

  /** Combine the results of field submatchers in source order. Keep the
    * original input when all fields preserve it, and rebuild once otherwise.
    */
  private def completeComponents(
      scrutinee: LocalVarSymbol,
      fields: Iterator[Component],
      aliases: Ls[VarSymbol],
      rebuildNeeded: Bool
  )(rebuild: Iterator[Term] => Term)(using ResultMode): MakeSplit =
    if isMatchOnly then testFields(scrutinee, fields)
    else
      val makeMakeSplit = fields.foldRight(
        (outputs: Ls[Term], bindings: Ls[Binding]) =>
          ((makeConsequent, alternative) =>
            log(dbg"current bindings: " + aliases.map(_.name).mkString("{", ", ", "}"))
            def finish(output: Usable): Split =
              val currentBindings = aliases.map:
                alias => RcdField(str(alias.name), output.use)
              makeConsequent(output, mergeBindings(bindings, currentBindings))
            if !rebuildNeeded then finish(preservedInput(scrutinee))
            else
              val output = buildOutput(rebuild(outputs.reverseIterator), aliases)
              // An alias and the match result must refer to the same rebuilt value.
              if aliases.isEmpty then finish(output)
              else tempLet("rebuilt", output)(finish)
          ): MakeSplit
      ):
        case (Original(input, alias), makeInnerSplit) => (outputs, bindings) =>
          val values = if rebuildNeeded then input.safeRef :: outputs else outputs
          alias match
            case N => makeInnerSplit(values, bindings)
            case S(name) =>
              val field = RcdField(str(name.name), preservedInput(input))
              makeInnerSplit(values, field :: bindings)
        case ((field, pattern), makeInnerSplit) =>
          val (matched, target) = selectedResult(field, pattern)
          val label = matched.label
          val resultSymbol = TempSymbol(N, initErasedType = N, s"result$label$$")
          val outputSymbol = TempSymbol(N, initErasedType = N, s"output$label$$")
          // A lifted alias and reconstruction both consume the component's
          // whole output. Nested aliases arrive in the submatcher's bindings.
          (outputFields: Ls[Term], bindings: Ls[Binding]) =>
            ((makeConsequent, alternative) =>
              val bindingsSymbol = TempSymbol(N, initErasedType = N, "bindings")
              val accumulatedBindings =
                if pattern.symbols.isEmpty then bindings
                else if matched isnt pattern then
                  RcdField(str(pattern.symbols.head.name), outputSymbol.safeRef) :: bindings
                else BindingGroup(bindingsSymbol, pattern.symbols) :: bindings
              val outputs =
                if !rebuildNeeded then outputFields
                else if eager then resultSymbol.safeRef :: outputFields
                else force(outputSymbol.safeRef) :: outputFields
              val innerSplit =
                makeInnerSplit(outputs, accumulatedBindings)
                  (makeConsequent, Split.End)
              val checked = field match
                case field: MatcherResult if field.testOnly =>
                  softAssert(!rebuildNeeded && pattern.symbols.isEmpty, "A field test cannot supply outputs")
                  Branch(resultSymbol.safeRef, innerSplit) ~: alternative
                // The tuple shape or constructor test guarantees these fields.
                // A missing structural field can fail even for a wildcard.
                // Without a branch here, later fields must reach the fallback directly.
                case m: MatcherResult if eager && m.present && pattern.isTotal(budget) => innerSplit ~~: alternative
                case _ if eager => onEagerMatch(resultSymbol, innerSplit, alternative)
                case _ => onMatch(resultSymbol, outputSymbol, Option.when(bindingLabels(label))(bindingsSymbol),
                  innerSplit, alternative)
              Split.Let(resultSymbol, target, checked)): MakeSplit
      makeMakeSplit(Nil, Nil)

  /** Keep only the outputs needed to bind the variables of a condition.
    * Each retained alias consumes its entire inner value. Elsewhere a
    * transformation, including one hidden in a synonym, is only a test.
    */
  private def forBindings(pattern: Pat, wanted: Set[VarSymbol]): Pat =
    def project(p: Pat): Pat = p match
      case Rename(inner, name) => if wanted.contains(name) then p else project(inner)
      case Extract(_, _, _) | Synonym(_) => Test(p)
      case And(ps) => And(ps.map(project))
      case Or(ps) => Or(ps.map(project))
      // Only retained aliases consume a whole output. Their subtrees
      // bypass projection above, so projected structures need no rebuild.
      case Tuple(leading, spread, _) =>
        val rest = spread.map: (kind, middle, trailing) =>
          (kind, project(middle), trailing.map(project))
        Tuple(leading.map(project), rest, rebuild = false).withLocOf(p)
      case ClassLike(head, args, _) =>
        ClassLike(head, args.map(_.map((id, field) => id -> project(field))), rebuild = false)
      case Record(entries = fields) => Record(fields.map((id, field) => id -> project(field)), rebuild = false)
      case g: Guarded =>
        // A nested guard needs its own inputs as well as the sites
        // supplying the enclosing condition's joins.
        val exports = g.exports.filter((_, outer) => wanted.contains(outer))
        val inputs = g.inputs.toSet ++ exports.iterator.map(_._1)
        g.copy(pattern = forBindings(g.pattern, inputs), exports = exports)
      case _ => p
    project(pattern)

  /** Test a condition on the bindings from one successful match. A false
    * condition rejects this whole alternative, including when the inner
    * pattern could have matched the input in more than one way.
    */
  private def completeGuard(
      guarded: Guarded, scrutinee: LocalVarSymbol, aliases: Ls[VarSymbol]
  )(using ResultMode): MakeSplit =
    // A predicate on a single alias can read the scrutinee directly when
    // the alias names the whole unchanged input. No binding record or
    // suspended output needs to cross the inner matcher boundary.
    def readsInput: Bool = guarded.pattern match
      case Rename(inner: Structured[?], name) => !inner.rebuild && guarded.inputs.forall(_ is name)
      case _ => false
    val mode = if isMatchOnly && (guarded.inputs.isEmpty || readsInput) then ResultMode.MatchOnly else ResultMode.Full
    val subject =
      if isMatchOnly && (mode is ResultMode.Full) then forBindings(guarded.pattern, guarded.inputs.toSet)
      else guarded.pattern
    val matcher = buildMultiMatcher(Iterator.single(subject))(using mode)
    (makeConsequent, alternative) =>
      // Finish the inner choice before testing the condition. Calling
      // the matcher here also keeps skipped guards out of field dispatch.
      val call = internalCall(matcher.ref, tup(fld(scrutinee.safeRef)), "guarded match")
      tempLet("guarded", call): result =>
        def check(condition: Term, success: Split): Split =
          tempLet("condition", condition): accepted =>
            Branch(accepted.safeRef, success) ~: Split.End
        // Clone the declarations and the condition together. References
        // to the pattern's symbols become local to this occurrence, while
        // captured names keep their original definitions.
        def condition(value: VarSymbol => Term): Term =
          val locals = guarded.inputs.flatMap: symbol =>
            LetDecl(symbol, Nil)(N) :: DefineVar(symbol, value(symbol))(N) :: Nil
          Blk(locals, guarded.guard).mkClone
        if mode is ResultMode.MatchOnly then
          Branch(result.safeRef, check(condition(_ => scrutinee.safeRef), makeConsequent(scrutinee, rcd()))) ~: alternative
        else
          val output = TempSymbol(N, initErasedType = N, "guardOutput")
          val bindings = TempSymbol(N, initErasedType = N, "guardBindings")
          def read(symbol: VarSymbol): Term = entry(bindings.safeRef, symbol.name)
          val success =
            if isMatchOnly then makeConsequent(scrutinee, rcd())
            else
              val fields = guarded.exports.map: (inner, outer) =>
                RcdField(str(outer.name), read(inner))
              val outer = aliases.map(s => RcdField(str(s.name), output.safeRef))
              makeConsequent(output, makeBindings(fields ::: outer))
          onMatch(result, output, Option.when(subject.symbols.nonEmpty)(bindings),
            check(condition(symbol => force(read(symbol))), success), alternative)

  /** Reuse a plain immutable node when every computed field agrees with
    * the original. A constructor with additional state, initialization code
    * or a parent constructor may do observable work even for equal fields.
    */
  private def rebuildClass(head: ClassLikeHead, input: LocalVarSymbol, fields: Iterator[Ident],
      originals: Map[Ident, LocalVarSymbol], arguments: Iterator[Term]): Term =
    def construct(values: Iterator[Term]): Term =
      `new`(Compiler.preservedReference(head.constructor), tup(values) :: Nil, s"rebuilt ${head.symbol.nme}")
    if !plainData(head) || config.target == CompilationTarget.Wasm then construct(arguments)
    else
      val names = fields.toList
      if !names.forall(originals.contains) then construct(arguments)
      else
        // Evaluate outputs once, left to right, inside the rebuild.
        // A subclass can satisfy the head but reconstruction discards its
        // extra fields. Check the prototype even when all arguments agree.
        val values = names.map(_ => TempSymbol(N, initErasedType = N, "field"))
        val bindings = values.flatMap: value =>
          LetDecl(value, Nil)(N) :: DefineVar(value, arguments.next())(N) :: Nil
        softAssert(!arguments.hasNext, "Each matched field contributes one constructor argument")
        val cls = new Term.NewSel(Compiler.preservedReference(head.constructor), Ident("class"), N)(FlowSymbol.synthSel("class"))
        cls.resolvedTargets = head.symbol :: Nil
        val prototype = internalCall(sel(ref(ctx.builtins.Object), "getPrototypeOf"),
          tup(fld(input.safeRef)), "matched prototype")
        val unchanged = names.lazyZip(values).foldRight[Split](Split.Else(prototype)):
          case ((name, value), next) =>
            val same = sameMatchValue(originals(name).safeRef, value.safeRef)
            plainTest(same, "sameField")(next)
        // A class prototype is never null. Join the failed checks here so
        // case-of-case cannot copy a wide constructor call into each arm.
        val candidate = SynthIf(unchanged ~~: Split.Else(`null`))
        val exact = app(State.builtinOpsMap("===").safeRef, tup(fld(candidate), fld(sel(cls, "prototype"))), "exact class")
        val reuse = plainTest(exact, "exactClass")(Split.Else(input.safeRef))
        Blk(bindings, SynthIf(reuse ~~: Split.Else(construct(values.iterator.map(_.safeRef)))))

  // A sole local alias already holds the suspended value. Forward it
  // directly, preserving the lookup for records supplied by other matchers.
  private def binding(record: Term, name: Str): Term = record match
    case Rcd(_, RcdField(Term.Lit(StrLit(key)), value, _) :: Nil) if key == name => value
    case _ => entry(record, name)

  private def completePattern(
      pattern: SpPat,
      scrutinee: LocalVarSymbol,
      subScrutinees: FieldResults,
      aliases: Ls[VarSymbol]
  )(using ResultMode): MakeSplit = trace(pre = s"completePattern: ${pattern.showDbg}"):
    budget.visit(pattern)
    val makeSplit = completePatternImpl(pattern, scrutinee, subScrutinees, aliases)
    (makeConsequent, alternative) =>
      // A conjunction can invoke a continuation once for each alternative.
      // Charge every invocation, not just construction of the closure: a
      // small pattern can otherwise emit exponentially many result branches.
      budget.visit(pattern)
      budget.spend(aliases.size.toLong)
      makeSplit(makeConsequent, alternative)

  private def completePatternImpl(
      pattern: SpPat,
      scrutinee: LocalVarSymbol,
      subScrutinees: FieldResults,
      aliases: Ls[VarSymbol]
  )(using ResultMode): MakeSplit =
    pattern match
    case region: (Concat | CharClass) =>
      // A sequence needs one global splitting decision. Treat it as an
      // atomic test so ordinary head specialization can keep surrounding
      // choices, guards and aliases in their source order.
      val (sequence, context) = new Instantiator(splitCompiler, stringPosition = true, expand = N)
        .stringRegion(region)
      val compiled = new StringCompiler(new PatternCompilationBudget)(using context)
        .compile(sequence, StringCompiler.Mode.Whole, region.diagnosticLoc)
      (makeConsequent, alternative) => compiled match
        case N => alternative
        case S(program) =>
          softAssert(!eager, "A string automaton produces suspended values")
          splitCompiler.runStringWhole(scrutinee.safeRef, program, !isMatchOnly, region.diagnosticLoc)(
            (output, slots) =>
              val bindings = if isMatchOnly then rcd() else makeBindings(
                aliases.map(a => RcdField(str(a.name), output.safeRef)) :::
                  slots.map((sym, value) => RcdField(str(sym.name), value.safeRef)))
              makeConsequent(output, bindings),
            alternative)
    case range: Range =>
      val success = completePattern(Wildcard, scrutinee, subScrutinees, aliases)
      (makeConsequent, alternative) =>
        makeRangeMembershipTest(scrutinee.safeRef, range.lower, range.upper, range.rightInclusive,
          success(makeConsequent, Split.End)) ~~: alternative
    case MatchedClassLike(head, fields, rebuild) =>
      val components = fields.iterator.map((field, pattern) => subScrutinees.component(field, pattern))
      completeComponents(scrutinee, components, aliases, rebuild): arguments =>
        rebuildClass(head, scrutinee, fields.keysIterator, subScrutinees.originals, arguments)
    case Tuple(leading, N, rebuild) =>
      val results = subScrutinees.tuples(leading.length)
      // The arity group supplies exactly one matcher result per position.
      val components = results.elements.iterator.zip(leading.iterator)
      val complete = completeComponents(scrutinee, components, aliases, rebuild)(values => tup(values))
      (makeConsequent, alternative) =>
        Branch(results.matches.safeRef, complete(makeConsequent, Split.End)) ~: alternative
    case tuple @ Tuple(leading, S((kind, middle, trailing)), rebuild) =>
      val components = testedParts(leading, kind, middle, trailing, rebuild).map: (part, pattern) =>
        spreadResult(scrutinee, part, pattern, subScrutinees) -> pattern
      val start = leading.size
      val complete = completeComponents(scrutinee, components, aliases, rebuild): values =>
        // The outputs place the middle at `start`, so they must include it.
        softAssert(!skipsMiddle(middle, rebuild), "Rebuilt a tuple output without its middle")
        spreadTupleOutput(values, start, kind)
      val shape = FlatPattern.Tuple(start + trailing.size, true).withLoc(tuple.toLoc)
      (makeConsequent, alternative) =>
        Branch(scrutinee.safeRef, shape, complete(makeConsequent, Split.End)) ~: alternative
    case Record(entries = fields) if fields.isEmpty =>
      // Nonempty records test object membership when reading their fields.
      // The empty pattern has no field reads to establish this condition.
      val success = completePattern(Wildcard, scrutinee, subScrutinees, aliases)
      (makeConsequent, alternative) =>
        Branch(scrutinee.safeRef, FlatPattern.Record(Nil), success(makeConsequent, Split.End)) ~: alternative
    case Record(fields, rebuild) =>
      val components = fields.iterator.map((field, pattern) => subScrutinees.component(field, pattern))
      completeComponents(scrutinee, components, aliases, rebuild): outputs =>
        recordOutput(fields.keysIterator, outputs)
    // The wildcard case always succeeds. Thus, the `alternative` is not used.
    case And(Nil) => (makeConsequent, _) =>
      if isMatchOnly then makeConsequent(scrutinee, rcd()) else
        val bindings = aliases.map:
          alias => RcdField(str(alias.name), preservedInput(scrutinee))
        makeConsequent(preservedInput(scrutinee), makeBindings(bindings))
    // The never case should always fail.
    case Or(Nil) => (_, alternative) => alternative
    // The disjunction case should check the result from each pattern in order.
    case Or(patterns) =>
      // Make those functions first so that symbols are allocated top-down.
      val functions = patterns.map:
        completePattern(_, scrutinee, subScrutinees, aliases)
      (makeConsequent, alternative) => functions.foldRight(alternative):
        case (makeSplit, innerSplit) => makeSplit(makeConsequent, innerSplit)
    // A specialized first conjunct can accept unconditionally and discard
    // its alternative (e.g. Str after a string test). A later conjunct can
    // still fail, so append the fallback to the entire conjunction.
    case And(patterns) if isMatchOnly =>
      val functions = patterns.map:
        completePattern(_, scrutinee, subScrutinees, Nil)
      val acceptAll: MakeSplit = (makeConsequent, _) => makeConsequent(scrutinee, rcd())
      functions.foldRight(acceptAll):
        case (makeSplit, makeInnerSplit) =>
        (makeConsequent, alternative) => makeSplit(
          makeConsequent = (_output, _bindings) =>
            makeInnerSplit(makeConsequent, Split.End),
          alternative = Split.End) ~~: alternative
    case And(patterns) =>
      val functions = patterns.map: pattern =>
        pattern -> completePattern(pattern, scrutinee, subScrutinees, Nil)
      val makeMakeSplit = functions.foldRight(
        (allOutputs: Ls[Usable], allBindings: Ls[Usable]) => (
          (makeConsequent, alternative) =>
            // Here, we need to make a tuple of all output values of patterns.
            // Then we merge the bindings of all patterns.
            val outputSymbol = TempSymbol(N, initErasedType = N, "combinedOutput")
            val outputTerm = buildOutput(tup(allOutputs.reverseIterator.map(output => force(output.use))), aliases)
            val bindingsSymbol = TempSymbol(N, initErasedType = N, "combinedBindings")
            // An outer alias captures the combined output. Passing it to
            // the conjuncts would give two bindings with the same name.
            val current = aliases.map(alias => RcdField(str(alias.name), outputSymbol.safeRef))
            val bindingsTerm = makeBindings(allBindings.foldLeft(current: Ls[RcdField | RcdSpread]):
              (fields, binding) => RcdSpread(binding.use) :: fields)
            splitLet(outputSymbol, outputTerm) <|:
              splitLet(bindingsSymbol, bindingsTerm) <|:
                makeConsequent(outputSymbol, bindingsSymbol)
        ): MakeSplit
      ):
        case ((pattern, makeSplit), makeInnerMakeSplit) =>
          (accOutputs: Ls[Usable], accBindings: Ls[Usable]) => (
            (makeConsequent, alternative) => makeSplit(
              // Get the output and bindings of the current pattern.
              makeConsequent = (output, bindings) =>
                val nextBindings =
                  if pattern.symbols.nonEmpty then
                    bindings :: accBindings
                  else
                    accBindings
                makeInnerMakeSplit(output :: accOutputs, nextBindings)
                  (makeConsequent, Split.End),
              alternative = Split.End) ~~: alternative
          ): MakeSplit
      makeMakeSplit(Nil, Nil)
    case Not(pattern) => (_, _) =>
      // TODO: Think about how to handle negation patterns.
      error(msg"Negation patterns are not supported yet." -> pattern.toLoc)
      Split.Else(bool(false))
    case Rename(pattern, name) =>
      completePattern(pattern, scrutinee, subScrutinees,
        if isMatchOnly then Nil else name :: aliases)
    case Test(inner) =>
      val matcher = buildMultiMatcher(Iterator.single(inner))(using ResultMode.MatchOnly)
      (makeConsequent, alternative) =>
        val call = internalCall(matcher.ref, tup(fld(scrutinee.safeRef)), "component test")
        tempLet("accepted", call): result =>
          val output = if isMatchOnly then scrutinee.safeRef else preservedInput(scrutinee)
          Branch(result.safeRef, makeConsequent(output, rcd())) ~: alternative
    case RuntimeCall(ctor: semantics.Pattern.Constructor) => (makeConsequent, alternative) =>
      val input = SplitCompiler.SymbolScrut(scrutinee)
      splitCompiler.makeMatchSplit(input, ctor, !isMatchOnly)(
        (output, _) =>
          if isMatchOnly then makeConsequent(scrutinee, rcd())
          else tempLet("matched", splitCompiler.suspend(output, needsCache(aliases))): result =>
            makeConsequent(result, makeBindings(aliases.map(a => RcdField(str(a.name), result.safeRef)))),
        alternative)
    case RuntimeCall(symbol: VarSymbol) => (makeConsequent, alternative) =>
      val call = splitCompiler.parameterMatch(symbol.safeRef, SplitCompiler.SymbolScrut(scrutinee), prefix = false)
      tempLet("argumentMatch", call): result =>
        val raw = TempSymbol(N, initErasedType = N, "argumentOutput")
        val success =
          if isMatchOnly then makeConsequent(scrutinee, rcd())
          else if !needsCache(aliases) then makeConsequent(raw, rcd())
          else
            // The worker transfers its output to one consumer. A field
            // matcher can share it across labels and enclosing aliases.
            tempLet("shared", memoize(raw.safeRef)): output =>
              makeConsequent(output, makeBindings(aliases.map(a => RcdField(str(a.name), output.safeRef))))
        Branch(result.safeRef, matchSuccessPattern(S(raw :: Nil)), success) ~: alternative
    case guarded: Guarded => completeGuard(guarded, scrutinee, aliases)
    case Extract(pattern, Nil, term: Term.Lit) if eager =>
      val inner = completePattern(pattern, scrutinee, subScrutinees, Nil)
      (makeConsequent, alternative) => inner((_, _) => makeConsequent(term.mkClone, rcd()), alternative)
    case Extract(pattern, (source, parameter) :: Nil, Term.SimpleRef(target)) if !isMatchOnly && (target is parameter) =>
      // In `P as x => x` the binding already holds a reusable suspended
      // output. Forward it without forcing it or suspending it a second time.
      val inner = completePattern(pattern, scrutinee, subScrutinees, Nil)
      (makeConsequent, alternative) => inner(
        (_, bindings) => tempLet("projected", binding(bindings.use, source.name)): result =>
          makeConsequent(result, makeBindings(aliases.map(a => RcdField(str(a.name), result.safeRef)))),
        alternative)
    case Extract(pattern, used, term) =>
      if isMatchOnly then
        completePattern(pattern, scrutinee, subScrutinees, Nil)
      else
        // Define the transformation once outside its input pattern's
        // alternatives. If it reads no bindings, it is itself a thunk.
        val transformSymbol = TempSymbol(N, initErasedType = N, "transform")
        val bindingsSymbol = VarSymbol(Ident("args"), erasedType = N, mut = false)
        val params = if used.isEmpty then paramList() else paramList(param(bindingsSymbol))
        // The bindings record can contain more fields than the transformation
        // consumes. A declared extraction projects only its own parameters.
        // With one input, the caller can pass its value directly. The
        // memoizer can force the binding's own thunk on first demand.
        val single = used match
          case (source, _) :: Nil => S(source)
          case _ => N
        val letBindings = used.flatMap: (symbol, termSymbol) =>
          val value = if single.isDefined then bindingsSymbol.safeRef else force(entry(bindingsSymbol.safeRef, symbol.name))
          LetDecl(termSymbol, Nil)(N) :: DefineVar(termSymbol, value)(N) :: Nil
        val makeSplit = completePattern(pattern, scrutinee, subScrutinees, Nil)
        (makeConsequent, alternative) => Split.Let(
          sym = transformSymbol,
          term = Term.erasedLambda(params, Blk(letBindings, term), N).mkClone,
          tail = makeSplit(
            makeConsequent = (_, bindings) =>
              // A literal is already a value. Every other transformation
              // can be shared by the output and aliases in outer patterns.
              val transform = transformSymbol.safeRef
              def input(source: VarSymbol) = binding(bindings.use, source.name)
              val result =
                if used.isEmpty then
                  if !needsCache(aliases) || term.isInstanceOf[Term.Lit] then transform
                  else memoize(transform)
                else if needsCache(aliases) then
                  val arg = single.fold(thunk(bindings.use))(input)
                  internalCall(State.patternHelpers.memoizeTransform.safeRef,
                    tup(fld(transform), fld(arg)), "memoize pattern transformation")
                else
                  val arg = single.fold(bindings.use)(source => force(input(source)))
                  thunk(internalCall(transform, tup(fld(arg)), "pattern transformation"))
              val resultSymbol = TempSymbol(N, initErasedType = N, "transformResult")
              val currentBindings = makeBindings(aliases.map:
                alias => RcdField(str(alias.name), resultSymbol.safeRef))
              Split.Let(resultSymbol, result, makeConsequent(resultSymbol, currentBindings)),
            alternative = alternative))
  
  /** Make a human-readable name for patterns that only have class patterns. If
   *  the patterns are too complicated, we just use the counter. */
  def makeMultiMatcherName(patterns: Ls[Pat]): Str =
    "matcher" +
    patterns.iterator.mapOption(_.shortName()).fold(multiMatchers.size.toString):
      _.reverse.mkString("__", "_", "")
    + "$"

object Compiler:
  type Label = Int

  /** Full and Once return false or a suspended output, paired with suspended
    * bindings when needed. In Once the caller consumes the output at most
    * once. Aliases can share it in either mode. Eager returns a value or
    * the private failure marker. A test returns a Boolean.
    */
  enum ResultMode:
    case Full, Once, Eager, MatchOnly
  
  /** An entry point and the local functions newly generated for it. */
  type MatcherGroup = (Matcher, Ls[TermDefinition])

  /** A local matcher function that other matchers can call before its body
    * has been built. All matchers take one input and return one result.
    */
  final class Matcher(name: Str, resultType: Opt[ErasedValueType])(using State):
    // Give recursive calls a known target. A lambda assigned to a local
    // would capture that local, so lifting would call through the closure.
    val input = VarSymbol(Ident("input"), erasedType = N, mut = false)
    private val member = BlockMemberSymbol(name, Nil, nameIsMeaningful = false)
    private val symbol = new TermSymbol(syntax.Fun, N, Ident(name),
      S(ErasedFuncSignature.Signature((N :: Nil) :: Nil, ErasedResult.Direct(resultType))))
    member.tsym = S(symbol)

    def ref: Term.MemberRef =
      val result = new Term.MemberRef(member)(N, FlowSymbol.memSym(member))
      result.resolvedTargets = symbol :: Nil
      result

    def define(body: Term): TermDefinition =
      val params = PlainParamList(Param.simple(input) :: Nil)(N)
      val definition = TermDefinition(syntax.Fun, member, symbol, params :: Nil, Nil, N, N, S(body),
        TermDefFlags.empty, Modulefulness.none, Annot.Private :: Annot.Internal :: Nil, N)(N, N, N)
      symbol.defn = S(definition)
      member.complete()
      definition
  
  /** Clone a source-level constructor reference for insertion into synthesized
    * matcher code, preserving the path chosen by source resolution.
    */
  def preservedReference(term: Term)(using State, codegen.Erasure): Term =
    term.mkClone
  
  import Pattern.*
  
  /** Can every field matcher return its value before the enclosing match
    * succeeds? Restrict speculative work to literal results and construction
    * with no user code. A guard, alias or arbitrary transformation needs
    * the suspended convention throughout its matcher graph.
    */
  private[ups] def canEvaluateEagerly(pattern: Pat)(using Context, Raise, codegen.Erasure): Bool =
    lazy val seen = collection.mutable.HashSet.empty[Instantiation]
    def loop(p: Pat): Bool = p match
      case And(Nil) | _: Literal | _: Range => true
      case Or(ps) => ps.forall(loop)
      case Synonym(key) => !seen.add(key) || loop(summon[Context].get(key))
      case Extract(inner, Nil, _: Term.Lit) => loop(inner)
      case ClassLike(head, args, rebuild) =>
        (!rebuild || plainData(head)) && args.forall(_.valuesIterator.forall(loop))
      case Tuple(fields, N, _) => fields.forall(loop)
      case _ => false
    loop(pattern)

  private[ups] def plainData(head: ClassLikeHead)(using codegen.Erasure): Bool =
    // ADT constructors extend the enclosing data class. Its implicit
    // super() is harmless only if the base adds no state or initialization.
    def emptyBase(parent: Term.New): Bool =
      parent.args.isEmpty && parent.rft.isEmpty &&
        parent.cls.resolvedSym.flatMap(_.asCls).flatMap(_.defn).exists: base =>
          base.isData.nonEmpty && base.ext.isEmpty && base.paramsOpt.isEmpty && base.auxParams.isEmpty &&
            base.body.nonMethods.isEmpty && base.body.blk.res.isInstanceOf[Term.OmittedResult]
    head.symbol.asCls.flatMap(_.defn).exists: cls =>
      cls.isData.nonEmpty && cls.ext.forall(emptyBase) && cls.auxParams.isEmpty &&
        cls.paramsOpt.exists: params =>
          params.variadic.isEmpty && params.params.forall(p => p.flags.isVal && !p.flags.mut) &&
            cls.body.nonMethods.size == params.params.size && cls.body.blk.res.isInstanceOf[Term.OmittedResult]

  extension [X](xs: Iterator[X])
    /** Apply a function to each element of the iterator. If any of the calls
     *  returns `None`, then the whole function returns `None`. */
    def mapOption[Y](f: X => Opt[Y]): Opt[Ls[Y]] =
      xs.foldLeft(S(Nil): Opt[Ls[Y]]):
        case (S(acc), x) => f(x) match
          case S(y) => S(y :: acc)
          case N => N
        case (N, _) => N
  
  /** Canadian Syllabics Pa */
  val FAKE_LEFT_ANGLE = "ᐸ"
  /** Canadian Syllabics Na */
  val FAKE_RIGHT_ANGLE = "ᐳ"
  
  // I learned the characters above from Go's trick:
  // https://news.ycombinator.com/item?id=14276891
  // and I introduced more symbols by following the trick.
  
  /** Katakana-Hiragana Prolonged Sound Mark */
  val FAKE_MINUS = "ー"
  /** Lisu Letter Ta */
  val FAKE_TOP = "ꓔ"
  /** Lisu Letter Tha */
  val FAKE_BOTTOM = "ꓕ"
  /** Lisu Letter Tone Na Po */
  val FAKE_COMMA = "ꓹ"
  /** Modifier Letter Left Half Ring */
  val FAKE_LEFT_PAREN = "ʿ"
  /** Modifier Letter Right Half Ring */
  val FAKE_RIGHT_PAREN = "ʾ"
  /** Latin Letter Lateral Click */
  val FAKE_BAR = "ǁ"
  
  extension (pattern: Pat)
    /** Make a human-readable short name using Unicode letters, which are
     *  allowed in in identifiers in the generated code, for patterns. */
    def shortName(prec: Int = 0): Opt[Str] = pattern match
      case Literal(IntLit(n)) => S((if n < 0 then FAKE_MINUS else "") + n.toString)
      case Literal(StrLit(s)) => S(s"str${s.length}")
      case Literal(UnitLit(true)) => S("null")
      case Literal(UnitLit(false)) => S("undefined")
      case ClassLike(head, arguments, _) => arguments.fold(S(head.symbol.nme)): arguments =>
        arguments.iterator.mapOption:
          case (_, pat) => pat.shortName(0)
        .map(_.reverse.mkString(head.symbol.nme + FAKE_LEFT_PAREN, FAKE_COMMA, FAKE_RIGHT_PAREN))
      case MatchedClassLike(head, entries, _) =>
        entries.iterator.mapOption:
          case (_, pat) => pat.shortName(0)
        .map(_.reverse.mkString(head.symbol.nme + FAKE_LEFT_PAREN, FAKE_COMMA, FAKE_RIGHT_PAREN))
      case Synonym(Instantiation(symbol, patterns, _)) =>
        if patterns.isEmpty then S(symbol.nme) else
          patterns.iterator.mapOption(_.shortName(0)).map:
            _.reverse.mkString(symbol.nme + FAKE_LEFT_ANGLE, FAKE_COMMA, FAKE_RIGHT_ANGLE)
      case Or(Nil) => S(FAKE_BOTTOM)
      case Or(patterns) => patterns.iterator.mapOption(_.shortName(1)).map:
        _.reverse.mkString(
          if prec > 0 then FAKE_LEFT_PAREN else "",
          FAKE_BAR,
          if prec > 0 then FAKE_RIGHT_PAREN else "")
      case And(Nil) => S(FAKE_TOP)
      case _ => N
