package hkmc2
package semantics
package ups


import hkmc2.utils.*, shorthands.*

import syntax.{Keyword, LetBind, SpreadKind, Tree}, Tree.{BoolLit, DecLit, Ident, IntLit, StrLit, UnitLit}
import Term.{Blk, Rcd, SynthIf}
import Pattern.{Instantiation, Head}
import Elaborator.{Ctx, State, ctx}, utils.TL
import ucs.{TermSynthesizer, FlatPattern, safeRef}
import Message.MessageContext, ucs.error

import collection.mutable.{Queue, Map as MutMap}, collection.immutable.{Set, Map}

/** The compiler for pattern definitions. It compiles instantiated patterns into
  * a few matcher functions. Each matcher function matches a set of patterns
  * and returns a record that contains the results of each pattern.
  */
class Compiler(using Context)(using codegen.Erasure)(using tl: TL)(using Ctx, State, Raise) extends TermSynthesizer:
  import Compiler.*, tl.*
  import Pattern.*

  /** A previously-computed matcher result for one field of the current
    * multi-matcher. In full mode the value also carries the original field
    * input, which is needed when a successful field pattern preserves its
    * scrutinee. Match-only mode never consumes that input, so it stores the
    * submatcher result directly.
    */
  private final case class MatcherResult(symbol: VarSymbol, labels: Set[Label]):
    private def result(using ResultMode): Term =
      if isMatchOnly then symbol.safeRef else sel(symbol.safeRef, "result")
    def input(using ResultMode): Term =
      softAssert(!isMatchOnly,
        "Match-only field matcher results should not expose their input.")
      sel(symbol.safeRef, "input")
    /** Read the result for one label from this matcher result, abstracting over
      * the singleton direct-return optimization.
      */
    def select(label: Label)(using ResultMode): Term =
      if labels.sizeCompare(1) === 0 then result
      else sel(result, label.asFieldName)
    /** Produce the default failure value for this matcher result with the same
      * shape that a successful submatcher call would have produced.
      */
    def default(using ResultMode): Term = matcherResult(`null`,
      if labels.sizeCompare(1) === 0 then emptyMatchResult("empty")
      else Rcd(false, labels.toList.sorted.map: label =>
        RcdField(str(label.asFieldName), emptyMatchResult("empty"))))
  
  /** Make a match result record containing `input` and `result` fields. */
  private def matcherResult(input: => Term, result: => Term)(using ResultMode): Term =
    if isMatchOnly then result
    else rcd(RcdField(str("input"), input), RcdField(str("result"), result))

  /** Apply the sub-matcher `matcher` to `input`, the value of one field or tuple element of the
    * scrutinee, and make the value that a `MatcherResult` reads: what the sub-matcher returns
    * and, except in match-only mode, `input` itself, which the patterns that return the field
    * unchanged need.
    */
  private def matchField(matcher: LocalVarSymbol, input: LocalVarSymbol)(using ResultMode): Term =
    matcherResult(input.safeRef, app(matcher.safeRef, tup(fld(input.safeRef)), "result"))
  
  private def bool(value: Bool): Term = Term.Lit(BoolLit(value))
  
  private def isMatchOnly(using mode: ResultMode): Bool = mode is ResultMode.MatchOnly
  
  private def emptyMatchResult(reason: Str)(using mode: ResultMode): Term =
    if isMatchOnly then bool(false) else makeMatchFailure(str(reason))
  
  private def nullifyEmptyBindings(bindings: Term): Term = bindings match
    case Rcd(false, Nil) => `null`
    case bindings => bindings
  
  extension (label: Label)
    /** This decides the the field name of each label in the match record. */
    def asFieldName: Str = s"p_$label"
  
  extension (pattern: Pat)
    /** Get or create a label for the pattern. */
    def label: Label = labelMap.getOrElseUpdate(pattern, labelMap.size)
  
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
        val spec = pattern.specialize(head, matchedClasses)
        val simp = spec.simplify
        log(dbg"• Label $label")
        log(dbg"  ‣ Expanded: ${spec.showDbg}")
        log(dbg"  ‣ Simplified: ${simp.showDbg}")
        (label, simp)
  
  private val labelMap: MutMap[Pat, Label] = MutMap()
  
  private val multiMatchers: MutMap[(ResultMode, Set[Label]), LocalVarSymbol] = MutMap.empty
  
  
  // A Boolean matcher can call a value-producing matcher to supply a
  // guard's bindings. Each request carries its own calling convention.
  // Labels are unordered for sharing, but emission follows the order of
  // the first request, including its fields and transformations.
  private val buildQueue: Queue[(LocalVarSymbol, Ls[Pat], ResultMode)] = Queue.empty
  
  /** Build a matcher for one entry pattern, returning only newly generated
    * functions. Callers compiling several entry points with this compiler
    * must collect all returned implementations.
    */
  def buildMatcher(pattern: Pat, resultMode: ResultMode): (LocalVarSymbol, Ls[Implementation]) = scoped("ucs:compiler"):
    given ResultMode = resultMode
    val entryPointSymbol = buildMultiMatcher(Iterator.single(pattern))
    val implementations = List.newBuilder[Implementation]
    while buildQueue.nonEmpty do
      val (symbol, patterns, mode) = buildQueue.dequeue()
      val (paramList, term) = buildMultiMatcherBody(patterns)(using mode)
      implementations += ((symbol, paramList, term))
    entryPointSymbol -> implementations.result()
  
  /** Reuse or schedule a multi-matcher and return its callable symbol.
    * `buildMatcher` drains the queue and returns the generated functions. */
  def buildMultiMatcher(patterns: Iterator[Pat])(using mode: ResultMode): LocalVarSymbol =
    val distinctPatterns = patterns.distinct.toList
    val key = mode -> distinctPatterns.iterator.map(_.label).toSet
    multiMatchers.getOrElseUpdate(key, {
      val f = TempSymbol(N, initErasedType = N, makeMultiMatcherName(distinctPatterns))
      buildQueue.enqueue((f, distinctPatterns, mode))
      f
    })
  
  /** Build the body of a multi-matcher function. The memoization is done by
   *  `buildMultiMatcher`. */
  def buildMultiMatcherBody(patterns: Ls[Pat])(using ResultMode): (ParamList, Term) = trace(
    pre = s"buildMultiMatcherBody: ${
      patterns.iterator.map: pattern =>
        s"${pattern.showDbg} => ${pattern.label}"
      .mkString("{", ", ", "}")}"
  ):
    val expandedPatterns = patterns.map(p => (p.label, p.expand(Set.empty)))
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
    // This is the parameter of the current multi-matcher.
    val scrutinee = VarSymbol(Ident("input"), erasedType = N, mut = false)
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
    val topmostSplit = branches.foldLeft(default: Split)((tail, branch) => branch ~: tail)
    val bodyTerm = SynthIf(topmostSplit)
    log(dbg"Multi-matcher body:\n${topmostSplit.prettyPrint}")
    (paramList(param(scrutinee)), bodyTerm)
  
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
    val subPatternsByField = fields.map: field =>
      field -> patterns.iterator.flatMap((_, p) => p.collectSubPatterns(field)).toList
    val named = Map.from(subPatternsByField.iterator.map: (field, subPatterns) =>
      field -> MatcherResult(VarSymbol(field, erasedType = N, mut = false), subPatterns.iterator.map(_.label).toSet))
    // Let bindings that bind the sub-scrutinee to the result of each matcher.
    val namedBindings = subPatternsByField.foldLeft(Ls.empty[Statement]): (statements, entry) =>
      val (field, subPatterns) = entry
      val subScrutinee = named(field)
      log(dbg"subPattern for field ${field.name}: ${
        subPatterns.iterator.map(_.showDbg).mkString("{", ", ", "}")}")
      val subMatcherSymbol = buildMultiMatcher(subPatterns.iterator)
      val result = knownFields.get(field) match
        case S(fieldSymbol) => matchField(subMatcherSymbol, fieldSymbol)
        case N =>
          // Check the presence of the field, and call the matcher if it exists.
          val fieldSymbol = TempSymbol(N, initErasedType = N, field.name)
          val fieldTest = FlatPattern.Record((field -> fieldSymbol) :: Nil)
          val consequent = Split.Else(matchField(subMatcherSymbol, fieldSymbol))
          val branch = Branch(scrutinee.safeRef, fieldTest, consequent)
          SynthIf(branch ~: Split.Else(subScrutinee.default))
      DefineVar(subScrutinee.symbol, result)(N) :: LetDecl(subScrutinee.symbol, Nil)(N) :: statements
    val (bindings, subScrutinees) =
      matchTuples(patterns.iterator.flatMap((_, p) => p.tuples), scrutinee, namedBindings, named)
    // For each pattern, we compile a split and bind the result to a variable.
    // The variable will be a field of the output record.
    val z = (bindings, Nil: Ls[(Label, Term)])
    val (statements, resultTerms) = patterns.foldLeft(z):
      case ((stmts, results), (label, pattern)) =>
        val symbol = TempSymbol(N, initErasedType = N, label.asFieldName + "$")
        val makeSplit = completePattern(pattern, scrutinee, subScrutinees, Nil)
        val split = makeSplit(
          // There is no topmost transform here, so we emit the direct success
          // value: `MatchSuccess` in full mode, `true` in match-only mode.
          makeConsequent = (outputSymbol, bindings) => Split.Else:
            if isMatchOnly then bool(true)
            else makeMatchSuccess(outputSymbol.use, nullifyEmptyBindings(bindings.use)),
          alternative = Split.Else(emptyMatchResult("topmost")))
        val test = SynthIf(split)
        (DefineVar(symbol, test)(N) :: LetDecl(symbol, Nil)(N) :: stmts, (label, symbol.safeRef) :: results)
    // Materialize the matcher's final return value. Singleton matchers return
    // their only field directly; multi-label matchers still return a record.
    val resultTerm = resultTerms match
      case (_, term) :: Nil => term
      case terms => Rcd(false, terms.reverseIterator.map: (label, term) =>
          RcdField(str(label.asFieldName), term)
        .toList)
    // Lastly, we return the matcher result, directly for singleton matchers
    // and as a record otherwise.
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
  
  /** Create the innermost `Else` split based on whether we have a transform
   *  term or not.
   *  @param output The default output of the pattern. It will not be evaluated
   *                if there is a transform term.
   */
  private def completeMatchSuccess(
    transformOpt: Opt[TempSymbol],
    output: => Term,
    bindings: => Term
  ): Split = transformOpt match
    // If no transform is provided, we just return the current scrutinee and
    // the bindings through `MatchSuccess`.
    case N => Split.Else:
      makeMatchSuccess(output, nullifyEmptyBindings(bindings))
    case S(transform) =>
      val resultSymbol = TempSymbol(N, initErasedType = N, "transformResult")
      val bindingsTerm = nullifyEmptyBindings(bindings)
      val transformTerm = app(transform.safeRef, tup(fld(bindingsTerm)), "the transform's result")
      Split.Let(resultSymbol, transformTerm, Split.Else(
        makeMatchSuccess(resultSymbol.safeRef)))
  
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
      named: Map[Ident, MatcherResult],
      tuples: Map[Int, TupleResults],
      spreadSlots: Map[(TuplePart, Label), TempSymbol]
  )

  private enum TuplePart:
    case Element(index: Int)
    // A pattern can distinguish an array from a view of the same elements.
    // Only share a slice match between spreads of the same kind.
    case Slice(kind: SpreadKind, leading: Int, trailing: Int)

  /** List the inputs to the component matchers in source order. Negative
    * indices count back from the end, independently of the slice length.
    */
  private def spreadParts(
      leading: Ls[Pat], kind: SpreadKind, middle: Pat, trailing: Ls[Pat]
  ): Iterator[(TuplePart, Pat)] =
    val end = trailing.size
    val before = leading.iterator.zipWithIndex.map((p, i) => TuplePart.Element(i) -> p)
    val slice = TuplePart.Slice(kind, leading.size, end) -> middle
    val after = trailing.iterator.zipWithIndex.map((p, i) => TuplePart.Element(i - end) -> p)
    before ++ Iterator.single(slice) ++ after

  /** List the parts of a tuple that a match tests, as `spreadParts` does, except a wildcard middle that
    * the output does not need. A wildcard accepts any slice, and only a rebuilt output reads its value:
    * omitting it spares the match the slice, which can take linear time.
    */
  private def testedParts(
      leading: Ls[Pat], kind: SpreadKind, middle: Pat, trailing: Ls[Pat]
  )(using ResultMode): Iterator[(TuplePart, Pat)] =
    val parts = spreadParts(leading, kind, middle, trailing)
    if skipsMiddle(leading, middle, trailing) then parts.filter:
      case (_: TuplePart.Slice, _) => false
      case _ => true
    else parts

  /** Whether a match of a tuple with these parts omits the wildcard `middle` (see `testedParts`). The output
    * of the match is rebuilt only if a component's output can differ from its input (see `completeComponents`).
    */
  private def skipsMiddle(leading: Ls[Pat], middle: Pat, trailing: Ls[Pat])(using ResultMode): Bool =
    middle match
      case And(Nil) => isMatchOnly || (leading.iterator ++ trailing.iterator).forall(_.preservesOriginalScrutinee)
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
      named: Map[Ident, MatcherResult]
  )(using ResultMode): (Ls[Statement], FieldResults) =
    if !tuples.hasNext then return bindings -> FieldResults(named, Map.empty, Map.empty)
    // Keep the first occurrence order of both arities and alternatives.
    val groups = collection.mutable.LinkedHashMap.empty[Int, collection.mutable.ListBuffer[Tuple]]
    lazy val seen = collection.mutable.HashSet.empty[(TuplePart, Label)]
    var spreadSlots = Map.empty[(TuplePart, Label), TempSymbol]
    var statements = bindings
    def bind(symbol: LocalVarSymbol, value: Term): Unit =
      statements = DefineVar(symbol, value)(N) :: LetDecl(symbol, Nil)(N) :: statements
    tuples.foreach:
      case tuple @ Tuple(leading, N) =>
        groups.getOrElseUpdate(leading.size, collection.mutable.ListBuffer.empty) += tuple
      case Tuple(leading, S((kind, middle, trailing))) =>
        testedParts(leading, kind, middle, trailing).foreach: (part, pattern) =>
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
        val matcher = buildMultiMatcher(patterns.iterator)
        val symbol = VarSymbol(Ident(s"element$index"), erasedType = N, mut = false)
        val element = MatcherResult(symbol, patterns.iterator.map(_.label).toSet)
        // Reading the element or running its transforms on a mismatched
        // tuple can throw or produce effects from an impossible alternative.
        val success = tempLet("element", callTupleGet(scrutinee.safeRef, index, s"tuple element $index")): input =>
          Split.Else(matchField(matcher, input))
        bind(symbol, SynthIf(Branch(matches.safeRef, success) ~: Split.Else(element.default)))
        element
      .toList
      size -> TupleResults(matches, elements)
    .toMap
    statements -> FieldResults(named, results, spreadSlots)

  /** A component either selects its label from a precomputed field matcher
    * or runs a single matcher when control reaches the component.
    */
  private type Component = (MatcherResult | Term, Pat)

  private def selectedResult(field: MatcherResult | Term, label: Label)(using ResultMode): Term = field match
    case field: MatcherResult => field.select(label)
    case call: Term => call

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
    val matcher = buildMultiMatcher(Iterator.single(pattern))
    val call = app(matcher.safeRef, tup(fld(input)), "tuple component match")
    results.spreadSlots.get(part -> pattern.label) match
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
      case ((field, pattern), makeInnerSplit) =>
        val label = pattern.label
        val target = selectedResult(field, label)
        val resultSymbol = TempSymbol(N, initErasedType = N, s"result$label$$")
        (makeConsequent, alternative) =>
          Split.Let(resultSymbol, target,
            Branch(resultSymbol.safeRef,
              makeInnerSplit(makeConsequent, Split.End)) ~: alternative)

  /** Combine the results of field submatchers in source order. Keep the
    * original input when all fields preserve it, and rebuild once otherwise.
    */
  private def completeComponents(
      scrutinee: LocalVarSymbol,
      fields: Iterator[Component],
      aliases: Ls[VarSymbol]
  )(rebuild: Iterator[Term] => Term)(using ResultMode): MakeSplit =
    if isMatchOnly then testFields(scrutinee, fields)
    else
      val makeMakeSplit = fields.foldRight(
        (outputs: Ls[Term], bindingsSymbols: Ls[TempSymbol], rebuildNeeded: Bool) =>
          ((makeConsequent, alternative) =>
            log(dbg"current bindings: " + aliases.map(_.name).mkString("{", ", ", "}"))
            def finish(output: Usable): Split =
              val currentBindings = aliases.map:
                alias => RcdField(str(alias.name), output.use)
              // Merge the field bindings with the aliases of the enclosing
              // value. A lone bindings record needs no copy when there are no aliases.
              val bindings = bindingsSymbols match
                case Nil => makeBindings(currentBindings)
                case bindingsSymbol :: Nil =>
                  if currentBindings.isEmpty then bindingsSymbol.safeRef
                  else makeBindings(RcdSpread(bindingsSymbol.safeRef) :: currentBindings)
                case _ =>
                  val spreads = bindingsSymbols.reverseIterator.map:
                    _.safeRef |> RcdSpread.apply
                  .toList
                  makeBindings(spreads ::: currentBindings)
              makeConsequent(output, bindings)
            if !rebuildNeeded then finish(scrutinee)
            else
              val output = rebuild(outputs.reverseIterator)
              // An alias and the match result must refer to the same rebuilt value.
              if aliases.isEmpty then finish(output)
              else tempLet("rebuilt", output)(finish)
          ): MakeSplit
      ):
        case ((field, pattern), makeInnerSplit) =>
          val label = pattern.label
          val target = selectedResult(field, label)
          val resultSymbol = TempSymbol(N, initErasedType = N, s"result$label$$")
          val outputSymbol = TempSymbol(N, initErasedType = N, s"output$label$$")
          val fieldAliases = pattern.aliases
          val fieldBindingsSymbol = TempSymbol(N, initErasedType = N, "fieldBindings")
          val fieldBindingsTerm = makeBindings(fieldAliases.map:
            alias => RcdField(str(alias.name), outputSymbol.safeRef))
          val preserve = pattern.preservesOriginalScrutinee
          // A direct call returns the original component in MatchSuccess
          // when it preserves its input. Reading the slice again would
          // allocate a second collection.
          val fieldOutput = field match
            case field: MatcherResult if preserve => field.input
            case _ => outputSymbol.safeRef
          (outputFields: Ls[Term], bindingsSymbols: Ls[TempSymbol], rebuildNeeded: Bool) =>
            ((makeConsequent, alternative) =>
              val bindingsSymbol = TempSymbol(N, initErasedType = N, "bindings")
              val accumulatedBindings =
                val withFieldAliases =
                  if fieldAliases.isEmpty then bindingsSymbols
                  else fieldBindingsSymbol :: bindingsSymbols
                if pattern.symbols.isEmpty then withFieldAliases
                else bindingsSymbol :: withFieldAliases
              val innerSplit =
                makeInnerSplit(fieldOutput :: outputFields, accumulatedBindings, rebuildNeeded || !preserve)
                  (makeConsequent, Split.End)
              Split.Let(resultSymbol, target, Branch(
                scrutinee = resultSymbol.safeRef,
                pattern = matchSuccessPattern(S(outputSymbol :: bindingsSymbol :: Nil)),
                continuation =
                  if fieldAliases.isEmpty then innerSplit
                  else Split.Let(fieldBindingsSymbol, fieldBindingsTerm, innerSplit)
              ) ~: alternative)): MakeSplit
      makeMakeSplit(Nil, Nil, false)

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
      case Tuple(leading, spread) =>
        Tuple(leading.map(project), spread.map: (kind, middle, trailing) =>
          (kind, project(middle), trailing.map(project))).withLocOf(p)
      case ClassLike(head, args) =>
        ClassLike(head, args.map(_.map((id, field) => id -> project(field))))
      case Record(fields) => Record(fields.map((id, field) => id -> project(field)))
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
    val mode = if isMatchOnly && guarded.inputs.isEmpty then ResultMode.MatchOnly else ResultMode.Full
    val subject =
      if isMatchOnly && guarded.inputs.nonEmpty then forBindings(guarded.pattern, guarded.inputs.toSet)
      else guarded.pattern
    val matcher = buildMultiMatcher(Iterator.single(subject))(using mode)
    (makeConsequent, alternative) =>
      // Finish the inner choice before testing the condition. Calling
      // the matcher here also keeps skipped guards out of field dispatch.
      val call = app(matcher.safeRef, tup(fld(scrutinee.safeRef)), "guarded match")
      tempLet("guarded", call): result =>
        def check(condition: Term, success: Split): Split =
          tempLet("condition", condition): accepted =>
            Branch(accepted.safeRef, success) ~: Split.End
        if mode is ResultMode.MatchOnly then
          Branch(result.safeRef, check(guarded.guard.mkClone, makeConsequent(scrutinee, rcd()))) ~: alternative
        else
          val output = TempSymbol(N, initErasedType = N, "guardOutput")
          val bindings = TempSymbol(N, initErasedType = N, "guardBindings")
          def read(symbol: VarSymbol): Term = sel(bindings.safeRef, symbol.name)
          // Clone the declarations and the condition together. References
          // to the pattern's symbols become local to this occurrence, while
          // captured names keep their original definitions.
          val locals = guarded.inputs.flatMap: symbol =>
            LetDecl(symbol, Nil)(N) :: DefineVar(symbol, read(symbol))(N) :: Nil
          val condition = Blk(locals, guarded.guard).mkClone
          val success =
            if isMatchOnly then makeConsequent(scrutinee, rcd())
            else
              val fields = guarded.exports.map: (inner, outer) =>
                RcdField(str(outer.name), read(inner))
              val outer = aliases.map(s => RcdField(str(s.name), output.safeRef))
              makeConsequent(output, makeBindings(fields ::: outer))
          Branch(result.safeRef, matchSuccessPattern(S(output :: bindings :: Nil)),
            check(condition, success)) ~: alternative

  private def completePattern(
      pattern: SpPat,
      scrutinee: LocalVarSymbol,
      subScrutinees: FieldResults,
      aliases: Ls[VarSymbol]
  )(using ResultMode): MakeSplit = trace(pre = s"completePattern: ${pattern.showDbg}"):
    pattern match
    case range: Range =>
      val success = completePattern(Wildcard, scrutinee, subScrutinees, aliases)
      (makeConsequent, alternative) =>
        makeRangeMembershipTest(scrutinee.safeRef, range.lower, range.upper, range.rightInclusive,
          success(makeConsequent, Split.End)) ~~: alternative
    case MatchedClassLike(head, fields) =>
      val components = fields.iterator.map((field, pattern) => subScrutinees.named(field) -> pattern)
      completeComponents(scrutinee, components, aliases): arguments =>
        `new`(Compiler.preservedReference(head.constructor), tup(arguments) :: Nil, s"rebuilt ${head.symbol.nme}")
    case Tuple(leading, N) =>
      val results = subScrutinees.tuples(leading.length)
      // The arity group supplies exactly one matcher result per position.
      val components = results.elements.iterator.zip(leading.iterator)
      val complete = completeComponents(scrutinee, components, aliases)(values => tup(values))
      (makeConsequent, alternative) =>
        Branch(results.matches.safeRef, complete(makeConsequent, Split.End)) ~: alternative
    case tuple @ Tuple(leading, S((kind, middle, trailing))) =>
      val components = testedParts(leading, kind, middle, trailing).map: (part, pattern) =>
        spreadResult(scrutinee, part, pattern, subScrutinees) -> pattern
      val start = leading.size
      val complete = completeComponents(scrutinee, components, aliases): values =>
        // The outputs place the middle at `start`, so they must include it.
        softAssert(!skipsMiddle(leading, middle, trailing), "Rebuilt a tuple output without its middle")
        spreadTupleOutput(values, start, kind)
      val shape = FlatPattern.Tuple(start + trailing.size, true).withLoc(tuple.toLoc)
      (makeConsequent, alternative) =>
        Branch(scrutinee.safeRef, shape, complete(makeConsequent, Split.End)) ~: alternative
    case Record(fields) if fields.isEmpty =>
      // Nonempty records test object membership when reading their fields.
      // The empty pattern has no field reads to establish this condition.
      val success = completePattern(Wildcard, scrutinee, subScrutinees, aliases)
      (makeConsequent, alternative) =>
        Branch(scrutinee.safeRef, FlatPattern.Record(Nil), success(makeConsequent, Split.End)) ~: alternative
    case Record(fields) =>
      val components = fields.iterator.map((field, pattern) => subScrutinees.named(field) -> pattern)
      completeComponents(scrutinee, components, aliases): outputs =>
        recordOutput(fields.keysIterator, outputs)
    // The wildcard case always succeeds. Thus, the `alternative` is not used.
    case And(Nil) => (makeConsequent, _) =>
      if isMatchOnly then makeConsequent(scrutinee, rcd()) else
        val bindings = aliases.map:
          alias => RcdField(str(alias.name), scrutinee.safeRef)
        makeConsequent(scrutinee, makeBindings(bindings))
    // The never case should always fail.
    case Or(Nil) => (_, _) => Split.Else(emptyMatchResult("never"))
    // The disjunction case should check the result from each pattern in order.
    case Or(patterns) =>
      // Make those functions first so that symbols are allocated top-down.
      val functions = patterns.map:
        completePattern(_, scrutinee, subScrutinees, aliases)
      (makeConsequent, alternative) => functions.foldRight(alternative):
        case (makeSplit, innerSplit) => makeSplit(makeConsequent, innerSplit)
    // The conjunction case should check all results from patterns and only
    // return `MatchSuccess` if all patterns succeed.
    case And(patterns) if isMatchOnly =>
      val functions = patterns.map:
        completePattern(_, scrutinee, subScrutinees, Nil)
      val acceptAll: MakeSplit = (makeConsequent, _) => makeConsequent(scrutinee, rcd())
      functions.foldRight(acceptAll):
        case (makeSplit, makeInnerSplit) =>
        (makeConsequent, alternative) => makeSplit(
          makeConsequent = (_output, _bindings) =>
            makeInnerSplit(makeConsequent, Split.End),
          alternative = alternative)
    case And(patterns) =>
      val functions = patterns.map: pattern =>
        pattern -> completePattern(pattern, scrutinee, subScrutinees, Nil)
      val makeMakeSplit = functions.foldRight(
        (allOutputs: Ls[Usable], allBindings: Ls[Usable]) => (
          (makeConsequent, alternative) =>
            // Here, we need to make a tuple of all output values of patterns.
            // Then we merge the bindings of all patterns.
            val outputSymbol = TempSymbol(N, initErasedType = N, "combinedOutput")
            val outputTerm = tup(allOutputs.reverseIterator.map(_.use |> fld).toSeq*)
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
              alternative = alternative)
          ): MakeSplit
      makeMakeSplit(Nil, Nil)
    case Not(pattern) => (_, _) =>
      // TODO: Think about how to handle negation patterns.
      error(msg"Negation patterns are not supported yet." -> pattern.toLoc)
      Split.Else(emptyMatchResult("unsupported negation pattern"))
    case Rename(pattern, name) =>
      completePattern(pattern, scrutinee, subScrutinees,
        if isMatchOnly then Nil else name :: aliases)
    case Test(inner) =>
      val matcher = buildMultiMatcher(Iterator.single(inner))(using ResultMode.MatchOnly)
      (makeConsequent, alternative) =>
        val call = app(matcher.safeRef, tup(fld(scrutinee.safeRef)), "component test")
        tempLet("accepted", call): result =>
          Branch(result.safeRef, makeConsequent(scrutinee, rcd())) ~: alternative
    case guarded: Guarded => completeGuard(guarded, scrutinee, aliases)
    case Extract(pattern, correspondence, term) =>
      if isMatchOnly then
        completePattern(pattern, scrutinee, subScrutinees, Nil)
      else
      // The symbol representing the transform function, which should be
      // declared at the outermost level.
        val transformSymbol = TempSymbol(N, initErasedType = N, "transform")
        // The transform function takes a single record as the argument.
        val bindingsSymbol = VarSymbol(Ident("args"), erasedType = N, mut = false)
        val params = paramList(param(bindingsSymbol))
        // The bindings record can contain more fields than the transformation
        // consumes. A declared extraction projects only its own parameters.
        val letBindings = correspondence.flatMap: (symbol, termSymbol) =>
          LetDecl(termSymbol, Nil)(N) ::
          DefineVar(termSymbol, sel(bindingsSymbol.safeRef, symbol.name))(N) :: Nil
        val makeSplit = completePattern(pattern, scrutinee, subScrutinees, Nil)
        (makeConsequent, alternative) => Split.Let(
          sym = transformSymbol,
          term = Term.erasedLambda(params, Blk(letBindings, term), N).mkClone,
          tail = makeSplit(
            // The `outputSymbol` is the output of `pattern`.
            //                vvvvvvvvvvvv
            makeConsequent = (outputSymbol, bindings) =>
              // Apply the transform to the bindings.
              val transformTerm = app(transformSymbol.safeRef,
                tup(fld(bindings.use)), "the transform's result")
              // Bind the transformation result to a new output symbol.
              val resultSymbol = TempSymbol(N, initErasedType = N, "transformResult")
              // Don't forget that current pattern may also have aliases which are
              // available in some outer transform patterns.
              val currentBindingsSymbol = TempSymbol(N, initErasedType = N, "bindings")
              val currentBindings = makeBindings(aliases.map:
                alias => RcdField(str(alias.name), resultSymbol.safeRef))
              Split.Let(resultSymbol, transformTerm,
                Split.Let(currentBindingsSymbol, currentBindings,
                  makeConsequent(resultSymbol, currentBindingsSymbol))),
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

  enum ResultMode:
    case Full, MatchOnly
  
  /** A multi-matcher implementation. */
  type Implementation = (LocalVarSymbol, ParamList, Term)
  
  /** Clone a source-level constructor reference for insertion into synthesized
    * matcher code, preserving the path chosen by source resolution.
    */
  def preservedReference(term: Term)(using State, codegen.Erasure): Term =
    term.mkClone
  
  import Pattern.*
  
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
      case ClassLike(head, arguments) => arguments.fold(S(head.symbol.nme)): arguments =>
        arguments.iterator.mapOption:
          case (_, pat) => pat.shortName(0)
        .map(_.reverse.mkString(head.symbol.nme + FAKE_LEFT_PAREN, FAKE_COMMA, FAKE_RIGHT_PAREN))
      case MatchedClassLike(head, entries) =>
        entries.iterator.mapOption:
          case (_, pat) => pat.shortName(0)
        .map(_.reverse.mkString(head.symbol.nme + FAKE_LEFT_PAREN, FAKE_COMMA, FAKE_RIGHT_PAREN))
      case Synonym(Instantiation(symbol, patterns)) =>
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
