package hkmc2
package semantics
package ups

import hkmc2.utils.*, shorthands.*
import Message.MessageContext
import ucs.{TermSynthesizer, FlatPattern, error, warn, safeRef}, ucs.extractors.*
import syntax.{Fun, Keyword, Tree}, Tree.{Ident, StrLit}, Keyword.{`as`, `=>`}
import collection.mutable.{Buffer, HashMap, HashSet}, collection.immutable.SeqMap
import codegen.{ErasedType, PrimitiveType}
import Elaborator.{Ctx, State, ctx}, utils.TL
import semantics.Pattern as SP // "SP" is short for "semantic patterns"
import Term.SimpleRef
import ups.Compiler.ResultMode
import ups.FixedPointCompiler.{Request, Search}

object SplitCompiler:
  private enum ScanStrategy:
    case General, MergeTests, ShareFallbacks

  /** A class that can generate `SimpleRef` to the scrutinee. It also comes with a few
   *  mutable maps to reuse sub-scrutinees. Memoization of sub-scrutinees help
   *  the normalization to merge let bindings from different branches.
   */
  sealed abstract class Scrut:
    private val subScrutinees: HashMap[ClassSymbol | PatternSymbol, Buffer[SymbolScrut]] = HashMap.empty
    private val fields: HashMap[Ident, SymbolScrut] = HashMap.empty
    private val tupleLead: HashMap[Int, SymbolScrut] = HashMap.empty
    private val tupleLast: HashMap[Int, SymbolScrut] = HashMap.empty
    
    def apply()(using State): SimpleRef
    
    /** Whether the split computes the value of this scrutinee only once something reads it, and nothing has
      * read it yet. `bindReferenced` omits a binding to such a value that its reader never refers to.
      */
    def isPending: Bool = false

    /** The temporary holding the `i`-th value that a pattern of `cs` extracts from this scrutinee.
      * For a class, that value is read from the `i`-th destructured field (see `Normalization.lowerSplit`),
      * so the temporary takes that field's representation. An untyped temporary would have the unknown
      * representation: it could not store an unboxed field, and binding its value to a pattern variable
      * would need a cast back to the field's representation.
      */
    def getSubScrutinee(cs: ClassSymbol | PatternSymbol)(i: Int)(using State): SymbolScrut =
      val scrutinees = subScrutinees.getOrElseUpdate(cs, Buffer.empty)
      while scrutinees.size <= i do
        val index = scrutinees.size
        val representation = cs match
          case cls: ClassSymbol =>
            val fields = cls.destructuredFields.getOrElse:
              lastWords(s"Positional sub-pattern of class ${cls.nme} without a primary parameter list")
            fields(index).erasedType
          // The values that a pattern definition extracts come from its untyped `unapply` result.
          case _: PatternSymbol => N
        scrutinees += TempSymbol(N, initErasedType = representation, s"arg$$${cs.nme}$$$index$$").toScrut
      scrutinees(i)
    def getTupleLeadSubScrutinee(index: Int)(using State): SymbolScrut =
      tupleLead.getOrElseUpdate(index, TempSymbol(N, initErasedType = N, s"element$index$$").toScrut)
    def getTupleLastSubScrutinee(index: Int)(using State): SymbolScrut =
      tupleLast.getOrElseUpdate(index, TempSymbol(N, initErasedType = N, s"lastElement$index$$").toScrut)
    def getFieldScrutinee(fieldName: Ident)(using State): SymbolScrut =
      fields.getOrElseUpdate(fieldName, TempSymbol(N, initErasedType = N, s"field_${fieldName.name}$$").toScrut)
  
  class SymbolScrut(val symbol: LocalVarSymbol) extends Scrut:
    def apply()(using State): SimpleRef = SimpleRef(symbol)(N)
  
  extension (symbol: LocalVarSymbol)
    def toScrut: SymbolScrut = SymbolScrut(symbol)
  
  /** A match can supply an existing value or a suspended computation.
    * Only a concrete scrutinee can serve as the input of a test.
    */
  type Output = Scrut | Deferred
  /** A suspended output shared by its aliases and the enclosing result.
    * Each consumer requests a reference while building the split. A consumer
    * that can call the thunk repeatedly counts as multiple uses on its own.
    */
  final class Deferred(thunk: Scrut):
    private var used = false
    private var shared = false
    private var fallbacksAtRead = 0L
    def needsCache(openFallbacks: Long): Bool = shared || (used && fallbacksAtRead != openFallbacks)
    def ref(openFallbacks: Long, reusable: Bool)(using State): SimpleRef =
      shared = used || reusable
      used = true
      fallbacksAtRead = openFallbacks
      thunk()

  type BindingMap = SeqMap[VarSymbol, Output]
  
  type SplitSequel[Output] = (makeConsequent: (Output, BindingMap) => Split, alternative: Split) => Split
  
  extension [Output](sequel: SplitSequel[Output])
    def map[Result](f: Output => Result): SplitSequel[Result] = (makeConsequent, alternative) =>
      sequel((output, bindings) => makeConsequent(f(output), bindings), alternative)
  
  type MakeConsequent = (output: Output, bindings: BindingMap) => Split
  
  /** The continuation function returned by `makeMatchSplit`.
   *  Note that `alternative` does not serve as the fallback split. It means the
   *  next split we should try when the current split fails.
   *  
   *  A continuation may ignore an output, for example under negation.
   *  Only a consumer that needs the value should request it with `read`.
   *  
   *  The `bindings` parameter is used to denote the variables that are bound
   *  during the matching process. The key is the pattern's variable symbol and
   *  the value is the corresponding output, shared with any other consumers.
   */
  type MakeSplit = (makeConsequent: MakeConsequent, alternative: Split) => Split
  
  object RejectSplit extends ((MakeConsequent, Split) => Split):
    def apply(makeConsequent: MakeConsequent, alternative: Split): Split = alternative
  
  extension (first: MakeSplit)
    def & (second: MakeSplit): SplitSequel[(Output, Output)] = (makeConsequent, alternative) =>
      first(
        (firstOutput, firstBindings) => second(
          (secondOutput, secondBindings) => makeConsequent(
            (firstOutput, secondOutput),
            firstBindings ++ secondBindings // Do we need to duplicate the bindings?
          ),
          alternative),
        alternative)
  
  type MakePrefixConsequent = (consumedOutput: Output, remainingOutput: Scrut, bindings: BindingMap) => Split
  
  /** The continuation function returned by `makeStringPrefixMatchSplit`. It
   *  represents functions making splits that match any given string's prefix.
   */
  type MakePrefixSplit = (makeConsequent: MakePrefixConsequent, alternative: Split) => Split
  
  object RejectPrefixSplit extends ((MakePrefixConsequent, Split) => Split):
    def apply(makeConsequent: MakePrefixConsequent, alternative: Split): Split = alternative
    
  extension (makePrefixSplit: MakePrefixSplit)
    /** Build another `MakePrefixSplit` if the function does not reject. */
    transparent inline def whenAccept(derivedFunction: => MakePrefixSplit): MakePrefixSplit =
      if makePrefixSplit is RejectPrefixSplit then RejectPrefixSplit else derivedFunction
  
  /** Visit variable references with their resolved symbols. A declaration
    * inside a guard can shadow a pattern binding of the same name.
    */
  private[ups] def foreachReference(terms: IterableOnce[Term])(visit: (Symbol, Term) => Unit): Unit =
    def go(statement: Statement): Unit = statement match
      case reference @ Term.SimpleRef(symbol) => visit(symbol, reference)
      case reference @ Term.Ref(symbol) => visit(symbol, reference)
      case _ => statement.subStatements.foreach(go)
    terms.iterator.foreach(go)
  
  /** The symbols of the variable references in `terms` (see `foreachReference`). */
  private[semantics] def referencedSymbols(terms: IterableOnce[Term]): collection.Set[Symbol] =
    val referenced = HashSet.empty[Symbol]
    foreachReference(terms)((symbol, _) => referenced += symbol)
    referenced
  
  /** The pairs of `parameters`, which map the variables of the pattern of the transformation `transform` to
    * the parameters of its function, whose parameter `transform` refers to. A match passes no argument for the
    * other variables, so it does not compute their values, such as the slice of a tuple spread.
    */
  private[semantics] def transformParameters(parameters: Ls[(VarSymbol, VarSymbol)], transform: Term)
      : Ls[(VarSymbol, VarSymbol)] =
    if parameters.isEmpty then Nil
    else
      val referenced = referencedSymbols(Iterator.single(transform))
      parameters.filter((_, parameterSymbol) => referenced.contains(parameterSymbol))

  /** Whether `@compile` is one of the annotations of a pattern expression.
    * It is the only annotation that changes how the expression is translated:
    * `checkPatternAnnotations` warns about or rejects every other one, and
    * the expression then keeps its ordinary translation.
    */
  private[ups] def requestsCompilation(annotated: SP.Annotated)(using codegen.Erasure, Ctx): Bool =
    annotated.annotations.exists:
      case R(term) => term.resolvedSym.flatMap(_.asBlkMember).exists(_ is ctx.builtins.annotations.compile)
      case L(_) => false
  
  /** Validate annotations on a pattern expression before translating it.
    * `@refocus` and `@unfocused` describe the matcher of a whole definition,
    * which specializing one use cannot check or change.
    */
  private[ups] def checkPatternAnnotations(annotated: SP.Annotated)(using codegen.Erasure, Ctx, Raise): Unit =
    def unsupported(loc: Opt[Loc]): Unit =
      warn(msg"This annotation is not supported here." -> loc,
        msg"Note: Patterns only support the `@compile` annotation." -> annotated.pattern.toLoc)
    annotated.annotations.foreach:
      case R(term) => term.resolvedSym.flatMap(_.asBlkMember) match
        case S(symbol) if symbol is ctx.builtins.annotations.compile => ()
        case S(symbol) if symbol is ctx.builtins.annotations.refocus =>
          error(msg"Place `@refocus` on the pattern definition." -> term.toLoc)
        case S(symbol) if symbol is ctx.builtins.annotations.unfocused =>
          error(msg"Place `@unfocused` on the pattern definition." -> term.toLoc)
        case _ => unsupported(term.toLoc)
      case L(loc) => unsupported(loc)

  /** A lazily created scrutinee. `toLet` binds it only if the split it wraps reads it. */
  class LazyScrut(nameHint: Opt[Str] = N)(using State) extends Scrut:
    private var _hasBeenUsed = false
    // Set once `toLet` omits the binding. A later read would refer to a symbol that has no binding.
    private var omitted = false
    private lazy val symbol =
      _hasBeenUsed = true
      TempSymbol(N, initErasedType = N, nameHint.getOrElse("output"))
    def apply()(using State): SimpleRef =
      assert(!omitted, "A lazily created scrutinee was read after its binding was omitted")
      SimpleRef(symbol)(N)
    override def isPending: Bool = !_hasBeenUsed
    def toList: Ls[TempSymbol] = if _hasBeenUsed then symbol :: Nil else Nil
    def toLet(term: => Term, tail: Split): Split =
      if _hasBeenUsed then Split.Let(symbol, term, tail)
      else
        omitted = true
        tail

import SplitCompiler.*

/** Compile patterns into splits that test an input and supply the winning
  * output and bindings. Only a named matcher can inline local predicates.
  * Within a recursive fold, `fold` identifies the declaration and the local
  * function that can handle direct references to it.
  */
class SplitCompiler(inlinePredicates: Bool, fold: Opt[(PatternSymbol, Compiler.Matcher)])
    (using codegen.Erasure)(using tl: TL)(using State, Ctx, Raise, Config) extends TermSynthesizer:
  import tl.*, SP.*
  import PatternAnalysis.preservesOriginalScrutinee
  import StringRegion.*
  
  val newResolution: Bool = config.language.useNewResolution
  
  private lazy val lt = State.builtinOpsMap("<")
  private lazy val add = State.builtinOpsMap("+")

  // One path per owner serves every copy of a body that this compiler makes.
  private val ownerPaths = HashMap.empty[ModuleOrObjectSymbol, Opt[Term]]

  /** A path to `owner` that holds wherever this compiler places a copy of a body, when
    * the program has one instance of `owner`: a module declared at the top level, or in
    * modules that are (see `AccessPath.findStaticPath`). A copy needs the path in the
    * place of `this`, which denotes `owner` in the body of `owner` only. The other owners
    * have no such path, since they can have several instances. A class has one per
    * construction. An object has the instances of the subclasses of its class besides
    * its own. A module declared in a class, in an object or in a function has one per
    * instance of the class or of the class of the object, or per call of the function.
    */
  private[ups] def ownerPath(owner: ThisSymbol): Opt[Term] = owner match
    case owner: ModuleOrObjectSymbol if owner.tree.k is syntax.Mod =>
      ownerPaths.getOrElseUpdate(owner, AccessPath.findStaticPath(owner).toOption)
    case _ => N

  // One copy per definition. A specialization compares the terms of its arguments by
  // identity, so a pattern that reaches itself must pass the same argument terms at
  // every round, or each round would be another specialization.
  private val portableBodies = HashMap.empty[PatternSymbol, SP]

  /** The body of `definition` for a use that selects no instance of its owner: a use
    * inside the owner, or a use of a member of a module that `ownerPath` names, which
    * can lie anywhere in the file. The body of a member refers to its owner and to the
    * owners around it as `this`. The copy names by their paths the owners that have one,
    * and these paths hold in every scope of the file. The other owners keep `this`: the
    * use lies inside them.
    */
  private[ups] def portableBody(definition: PatternDef): SP = definition.owner match
    case N => definition.pattern
    case S(_) => portableBodies.getOrElseUpdate(definition.sym, {
      val substitution = new SymbolSubst:
        override def receiverFor(symbol: ThisSymbol): Opt[Term] = ownerPath(symbol)
      Cloner(substitution).pattern(definition.pattern)
    })

  /** Read an output at a use that needs its value, such as a guard,
    * a transformation argument or a source-level binding.
    */
  private def read(output: Output): Term = output match
    case value: Deferred => force(value.ref(openFallbacks, reusable = false))
    case input: Scrut => input()

  /** Wrap `body` in bindings for the pattern variables its reader references.
    * Omit unused bindings that would compute a pending scrutinee, such as a
    * tuple slice, or evaluate a suspended transformation.
    */
  private[semantics] def bindReferenced(bindings: BindingMap, referenced: => collection.Set[Symbol],
      substitution: SymbolSubst, body: Split): Split =
    bindings.iterator.foldLeft(body):
      case (innerSplit, (symbol, value)) =>
        // A continuation can use a thunk after a guard accepts. Even when the
        // thunk already has a binding, forcing it in the guard can be premature.
        val pending = value match
          case _: Deferred => true
          case input: Scrut => input.isPending
        if pending && !referenced.contains(symbol) then innerSplit
        else Split.Let(substitution.mapVarSym(symbol), read(value), innerSplit)

  private def deferredBindings(slots: Ls[(VarSymbol, LazyScrut)]): BindingMap =
    SeqMap.from(slots.iterator.map((v, slot) => v -> Deferred(slot)))

  private[ups] def suspend(output: Output, reusable: Bool): Term = output match
    case value: Deferred => value.ref(openFallbacks, reusable)
    case input: Scrut => thunk(input())

  // The right arm of a choice is built once, but the left arm can put it
  // on several failure paths. If the right arm can itself fall through, a
  // single path can reach the same read twice. Count open fallbacks as we
  // finish building them. A read inside one sees a smaller count than its
  // enclosing binding. This conservatively includes unrelated fallbacks
  // built between the read and the binding, without another split traversal.
  private var openFallbacks = 0L
  private def fallback(split: Split): Split =
    if !split.isFull then openFallbacks += 1
    split

  extension (first: MakeSplit)
    private def | (second: MakeSplit): MakeSplit = (makeConsequent, alternative) =>
      first(makeConsequent, fallback(second(makeConsequent, alternative)))

  // A sole read can run immediately only when it is the very next operation.
  // Crossing even one more test could evaluate a discarded transformation.
  private def immediateRead(symbol: SimpleRefSymbol, tail: Split)(value: => Term): Opt[Split] = tail match
    case Split.Let(name, Term.App(SimpleRef(fn), Term.Tup(Nil)), rest) if fn is symbol =>
      S(Split.Let(name, value, rest))
    case Split.Else(Term.App(SimpleRef(fn), Term.Tup(Nil))) if fn is symbol =>
      S(Split.Else(value))
    case _ => N

  /** Suspend a computation for the consumers of one successful match. Omit
    * unused computations and cache the result if several consumers need it.
    */
  private def defer(name: Str, body: => Term)(next: Output => Split): Split =
    val slot = new LazyScrut(S(name))
    val output = Deferred(slot)
    // Build the continuation first. A later choice can build it once per arm,
    // so even a thunk whose body reads an alias once may run more than once.
    // Cache at the point of reuse, including for thunks returned by workers.
    // Then each thunk body runs at most once and its reads count individually.
    val tail = next(output)
    val cache = output.needsCache(openFallbacks)
    val immediate = if cache || slot.isPending then N else immediateRead(slot().sym, tail)(body)
    immediate.getOrElse(slot.toLet(if cache then delayed(body) else thunk(body), tail))

  /** Return the symbol to bind to a successful matcher's output and the
    * split that consumes it. A worker hands its caller a thunk that the
    * caller may force once. Only a second use needs a separate cache.
    */
  private def workerOutput(deferred: Bool)(next: Output => Split): (TempSymbol, Split) =
    // Destructuring MatchSuccess needs a symbol even for an unused output.
    val symbol = TempSymbol(N, initErasedType = N, "output")
    if !deferred then symbol -> next(symbol.toScrut)
    else
      val output = Deferred(symbol.toScrut)
      val tail = next(output)
      if output.needsCache(openFallbacks) then
        val raw = TempSymbol(N, initErasedType = N, "computeOutput")
        raw -> Split.Let(symbol, memoize(raw.safeRef), tail)
      else symbol -> tail

  private def withInput(output: Output)(next: Scrut => Split): Split = output match
    case input: Scrut => next(input)
    case _: Deferred => tempLet("input", read(output))(symbol => next(symbol.toScrut))

  // A generated pattern with a nontrivial output has a worker that returns
  // that output suspended. Use a symbol key shared across compilation units
  // so an unrelated method of a user-defined Pattern cannot intercept it.
  private def workerKey(prefix: Bool): Term.SimpleRef = State.patternHelpers.key(prefix).safeRef

  private def worker(method: Term.NewSel, key: Term.SimpleRef): Term.NewSel =
    method.keyAccess = S(key)
    method

  /** Type checking needs the source tests, guards and transformations in
    * the direct split. Matcher specialization introduces private runtime
    * helpers and can remove branches whose bodies also need checking. */
  protected def forTyping: Bool = false

  /** Call the matcher supplied for a pattern parameter. Custom pattern
    * objects and matchers that preserve their input only have the public
    * methods. Wrap their concrete output in the same calling convention.
    */
  private[ups] def parameterMatch(receiver: Term, input: Scrut, prefix: Bool): Term =
    val method = if prefix then State.patternUnapplyStringPrefixSymbol else State.patternUnapplySymbol
    def call(fn: Term): Term = app(fn, tup(fld(input())), "pattern argument match")
    if forTyping then
      return Term.SynthIf(adaptResult(call(sel(receiver, method.nme)), prefix)(thunk, identity))
    val direct = adaptResult(call(sel(receiver, method)), prefix)(thunk, identity)
    val key = workerKey(prefix)
    Term.SynthIf(tempLet("worker", Term.DynSel(receiver, key, arrayIdx = false, checked = false)): target =>
      Branch(target.safeRef, FlatPattern.Lit(Tree.UnitLit(false)), direct) ~:
        Split.Else(internalCall(worker(sel(receiver, method), key), tup(fld(input())), "pattern worker")))

  /** Convert a matcher result at the boundary between public and internal
    * calls. Preserve the unmatched suffix of a successful prefix match.
    */
  private def adaptResult(call: Term, prefix: Bool)(convert: Term => Term, onFailure: Term => Term): Split =
    tempLet("matched", call): result =>
      val output = TempSymbol(N, initErasedType = N, "output")
      val value =
        if prefix then tup(
          fld(convert(callTupleGet(output.safeRef, 0, "prefix"))),
          fld(callTupleGet(output.safeRef, 1, "postfix")))
        else convert(output.safeRef)
      Branch(result.safeRef, matchSuccessPattern(S(output :: Nil)),
        Split.Else(makeMatchSuccess(value))) ~: Split.Else(onFailure(result.safeRef))

  private def carriesExtractionSlots(context: Context): Bool =
    context.definitions.keysIterator.exists:
      _.symbol.defn.exists(_.extractionParams.nonEmpty)

  private def explicitlyDiscardsOutput(pattern: SP): Bool = pattern match
    case Alias(_, id) if id.name == "_" => true
    case Chain(_, Wildcard()) => true
    case Annotated(pattern, _) => explicitlyDiscardsOutput(pattern)
    case _ => false

  private def warnOnDiscardedExtractionOutputs(
      patternSymbol: PatternSymbol,
      extractionMatches: Opt[Ls[SP]]
  ): Unit =
    extractionMatches.foreach(_.foreach: subPattern =>
      if !explicitlyDiscardsOutput(subPattern) &&
          !preservesOriginalScrutinee(subPattern)
      then
        warn(
          msg"This extraction argument's transformation result is discarded by pattern `${patternSymbol.nme}`." -> subPattern.toLoc,
          msg"Write `... as _` to discard it explicitly." -> N
        ))

  private def warnOnDiscardedExtractionOutputs(pattern: SP): Unit = pattern match
    case Constructor(target, arguments) =>
      target.resolvedSym.flatMap(_.asPat).foreach: patternSymbol =>
        patternSymbol.defn.foreach: defn =>
          val (_, extractionMatches, _) =
            matchParametersWithArguments(defn, arguments, target.toLoc, reportErrors = false)
          warnOnDiscardedExtractionOutputs(patternSymbol, extractionMatches)
      arguments.foreach(_.foreach(warnOnDiscardedExtractionOutputs))
    case Composition(_, left, right) =>
      warnOnDiscardedExtractionOutputs(left)
      warnOnDiscardedExtractionOutputs(right)
    case Negation(pattern) =>
      warnOnDiscardedExtractionOutputs(pattern)
    case Concatenation(left, right) =>
      warnOnDiscardedExtractionOutputs(left)
      warnOnDiscardedExtractionOutputs(right)
    case Tuple(leading, spread) =>
      leading.foreach(warnOnDiscardedExtractionOutputs)
      spread.foreach: (_, middle, trailing) =>
        warnOnDiscardedExtractionOutputs(middle)
        trailing.foreach(warnOnDiscardedExtractionOutputs)
    case Record(fields) =>
      fields.iterator.foreach((_, pattern) => warnOnDiscardedExtractionOutputs(pattern))
    case Chain(first, second) =>
      warnOnDiscardedExtractionOutputs(first)
      warnOnDiscardedExtractionOutputs(second)
    case Alias(pattern, _) =>
      warnOnDiscardedExtractionOutputs(pattern)
    case Transform(pattern, _, _) =>
      warnOnDiscardedExtractionOutputs(pattern)
    case Annotated(pattern, _) =>
      warnOnDiscardedExtractionOutputs(pattern)
    case Guarded(pattern, _) =>
      warnOnDiscardedExtractionOutputs(pattern)
    case Wildcard() | Literal(_) | Range(_, _, _) => ()

  private def hasExplicitExtractionMatches(scrutinee: Scrut, pattern: SP): Bool = pattern match
    case Constructor(target, arguments) => target.resolvedSym.flatMap(_.asPat).exists: patternSymbol =>
      val defn = patternSymbol.defn.getOrElse:
        lastWords(s"Pattern `${patternSymbol.nme}` has not been elaborated.")
      val (_, extractionMatches, _) =
        matchParametersWithArguments(defn, arguments, target.toLoc, reportErrors = false)
      extractionMatches.exists(_.nonEmpty)
    case _ => false
  
  extension (patterns: Ls[SP])
    /**
     * Folds over sub-patterns to create a consequent making function with
     * accumulated sub-scrutinees. This function processes a list of patterns by
     * creating a consequent making function that applies consequent making
     * function of each sub-pattern from right to left.
     * 
     * Mental model example: for patterns `[p1, p2, p3]` with sub-scrutinees
     * `[s1, s2, s3]`, this function creates:
      
     * ```
     * s1 is p1 and s2 is p2 and s3 is p3 and
     *   {| z(outerOutput + bindings1 + bindings2 + bindings3) |}
     * ```
     * 
     * @param z The initial consequent making function to start the fold with.
     * @param getSubScrutinee To get a scrutinee for a given pattern index.
     * @return A tuple containing:
     *         - A list of `(BlockLocalSymbol, Option[Loc])` pairs for each
     *           sub-scrutinee and its location.
     *         - A `MakeConsequent` function that creates the nested match split.
     */
    def folded(z: MakeConsequent)(getSubScrutinee: Int => SymbolScrut)
    : (Ls[(LocalVarSymbol, Opt[Loc])], MakeConsequent) =
      patterns.iterator.zipWithIndex.foldRight((Nil, z)):
        case ((subPattern, index), (accSubScrutinees, makeInnerSplit)) =>
          val subScrutinee = getSubScrutinee(index)
          val makeThisSplit: MakeConsequent = (outerOutput, outerBindings) =>
            makeMatchSplit(subScrutinee, subPattern, false)(
              // Note that the individual pattern's output is ignored because
              // in real world it's hard to synthesized a valid object if the
              // pattern carries some transformation.
              (_elementOutput, elementBindings) => makeInnerSplit(
                outerOutput, // TODO: Combine `outerOutput` and `elementOutput`
                outerBindings ++ elementBindings),
              Split.End)
          ((subScrutinee.symbol -> subPattern.toLoc) :: accSubScrutinees, makeThisSplit)
    
    def makePatternBindings(using State): Ls[(TempSymbol, SP)] =
      patterns.iterator.zipWithIndex.map:
        case (pattern, index) => new TempSymbol(N, initErasedType = N, s"patternArgument${index}$$") -> pattern
      .toList
  
  /** Match sub-patterns from left to right, accumulating their bindings.
    * When a component can change and the caller needs the result, rebuild the enclosing
    * value from the successful outputs in their original positions.
    */
  private def matchComponents(
      scrutinee: Scrut,
      components: Ls[(SP, Scrut)],
      rebuildNeeded: Bool,
      nameHint: Str,
      makeConsequent: MakeConsequent
  )(rebuild: Iterator[Term] => Term): Split =
    def finish(outputs: Ls[Output], bindings: BindingMap): Split =
      if rebuildNeeded then
        defer(nameHint, rebuild(outputs.reverseIterator.map(read)))(makeConsequent(_, bindings))
      else makeConsequent(scrutinee, bindings)
    val start = components.foldRight(finish):
      case ((pattern, input), next) =>
        val needsOutput = rebuildNeeded && !preservesOriginalScrutinee(pattern)
        (outputs, bindings) => makeMatchSplit(input, pattern, needsOutput)(
          (output, newBindings) =>
            val accumulated =
              if rebuildNeeded then (if needsOutput then output else input) :: outputs
              else outputs
            next(accumulated, bindings ++ newBindings),
          Split.End)
    start(Nil, SeqMap.empty)

  /**
    * Check whether the number of parameters in class-like patterns matches the
    * number in their definition, and whether each parameter is accessible.
    *
    * @param scrutinee the scrutinee
    * @param classTerm the term that resolves to the class
    * @param classSymbol the symbol for the class to be matched
    * @param arguments sub-patterns 
    */
  private def makeMatchClassSplit(
      scrutinee: Scrut,
      classTerm: Term,
      classSymbol: ClassSymbol,
      arguments: Opt[Ls[SP]],
      outputNeeded: Bool
  ): MakeSplit =
    val paramsOpt = classSymbol.defn match
      case N => lastWords(s"Class ${classSymbol.name} does not have a definition")
      case S(cd) => cd.paramsOpt
    // Check if the number of arguments matches the number of parameters.
    val allArguments = arguments.getOrElse(Nil)
    val rebuildNeeded = outputNeeded && allArguments.exists(arg => !preservesOriginalScrutinee(arg))
    def reportInaccessibleParameter(param: Param, arg: SP): Unit =
      val inaccessible = msg"because the corresponding parameter `${param.sym.name}` is not publicly accessible" -> param.sym.toLoc
      if rebuildNeeded then
        error(
          msg"This pattern cannot be matched" -> arg.toLoc,
          inaccessible,
          msg"because rebuilding the matched `${classSymbol.name}` value requires reading every constructor argument" -> classTerm.toLoc,
          msg"Suggestion: mark this parameter with `val` so it becomes accessible" -> N
        )
      else
        error(
          msg"This pattern cannot be matched" -> arg.toLoc,
          inaccessible,
          msg"Suggestion: use a wildcard pattern `_` in this position" -> N,
          msg"Suggestion: mark this parameter with `val` so it becomes accessible" -> N
        )
    val successful = paramsOpt match
      case S(paramList) => arguments match
        case S(args) =>
          // Check the number of parameters is correct.
          if args.size != paramList.params.size then
            val loc = Loc(args) orElse classTerm.toLoc
            error:
              if paramList.params.isEmpty then
                msg"The constructor does not take any arguments but found ${
                  "argument" countBy args.size}." -> loc
              else
                msg"Expected ${"argument" countBy paramList.params.size
                }, but found ${if args.size < paramList.params.size then "only " else ""
                }${"argument" countBy args.size}." -> loc
          // Check the fields are accessible.
          paramList.params.iterator.zip(args).map:
            case (param @ Param(flags = flags), Wildcard()) if !flags.isVal && !rebuildNeeded => true
            case (param @ Param(flags = flags), arg) if !flags.isVal =>
              reportInaccessibleParameter(param, arg)
              false
            case _ => true
          // If the number of arguments are more than the number of parameters,
          // or one of parameters is incessible, we cannot make the branch.
          .foldLeft(args.size <= paramList.params.size)(_ && _)
        case N => arguments match
          case S(args) =>
            error(msg"class ${classSymbol.name} does not have parameters" -> classTerm.toLoc,
              msg"but the pattern has ${"sub-pattern" countBy args.size}" -> Loc(args))
            false
          case N => true // No parameters, no arguments. This is fine.
      case N => arguments match // No parameter lists. Check if scruts are empty.
        case S(Nil) =>
          error(msg"Class ${classSymbol.name} does not have a parameter list" -> classTerm.toLoc)
          true
        case S(args) =>
          error(msg"Class ${classSymbol.name} does not have a parameter list" -> classTerm.toLoc,
            msg"but the pattern has ${"sub-pattern" countBy args.size}" -> Loc(args))
          false
        case N => true
    if successful then (makeConsequent, alternative) =>
      val components = allArguments.iterator.zipWithIndex.map:
        case (argument, index) => argument -> scrutinee.getSubScrutinee(classSymbol)(index)
      .toList
      val destructuringArguments = arguments.map(_ => components.map((arg, input) => input.symbol -> arg.toLoc))
      val consequent = matchComponents(scrutinee, components, rebuildNeeded, s"${classSymbol.name}Output", makeConsequent): args =>
        `new`(classTerm, tup(args) :: Nil, s"rebuilt ${classSymbol.name}")
      val pattern = FlatPattern.ClassLike(classTerm, classSymbol, destructuringArguments, false)(Tree.Dummy)
      Branch(scrutinee(), pattern, consequent) ~: alternative
    else RejectSplit
  
  /**
    * Make a split that matches the given object. Meanwhile, check whether the
    * object pattern has an argument list.
    *
    * @param scrutinee the scrutinee
    * @param objectSymbol the symbol for the object
    * @param arguments objects do not have parameters, thus the arguments are
    *                  only used for error checking
    */
  private def makeMatchObjectSplit(
      patternLoc: Opt[Loc],
      scrutinee: Scrut,
      objectTerm: Term,
      objectSymbol: ModuleOrObjectSymbol,
      arguments: Opt[Ls[SP]]
  ): MakeSplit =
    val shouldReject = arguments match
      case S(Nil) =>
        // The object pattern comes with an unnecessary parameter list, but it
        // can still be compiled.
        error(msg"`${objectSymbol.name}` is an object." -> objectSymbol.id.toLoc,
          msg"Its pattern cannot have an argument list." -> patternLoc)
        false
      case S(_ :: _) =>
        // One or more parameters are provided, thus we cannot compile the
        // following consequent split.
        error(msg"`${objectSymbol.name}` is an object." -> objectSymbol.id.toLoc,
          msg"Its pattern cannot have arguments." -> patternLoc)
        true
      case N => false
    if shouldReject then RejectSplit else (makeConsequent, alternative) =>
      val outputSymbol = new LazyScrut()
      val consequent = makeConsequent(outputSymbol, SeqMap.empty)
      val pattern = FlatPattern.ClassLike(objectTerm, objectSymbol, N, false)(Tree.Dummy)
      Branch(scrutinee(), pattern, outputSymbol.toLet(scrutinee(), consequent)) ~: alternative
  
  /**
    * When a scrutinee is matched with a defined pattern `P`, this method checks
    * whether the arguments provided by the user (both pattern arguments and
    * extraction parameters) match the parameters in the definition of `P`. This
    * part of the logic is used by both efficiently compiled patterns and
    * naively compiled patterns to ensure the consistency of diagnostics.
    *
   * @param defn the pattern's definition
    * @param arguments all arguments provided by the user
    * @param patternLoc the location of the reference to the pattern, which
    *                   locates the errors about a pattern used without arguments
    * @return Return a triple. The first element is the pattern arguments
    *         received when `P` is parameterized. The second element is the
    *         sub-patterns used to match the value returned after `P` is applied.
    *         The third element indicates whether expanding this branch should
    *         be abandoned due to invalid arguments.
    */
  private def matchParametersWithArguments(
      defn: PatternDef,
      arguments: Opt[Ls[SP]],
      patternLoc: Opt[Loc],
      reportErrors: Bool = true
  )(using Raise): (Ls[SP], Opt[Ls[SP]], Bool) =
    val argumentCount = arguments.fold(0)(_.length)
    val patternParameterCount = defn.patternParams.length
    val loc = Loc(arguments.getOrElse(Nil)).orElse(patternLoc)
    defn.useArguments(arguments) match
      case PatternDef.UseArguments.Accepted(patternArguments, extractionSubPatterns) =>
        (patternArguments, extractionSubPatterns, false)
      case PatternDef.UseArguments.MissingPatternArguments =>
        // Pattern parameters are required.
        if reportErrors then
          error:
            msg"Expected ${"pattern argument" countBy patternParameterCount
            }, but found only ${"pattern argument" countBy argumentCount}." -> loc
        (Nil, N, true)
      case PatternDef.UseArguments.MismatchedExtractionArguments =>
        val extractionParameterCount = defn.extractionParams.size
        val extractionArgumentCount = argumentCount - patternParameterCount
        if reportErrors then
          error:
            msg"Expected ${"extraction argument" countBy extractionParameterCount
            }, but found ${if extractionArgumentCount < extractionParameterCount then "only " else ""
            }${"argument" countBy extractionArgumentCount}." -> loc
        (Nil, N, true)
  
  /**
    * Create a split that naively compiles and then binds the pattern arguments.
    *
    * @param patternArguments the pattern arguments with their symbols
    * @param split the inner split to be enclosed
    */
  def buildPatternArguments(
      patternArguments: List[(LocalVarSymbol, SP)],
      split: Split
  ): Split = patternArguments.foldRight(split):
    case ((symbol, pattern), innerSplit) =>
      Split.Let(symbol, compileAnonymousPattern(pattern), innerSplit)
  
  /** The pattern definition that the head of `ctor` denotes with the pattern arguments of `ctor`: the arguments
    * that `ctor` supplies for the `pattern` parameters of the definition. The result is empty for a constructor
    * pattern with another head, and for one whose head is ambiguous or erroneous.
    */
  private def patternArgumentsOf(ctor: Constructor): Opt[(PatternSymbol, Ls[SP])] =
    val head =
      if newResolution then ctor.resolvedTargets.distinct match
        case (symbol: PatternSymbol) :: Nil if !ctor.isErroneous => S(symbol)
        case _ => N
      else ctor.target.resolvedSym.flatMap(_.asClsLike).collect { case symbol: PatternSymbol => symbol }
    for symbol <- head; defn <- symbol.defn yield
      // The split of the constructor pattern reports the arguments that do not fit the definition.
      symbol -> matchParametersWithArguments(defn, ctor.arguments, ctor.target.toLoc, reportErrors = false)._1
  
  /** A variable bound inside an argument of `head`. Keep the original
    * alias for diagnostics when a disjunction gives the variable a new
    * symbol in the enclosing scope.
    */
  private final case class ArgumentVariable(alias: Alias, symbol: VarSymbol, argument: SP, head: PatternSymbol):
    def note: (Message, Opt[Loc]) =
      msg"This argument of pattern '${head.nme}' binds it; the pattern may match the argument several times, or never." ->
        argument.toLoc
  
  /** The variables that the pattern arguments in `pattern` bind and that elaboration places in the scope of the
    * terms that follow `pattern`. Each reference that a guard or a transformation in `pattern` makes to such a
    * variable outside of the argument that binds it is passed to `misuse`, with the variable.
    *
    * A constructor pattern whose head is a pattern definition passes each pattern argument to the definition as
    * a pattern object. The definition matches that object as many times as it needs to, possibly never:
    * `Nullable(Int as n)` does not match `Int as n` against `null`. A variable of a pattern argument therefore
    * has a value during one match of the argument only, where the guards of the argument can use it.
    * Elaboration runs before the heads of constructor patterns are resolved, so it does not tell pattern
    * arguments from the sub-patterns of a class pattern: it places the variables of both in the scope of the
    * terms that follow the constructor pattern, which this method and its callers check.
    */
  private def argumentVariables(pattern: SP, misuse: (ArgumentVariable, Term) => Unit): Ls[ArgumentVariable] =
    def go(pattern: SP): Ls[ArgumentVariable] = pattern match
      case ctor @ Constructor(_, arguments) =>
        val (head, patternArguments) = patternArgumentsOf(ctor).unzip
        arguments.getOrElse(Nil).flatMap: argument =>
          val nested = go(argument)
          head.filter(_ => patternArguments.exists(_.exists(_ is argument))).fold(nested): head =>
            // `nested` attributes the variables of the pattern arguments inside `argument` to these arguments.
            val own = argument.variables.varMap.valuesIterator
              .filterNot(binding => nested.exists(_.symbol is binding.symbol))
              .map(binding => ArgumentVariable(binding.first, binding.symbol, argument, head))
            nested ++ own
      case Guarded(inner, guard) =>
        val variables = go(inner)
        reportReferences(guard :: Nil, variables.iterator.map(v => v.symbol -> v), misuse)
        variables
      case Transform(inner, parameters, transform) =>
        val variables = go(inner)
        // The transformation refers to its own parameter for each variable of `inner`.
        reportReferences(transform :: Nil, parameters.iterator.flatMap: (variable, parameter) =>
          variables.find(_.symbol is variable).map(parameter -> _), misuse)
        // A transformation consumes the variables of its pattern.
        Nil
      case Negation(inner) =>
        go(inner)
        // Elaboration rejects the variables of a negated pattern.
        Nil
      case Alias(inner, _) => go(inner)
      case Annotated(inner, _) => go(inner)
      case union @ Composition(true, left, right) =>
        // A use after the disjunction refers to its join. If either input
        // comes from a pattern argument, the join can lack a value.
        (go(left) ::: go(right)).flatMap: variable =>
          union.variables.varMap.get(variable.symbol.name).map(binding => variable.copy(symbol = binding.symbol))
      case Composition(false, left, right) => go(left) ::: go(right)
      case Chain(first, second) => go(first) ::: go(second)
      case Concatenation(left, right) => go(left) ::: go(right)
      case Tuple(leading, spread) => leading.flatMap(go) ::: spread.fold(Nil):
        case (_, middle, trailing) => go(middle) ::: trailing.flatMap(go)
      case Record(fields) => fields.flatMap((_, field) => go(field))
      case _: (Wildcard | Literal | Range) => Nil
    go(pattern)
  
  /** Pass to `misuse` each reference in `terms` to a symbol of `variables`, with the variable of the symbol. */
  private def reportReferences(
      terms: IterableOnce[Term],
      variables: Iterator[(VarSymbol, ArgumentVariable)],
      misuse: (ArgumentVariable, Term) => Unit
  ): Unit = if variables.hasNext then
    val variableOf = variables.toMap[Symbol, ArgumentVariable]
    foreachReference(terms): (symbol, reference) =>
      variableOf.get(symbol).foreach(misuse(_, reference))
  
  /** Whether no term uses a variable of a pattern argument in `pattern` outside of that argument (see
    * `argumentVariables` for why such a variable is not bound there). Each such use is reported as an error.
    *
    * @param scope the terms that elaboration placed in the scope of the variables of `pattern`
    * @param outputs the extraction parameters that the variables of `pattern` bind, for the pattern of a
    *                pattern definition
    */
  def confinesArgumentVariables(pattern: SP, scope: => IterableOnce[Term], outputs: Ls[Param]): Bool =
    var confined = true
    def misuse(variable: ArgumentVariable, use: Term): Unit =
      confined = false
      error(
        msg"Pattern variable '${variable.symbol.name}' cannot be used outside of the pattern argument that binds it." ->
          use.toLoc,
        variable.note)
    val variables = argumentVariables(pattern, misuse)
    // Most patterns have no such variable: `scope` is only computed for the others.
    if variables.nonEmpty then
      reportReferences(scope, variables.iterator.map(v => v.symbol -> v), misuse)
    variables.foreach: variable =>
      if outputs.exists(output => pattern.variables.varMap.get(output.sym.name).exists(_.symbol is variable.symbol)) then
        confined = false
        error(
          msg"Extraction parameter '${variable.symbol.name}' cannot be bound in a pattern argument." ->
            variable.alias.id.toLoc,
          variable.note)
    confined
  
  /** The symbols of the variables of `pattern` that a match against `pattern` binds: those that elaboration
    * allocated, except the variables of pattern arguments (see `argumentVariables`).
    */
  private def boundVariables(pattern: SP): Ls[VarSymbol] =
    val local = argumentVariables(pattern, (_, _) => ()).iterator.map(_.symbol).toSet
    pattern.variables.symbols.filterNot(local)
  
  /** Re-key the successful alternative's values by the symbols visible
    * after the disjunction. This also closes the scope of local aliases.
    * Variables inside pattern arguments can lack a value in this match.
    */
  private def joinedBindings(union: Composition, bindings: BindingMap): BindingMap =
    if bindings.isEmpty || union.variables.varMap.isEmpty then SeqMap.empty
    else SeqMap.from(union.joins.flatMap: join =>
      bindings.get(join.left.symbol).orElse(bindings.get(join.right.symbol)).map(join -> _))

  /** The arguments that a match passes to a transformation for `symbols`, the variables of the pattern of the
    * transformation that supply its parameters, given the `bindings` of the match.
    */
  private def transformArguments(symbols: Ls[VarSymbol], bindings: BindingMap): Seq[Fld] =
    symbols.iterator.map: symbol =>
      // A match does not bind the variables of pattern arguments, and `confinesArgumentVariables` rejects the
      // transformations that use them: the value passed for such a variable is never read.
      fld(bindings.get(symbol).fold(`null`)(read))
    .toSeq
  
  /** Match the extraction arguments of a named pattern against its returned value. A single argument
    * matches the entire output, and multiple arguments match the components of its output tuple.
    * Even in a prefix match these arguments operate on whole values. The caller holds the remaining string.
    */
  private def matchExtractions(scrutinee: Scrut, pattern: PatternSymbol, arguments: Opt[Ls[SP]], output: Output)
      (makeConsequent: MakeConsequent): Split =
    arguments.fold(makeConsequent(output, SeqMap.empty)): patterns =>
      val (slots, matchArguments) = patterns.folded(makeConsequent)(scrutinee.getSubScrutinee(pattern))
      // The arguments need the concrete result. Pass that same value
      // to the continuation so the computation has only one consumer.
      slots match
        case Nil => matchArguments(output, SeqMap.empty)
        case (single, _) :: Nil => Split.Let(single, read(output), matchArguments(single.toScrut, SeqMap.empty))
        case _ => withInput(output): input =>
          makeTupleBranch(input(), slots.map(_._1), matchArguments(input, SeqMap.empty), Split.End, N)
  
  // Following a selection through a different receiver could skip its
  // evaluation or use a different instance of a nested class.
  private def directReference(term: Term, member: BlockMemberSymbol, definition: PatternDef): Bool =
    term.withoutCaptures match
      case Term.MemberRef(sym) => sym is member
      case sel @ Term.NewSel(prefix, _, N) if !sel.hasDynamicTarget =>
        sel.resolvedMembers match
          case selected :: Nil if selected is member => prefix match
            case Term.SelfRef(owner: ModuleOrObjectSymbol) => definition.owner.contains(owner)
            // A portable body replaces a module's `this` with this exact path.
            // A user selection can evaluate code even when it resolves to the same member.
            case _ => definition.owner.flatMap(ownerPath).exists(_ is prefix)
          case _ => false
      case _ => false

  /** Can a generated matcher test this local definition directly and reuse
    * the scrutinee as the successful output?
    */
  private def canInlinePredicate(target: Term, definition: PatternDef): Bool =
    // Match the operand that the split will use. A class may need a
    // projection from its constructor function. An object uses the target
    // itself. Never follow another named pattern.
    def directConstructor(ctor: Constructor): Bool = ctor.resolvedTargets match
      case (cls: ClassSymbol) :: Nil => cls.defn.exists(d => directReference(ctor.classOperand, d.bsym, definition))
      case (obj: ModuleOrObjectSymbol) :: Nil => obj.defn.exists(d => directReference(ctor.target, d.bsym, definition))
      case _ => false

    // Bound code growth per call by the number of tests. A bound on the
    // nesting of `|` would depend on parentheses: `(A | B) | (C | D)` has
    // two levels and `A | B | C | D` has three.
    // Return the unused part of `budget`, or a negative number when the
    // choice exceeds the budget or contains an unsupported pattern.
    def unused(pattern: SP, budget: Int): Int =
      if budget <= 0 then -1 else pattern match
        case Composition(true, l, r) =>
          // Reserve one test for the right side. Each level of nesting on
          // either side then lowers the budget, which bounds this traversal.
          val rest = unused(l, budget - 1)
          if rest < 0 then rest else unused(r, rest + 1)
        case ctor @ Constructor(_, N) if !ctor.isErroneous && directConstructor(ctor) => budget - 1
        case _: (Literal | Wildcard) => budget - 1
        // Whole-value ranges test the domain and both bounds. A character
        // range also checks that the string has length one.
        case Range(_: StrLit, _, _) => budget - 4
        case _: Range => budget - 3
        case _ => -1

    // A guard can contain arbitrary code. Bound its expansion as well as
    // the number of head tests, and keep binding scopes out of the copy.
    def smallGuard(condition: Term): Bool =
      var left = 12
      def small(t: Term): Bool =
        left -= 1
        left >= 0 && (t match
          case _: (Term.App | Term.Tup | Term.NewSel | Term.Capture | AnyRef_ | Term.Lit) => t.subTerms.forall(small)
          case _ => false)
      small(condition)

    definition.parameters.isEmpty && !definition.naiveMatching &&
      PatternAnalysis.localPattern(definition.sym) && directReference(target, definition.bsym, definition) &&
      (definition.pattern match
        case Guarded(Alias(inner, _), condition) => unused(inner, 4) >= 0 && smallGuard(condition)
        case p => unused(p, 4) >= 0)

  /**
    * Make a split that matches the given pattern in the naive way. Note that
    * the efficient pattern compilation without backtracking is handled in the
    * case of `Annotated(_, _)`.
    *
    * @param scrutinee the scrutinee
    * @param patternTerm the term that resolved to the pattern
    * @param patternSymbol the symbol for the pattern
    * @param arguments pattern arguments and extraction arguments
    */
  private def makeMatchPatternSplit(
      scrutinee: Scrut,
      patternTerm: Term,
      patternSymbol: PatternSymbol,
      arguments: Opt[Ls[SP]]
  ): MakeSplit =
    val defn = patternSymbol.defn.getOrElse:
      lastWords(s"Pattern `${patternSymbol.nme}` has not been elaborated.")
    val (patternArguments, extractionMatches, shouldReject) =
      matchParametersWithArguments(defn, arguments, patternTerm.toLoc)
    warnOnDiscardedExtractionOutputs(patternSymbol, extractionMatches)
    if shouldReject then RejectSplit
    else if inlinePredicates && newResolution && arguments.isEmpty && canInlinePredicate(patternTerm, defn) then
      // The same guarded test can occur twice in one rule. Give its alias
      // a fresh scope each time, even when the caller uses the same name.
      val body = portableBody(defn) match
        case p: Guarded => Cloner(SymbolSubst.Id).pattern(p)
        case p => p
      val predicate = makeMatchSplit(scrutinee, body, outputNeeded = false)
      if !body.isInstanceOf[Composition | Guarded] then predicate
      else (makeConsequent, alternative) =>
        // Finish the choice before entering the caller. A failed guard
        // must not retry another arm. Passing the continuation to each
        // arm here could also multiply it across nested choices.
        val test = matchTest[Output](predicate)
        val matched = TempSymbol(N, initErasedType = S(ErasedType.Bool), "matched")
        Split.Let(matched, test, Branch(matched.safeRef, makeConsequent(scrutinee, SeqMap.empty)) ~: alternative)
    else (makeConsequent, alternative) =>
      // First, we need to prepare the objects that performs the naive matching
      // of pattern arguments which will be passed to the pattern.
      val patternBindings = patternArguments.makePatternBindings
      val wrapPatternArgumentDefinitions = buildPatternArguments(patternBindings, _)
      // A nested match can accept the input before its caller needs any output.
      val unapplyArguments = patternBindings.map(_._1.safeRef |> fld) :+ fld(scrutinee())
      val deferred = summon[codegen.Erasure].deferredOutputs(patternSymbol)
      val method =
        if deferred then worker(sel(patternTerm, patternSymbol.unapply.deferred), workerKey(prefix = false))
        else sel(patternTerm, patternSymbol.unapply)
      val unapplyCall = internalCall(method, tup(unapplyArguments*), "result of unapply")
      val unapplyResult = TempSymbol(N, initErasedType = N, "unapplyResult")
      val wrapUnapply = Split.Let(unapplyResult, unapplyCall, _)
      // Then, we need to destruct the produced `MatchSuccess`.
      val (outputSymbol, consequent) = workerOutput(deferred): output =>
        matchExtractions(scrutinee, patternSymbol, extractionMatches, output)(makeConsequent)
      val bindingsSymbol = TempSymbol(N, initErasedType = N, "bindings") // TODO: This can be automatically removed when no transformation is used.
      val pattern = matchSuccessPattern(S(outputSymbol :: bindingsSymbol :: Nil))
      def invoke(failure: Split): Split =
        val matched = Branch(unapplyResult.safeRef, pattern, consequent) ~: failure
        wrapPatternArgumentDefinitions(wrapUnapply(matched))
      // A leading character range rejects non-strings, empty strings
      // and unrelated tokens before a call can do any other work. Move
      // this cheap test to the caller too. Only skip a direct reference,
      // since evaluating a receiver or arguments can have effects.
      defn.pattern match
        // A code unit can only test a range with single-unit bounds.
        // Leave supplementary characters to the string automaton.
        case Concatenation(Range(lo @ StrLit(l), hi @ StrLit(h), inclusive), _)
            if l.length == 1 && h.length == 1 && arguments.isEmpty &&
              PatternAnalysis.localPattern(patternSymbol) && directReference(patternTerm, defn.bsym, defn) =>
          val nonEmpty = app(lt.safeRef, tup(fld(int(0)), fld(sel(scrutinee(), "length"))), "string is not empty")
          val test = plainTest(nonEmpty, "nonEmpty"):
            tempLet("stringHead", callStringGet(scrutinee(), 0, "head")): head =>
              makeRangeTest(head.safeRef, lo, hi, inclusive, invoke(Split.End))
          stringBranch(scrutinee, test) ~: alternative
        case _ => invoke(alternative)
  
  /** Validate recorded constructor candidates for both full and prefix matching. */
  private[ups] def resolvedConstructor(ctor: Constructor): Opt[Symbol] =
    val target = ctor.target.withoutCaptures
    val ambiguousReceiver = target match
      case ref: Term.UnresolvedRef => ref.resolvedMembers.distinct.sizeCompare(1) > 0
      case _ => false
    val erroneousTarget = target match
      case ref: NewResolvable => ref.isErroneous
      case Term.Error() => true
      case _ => false
    val targets = ctor.resolvedTargets.distinct
    if ctor.isErroneous || erroneousTarget then N
    else if ambiguousReceiver || targets.sizeCompare(1) > 0 then
      error(msg"Constructor pattern is ambiguous." -> ctor.toLoc)
      N
    else targets match
      case sym :: Nil => S(sym)
      case _ =>
        error(msg"Cannot use this ${target.describe} as a pattern." -> ctor.toLoc)
        N

  /** Report errors when pattern parameters are used incorrectly. */
  private[ups] def validatePatternParameter[A](
      parameterTerm: Term,
      parameterSymbol: VarSymbol,
      arguments: Opt[Ls[SP]],
      patternLoc: Opt[Loc],
      default: A
  )(body: => A)(using Raise): A = parameterSymbol.decl match
    case S(param @ Param(flags = FldFlags(pat = true))) => arguments match
      case S(list) =>
        // The object pattern comes with an unnecessary parameter list, but it
        // can still be compiled.
        error(msg"`${parameterSymbol.name}` is a pattern parameter." -> param.toLoc,
          msg"It cannot be applied${if list.isEmpty then "" else " to any arguments"}." -> patternLoc)
        default
      case N => body
    case S(_) | N =>
      error(msg"Cannot use this ${parameterTerm.describe} as a pattern" -> parameterTerm.toLoc)
      default
  
  private def makeMatchPatternParameterSplit(
      scrutinee: Scrut,
      parameterTerm: Term,
      parameterSymbol: VarSymbol,
      arguments: Opt[Ls[SP]],
      patternLoc: Opt[Loc]
  ): MakeSplit =
    validatePatternParameter[MakeSplit](
      parameterTerm, parameterSymbol, arguments, patternLoc, RejectSplit
    ): (makeConsequent, alternative) =>
      // A pattern parameter holds a pattern object, whose methods are those of the `Pattern` interface of
      // the runtime.
      val unapplyCall = parameterMatch(parameterTerm, scrutinee, prefix = false)
      tempLet(s"matchSuccess_${parameterSymbol.name}", unapplyCall): matchSuccessSymbol =>
        val (outputSymbol, consequent) = workerOutput(deferred = true)(makeConsequent(_, SeqMap.empty))
        val bindingsSymbol = TempSymbol(N, initErasedType = N, "bindings")
        val pattern = matchSuccessPattern(S(outputSymbol :: bindingsSymbol :: Nil))
        Branch(matchSuccessSymbol.safeRef, pattern, consequent) ~: alternative
  
  /** Complete the match with a Boolean before control returns to the caller. */
  private def matchTest[A](make: SplitSequel[A]): Term =
    Term.SynthIf(make(
      (_, _) => Split.Else(Term.Lit(Tree.BoolLit(true))),
      Split.Else(Term.Lit(Tree.BoolLit(false)))))

  // Nested transforms and guards ask about overlapping subpatterns. Cache
  // by pattern identity for the lifetime of this split compiler so a chain
  // of transforms needs only one traversal of its children.
  private lazy val choiceCache = HashMap.empty[SP, Bool]

  /** Can an unfinished success continuation fall through to another arm
    * of this match? A named call returns a single result, but its extraction
    * arguments can contain choices. A nested guard closes its own choices.
    */
  private def hasChoice(pattern: SP): Bool = choiceCache.getOrElseUpdate(pattern, pattern match
    case Composition(true, _, _) => true
    case Composition(false, left, right) => hasChoice(left) || hasChoice(right)
    case Chain(first, second) => hasChoice(first) || hasChoice(second)
    case Concatenation(left, right) => hasChoice(left) || hasChoice(right)
    case Constructor(_, args) => args.exists(_.exists(hasChoice))
    case Tuple(leading, spread) =>
      leading.exists(hasChoice) || spread.exists: (_, middle, trailing) =>
        hasChoice(middle) || trailing.exists(hasChoice)
    case Record(fields) => fields.exists((_, field) => hasChoice(field))
    case Alias(inner, _) => hasChoice(inner)
    case Transform(inner, _, _) => hasChoice(inner)
    case Annotated(inner, _) => hasChoice(inner)
    case _: (Wildcard | Literal | Range | Negation | Guarded) => false)

  /** Apply a transform to the bindings of a successful whole or prefix match.
    * Pass the suspended result and the inner match's output to the continuation
    * so a prefix match can retain its suffix.
    */
  private def transformed[A](
      spec: Transform, make: => SplitSequel[A], prefix: Bool
  ): ((Output, A) => Split, Split) => Split =
    val used = transformParameters(spec.parameters, spec.transform)
    val symbols = used.map(_._1)
    val params = used.map((_, parameter) => Param.simple(parameter))
    val shared = hasChoice(spec.pattern)
    (next, alternative) =>
      val function = new LazyScrut(S("transform"))
      def bind(tail: Split): Split =
        function.toLet({
          val lambda = Term.erasedLambda(PlainParamList(params)(N), spec.transform, N)
          if prefix then lambda else lambda.mkClone
        }, tail)

      // Construct the function after the tests when only one continuation
      // can use it. Choices share a single definition outside their arms,
      // so nesting disjunctions cannot multiply copies of the transform body.
      val matched = make(
        (output, bindings) =>
          val success = defer("transformResult", {
            val arguments = transformArguments(symbols, bindings)
            internalCall(function(), tup(arguments*), "the transform's result")
          })(next(_, output))
          if shared then success else bind(success),
        alternative)
      if shared then bind(matched) else matched

  /** Select the outputs a continuation needs from the winning arm.
    * A prefix match can supply the remaining suffix as well as its result.
    */
  private final class GuardOutputs[A]:
    private val slots = Buffer.empty[(LazyScrut, A => Term)]
    def request(name: Str)(read: A => Term): Scrut =
      val slot = new LazyScrut(S(name))
      slots += slot -> read
      slot
    def used: Ls[(TempSymbol, A => Term)] =
      slots.iterator.flatMap((slot, read) => slot.toList.iterator.map(_ -> read)).toList

  /** Check the guard on the first successful match of `pattern`. A rejection
    * continues outside the guarded pattern. Prefix matches also pass on the
    * suffix left by the winning arm.
    */
  private def guarded[A](pattern: SP, guard: Term, make: SplitSequel[A], prefix: Bool)
      (result: GuardOutputs[A] => A): SplitSequel[A] = (makeConsequent, alternative) =>
    lazy val guardReferences = referencedSymbols(Iterator.single(guard))
    def check(output: A, bindings: BindingMap): Split =
      val guardSymbol = TempSymbol(N, initErasedType = N, "guardResult")
      val branch = Branch(guardSymbol.safeRef, makeConsequent(output, bindings))
      // A whole match may only receive integers while the prefix method
      // receives strings. Each generated guard needs locals with the
      // representation of its own inputs and fresh nested match temporaries.
      val substitution = if !prefix then SymbolSubst.Id else new SymbolSubst:
        private val locals = bindings.keysIterator.map: symbol =>
          val local = VarSymbol(symbol.id, erasedType = N, mut = symbol.mut)
          local.decl = symbol.decl
          local.sourceAliases = symbol.sourceAliases
          symbol -> local
        .toMap
        override def mapVarSym(sym: VarSymbol): VarSymbol = locals.getOrElse(sym, sym)
      val condition = if prefix then Cloner(substitution).term(guard) else guard
      val innermost = Split.Let(guardSymbol, condition, branch ~: Split.End)
      // Desugaring also introduces bindings for the continuation. The guard
      // can read a binding even when it does not escape (see `where.mls`).
      bindReferenced(bindings, guardReferences, substitution, innermost)
    if !hasChoice(pattern) then make(check, alternative)
    else
      // Normalization fills an open continuation with the next alternative.
      // End each arm with a value so a false guard cannot resume the choice.
      // Build the continuation first to find out which outputs and variables
      // it needs: the winning arm passes on only those.
      val outputs = new GuardOutputs[A]
      val slots = boundVariables(pattern).map(v => v -> new LazyScrut(S(v.nme)))
      // Carry the winning computations across the join. Only inputs
      // of the guard itself need to run before it accepts the match.
      // An arm passes each thunk once, but both the guard and the
      // successful continuation can force it, so it must support reuse.
      val success = check(result(outputs), deferredBindings(slots))
      val used = outputs.used
      val usedSlots = slots.flatMap((v, slot) => slot.toList.map(v -> _))
      val fields = used.map(_._1) ::: usedSlots.map(_._2)
      if fields.isEmpty then
        tempLet("guardMatched", matchTest(make)): matched =>
          Branch(matched.safeRef, success) ~: alternative
      else
        val inner = make(
          (output, bindings) =>
            val values = used.iterator.map((_, select) => select(output)) ++
              usedSlots.iterator.map((v, _) => suspend(bindings(v), reusable = true))
            Split.Else(tup(values)),
          Split.Else(`null`))
        tempLet("guardInput", Term.SynthIf(inner)): input =>
          makeTupleBranch(input.safeRef, fields, success, alternative, N)

  def makeMatchSplit(scrutinee: Scrut, pattern: SP): MakeSplit =
    makeMatchSplit(scrutinee, pattern, true)

  // Each successful prefix can build a fresh copy of the same suffix.
  // Mark all contiguous parts of a sequence when reporting the outer split.
  // Separate uses of a guarded definition each have their own source node.
  private var warnedSequences = Set.empty[Identity[SP.Concatenation]]

  private def firstSequenceWarning(sequence: SP.Concatenation): Bool =
    def mark(pattern: SP): Unit = pattern match
      case part @ Concatenation(left, right) =>
        warnedSequences += Identity(part)
        mark(left)
        mark(right)
      case _ => ()
    if warnedSequences.contains(Identity(sequence)) then false
    else
      mark(sequence)
      true

  /** Make a UCS split that matches the entire scrutinee against the pattern.
   *  Since each pattern has an output, the split is responsible for creating
   *  a binding that holds the output value and pass it to the continuation
   *  function that makes the consequent split.
   */
  def makeMatchSplit(scrutinee: Scrut, pattern: SP, outputNeeded: Bool): MakeSplit =
    pattern match
      case ctor @ Constructor(target, arguments) if newResolution =>
        resolvedConstructor(ctor) match
          case S(classSymbol: ClassSymbol) =>
            makeMatchClassSplit(scrutinee, ctor.classOperand, classSymbol, arguments, outputNeeded)
          case S(objectSymbol: ModuleOrObjectSymbol) =>
            makeMatchObjectSplit(pattern.toLoc, scrutinee, target, objectSymbol, arguments)
          case S(patternSymbol: PatternSymbol) =>
            fold match
              // Even a reference to this declaration can call through a
              // different receiver, with different captured values.
              case S((name, matcher)) if (patternSymbol is name) && arguments.isEmpty &&
                  name.defn.exists(d => directReference(target, d.bsym, d)) =>
                callFold(scrutinee, matcher, Nil)
              case _ => matchDefinition(scrutinee, ctor, patternSymbol, outputNeeded)
          case S(symbol: VarSymbol) =>
            makeMatchPatternParameterSplit(scrutinee, target, symbol, arguments, pattern.toLoc)
          case _ => RejectSplit
      case ctor @ Constructor(target, arguments) => target.resolvedSym match
        case S(symbol: VarSymbol) =>
          makeMatchPatternParameterSplit(scrutinee, target, symbol, arguments, pattern.toLoc)
        case symbolOption => symbolOption.flatMap(_.asClsLike) match
          case S(classSymbol: ClassSymbol) =>
            makeMatchClassSplit(scrutinee, target, classSymbol, arguments, outputNeeded)
          case S(objectSymbol: ModuleOrObjectSymbol) =>
            makeMatchObjectSplit(pattern.toLoc, scrutinee, target, objectSymbol, arguments)
          case S(patternSymbol: PatternSymbol) =>
            matchDefinition(scrutinee, ctor, patternSymbol, outputNeeded)
          case N =>
            error(msg"Cannot use this ${target.describe} as a pattern." -> target.toLoc)
            RejectSplit
      case union @ Composition(true, left, right) =>
        val make = makeMatchSplit(scrutinee, left, outputNeeded) | makeMatchSplit(scrutinee, right, outputNeeded)
        (makeConsequent, alternative) => make(
          (output, bindings) => makeConsequent(output, joinedBindings(union, bindings)), alternative)
      case Composition(false, left, right) => (makeConsequent, alternative) =>
        if outputNeeded then
          makeMatchSplit(scrutinee, left, true)(
            (leftOutput, leftBindings) => makeMatchSplit(scrutinee, right, true)(
              (rightOutput, rightBindings) =>
                defer("product", tup(fld(read(leftOutput)), fld(read(rightOutput)))): output =>
                  makeConsequent(output, leftBindings ++ rightBindings) ~~: alternative,
              alternative),
            alternative)
        else
          makeMatchSplit(scrutinee, left, false)(
            (_leftOutput, leftBindings) => makeMatchSplit(scrutinee, right, false)(
              (_rightOutput, rightBindings) =>
                makeConsequent(scrutinee, leftBindings ++ rightBindings) ~~: alternative,
              alternative),
            alternative)
      case Negation(pattern) => (makeConsequent, alternative) =>
        // Currently, the negation pattern produces the original value. In the
        // future, we would include diagnostic information about why the pattern
        // failed. Note that this feature requires the `alternative` parameter
        // to be a function that takes a diagnostic information generation
        // function.
        val outputSymbol = new LazyScrut()
        val success = outputSymbol.toLet(scrutinee(), makeConsequent(outputSymbol, SeqMap.empty) ~~: alternative)
        if alternative.isFull then
          makeMatchSplit(scrutinee, pattern, false)(
            (_output, _bindings) => alternative, // The output and bindings are discarded.
            success)
        else
          // An unfinished split means fallthrough, not a committed rejection.
          // Swapping it into the inner pattern's consequent would let a match
          // fall through to `success` (notably when a while loop should exit).
          // Complete both inner outcomes before branching on the match result.
          val test = matchTest[Output](makeMatchSplit(scrutinee, pattern, false))
          tempLet("negated", test): result =>
            Branch(result.safeRef, FlatPattern.Lit(Tree.BoolLit(false)), success) ~: alternative
      // Note that we might duplicate the alternative split here.
      case Wildcard() => (makeConsequent, alternative) => makeConsequent(scrutinee, SeqMap.empty) ~~: alternative
      case Literal(literal) => (makeConsequent, alternative) =>
        Branch(scrutinee(), FlatPattern.Lit(literal), makeConsequent(scrutinee, SeqMap.empty)) ~: alternative
      case Range(StrLit(lo), StrLit(hi), _) if lo.length > 1 || hi.length > 1 =>
        makeStringRegionSplit(scrutinee, pattern, outputNeeded)
      case Range(lower, upper, rightInclusive) => (makeConsequent, alternative) =>
        // Relational operators can coerce unrelated values into the interval.
        // Check the domain before comparing bounds or reading a string's length.
        val domain = rangeDomain(lower).getOrElse(lastWords("Unexpected literal in a range pattern"))
        // A prefix match passes a single character to `makeRangeTest`.
        // A whole match must establish that the entire input is one character.
        val test = makeRangeMembershipTest(
          scrutinee(), lower, upper, rightInclusive, makeConsequent(scrutinee, SeqMap.empty))
        Branch(scrutinee(), FlatPattern.ClassLike(ref(domain), domain, N, false)(Tree.Dummy), test) ~: alternative
      case sequence @ Concatenation(left, right) => regionSupport(pattern, Set.empty) match
        case unsupported: RegionSupport.Unsupported =>
          // A guard can reject a chosen prefix and a chain can inspect its
          // transformed value. Keep those checks at the prefix boundary.
          // Named subpatterns can use their compiled methods, but the two
          // sides cannot jointly choose a split across that boundary.
          if !unsupported.quiet && firstSequenceWarning(sequence) then warn(
            msg"This sequence matches its prefix greedily. A later failure may miss a shorter match." -> pattern.toLoc,
            msg"${unsupported.construct} are not supported by string pattern compilation." -> unsupported.loc)
          (makeConsequent, alternative) =>
            makeStringPrefixMatchSplit(scrutinee, left)(
              (consumedOutput, remainingOutput, bindingsFromConsumed) =>
                makeMatchSplit(remainingOutput, right, outputNeeded)(
                  (postfixOutput, bindingsFromRemaining) =>
                    if outputNeeded then
                      defer("concatenatedOutput", app(add.safeRef,
                        tup(fld(read(consumedOutput)), fld(read(postfixOutput))), "concatenated string output")): output =>
                        makeConsequent(output, bindingsFromConsumed ++ bindingsFromRemaining) ~~: alternative
                    else
                      makeConsequent(scrutinee, bindingsFromConsumed ++ bindingsFromRemaining) ~~: alternative,
                  alternative),
              alternative
            )
        case RegionSupport.UnsafeRecursion(site) =>
          reportNonProgress(site)
          RejectSplit
        case RegionSupport.Supported =>
          makeStringRegionSplit(scrutinee, pattern, outputNeeded)
      case tuple @ Tuple(leading, rest) => (makeConsequent, alternative) =>
        val before = leading.iterator.zipWithIndex.foldRight(Ls.empty[(SP, SymbolScrut)]):
          case ((element, index), rest) => (element -> scrutinee.getTupleLeadSubScrutinee(index)) :: rest
        val rebuildNeeded = outputNeeded && !preservesOriginalScrutinee(tuple)
        val leadingSymbols = before.map(_._2.symbol)
        rest match
          case N =>
            val consequent = matchComponents(scrutinee, before, rebuildNeeded, "tupleOutput", makeConsequent)(values => tup(values))
            makeTupleBranch(scrutinee(), leadingSymbols, consequent, alternative, tuple.toLoc)
          case S((kind, spread, trailing)) =>
            val trailingSize = trailing.size
            val after = trailing.iterator.zipWithIndex.map: (element, index) =>
              element -> scrutinee.getTupleLastSubScrutinee(trailingSize - index)
            .toList
            // Keep the two spread kinds distinct. A lazy snapshot and the collection's
            // own slice can have different types even when their bounds agree.
            // Slice only if the spread pattern, a binding the branch reads, or
            // a rebuilt output reads the middle: `[x, .._, y]` takes no slice.
            val middle = new LazyScrut(S("middleElements"))
            val components = before ::: ((spread -> middle) :: after)
            val consequent = matchComponents(scrutinee, components, rebuildNeeded, "tupleOutput", makeConsequent): outputs =>
              spreadTupleOutput(outputs, leading.size, kind)
            makeTupleBranch(scrutinee(), leadingSymbols, kind, middle.toLet, after.map(_._2.symbol),
              consequent, alternative, tuple.toLoc)
      case record @ Record(fields) => (makeConsequent, alternative) =>
        val components = fields.map((name, pattern) => pattern -> scrutinee.getFieldScrutinee(name))
        val entries = fields.lazyZip(components).map((field, component) => field._1 -> component._2.symbol)
        val rebuildNeeded = outputNeeded && !preservesOriginalScrutinee(record)
        val consequent = matchComponents(scrutinee, components, rebuildNeeded, "recordOutput", makeConsequent): outputs =>
          recordOutput(fields.iterator.map(_._1), outputs)
        Branch(scrutinee(), FlatPattern.Record(entries), consequent) ~: alternative
      case Chain(first, second) => (makeConsequent, alternative) =>
        makeMatchSplit(scrutinee, first, true)(
          (firstOutput, firstBindings) => withInput(firstOutput): input =>
            makeMatchSplit(input, second, outputNeeded)(
              (secondOutput, secondBindings) => makeConsequent(secondOutput, firstBindings ++ secondBindings),
              alternative),
          alternative)
      case alias @ Alias(pattern, _) => (makeConsequent, alternative) =>
        makeMatchSplit(scrutinee, pattern, true)(
          (output, bindings) => makeConsequent(output, bindings + (alias.symbol -> output)),
          alternative)
      case spec @ Transform(pattern, _, _) =>
        if !outputNeeded then makeMatchSplit(scrutinee, pattern, false)
        else
          val make = transformed(spec, makeMatchSplit(scrutinee, pattern, true), prefix = false)
          (success, failure) => make((result, _) => success(result, SeqMap.empty), failure)
      case annotated: Annotated =>
        checkPatternAnnotations(annotated)
        if !forTyping && requestsCompilation(annotated)
        then compilePattern(scrutinee, annotated.pattern, outputNeeded, Request.Explicit)
        else makeMatchSplit(scrutinee, annotated.pattern, outputNeeded)
      case Guarded(pattern, guard) =>
        guarded[Output](pattern, guard, makeMatchSplit(scrutinee, pattern, outputNeeded), prefix = false):
          outputs => Deferred(outputs.request("guardOutput")(suspend(_, reusable = true)))
  
  private def makeMatchPrefixPatternSplit(
      scrutinee: Scrut,
      patternTerm: Term,
      patternSymbol: PatternSymbol,
      arguments: Opt[Ls[SP]]
  )(using Raise): MakePrefixSplit =
    val defn = patternSymbol.defn.getOrElse(die)
    val (patternArguments, extractionMatches, shouldReject) =
      matchParametersWithArguments(defn, arguments, patternTerm.toLoc)
    warnOnDiscardedExtractionOutputs(patternSymbol, extractionMatches)
    if shouldReject then RejectPrefixSplit else (makeConsequent, alternative) =>
      val remainingSymbol = TempSymbol(N, initErasedType = S(ErasedType.Str), "remaining").toScrut
      val deferred = summon[codegen.Erasure].deferredOutputs(patternSymbol)
      val (outputSymbol, consequent) = workerOutput(deferred): output =>
        matchExtractions(scrutinee, patternSymbol, extractionMatches, output):
          (output, bindings) => makeConsequent(output, remainingSymbol, bindings)
      val patternBindings = patternArguments.makePatternBindings
      val unapplyCall =
        val args = tup(patternBindings.map(_._1.safeRef) :+ scrutinee())
        val method = if deferred then worker(sel(patternTerm, patternSymbol.unapplyStringPrefix.deferred), workerKey(prefix = true))
          else sel(patternTerm, patternSymbol.unapplyStringPrefix)
        internalCall(method, args, "result of unapplyStringPrefix")
      val split = tempLet("unapplyResult", unapplyCall): matchSuccessSymbol =>
        val outputPairSymbol = TempSymbol(N, initErasedType = N, "outputPair")
        val bindingsSymbol = TempSymbol(N, initErasedType = N, "bindings")
        Branch(
          matchSuccessSymbol.safeRef,
          matchSuccessPattern(S(outputPairSymbol :: bindingsSymbol :: Nil)),
          // Bind the `remaining` variable to the second element of the output
          // of `matchSuccess`.
          Split.Let(outputSymbol, callTupleGet(outputPairSymbol.safeRef, 0, "prefix"),
            Split.Let(remainingSymbol.symbol, callTupleGet(outputPairSymbol.safeRef, 1, "postfix"), consequent))
        ) ~: alternative
      buildPatternArguments(patternBindings, split)
  
  private def makeMatchPrefixPatternParameterSplit(
      scrutinee: Scrut,
      parameterTerm: Term,
      parameterSymbol: VarSymbol,
      arguments: Opt[Ls[SP]],
      patternLoc: Opt[Loc]
  )(using Raise): MakePrefixSplit =
    validatePatternParameter[MakePrefixSplit](
      parameterTerm, parameterSymbol, arguments, patternLoc, RejectPrefixSplit
    ): (makeConsequent, alternative) =>
      val unapplyCall = parameterMatch(parameterTerm, scrutinee, prefix = true)
      tempLet(s"matchSuccess_${parameterSymbol.name}", unapplyCall): matchSuccessSymbol =>
        // Destruct the `MatchSuccess` produced by the `unapply` method.
        val outputPairSymbol = TempSymbol(N, initErasedType = N, "outputPair").toScrut
        val bindingsSymbol = TempSymbol(N, initErasedType = N, "bindings").toScrut
        val pattern = matchSuccessPattern(S(Ls(outputPairSymbol.symbol, bindingsSymbol.symbol)))
        // Destruct the first field of the `MatchSuccess` as a pair.
        val remainingSymbol = TempSymbol(N, initErasedType = S(ErasedType.Str), "remaining").toScrut // Denotes the remaining value.
        // Assemble the `Split`s in order from inside to outside.
        val (outputSymbol, consequent1) = workerOutput(deferred = true)(makeConsequent(_, remainingSymbol, SeqMap.empty))
        val consequent2 = makeTupleBranch(outputPairSymbol(),
          Ls(outputSymbol, remainingSymbol.symbol), consequent1, Split.End, N)
        Branch(matchSuccessSymbol.safeRef, pattern, consequent2) ~: alternative
  
  private def stringBranch(input: Scrut, success: Split): Branch =
    Branch(input(), FlatPattern.ClassLike(ref(ctx.builtins.Str), ctx.builtins.Str, N, false)(Tree.Dummy), success)

  /** Construct a UCS split to match the prefix of the given scrutinee.
   * 
   *  @return The return value is a function that builds the split. */
  protected def makeStringPrefixMatchSplit(
      scrutinee: Scrut,
      pattern: SP,
  )(using Raise): MakePrefixSplit =
    val make = makeStringPrefixMatchSplitImpl(scrutinee, pattern)
    // Prefix patterns also receive non-strings when an outer match tries
    // different token kinds. Refine the input before reading its length or
    // invoking string helpers; a missing property is not a failed match.
    make.whenAccept: (makeConsequent, alternative) =>
      stringBranch(scrutinee, make(makeConsequent, alternative)) ~: alternative
  
  // With no further constraints, the longest prefix accepted by either
  // Str or the wildcard is the entire input, including the empty string.
  private def consumeString(scrutinee: Scrut): MakePrefixSplit = (success, _) =>
    val empty = TempSymbol(N, initErasedType = S(ErasedType.Str), "emptyString")
    Split.Let(empty, str(""), success(scrutinee, empty.toScrut, SeqMap.empty))

  private def makeStringPrefixMatchSplitImpl(
      scrutinee: Scrut,
      pattern: SP,
  )(using Raise): MakePrefixSplit = pattern match
    case ctor @ Constructor(target, arguments) =>
      (if newResolution then resolvedConstructor(ctor) else target.resolvedSym) match
        // The case when the target refers to a pattern parameter.
        case S(symbol: VarSymbol) =>
          makeMatchPrefixPatternParameterSplit(scrutinee, target, symbol, arguments, pattern.toLoc)
        case symbolOption => symbolOption.flatMap(_.asClsLike) match
          case S(symbol: PatternSymbol) =>
            makeMatchPrefixPatternSplit(scrutinee, target, symbol, arguments)
          // We accept the string class as a valid string pattern as it literally
          // means all strings.
          case S(symbol: ClassSymbol) if symbol is ctx.builtins.Str =>
            arguments match
              case S(args) if args.nonEmpty =>
                error(
                  msg"`${symbol.name}` does not take any arguments." -> target.toLoc,
                  msg"But the pattern has ${"sub-pattern" countBy args.size}." -> Loc(args)
                )
                RejectPrefixSplit
              case _ => consumeString(scrutinee)
          case S(_: ModuleOrObjectSymbol) | S(_: ClassSymbol) | N =>
            RejectPrefixSplit
    case union @ Composition(true, left, right) =>
      val makeLeft = makeStringPrefixMatchSplit(scrutinee, left)
      val makeRight = makeStringPrefixMatchSplit(scrutinee, right)
      // Preserve rejection so an enclosing guard or transformation can omit
      // its body from the prefix method. Even a sole viable arm must export
      // its bindings through the disjunction's joins.
      if (makeLeft is RejectPrefixSplit) && (makeRight is RejectPrefixSplit) then RejectPrefixSplit
      else (makeConsequent, alternative) =>
        val success: MakePrefixConsequent = (output, remaining, bindings) =>
          makeConsequent(output, remaining, joinedBindings(union, bindings))
        makeLeft(success, fallback(makeRight(success, alternative)))
    case Composition(false, left, right) => (makeConsequent, alternative) =>
      // Both sides must match the same input. The left side chooses a prefix,
      // but its output can be a transformed value of any type. Recover the
      // input prefix from the suffix and test the right side in full mode.
      // If it fails, we should check if `left` can match a different prefix.
      // TODO: Implement the correct backtracking behavior.
      makeStringPrefixMatchSplit(scrutinee, left)(
        (leftOutput, leftRemains, leftBindings) =>
          val size = app(State.builtinOpsMap("-").safeRef,
            tup(fld(sel(scrutinee(), "length")), fld(sel(leftRemains(), "length"))), "prefix length")
          val prefix = TempSymbol(N, initErasedType = S(ErasedType.Str), "prefix")
          val consumed = internalCall(stringTake, tup(fld(scrutinee()), fld(size)), "matched prefix")
          Split.Let(prefix, consumed, makeMatchSplit(prefix.toScrut, right)(
            (rightOutput, rightBindings) =>
              defer("product", tup(fld(read(leftOutput)), fld(read(rightOutput)))): output =>
                makeConsequent(output, leftRemains, leftBindings ++ rightBindings),
            alternative)),
        alternative)
    case Negation(pattern) =>
      // This case is tricky. The question is how many of characters should be
      // left to the continuation? For example, to match string "match is over"
      // against pattern `~"game" ~ " is over"`. The first step is to match
      // pattern `"game"` as a prefix of the input. After we found it doesn't
      // not match, how many characters should we consume in this step? From a
      // global perspective, we know that we should consume the prefix
      // `"match is "``, but with backtracking, we have to try every
      // combinations before we can make a conclusion.
      RejectPrefixSplit
    case Wildcard() => consumeString(scrutinee)
    case Literal(prefix: StrLit) => (makeConsequent, alternative) =>
      // Check if the scrutinee is the same as the literal. If so, we return
      // an empty string as the remaining value.
      val isLeadingSymbol = TempSymbol(N, initErasedType = S(ErasedType.Bool), "isLeading")
      val isLeadingTerm = callStringStartsWith(
        scrutinee(), Term.Lit(prefix), "the result of startsWith")
      val outputSymbol = TempSymbol(N, initErasedType = S(ErasedType.Str), "consumed")
      val outputTerm = callStringTake(scrutinee(), prefix.value.length, "the consumed part of input")
      val remainsSymbol = TempSymbol(N, initErasedType = S(ErasedType.Str), "remains")
      val remainsTerm = callStringDrop(scrutinee(), prefix.value.length, "the remaining input")
      Split.Let(isLeadingSymbol, isLeadingTerm,
        Branch(isLeadingSymbol.safeRef,
          Split.Let(outputSymbol, outputTerm,
            Split.Let(remainsSymbol, remainsTerm,
              makeConsequent(outputSymbol.toScrut, remainsSymbol.toScrut, SeqMap.empty)))
        ) ~: alternative)
    // Non-string literal patterns are directly discarded.
    case Literal(_) => RejectPrefixSplit
    case Range(_: StrLit, _: StrLit, _) =>
      // Consume the complete surrogate pair for a supplementary character.
      makeStringPrefixAutomatonSplit(scrutinee, pattern)
    // Other range patterns cannot be string prefixes.
    case Range(_, _, _) => RejectPrefixSplit
    case Concatenation(left, right) => (makeConsequent, alternative) =>
      makeStringPrefixMatchSplit(scrutinee, left)(
        (leftConsumedOutput, leftRemainingOutput, leftBindings) =>
          makeStringPrefixMatchSplit(leftRemainingOutput, right)(
            (rightConsumedOutput, rightRemainingOutput, rightBindings) =>
              defer("combinedOutput", app(add.safeRef,
                tup(fld(read(leftConsumedOutput)), fld(read(rightConsumedOutput))), "combined output")): output =>
                makeConsequent(output, rightRemainingOutput, leftBindings ++ rightBindings),
            alternative),
        alternative)
    // Tuples and records cannot be string prefixes.
    case Tuple(_, _) => RejectPrefixSplit
    case Record(_) => RejectPrefixSplit
    case Chain(first, second) => (makeConsequent, alternative) =>
      // This case is different because the first pattern might haven
      // non-string output. So, we should apply `makeMatchSplit` to the second
      // pattern, and finally pass the remains from the first pattern to the
      // continuation.
      makeStringPrefixMatchSplit(scrutinee, first)(
        (firstOutput, firstRemains, firstBindings) =>
          withInput(firstOutput): input =>
            makeMatchSplit(input, second)(
              (secondOutput, secondBindings) =>
                makeConsequent(secondOutput, firstRemains, firstBindings ++ secondBindings),
              alternative),
        alternative)
    case alias @ Alias(pattern, _) =>
      val make = makeStringPrefixMatchSplit(scrutinee, pattern)
      make.whenAccept:
        (makeConsequent, alternative) => make(
          (output, remains, bindings) => makeConsequent(output, remains, bindings + (alias.symbol -> output)),
          alternative)
    case spec @ Transform(pattern, _, _) =>
      val make = makeStringPrefixMatchSplit(scrutinee, pattern)
      make.whenAccept:
        val inner: SplitSequel[Scrut] = (success, failure) =>
          make((_, suffix, bindings) => success(suffix, bindings), failure)
        val run = transformed(spec, inner, prefix = true)
        (success, failure) => run((result, suffix) => success(result, suffix, SeqMap.empty), failure)
    case Guarded(pattern, guard) =>
      val make = makeStringPrefixMatchSplit(scrutinee, pattern)
      make.whenAccept:
        val inner: SplitSequel[(Output, Scrut)] = (success, failure) =>
          make((output, suffix, bindings) => success((output, suffix), bindings), failure)
        val test = guarded(pattern, guard, inner, prefix = true): outputs =>
          (Deferred(outputs.request("guardOutput")(pair => suspend(pair._1, reusable = true))),
            outputs.request("guardSuffix")(pair => pair._2()))
        (success, failure) => test((result, bindings) => success(result._1, result._2, bindings), failure)
    case annotated: Annotated =>
      checkPatternAnnotations(annotated)
      if requestsCompilation(annotated) then
        error(msg"String patterns are not yet supported by efficient compilation." -> annotated.pattern.toLoc)
      makeStringPrefixMatchSplit(scrutinee, annotated.pattern)
  
  /** Match `input` against the use `ctor` of the pattern definition `symbol`.
    * A use of a parametric string pattern compiles the instantiated pattern
    * in place (see `StringRegion.isParametricStringSite`). Any other use calls
    * the matcher methods of the definition. `needed` tells whether the output
    * of the match is used.
    */
  private def matchDefinition(input: Scrut, ctor: Constructor, symbol: PatternSymbol, needed: Bool): MakeSplit =
    if !isParametricStringSite(symbol, ctor.arguments) then
      makeMatchPatternSplit(input, ctor.target, symbol, ctor.arguments)
    else if symbol.defn.exists(d => stringOnlyAlternatives(d.pattern)) then
      makeStringRegionSplit(input, ctor, needed)
    else
      // Specialize the entire choice. The general matcher dispatches on
      // the input before sending only the string alternatives to the scanner.
      compilePattern(input, ctor, needed, Request.Explicit)

  /** Instantiate `pattern` and compile it to an automaton that matches the
    * whole input or a prefix of it, as `mode` says. The result is `N` when the
    * pattern cannot be compiled or exceeds a compilation limit, and the error
    * has been reported.
    */
  private def stringProgram(pattern: SP, mode: StringCompiler.Mode)(using Raise): Opt[StringCompiler.Compiled] =
    try
      val instantiator = new Instantiator(this, stringPosition = true, expand = N)
      val (instantiated, context) = instantiator(pattern, pattern.variables.varMap.valuesIterator)
      new StringCompiler(new PatternCompilationBudget)(using context).compile(instantiated, mode, pattern.toLoc)
    catch case limit: PatternCompilationLimit =>
      limit.report(pattern.toLoc)
      N

  private def stringTest = FlatPattern.ClassLike(ref(ctx.builtins.Str), ctx.builtins.Str, N, false)(Tree.Dummy)

  // A parser returns null on failure, so its result needs the top reference
  // representation until the tuple test succeeds. Output and capture slots
  // always contain nullary functions, even when the value itself is null.
  private def stringThunk = ErasedType.Function(rsc = S(false))

  private def letStringResult(name: Str, tpe: codegen.ErasedValueType, term: Term)
      (inner: TempSymbol => Split): Split =
    val symbol = TempSymbol(N, initErasedType = S(tpe), name)
    Split.Let(symbol, term, inner(symbol))

  /** Read the root-visible bindings of `program` from the tuple `result`
    * that its parser returned, in which they start at index `offset`, and
    * pass the temporaries holding them to `success`.
    */
  private def parseSlots(program: StringCompiler.Compiled, result: TempSymbol, offset: Int)
      (success: Ls[(VarSymbol, TempSymbol)] => Split): Split =
    val slots = program.visibleSlots.map: (symbol, index) =>
      (symbol, TempSymbol(N, initErasedType = S(stringThunk), symbol.name), index)
    slots.foldRight(success(slots.map((symbol, value, _) => symbol -> value))):
      case ((_, local, index), tail) =>
        Split.Let(local, callTupleGet(result.safeRef, offset + index, "string binding"), tail)

  /** Match a string and pass its suspended output and captures to the
    * continuation. A Boolean test needs only the reverse scanner.
    */
  private[ups] def runStringWhole(input: SimpleRef, program: StringCompiler.Compiled, needed: Bool, loc: Opt[Loc])
      (success: (TempSymbol, Ls[(VarSymbol, TempSymbol)]) => Split, failure: Split): Split =
    val recognize = program.recognitionSuffices(needed)
    val accepted =
      if recognize then
        val call = matchString(program.matcher, input)
        letStringResult("stringMatched", ErasedType.Bool, call): matched =>
          Branch(matched.safeRef, letStringResult("stringOutput", stringThunk, thunk(input))(success(_, Nil))) ~: failure
      else
        val call = parseString(program, input, loc)
        tempLet("parseResult", call): result =>
          val parsed = letStringResult("stringOutput", stringThunk, callTupleGet(result.safeRef, 0, "string output")): output =>
            parseSlots(program, result, 1)(success(output, _))
          Branch(result.safeRef, FlatPattern.Tuple(1, true), parsed) ~: failure
    // The scanner reads the length and UTF-16 units of the input.
    Branch(input, stringTest, accepted) ~: failure

  /** The bindings of a string match, each read from the temporary that
    * `parseSlots` assigned to its variable. */
  private def stringBindings(slots: Ls[(VarSymbol, TempSymbol)]): BindingMap =
    SeqMap.from(slots.iterator.map((symbol, local) => symbol -> Deferred(local.toScrut)))

  // The same source occurrence can reach both automaton builders, even
  // for a single range nested in a larger split. Remember failures only
  // for this split compiler and only for that occurrence. Other regions
  // can have independent prefix errors.
  private var failedWholeRegions = Set.empty[Identity[SP]]

  // Whole and prefix automata instantiate the same pattern separately.
  // Validate each annotated source occurrence once across those traversals.
  // Both automata must still report their own compilation failures.
  private var checkedAnnotations = Set.empty[Identity[SP.Annotated]]

  private[ups] def checkInstantiatedAnnotations(annotated: SP.Annotated)(using Raise): Unit =
    val key = Identity(annotated)
    if !checkedAnnotations.contains(key) then
      checkedAnnotations += key
      checkPatternAnnotations(annotated)

  /** Match the whole scrutinee against the string sequence `pattern` with
    * one automaton. A pattern that fails to compile matches nothing, and
    * `makeStringPrefixAutomatonSplit` does not compile it a second time.
    */
  private def makeStringRegionSplit(scrutinee: Scrut, pattern: SP, outputNeeded: Bool): MakeSplit =
    val diagnostics = new Diagnostic.Reporter(summon[Raise])
    val compiled = stringProgram(pattern, StringCompiler.Mode.Whole)(using diagnostics)
    if diagnostics.hasErrors then failedWholeRegions += Identity(pattern)
    compiled match
      case N => RejectSplit
      case S(program) => (success, failure) =>
        runStringWhole(scrutinee(), program, outputNeeded || program.visibleSlots.nonEmpty, pattern.toLoc)(
          (output, slots) => success(Deferred(output.toScrut), stringBindings(slots)), failure)

  /** The remainder is needed immediately for subsequent tests. The
    * consumed output and captures can wait until their first use.
    */
  private def makeStringPrefixAutomatonSplit(scrutinee: Scrut, pattern: SP): MakePrefixSplit =
    // A successful whole match compilation does not guarantee the prefix
    // boundary and trailing loop will fit within the same budget.
    if failedWholeRegions.contains(Identity(pattern)) then return RejectPrefixSplit
    stringProgram(pattern, StringCompiler.Mode.Prefix) match
      case N => RejectPrefixSplit
      case S(program) => (success, failure) =>
        val call = parseString(program, scrutinee(), pattern.toLoc)
        val accepted = tempLet("prefixResult", call): result =>
          val parsed = letStringResult("consumed", stringThunk, callTupleGet(result.safeRef, 0, "consumed prefix")): output =>
            letStringResult("remaining", ErasedType.Str, callTupleGet(result.safeRef, 1, "remaining input")): remaining =>
              parseSlots(program, result, 2): slots =>
                success(Deferred(output.toScrut), remaining.toScrut, stringBindings(slots))
          Branch(result.safeRef, FlatPattern.Tuple(2, true), parsed) ~: failure
        Branch(scrutinee(), stringTest, accepted) ~: failure

  /** A reporter for compiling the prefix method (`unapplyStringPrefix`) of a
    * definition with `makeStringPrefixMatchSplit`. It logs errors and warnings
    * without reporting them, and reports internal errors.
    *
    * Every definition gets a prefix method, including a definition that
    * matches no string. Element-by-element matching can report limitations of
    * that method even when no match calls it, for example for an annotated
    * body. Automaton construction uses the enclosing reporter directly,
    * including for standalone character ranges.
    *
    * Internal errors always reach the user. `softAssert` and `softTODO` exist
    * to be seen, and dropping them would hide a compiler bug that only a
    * prefix method can reach.
    */
  private def prefixMethodRaise: Raise =
    val report = summon[Raise]
    diagnostic => diagnostic.kind match
      case Diagnostic.Kind.Internal => report(diagnostic)
      case Diagnostic.Kind.Error | Diagnostic.Kind.Warning =>
        log(s"Suppressed while compiling `unapplyStringPrefix`: ${diagnostic.theMsg}")

  /** Can a direct split match this subpattern without introducing a choice
    * or calling a named transformation?
    */
  private def simple(p: SP, inClass: Bool): Bool =
    def body(name: PatternSymbol): Opt[SP] =
      name.defn.collect:
        case d if d.parameters.isEmpty => d.pattern
    def predicate(p: SP): Bool = p match
      case Composition(true, l, r) => predicate(l) && predicate(r)
      case Constructor(target, N) => target.resolvedSym.exists(_.asPat.isEmpty)
      case _: (Literal | Range | Wildcard) => true
      case _ => false
    p match
      case Constructor(target, args) => target.resolvedSym.exists: sym =>
        sym.asClsLike match
          case S(name: PatternSymbol) => args.isEmpty && body(name).exists(predicate)
          case S(_) => args.forall(_.forall(simple(_, inClass = true)))
          // A parameter can transform a field. Keep such constructors in
          // the multi-matcher so unchanged instances can be shared.
          case N => !inClass && args.isEmpty && sym.isInstanceOf[VarSymbol]
      case Alias(inner, _) => simple(inner, inClass)
      case Tuple(fields, N) => fields.forall(simple(_, inClass))
      case Guarded(inner, _) => simple(inner, inClass)
      case _: (Literal | Range | Wildcard) => true
      case _ => false

  /** A direct split can pass field bindings straight to a transformation.
    * Keep choices at the top level so each arm has one success continuation.
    * Named subpatterns must be simple predicates, since expanding recursion
    * or nested choices here could multiply work at every level.
    */
  private def directBody(pattern: SP, step: Bool): Bool =
    def eligible(p: SP): Bool = p match
      case Composition(true, l, r) => eligible(l) && eligible(r)
      case Transform(inner, _, _) => simple(inner, inClass = false)
      case _ => simple(p, inClass = false)
    def hasInputs(p: SP): Bool = p match
      case Composition(true, l, r) => hasInputs(l) || hasInputs(r)
      case Transform(_, params, _) => params.nonEmpty
      case _ => false
    eligible(pattern) && (step || hasInputs(pattern))

  /** Recover a small local predicate without expanding its choice into
    * the caller or exposing the bindings of its guard.
    */
  private def directPredicate(key: Pattern.Instantiation): Opt[Constructor] =
    key.source.filter: call =>
      call.arguments.isEmpty && key.symbol.defn.exists(canInlinePredicate(call.target, _))

  /** Recover a direct split for the rewrite rules left after separating
    * the descents of a recursive step. These no longer name a definition.
    * Each rule has a single success path and consumes its own bindings.
    * Named predicates finish their own choices before the rule continues.
    */
  private def directRules(pattern: Pat): Opt[SP] =
    import Compiler.mapOption
    // mapOption accumulates in reverse. Restore the source order of both
    // constructor arguments and rules before emitting the split.
    def tests(ps: Iterator[Pat]): Opt[Ls[SP]] = ps.mapOption(test).map(_.reverse)
    def test(p: Pat): Opt[SP] = p match
      case Pattern.Wildcard => S(Wildcard())
      case Pattern.Literal(lit) => S(Literal(lit))
      case Pattern.Range(_, lo, hi, inclusive) => S(Range(lo, hi, inclusive))
      case Pattern.RuntimeCall(call: Constructor) => S(call)
      case Pattern.Synonym(key) => directPredicate(key)
      // A transform discards the enclosing structure, but an alias can
      // observe it. Substitution may hide the need to rebuild a class
      // from its fields, e.g. when Box(P) matches a subclass and P is 1.
      case Pattern.Rename(inner: Pattern.Structured[?], _) if inner.rebuild => N
      case Pattern.Rename(inner, name) => test(inner).map(Alias(_, name.id)(name))
      case Pattern.ClassLike(head, fields, _) =>
        tests(fields.iterator.flatMap(_.valuesIterator)).map: args =>
          val ctor = Constructor(Compiler.preservedReference(head.constructor), fields.map(_ => args))
          ctor.resolvedTargets = head.symbol :: Nil
          ctor
      case Pattern.Tuple(fields, N, _) => tests(fields.iterator).map(Tuple(_, N))
      case _ => N
    def rule(p: Pat): Opt[SP] = p match
      // A guard can use aliases that the transformation never reads.
      // Keep joins that rename an exported binding in the general matcher.
      case Pattern.Extract(Pattern.Guarded(inner, _, exports, guard), params, term)
          if exports.forall((a, b) => a is b) =>
        test(inner).map(p => Transform(Guarded(p, guard), params, term))
      case Pattern.Extract(inner, params, term) => test(inner).map(Transform(_, params, term))
      case _ => N
    pattern match
      case Pattern.Or(arms) if arms.nonEmpty =>
        arms.iterator.mapOption(rule).map(_.reverse.reduceLeft(Composition(true, _, _)))
      case single => rule(single)

  private def guardedPredicate(name: PatternSymbol): Bool =
    name.defn.exists(_.pattern.isInstanceOf[SP.Guarded])

  /** Choose a direct matcher for scans with disjoint recursive paths.
    * Share failure paths when a guard can reject a long prefix, and merge
    * common constructor tests for unguarded scans. Use the general matcher
    * if we cannot prove that at most one recursive call can run per step.
    *
    * A multi-matcher would specialize that call for each combination of tests
    * on the remaining input, even when the first rule already succeeded.
    */
  private def scanStrategy(defn: PatternDef, body: Pat, budget: PatternCompilationWorkBudget)(using Context): ScanStrategy =
    import Pattern.*
    import ScanStrategy.*
    // Only the rules can invoke a parameter. Repeated calls on the same
    // input need the multi-matcher to share their result.
    var seenCall = false
    var seenChoice = false
    var guarded = false
    def test(p: Pat, inRule: Bool): Bool = p match
      case And(Nil) | _: Pattern.Literal | _: Pattern.Range => true
      case ClassLike(_, fields, _) => fields.forall(_.valuesIterator.forall(test(_, inRule)))
      case Rename(inner: Structured[?], _) if inner.rebuild => false
      case Rename(inner, _) => test(inner, inRule)
      case Synonym(key) =>
        // A guard in an inlined predicate can reject the input after its
        // head test succeeds, even when the enclosing rule has no guard.
        if guardedPredicate(key.symbol) then guarded = true
        directPredicate(key).nonEmpty
      // An inline choice can duplicate its continuation. Allow one pair
      // of disjoint tests, so a failing call cannot enter the other arm.
      case Or(l :: r :: Nil) if !inRule && !seenChoice =>
        seenChoice = true
        test(l, inRule) && test(r, inRule) && !l.mayOverlap(r, budget)
      case RuntimeCall(_: VarSymbol) if inRule && !seenCall =>
        seenCall = true
        true
      case _ => false
    // All side tests must precede the recursive call. Keep the multi-matcher
    // where it can reuse a node whose reconstructed fields are unchanged.
    def descent(p: Pat): Bool = p match
      case Synonym(key) => (key.symbol is defn.sym) &&
        key.arguments.corresponds(defn.patternParams)((arg, param) => arg == RuntimeCall(param.sym))
      case ClassLike(h, S(fields), _) if fields.nonEmpty && !Compiler.plainData(h) =>
        fields.valuesIterator.take(fields.size - 1).forall(test(_, inRule = false)) && descent(fields.last._2)
      case _ => false
    val root = body match
      case Synonym(key) => summon[Context].get(key)
      case _ => body
    root match
      case Or(arms) if defn.extractionParams.isEmpty &&
          PatternAnalysis.localPattern(defn.sym) =>
        val (rules, paths) = arms.partitionMap:
          case Extract(pattern = Guarded(pattern = p)) =>
            guarded = true
            L(p)
          case Extract(pattern = p) => L(p)
          case path => R(path)
        // Bound the pairwise check. Disjointness must follow from tests
        // before recursion, or failure could retry a suffix exponentially.
        if rules.isEmpty || paths.isEmpty || paths.sizeCompare(4) > 0 then return General
        val prefixes = paths.collect:
          case path @ ClassLike(h, S(fields), _) if fields.nonEmpty && descent(path) =>
            ClassLike(h, S(fields.updated(fields.last._1, Pattern.Wildcard)), rebuild = false)
        if paths.size != prefixes.size || !rules.forall(test(_, inRule = true)) then return General
        val disjoint = prefixes.tails.forall:
          case first :: rest => !rest.exists(first.mayOverlap(_, budget))
          case Nil => true
        if !disjoint then General
        else if guarded then ShareFallbacks
        else MergeTests
      case _ => General

  /** Recognize a fold with one transforming constructor arm that binds the
    * results of recursive calls on individual fields. All other fields and
    * arms must qualify for direct matching on their own.
    */
  private def directFold(name: PatternSymbol, pattern: SP): Bool =
    def child(p: SP): Bool = p match
      case Alias(call @ Constructor(_, N), _) => call.resolvedTargets match
        case (target: PatternSymbol) :: Nil => target is name
        case _ => false
      case _ => false
    // A single arm can call the worker once per child and pass its suspended
    // output straight to the transformation. Competing recursive arms need
    // the multi-matcher. Retrying a child after a later field fails can
    // double the work at every level.
    def recursiveArms(p: SP): Opt[Int] = p match
      case Composition(true, l, r) =>
        for
          left <- recursiveArms(l)
          right <- recursiveArms(r)
        yield left + right
      case Transform(ctor @ Constructor(_, S(fields)), _, _)
          if ctor.classOperand.resolvedSym.exists(_.asCls.nonEmpty) && fields.exists(child) =>
        Option.when(fields.forall(f => child(f) || simple(f, inClass = true)))(1)
      case _ => Option.when(directBody(p, step = true))(0)
    recursiveArms(pattern).contains(1)

  /** Call a local fold, which returns false or a suspended output. Only the
    * outer call introduces the function. Recursive calls use its local name.
    */
  private def callFold(input: Scrut, matcher: Compiler.Matcher, definitions: Ls[TermDefinition]): MakeSplit =
    (success, failure) =>
      val call = internalCall(matcher.ref, tup(fld(input())), "fold result")
      val term = if definitions.isEmpty then call else Term.Blk(definitions, call)
      val (output, next) = workerOutput(deferred = true)(success(_, SeqMap.empty))
      tempLet("foldResult", term): result =>
        onMatch(result, output, N, next, failure)

  /** Keep the named worker's MatchSuccess wrapper outside the recursion.
    * The local function returns the winning output thunk directly.
    */
  private def makeFoldSplit(input: Scrut, name: PatternSymbol, pattern: SP): MakeSplit =
    val matcher = Compiler.Matcher("fold", N)
    // Scope the recursive binding to this function. The prefix matcher
    // and calls outside the fold use the named pattern's methods.
    val compiler = new SplitCompiler(inlinePredicates, S(name -> matcher))
    // This matcher is the whole matcher of `name`: the one place that lowers
    // the guards of `pattern` without cloning them.
    val make = compiler.makeMatchSplit(matcher.input.toScrut, pattern, true)
    val definition = matcher.define(compiler.directMatcherBody(make, ResultMode.Once))
    callFold(input, matcher, definition :: Nil)

  /** Complete a direct match that exports no aliases.
    * An eager matcher returns the winning transformation's
    * result and the other modes return it suspended, so that callers that only
    * test the input can discard it. A failed match returns the absence of a
    * step in an eager matcher and false in the other modes.
    *
    * A guard brings its own alias bindings and term into the body. Only
    * the definition's whole matcher may lower those bindings directly.
    */
  private def directMatcherBody(make: MakeSplit, mode: ResultMode): Term =
    val eager = mode is ResultMode.Eager
    val failure = if eager then State.patternHelpers.noStep.safeRef else Term.Lit(Tree.BoolLit(false))
    val split = make(
      (output, _) => Split.Else(if eager then read(output) else suspend(output, mode is ResultMode.Full)),
      Split.Else(failure))
    Term.SynthIf(split)

  /** Does this rule need its own bindings or a separate failure path?
    * A guard can bind aliases and local names even inside a field.
    * A transformation gets a fresh lambda in `transformed`.
    */
  private def needsRuleClone(pattern: SP): Bool =
    // A computed receiver can itself contain a binding scope.
    def path(t: Term): Bool = t.withoutCaptures match
      case _: (Term.SimpleRef | Term.SelfRef) => true
      case ref: Term.MemberRef => ref.keyAccess.isEmpty
      case sel @ Term.NewSel(prefix, _, N) => sel.keyAccess.isEmpty && path(prefix)
      case _ => false
    pattern match
      case Transform(inner, _, _) => needsRuleClone(inner)
      case Alias(inner, _) => needsRuleClone(inner)
      case ctor @ Constructor(_, args) =>
        // An inlined predicate already has fresh bindings. Its guard can
        // nevertheless reject a long prefix. Separate field symbols let
        // normalization share the fallback across those failures.
        val guarded = ctor.resolvedTargets.exists:
          case name: PatternSymbol => guardedPredicate(name)
          case _ => false
        guarded || !path(ctor.classOperand) || args.exists(_.exists(needsRuleClone))
      case Tuple(fields, N) => fields.exists(needsRuleClone)
      case _: (Literal | Range | Wildcard) => false
      case _ => true

  /** Use a single local function for a bounded match without exported aliases. */
  private def directMatcher(pattern: Pat, mode: ResultMode): Opt[Compiler.MatcherGroup] =
    val eager = mode is ResultMode.Eager
    val body = pattern match
      case Pattern.Synonym(Pattern.Instantiation(symbol, Nil, Instantiator.Enclosing.Own)) =>
        symbol.defn.collect:
          case d if d.parameters.isEmpty && directBody(d.pattern, step = eager) => portableBody(d)
      case _ if eager && newResolution => directRules(pattern)
      case _ => N
    body.map: rules =>
      val matcher = Compiler.Matcher("matcher", N)
      val input = matcher.input.toScrut
      // Each arm ends in a return and exports no bindings, so there is
      // no join to build. Keep the same field symbols in unguarded rules
      // so normalization can merge nested tests and field reads.
      def make(p: SP): MakeSplit = p match
        case Composition(true, l, r) => make(l) | make(r)
        case _ =>
          val rule = makeMatchSplit(input, p, true)
          // The definition and each use of these rules need distinct
          // bindings for guard aliases and parameters of function literals
          // in guards. Clone the split because `directReference` needs the
          // original owner path to recognize inlined predicates. Attach the
          // fallback after cloning so no rule copies its successors.
          if needsRuleClone(p) then (success, failure) => rule(success, Split.End).mkClone ~~: failure
          else rule
      matcher -> (matcher.define(directMatcherBody(make(rules), mode)) :: Nil)

  /** Build an entry point for the requested use of its output. Return the
    * actual calling convention with the matcher and its local definitions.
    * A direct matcher runs only the winning transformation. Multi-matchers
    * also run speculative field matchers, so even an immediate consumer
    * may need to force a suspended result.
    */
  private[ups] def buildMatcher(pattern: Pat, demand: ResultMode, budget: PatternCompilationWorkBudget)(using Context):
      (ResultMode, Compiler.MatcherGroup) =
    def general(mode: ResultMode) = mode -> (new Compiler(this, budget)).buildMatcher(pattern, mode)
    // Keep head-only dispatch in the multi-matcher. It can specialize
    // literal branches against ranges without performing comparisons.
    if demand is ResultMode.MatchOnly then general(demand)
    else if (demand isnt ResultMode.Full) && Compiler.canEvaluateEagerly(pattern) then general(ResultMode.Eager)
    else directMatcher(pattern, demand) match
      case S(group) => demand -> group
      case N => general(if demand is ResultMode.Eager then ResultMode.Once else demand)

  private def directDefinition(name: PatternSymbol, pattern: SP): Bool =
    // A definition that only forwards to another pattern has no
    // tests of its own to combine with the callee's. Call the compiled
    // method once, keeping specialization for enclosing matches.
    val forwards = pattern match
      case Constructor(target, _) => target.resolvedSym.flatMap(_.asPat).exists(_ isnt name)
      case _ => false
    forwards || directBody(pattern, step = true)

  /** Compile a non-backtracking match. Known pattern arguments specialize
    * their definitions. An enclosing unapply can also supply a pattern
    * object at runtime, which the matcher calls when it reaches that test.
    */
  private def compilePattern(scrutinee: Scrut, pattern: SP, outputNeeded: Bool, request: Request): MakeSplit =
    val budget = new PatternCompilationWorkBudget("patternMatcherWorkLimit", config.patternMatcherWorkLimit)
    // Fixed-point preparation is eager, whereas ordinary matcher generation
    // runs when the returned split builder is invoked. Abort either phase at
    // this source boundary, before any partial matcher definitions escape.
    def guarded[A](fallback: => A)(body: => A): A =
      try body
      catch case limit: PatternCompilationLimit =>
        limit.report(pattern.toLoc)
        fallback
    guarded[MakeSplit](RejectSplit):
      val makeSplit = prepareCompiledPattern(scrutinee, pattern, outputNeeded, request, budget)
      (makeConsequent, alternative) => guarded(alternative):
        makeSplit(makeConsequent, alternative)

  private def prepareCompiledPattern(
      scrutinee: Scrut, pattern: SP, outputNeeded: Bool, request: Request, budget: PatternCompilationWorkBudget
  ): MakeSplit =
    // Fixed-point patterns — patterns piping their own output back into
    // themselves, such as `pattern S = P as S | _` — are compiled to an
    // iterative matcher machine instead of the multi-matcher scheme below
    // (see `FixedPointCompiler`). Fixed-point-shaped patterns the machine
    // compilation does not support fall back to the naive translation.
    // An imported pattern or a member can refer to private names and
    // instance fields. Keep even a fixed-point machine on its receiver.
    // A parametric string site needs its arguments here. Sending it back
    // to matchDefinition would request the same specialization again.
    pattern match
      case Constructor(target, args) if newResolution && request == Request.Explicit &&
          target.resolvedSym.flatMap(_.asPat).exists(name =>
            !PatternAnalysis.localPattern(name) && !isParametricStringSite(name, args)) =>
        return makeMatchSplit(scrutinee, pattern, outputNeeded)
      case _ => ()
    val compiler = FixedPointCompiler(this, request, budget)
    val outcome = compiler.compile(pattern)
    // Check the plan selected for this body. A specialization at another
    // site can populate the symbol's cache before we lower the definition.
    request match
      case Request.Refocus(annotation) => outcome match
        case S(FixedPointCompiler.Outcome.Compiled(plan, _)) if plan.search != Search.Refocus =>
          error(msg"`@refocus` requires a recursive evaluation context." -> annotation.toLoc,
            msg"This loop would search from the root on every step." -> pattern.toLoc)
          return RejectSplit
        case S(FixedPointCompiler.Outcome.Compiled(_, _)) => ()
        case S(FixedPointCompiler.Outcome.Unsupported) => return RejectSplit
        case N =>
          error(msg"`@refocus` requires a fixed-point pattern definition." -> annotation.toLoc)
          return RejectSplit
      case _ => ()
    outcome match
      case S(FixedPointCompiler.Outcome.Compiled(plan, outputPattern)) =>
        // A body-annotated definition is fully machine-compiled, so mirror
        // the eager diagnostics of `compilePatternImpl` here. At a match
        // site, the shorthand sub-pattern is matched naively and warns on
        // its own, and the definition itself has no extraction parameters.
        if pattern.isInstanceOf[SP.Chain] || pattern.isInstanceOf[SP.Composition] then
          warnOnDiscardedExtractionOutputs(pattern)
        val run = compiler.reusableMethod(pattern) match
          case S((target, name)) => makeMatchPatternSplit(scrutinee, target, name, N)
          case N => makeFixedPointMatchSplit(scrutinee, plan.build(compiler))
        // The shorthand P(Q) matches Q against the machine's output and
        // forwards Q's result. Keep this continuation at the match site.
        outputPattern match
          case N => run
          case S(subPattern) => (makeConsequent, alternative) =>
            run((output, _) => withInput(output): input =>
              makeMatchSplit(input, subPattern, outputNeeded)(makeConsequent, Split.End),
              alternative)
      case S(FixedPointCompiler.Outcome.Unsupported) =>
        makeMatchSplit(scrutinee, pattern, outputNeeded)
      case N if request == Request.Explicit => compilePatternImpl(scrutinee, pattern, outputNeeded, N, budget)
      case N => makeMatchSplit(scrutinee, pattern, outputNeeded)

  /** Embed a compiled fixed-point machine at a match site: bind the machine
    * as a local function, call it on the scrutinee, and destructure the
    * resulting suspended output.
    *
    * A machine is only ever built when it fully implements the pattern (see
    * `FixedPointCompiler.unmatchedIntermediates`), so a failed run simply
    * fails the match. There is deliberately no naive retry here: it would
    * redo every rewriting step the machine already performed, which is
    * observable whenever a transformation has side effects. */
  private def makeFixedPointMatchSplit(
      scrutinee: Scrut,
      build: => FixedPointCompiler.Machine
  ): MakeSplit = (makeConsequent, alternative) =>
    val machine = build
    val matcherSymbol = TempSymbol(N, initErasedType = N, "fixedPointMatcher")
    val matcherBody = Term.Blk(
      machine.prelude :+ Term.SynthWhile(machine.loop), machine.result)
    val callTerm = internalCall(matcherSymbol.safeRef, tup(fld(scrutinee())), "fixed-point match result")
    Split.Let(matcherSymbol, Term.erasedLambda(machine.params, matcherBody, N),
      tempLet("fixedPointResult", callTerm): resultSymbol =>
        val outputSymbol = TempSymbol(N, initErasedType = N, "output").toScrut
        val consequent = makeConsequent(Deferred(outputSymbol), SeqMap.empty)
        onMatch(resultSymbol, outputSymbol.symbol, N, consequent, alternative))

  private def compilePatternImpl(scrutinee: Scrut, pattern: SP, outputNeeded: Bool,
      owner: Opt[PatternSymbol], budget: PatternCompilationWorkBudget): MakeSplit = (success, failure) => scoped("ucs:ups:compilation"):
    compiledSplit(scrutinee, pattern, outputNeeded, owner, success, failure, budget)

  private def compiledSplit(scrutinee: Scrut, pattern: SP, outputNeeded: Bool,
      owner: Opt[PatternSymbol], makeConsequent: MakeConsequent, alternative: Split, budget: PatternCompilationWorkBudget): Split =
    warnOnDiscardedExtractionOutputs(pattern)
    // The record of bindings that the matcher returns has no field for the variables of pattern arguments.
    val variables = boundVariables(pattern)
    val outputSymbol = TempSymbol(N, initErasedType = N, "patternOutput")
    val output = Deferred(outputSymbol.toScrut)
    val bindingsSymbol = TempSymbol(N, initErasedType = N, "bindings")
    // The branch refers to the original alias symbols; the matcher's bindings
    // record supplies their values. Build the branch before the matcher, which
    // computes only the bindings that the branch reads: the matcher then takes
    // no slice for an unused tuple spread, for example.
    val bindings = variables.map(symbol => symbol -> new LazyScrut(S(symbol.nme)))
    val consequentWithBindings = Option.when(variables.nonEmpty):
      bindings.foldRight(makeConsequent(output, deferredBindings(bindings))):
        case ((symbol, value), tail) => value.toLet(entry(bindingsSymbol.safeRef, symbol.nme), tail)
    val used = bindings.iterator.collect { case (symbol, value) if !value.isPending => symbol }.toSet
    // Instantiate the pattern and all patterns used in it.
    // An explicit request can combine local patterns that opted out
    // separately, e.g. two recursive checks on the same list. Keep the
    // root so an unsupported construct there gets its own diagnostic.
    val instantiator = new Instantiator(this, stringPosition = false, expand = Option.when(owner.isEmpty)(pattern))
    val (synonym, context) = owner match
      case S(name) if name.defn.exists(_.parameters.isEmpty) => instantiator.named(name)
      case _ => instantiator(pattern, pattern.variables.varMap.valuesIterator.filter(binding => used(binding.symbol)))
    val strategy = owner.flatMap(_.defn) match
      case S(d) if variables.isEmpty => scanStrategy(d, synonym, budget)(using context)
      case _ => ScanStrategy.General
    if strategy is ScanStrategy.MergeTests then
      return makeMatchSplit(scrutinee, pattern, outputNeeded)(makeConsequent, alternative)
    if strategy is ScanStrategy.ShareFallbacks then
      // A guard can fail after testing a long prefix. Separate scrutinees
      // let normalization share the remaining alternatives across failures
      // without specializing them for every earlier field test. Unguarded
      // scans benefit from merging common constructor tests.
      // Combine the rules with `|`, so that an alternative that can fall
      // through counts among `openFallbacks`, as in every other choice.
      def rules(p: SP): MakeSplit = p match
        case Composition(true, l, r) => rules(l) | rules(r)
        case _ => (success, failure) => tempLet("scan", scrutinee()): local =>
          makeMatchSplit(local.toScrut, p, outputNeeded)(success, failure)
      return rules(pattern)(makeConsequent, alternative)
    // Decide whether the compiled matcher needs to produce outputs or can
    // represent success and failure using Boolean values.
    //
    // A transform-free match can supply the original input. Extraction
    // arguments and aliases can require values even for a Boolean caller.
    val needsValues = used.nonEmpty || hasExplicitExtractionMatches(scrutinee, pattern) ||
      carriesExtractionSlots(context) ||
      (outputNeeded && !synonym.preservesOriginalScrutinee(budget)(using context, summon[Raise]))
    // A bare @compile reference can use the same suspended result as
    // the named worker. A predicate or eager rewrite can avoid that
    // boundary entirely, so retain its specialized calling convention.
    val erasure = summon[codegen.Erasure]
    (pattern, synonym) match
      case (Constructor(target, N), Pattern.Synonym(Pattern.Instantiation(name, Nil, Instantiator.Enclosing.Own)))
          if newResolution && owner.isEmpty && needsValues && PatternAnalysis.localPattern(name) &&
            erasure.deferredOutputs(name) && !erasure.requiresDirectMatch(name) &&
            name.defn.exists(d => d.parameters.isEmpty && !directDefinition(name, d.pattern)) &&
            !Compiler.canEvaluateEagerly(synonym)(using context, summon[Raise], erasure) =>
        softAssert(consequentWithBindings.isEmpty, "A bare pattern reference cannot export bindings")
        return makeMatchPatternSplit(scrutinee, target, name, N)(makeConsequent, alternative)
      case _ => ()
    // Build the continuation before choosing the cache policy. Like a
    // worker output, a compiled output can be read again on backtracking.
    val consequent =
      if needsValues then consequentWithBindings.getOrElse(makeConsequent(output, SeqMap.empty))
      // A branch built before choosing the matcher mode expects a suspended
      // output even when it reads no variables. In this mode it returns the input.
      else consequentWithBindings.fold(makeConsequent(scrutinee, SeqMap.empty)):
        Split.Let(outputSymbol, thunk(scrutinee()), _)
    val shared = used.nonEmpty || output.needsCache(openFallbacks)
    val immediate =
      if !needsValues || shared then N else immediateRead(outputSymbol, consequent)(outputSymbol.safeRef)
    val demand =
      if !needsValues then ResultMode.MatchOnly
      else if shared then ResultMode.Full
      else if immediate.nonEmpty then ResultMode.Eager
      else ResultMode.Once
    val (resultMode, (matcher, implementations)) = buildMatcher(synonym, demand, budget)(using context)
    implementations.foreach(d => log(d.showDbg))
    val call = internalCall(matcher.ref, tup(fld(scrutinee())), "result of matcher function")
    val resultTerm = Term.Blk(implementations, call)
    resultMode match
      case ResultMode.MatchOnly =>
        val resultSymbol = TempSymbol(N, initErasedType = S(ErasedType.Bool), "matchSuccess")
        Split.Let(resultSymbol, resultTerm, Branch(resultSymbol.safeRef, consequent) ~: alternative)
      case ResultMode.Eager =>
        immediate match
          case S(body) => Split.Let(outputSymbol, resultTerm, onEagerMatch(outputSymbol, body, alternative))
          case N =>
            // A worker promises a suspended output. Wrap only the final
            // value at this boundary, keeping all recursive calls eager.
            tempLet("matchResult", resultTerm): result =>
              onEagerMatch(result, Split.Let(outputSymbol, thunk(result.safeRef), consequent), alternative)
      case ResultMode.Full | ResultMode.Once =>
        tempLet("matchResult", resultTerm): result =>
          onMatch(result, outputSymbol, Option.when(used.nonEmpty)(bindingsSymbol), consequent, alternative)
  
  private def reportNonProgress(site: SP): Unit =
    error(msg"This recursive prefix call can repeat without consuming any input." -> site.toLoc,
      msg"Match a nonempty prefix before returning to the same pattern." -> N)

  /** Compile whole-value and prefix matches once each. Public methods
    * expose concrete results. Nested matches use the same implementations
    * with the output suspended, keeping a prefix's suffix available for
    * the next test. Input-preserving patterns need only the public methods.
    */
  private def matchers[A](owner: InnerSymbol, pattern: SP, parameters: Ls[Param],
      extractions: Ls[Param], confined: Bool)
      (emit: (Bool, Opt[PatternHelper], ParamList, Split) => A): Ls[A] =
    val deferred = owner match
      case named: PatternSymbol => summon[codegen.Erasure].deferredOutputs(named)
      case _ => !preservesOriginalScrutinee(pattern)
    // Nested callers only test for MatchSuccess. Returning false lets a failed
    // child reject an entire fold without allocating and freezing a failure
    // at every level. The public method supplies a fresh MatchFailure(null).
    // Detailed match errors would need a way to pass their payload through
    // the worker to that method.
    def failure: Split = Split.Else(if deferred then Term.Lit(Tree.BoolLit(false)) else makeMatchFailure())
    def extractedOutput(output: Output, bindings: BindingMap): Term =
      def getBinding(p: Param) =
        pattern.variables.varMap.get(p.sym.name).flatMap(b => bindings.get(b.symbol))
          .fold(Term.Error().withLocOf(p))(read)
      extractions match
        // A pattern without extraction parameters returns its whole output. A single parameter
        // supplies the output directly, and several form a tuple in declaration order.
        // A worker transfers its thunk to one caller. The public adapter
        // forces it once and nested matchers protect reuse in `workerOutput`.
        case Nil => if deferred then suspend(output, reusable = false) else read(output)
        case ps =>
          def result = if ps.tail.isEmpty then getBinding(ps.head) else tup(ps.map(getBinding))
          if deferred then thunk(result) else result
    val sequence = Option.when(confined && containsStringSeq(pattern))(regionSupport(pattern, Set.empty))
    // A prefix worker can call itself without ever running the whole matcher.
    // Reject both entry points before generating either recursive body.
    val valid = sequence match
      case S(RegionSupport.UnsafeRecursion(site)) =>
        reportNonProgress(site)
        false
      case _ => confined
    def methods(prefix: Bool, body: Scrut => Split): Ls[A] =
      def input() = VarSymbol(Ident("input"), erasedType = Option.when(prefix)(ErasedType.Str), mut = false)
      def params(scrut: VarSymbol) =
        // Pattern parameters are passed as objects, followed by the scrutinee.
        val arguments = parameters.map(p => p.copy(flags = FldFlags.empty)(p.toLoc))
        PlainParamList(arguments :+ Param.simple(scrut))(N)
      val scrut = input()
      val split = if valid then body(scrut.toScrut) else failure
      log(dbg"Translated `${if prefix then "unapplyStringPrefix" else "unapply"}`: ${split.prettyPrint}")
      if !deferred then emit(prefix, N, params(scrut), split) :: Nil
      else
        val argument = input()
        val self = Term.SelfRef(owner)(Ident("this"))
        val args = tup(parameters.iterator.map(_.sym.safeRef) ++ Iterator.single(argument.safeRef))
        val method = owner match
          case named: PatternSymbol => sel(self, (if prefix then named.unapplyStringPrefix else named.unapply).deferred)
          case _ => sel(self, if prefix then State.patternUnapplyStringPrefixSymbol else State.patternUnapplySymbol)
        val call = internalCall(worker(method, workerKey(prefix)), args, "pattern result")
        val strict = adaptResult(call, prefix)(force, _ => makeMatchFailure())
        emit(prefix, S(State.patternHelpers.key(prefix)), params(scrut), split) ::
          emit(prefix, N, params(argument), strict) :: Nil
    val stringRegion = !forTyping && parameters.isEmpty && sequence.contains(RegionSupport.Supported)
    def wholeMatcher(input: Scrut): MakeSplit =
      val needed = extractions.isEmpty
      def direct = makeMatchSplit(input, pattern, needed)
      def strings: MakeSplit =
        // A transformation around a recursive sequence belongs inside
        // its automaton so each activation captures its own bindings.
        val region = makeStringRegionSplit(input, pattern, needed)
        if stringOnlyAlternatives(pattern) then region
        else (success, failure) =>
          // A failed string parse must not retry the general matcher.
          softAssert(failure.isFull, "definition matcher requires a complete failure continuation")
          Branch(input(), stringTest, region(success, failure)) ~: direct(success, failure)
      owner match
        case _ if forTyping => direct
        case name: PatternSymbol =>
          val naive = name.defn.exists(_.naiveMatching)
          val waiver = name.defn.flatMap(_.unfocusedAnnotation)
          name.defn.flatMap(_.refocusAnnotation) match
            case S(annotation) if naive =>
              error(msg"`@refocus` and `@naiveMatching` cannot be used together." -> annotation.toLoc)
              RejectSplit
            case S(annotation) if waiver.isDefined =>
              error(msg"`@refocus` and `@unfocused` cannot be used together." -> annotation.toLoc)
              RejectSplit
            case S(annotation) if extractions.nonEmpty =>
              error(msg"`@refocus` requires a definition without extraction parameters." -> annotation.toLoc)
              RejectSplit
            case S(annotation) if !PatternAnalysis.localPattern(name) =>
              // The machine specializes the definitions that the step refers to. A member
              // of a class keeps ordinary matching, since each instance of the class can
              // give these definitions different captured values. So does a member of an
              // object or a module nested in a class, an object or a function, which can
              // read the values of each instance or call around it.
              val place = name.defn.flatMap(_.owner) match
                case S(_: ClassSymbol) => "a class"
                case _ => "an object or a module nested in a class, an object or a function"
              error(msg"`@refocus` requires a definition outside of ${place}." -> annotation.toLoc)
              RejectSplit
            case S(annotation) =>
              // The requirement concerns the body whether or not it also carries `@compile`.
              // Validate its annotations here, since this path does not go through the case
              // of `makeMatchSplit` that handles an annotated pattern.
              val body = pattern match
                case annotated: Annotated =>
                  checkPatternAnnotations(annotated)
                  annotated.pattern
                case _ => pattern
              compilePattern(input, body, needed, Request.Refocus(annotation))
            case N if naive && waiver.isDefined =>
              // `@unfocused` describes the loop of a compiled matcher, and `@naiveMatching`
              // asks for a matcher without one.
              error(msg"`@unfocused` and `@naiveMatching` cannot be used together." -> waiver.flatMap(_.toLoc))
              RejectSplit
            case N if stringRegion => strings
            case N if !newResolution || naive || directDefinition(name, pattern) => direct
            case N if !summon[codegen.Erasure].requiresDirectMatch(name) =>
              if parameters.isEmpty && extractions.isEmpty && directFold(name, pattern) then
                makeFoldSplit(input, name, pattern)
              else
                val budget = new PatternCompilationWorkBudget("patternMatcherWorkLimit", config.patternMatcherWorkLimit)
                (success, failure) =>
                  try compilePatternImpl(input, pattern, needed, S(name), budget)(success, failure)
                  catch case limit: PatternCompilationLimit =>
                    limit.report(pattern.toLoc)
                    failure
            case N if extractions.isEmpty => pattern match
              case _: (Chain | Composition) => compilePattern(input, pattern, needed, Request.Automatic)
              case _ => direct
            case N => direct
        case _ if stringRegion => strings
        case _ => direct
    // Only the internal worker returns a suspended value. Named and parameter
    // matches unpack its success and prefix pair, and the public adapter
    // constructs fresh frozen containers in adaptResult. Skip freezing both
    // worker containers, leaving the user's output untouched.
    def resultContainer(allocation: Term.New | Term.Tup): Term =
      if deferred then Term.Mut(allocation) else allocation
    def success(value: Term): Term = resultContainer(makeMatchSuccess(value))
    val whole = scoped("ucs:translation"):
      methods(prefix = false, input => wholeMatcher(input)(
        (output, bindings) => Split.Else(success(extractedOutput(output, bindings))),
        failure))
    val prefix = scoped("ucs:cp"):
      def makePrefix(input: Scrut): MakePrefixSplit =
        if stringRegion then makeStringPrefixAutomatonSplit(input, pattern)
        else makeStringPrefixMatchSplit(input, pattern)(using prefixMethodRaise)
      methods(prefix = true, input => makePrefix(input)(
        (output, remaining, bindings) => Split.Else:
          val pair = tup(fld(extractedOutput(output, bindings)), fld(remaining()))
          success(resultContainer(pair)),
        failure))
    whole ::: prefix

  /** Generate the methods of a pattern definition, including the symbol
    * keys of any internal workers. The public methods implement `unapply`
    * and `unapplyStringPrefix` with their declared calling conventions.
    */
  def compilePattern(pd: PatternDef): Ls[(PatternSymbol#Method, Opt[PatternHelper], ParamList, Split)] =
  trace(
    pre = s"compilePattern <<< ${pd.showDbg}",
    post = (methods: Ls[(PatternSymbol#Method, Opt[PatternHelper], ParamList, Split)]) =>
      s"compilePattern >>> ${methods.map((method, _, params, split) => (method.member, params, split))}"
  ):
    // The terms of a pattern definition that use its variables are the guards and the transformations of its
    // pattern. The methods of a definition that misuses a variable of a pattern argument reject every value:
    // their translation would refer to variables that have no binding.
    val confined = confinesArgumentVariables(pd.pattern, Nil, pd.extractionParams)
    matchers(pd.sym, pd.pattern, pd.patternParams, pd.extractionParams, confined): (prefix, key, params, split) =>
      val public = if prefix then pd.sym.unapplyStringPrefix else pd.sym.unapply
      val method = if key.isEmpty then public else public.deferred
      (method, key, params, split)
  
  /** Translate an anonymous pattern into a pattern object. They are usually pattern arguments. */
  private[ups] def compileAnonymousPattern(pattern: SP): Term = trace(
    pre = s"compileAnonymousPattern <<< $pattern", 
    post = (blk: Term) => s"compileAnonymousPattern >>> $blk"
  ):
    // A reference to a pattern parameter or to a pattern definition without pattern parameters denotes a
    // pattern object, which is passed as it is: wrapping it would allocate one more object for each match,
    // and at each step of a recursive pattern. A definition with pattern parameters needs its pattern
    // arguments: the general translation below reports their absence.
    val term = pattern match
      case Constructor(target, N) =>
        val denotesPatternObject = target.resolvedSym.exists:
          case parameter: VarSymbol => parameter.decl.exists:
            case Param(flags = FldFlags(pat = isPatternParameter)) => isPatternParameter
            case _ => false
          case symbol => symbol.asPat.exists(_.defn.exists(_.isPatternObject))
        if denotesPatternObject then S(Compiler.preservedReference(target)) else N
      case _ => N
    term.getOrElse:
      // A pattern argument takes only the value to match (see PatternDef.isPatternObject).
      // Its anonymous subclass of the runtime's Pattern inherits apply and lift.
      def methods(owner: ClassSymbol): Ls[TermDefinition] =
        matchers(owner, pattern, Nil, Nil, confined = true): (prefix, key, params, split) =>
          val method = if prefix then State.patternUnapplyStringPrefixSymbol else State.patternUnapplySymbol
          val name = if key.isEmpty then method.nme else method.nme + "$match"
          val annotations = key.toList.map(k => Annot.JsSymbol(SymbolKey(k :: Nil)(k.safeRef))(N))
          val signature = codegen.ErasedFuncSignature.patternMatcher(Nil, params.params.head.sym.erasedType)
          methodDefinition(owner, name, params, Term.SynthIf(split), signature, annotations, pattern.toLoc)
      newSubclass(patternClass, methods, pattern.toLoc)
