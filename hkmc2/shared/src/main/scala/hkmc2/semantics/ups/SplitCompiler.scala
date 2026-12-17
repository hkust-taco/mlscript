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

object SplitCompiler:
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
  
  type BindingMap = SeqMap[VarSymbol, Scrut]
  
  type SplitSequel[Output] = (makeConsequent: (Output, BindingMap) => Split, alternative: Split) => Split
  
  extension [Output](sequel: SplitSequel[Output])
    def map[Result](f: Output => Result): SplitSequel[Result] = (makeConsequent, alternative) =>
      sequel((output, bindings) => makeConsequent(f(output), bindings), alternative)
  
  type MakeConsequent = (output: Scrut, bindings: BindingMap) => Split
  
  /** The continuation function returned by `makeMatchSplit`.
   *  Note that `alternative` does not serve as the fallback split. It means the
   *  next split we should try when the current split fails.
   *  
   *  Note: I realized that it would make more sense to let `output` be a term.
   *  Because in some cases, the output is not used in the consequent split.
   *  For example, the output of the `negation` pattern is discarded.
   *  
   *  The `bindings` parameter is used to denote the variables that are bound
   *  during the matching process. The key is the pattern's variable symbol and
   *  the value is the local symbol that represents the matched values.
   */
  type MakeSplit = (makeConsequent: MakeConsequent, alternative: Split) => Split
  
  object RejectSplit extends ((MakeConsequent, Split) => Split):
    def apply(makeConsequent: MakeConsequent, alternative: Split): Split = alternative
  
  extension (first: MakeSplit)
    def | (second: MakeSplit): MakeSplit = (makeConsequent, alternative) =>
      first(makeConsequent, second(makeConsequent, alternative))
    def & (second: MakeSplit): SplitSequel[(Scrut, Scrut)] = (makeConsequent, alternative) =>
      first(
        (firstOutput, firstBindings) => second(
          (secondOutput, secondBindings) => makeConsequent(
            (firstOutput, secondOutput),
            firstBindings ++ secondBindings // Do we need to duplicate the bindings?
          ),
          alternative),
        alternative)
  
  type MakePrefixConsequent = (consumedOutput: Scrut, remainingOutput: Scrut, bindings: BindingMap) => Split
  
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
    val referenced = referencedSymbols(Iterator.single(transform))
    parameters.filter((_, parameterSymbol) => referenced.contains(parameterSymbol))
  
  /** Wrap `body` in the bindings of the pattern variables in `bindings`, for a reader of these variables
    * that refers to the symbols in `referenced`. Binding a variable to a pending scrutinee (see
    * `Scrut.isPending`) makes the split compute its value, such as the slice of a tuple spread, so the
    * bindings of the pending scrutinees that the reader never refers to are omitted.
    */
  private[semantics] def bindReferenced(bindings: BindingMap, referenced: => collection.Set[Symbol], body: Split)
      (using State): Split =
    bindings.iterator.foldLeft(body):
      case (innerSplit, (symbol, value)) =>
        if value.isPending && !referenced.contains(symbol) then innerSplit
        else Split.Let(symbol, value(), innerSplit)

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

/** This class compiles a pattern to a split that matches the pattern. */
class SplitCompiler(using codegen.Erasure)(using tl: TL)(using State, Ctx, Raise, Config) extends TermSynthesizer:
  import tl.*, SP.*
  
  val newResolution: Bool = config.language.useNewResolution
  
  private lazy val lt = State.builtinOpsMap("<")
  private lazy val add = State.builtinOpsMap("+")

  private def carriesExtractionSlots(context: Context): Bool =
    context.definitions.keysIterator.exists:
      _.symbol.defn.exists(_.extractionParams.nonEmpty)

  /** Conservatively checks whether a source-level pattern preserves its own
    * scrutinee as the produced output.
    */
  private def preservesOriginalScrutinee(pattern: SP): Bool =
    // The matcher cache does not cover this walk through source definitions.
    // Every contributing sub-pattern must preserve its input, so a single
    // reachable transformation settles the whole query. Visit each definition
    // once, even when siblings share it or recursion changes its arguments.
    lazy val seen = HashSet.empty[PatternSymbol | VarSymbol]
    // A parameter contributes only if its definition uses it in an output
    // position. Check all arguments supplied to that parameter, whether we
    // encounter the call site or the use first. Keep each argument's lexical
    // scope so a recursive call cannot bind a free parameter of the query.
    lazy val pending = HashMap.empty[VarSymbol, Ls[(SP, Set[VarSymbol])]]
    def loop(pattern: SP, parameters: Set[VarSymbol]): Bool = pattern match
      case Constructor(target, arguments) => target.resolvedSym match
        case S(symbol: VarSymbol) =>
          if arguments.nonEmpty || !parameters.contains(symbol) then false
          else if !seen.add(symbol) then true
          else pending.remove(symbol).exists(_.forall((arg, scope) => loop(arg, scope)))
        case symbolOption => symbolOption.flatMap(_.asClsLike) match
          case S(_: ClassSymbol | _: ModuleOrObjectSymbol) =>
            arguments.forall(_.forall(loop(_, parameters)))
          case S(symbol: PatternSymbol) => symbol.defn match
            case N => false
            // A definition can project or reorder fields even without a transform.
            case S(defn) if defn.extractionParams.nonEmpty => false
            case S(defn) =>
              val args = arguments.getOrElse(Nil)
              val params = defn.patternParams
              if args.length < params.length then false
              else
                // Trailing extraction arguments match separate outputs.
                val argsPreserve = params.isEmpty || params.lazyZip(args).forall: (param, arg) =>
                  if seen.contains(param.sym) then loop(arg, parameters)
                  else
                    pending(param.sym) = (arg, parameters) :: pending.getOrElse(param.sym, Nil)
                    true
                if !argsPreserve then false
                else if !seen.add(symbol) then true
                else loop(defn.pattern, params.iterator.map(_.sym).toSet)
          case N => false
      // A conjunction returns both outputs, even when each equals the input.
      case Composition(false, _, _) => false
      case Composition(true, left, right) =>
        loop(left, parameters) && loop(right, parameters)
      case Negation(_) => true
      case Wildcard() | Literal(_) | Range(_, _, _) => true
      case Concatenation(left, right) =>
        loop(left, parameters) && loop(right, parameters)
      case Tuple(leading, spread) =>
        leading.forall(loop(_, parameters)) &&
          spread.forall: (_, middle, trailing) =>
            loop(middle, parameters) &&
              trailing.forall(loop(_, parameters))
      case Record(fields) =>
        fields.iterator.forall((_, pattern) => loop(pattern, parameters))
      case Chain(first, second) =>
        loop(first, parameters) && loop(second, parameters)
      case Alias(pattern, _) =>
        loop(pattern, parameters)
      case Transform(_, _, _) => false
      case Annotated(pattern, _) =>
        loop(pattern, parameters)
      case Guarded(pattern, _) =>
        loop(pattern, parameters)
    loop(pattern, Set.empty)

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
    def finish(outputs: Ls[Scrut], bindings: BindingMap): Split =
      if rebuildNeeded then
        val output = new LazyScrut(S(nameHint))
        output.toLet(rebuild(outputs.reverseIterator.map(value => value())), makeConsequent(output, bindings))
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
    if argumentCount < patternParameterCount then
      // Since pattern parameters are required, if the total number of arguments
      // is less than this number, the pattern matching is definitely incorrect.
      if reportErrors then
        error:
          msg"Expected ${"pattern argument" countBy patternParameterCount
          }, but found only ${"pattern argument" countBy argumentCount}." -> loc
      (Nil, N, true)
    else arguments match
      // Now that the number of pattern parameters can definitely be satisfied,
      // what we need is to properly pair the parameters with the arguments.
      case N => (Nil, N, false) // This implies `patternParameterCount` is 0.
      case S(arguments) if argumentCount === patternParameterCount =>
        // All the arguments satisfy the pattern arguments, with none left over.
        (arguments, N, false)
      case S(arguments) =>
        val extractionParameterCount = defn.extractionParams.size
        val extractionArgumentCount = argumentCount - patternParameterCount
        if extractionArgumentCount === extractionParameterCount then
          // Match arguments and parameters pairwisely.
          val (patternArguments, extractionSubPatterns) =
            arguments.iterator.zip(defn.parameters).toList.partitionMap:
              case (patternArgument, Param(flags = FldFlags(pat = true))) =>
                L(patternArgument)
              case (subPattern, _) => R(subPattern)
          (patternArguments, S(extractionSubPatterns), false)
        else arguments match
          // When the pattern does not have any parameters, the user can provide
          // an argument as a shorthand of matching the output. For example,
          // `x is P(Q) === x is P as Q` when `P`` is not parameterized.
          case outputPattern :: Nil if defn.parameters.isEmpty =>
            (Nil, S(outputPattern :: Nil), false)
          case _ :: _ | Nil =>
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
      Split.Let(symbol, compileAnonymousPattern(Nil, Nil, pattern), innerSplit)
  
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
      fld(bindings.get(symbol).fold(`null`)(_()))
    .toSeq
  
  /** Match the extraction arguments of a named pattern against its returned value. A single argument
    * matches the entire output, and multiple arguments match the components of its output tuple.
    * Even in a prefix match these arguments operate on whole values. The caller holds the remaining string.
    */
  private def matchExtractions(scrutinee: Scrut, pattern: PatternSymbol, arguments: Opt[Ls[SP]], output: Scrut)
      (makeConsequent: MakeConsequent): Split =
    arguments.fold(makeConsequent(output, SeqMap.empty)): patterns =>
      val (slots, matchArguments) = patterns.folded(makeConsequent)(scrutinee.getSubScrutinee(pattern))
      val consequent = matchArguments(output, SeqMap.empty)
      slots match
        case Nil => consequent
        case (single, _) :: Nil => Split.Let(single, output(), consequent)
        case _ => makeTupleBranch(output(), slots.map(_._1), consequent, Split.End, N)
  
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
    if shouldReject then RejectSplit else (makeConsequent, alternative) =>
      // First, we need to prepare the objects that performs the naive matching
      // of pattern arguments which will be passed to the pattern.
      val patternBindings = patternArguments.makePatternBindings
      val wrapPatternArgumentDefinitions = buildPatternArguments(patternBindings, _)
      // Then, we can call the `unapply` method.
      val unapplyArguments = patternBindings.map(_._1.safeRef |> fld) :+ fld(scrutinee())
      val unapplyCall = app(sel(patternTerm, patternSymbol.unapply), tup(unapplyArguments*), s"result of unapply")
      val unapplyResult = TempSymbol(N, initErasedType = N, "unapplyResult")
      val wrapUnapply = Split.Let(unapplyResult, unapplyCall, _)
      // Then, we need to destruct the produced `MatchSuccess`.
      val outputSymbol = TempSymbol(N, initErasedType = N, "output").toScrut // TODO: We can use `LazyScrut` for this, but the match result pattern's parameters requires a symbol.
      val bindingsSymbol = TempSymbol(N, initErasedType = N, "bindings") // TODO: This can be automatically removed when no transformation is used.
      val wrapDestruction = (consequent: Split) =>
        val pattern = matchSuccessPattern(S(outputSymbol.symbol :: bindingsSymbol :: Nil))
        Branch(unapplyResult.safeRef, pattern, consequent) ~: alternative
      // Finally, the inner split that does the work.
      val consequent = matchExtractions(scrutinee, patternSymbol, extractionMatches, outputSymbol)(makeConsequent)
      // Here we go!
      wrapPatternArgumentDefinitions(wrapUnapply(wrapDestruction(consequent)))
  
  /** Validate recorded constructor candidates for both full and prefix matching. */
  private def resolvedConstructor(ctor: Constructor): Opt[Symbol] =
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
  private def validatePatternParameter[A](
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
      val unapplyTerm = sel(parameterTerm, State.patternUnapplySymbol)
      val unapplyCall = app(unapplyTerm, tup(fld(scrutinee())), s"result of unapply")
      tempLet(s"matchSuccess_${parameterSymbol.name}", unapplyCall): matchSuccessSymbol =>
        val outputSymbol = TempSymbol(N, initErasedType = N, "output").toScrut
        val bindingsSymbol = TempSymbol(N, initErasedType = N, "bindings").toScrut
        val pattern = matchSuccessPattern(S(Ls(outputSymbol.symbol, bindingsSymbol.symbol)))
        val consequent = makeConsequent(outputSymbol, SeqMap.empty)
        Branch(matchSuccessSymbol.safeRef, pattern, consequent) ~: alternative
  
  /** Complete the match with a Boolean before control returns to the caller. */
  private def matchTest[A](make: SplitSequel[A]): Term =
    Term.SynthIf(make(
      (_, _) => Split.Else(Term.Lit(Tree.BoolLit(true))),
      Split.Else(Term.Lit(Tree.BoolLit(false)))))

  /** Can an unfinished success continuation fall through to another arm
    * of this match? A named call returns a single result, but its extraction
    * arguments can contain choices. A nested guard closes its own choices.
    */
  private def hasChoice(pattern: SP): Bool = pattern match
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
    case _: (Wildcard | Literal | Range | Negation | Guarded) => false

  /** Select the outputs a continuation needs from the winning arm.
    * A prefix match can supply the remaining suffix as well as its result.
    */
  private final class GuardOutputs[A]:
    private val slots = Buffer.empty[(LazyScrut, A => Scrut)]
    def request(name: Str)(read: A => Scrut): Scrut =
      val slot = new LazyScrut(S(name))
      slots += slot -> read
      slot
    def used: Ls[(TempSymbol, A => Scrut)] =
      slots.iterator.flatMap((slot, read) => slot.toList.iterator.map(_ -> read)).toList

  /** Check the guard on the first successful match of `pattern`. A rejection
    * continues outside the guarded pattern. Prefix matches also pass on the
    * suffix left by the winning arm.
    */
  private def guarded[A](pattern: SP, guard: Term, make: SplitSequel[A])
      (result: GuardOutputs[A] => A): SplitSequel[A] = (makeConsequent, alternative) =>
    lazy val guardReferences = referencedSymbols(Iterator.single(guard))
    def check(output: A, bindings: BindingMap): Split =
      val guardSymbol = TempSymbol(N, initErasedType = N, "guardResult")
      val branch = Branch(guardSymbol.safeRef, makeConsequent(output, bindings))
      val innermost = Split.Let(guardSymbol, guard, branch ~: Split.End)
      // The creation of bindings here is repeated with the creation of
      // bindings during desugaring. We can add a piece of information
      // to the `bindings` map. See tests in `where.mls`.
      bindReferenced(bindings, guardReferences, innermost)
    if !hasChoice(pattern) then make(check, alternative)
    else
      // Normalization fills an open continuation with the next alternative.
      // End each arm with a value so a false guard cannot resume the choice.
      // Build the continuation first to find out which outputs and variables
      // it needs: the winning arm passes on only those.
      val outputs = new GuardOutputs[A]
      val slots = boundVariables(pattern).map(v => v -> new LazyScrut(S(v.nme)))
      val success = check(result(outputs), SeqMap.from(slots))
      val used = outputs.used
      val usedSlots = slots.flatMap((v, slot) => slot.toList.map(v -> _))
      val fields = used.map(_._1) ::: usedSlots.map(_._2)
      if fields.isEmpty then
        tempLet("guardMatched", matchTest(make)): matched =>
          Branch(matched.safeRef, success) ~: alternative
      else
        val inner = make(
          (output, bindings) =>
            val values = used.iterator.map((_, read) => read(output)()) ++
              usedSlots.iterator.map((v, _) => bindings(v)())
            Split.Else(tup(values)),
          Split.Else(`null`))
        tempLet("guardInput", Term.SynthIf(inner)): input =>
          makeTupleBranch(input.safeRef, fields, success, alternative, N)

  def makeMatchSplit(scrutinee: Scrut, pattern: SP): MakeSplit =
    makeMatchSplit(scrutinee, pattern, true)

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
            makeMatchClassSplit(scrutinee, target, classSymbol, arguments, outputNeeded)
          case S(objectSymbol: ModuleOrObjectSymbol) =>
            makeMatchObjectSplit(pattern.toLoc, scrutinee, target, objectSymbol, arguments)
          case S(patternSymbol: PatternSymbol) =>
            makeMatchPatternSplit(scrutinee, target, patternSymbol, arguments)
          case S(symbol: VarSymbol) =>
            makeMatchPatternParameterSplit(scrutinee, target, symbol, arguments, pattern.toLoc)
          case _ => RejectSplit
      case Constructor(target, arguments) => target.resolvedSym match
        case S(symbol: VarSymbol) =>
          makeMatchPatternParameterSplit(scrutinee, target, symbol, arguments, pattern.toLoc)
        case symbolOption => symbolOption.flatMap(_.asClsLike) match
          case S(classSymbol: ClassSymbol) =>
            makeMatchClassSplit(scrutinee, target, classSymbol, arguments, outputNeeded)
          case S(objectSymbol: ModuleOrObjectSymbol) =>
            makeMatchObjectSplit(pattern.toLoc, scrutinee, target, objectSymbol, arguments)
          case S(patternSymbol: PatternSymbol) =>
            makeMatchPatternSplit(scrutinee, target, patternSymbol, arguments)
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
                val outputScrut = new LazyScrut()
                outputScrut.toLet(
                  tup(leftOutput() |> fld, rightOutput() |> fld),
                  makeConsequent(outputScrut, leftBindings ++ rightBindings) ~~: alternative),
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
          val test = matchTest[Scrut](makeMatchSplit(scrutinee, pattern, false))
          tempLet("negated", test): result =>
            Branch(result.safeRef, FlatPattern.Lit(Tree.BoolLit(false)), success) ~: alternative
      // Note that we might duplicate the alternative split here.
      case Wildcard() => (makeConsequent, alternative) => makeConsequent(scrutinee, SeqMap.empty) ~~: alternative
      case Literal(literal) => (makeConsequent, alternative) =>
        Branch(scrutinee(), FlatPattern.Lit(literal), makeConsequent(scrutinee, SeqMap.empty)) ~: alternative
      case Range(lower, upper, rightInclusive) => (makeConsequent, alternative) =>
        // Relational operators can coerce unrelated values into the interval.
        // Check the domain before comparing bounds or reading a string's length.
        val domain = rangeDomain(lower).getOrElse(lastWords("Unexpected literal in a range pattern"))
        // A prefix match passes a single character to `makeRangeTest`.
        // A whole match must establish that the entire input is one character.
        val test = makeRangeMembershipTest(
          scrutinee(), lower, upper, rightInclusive, makeConsequent(scrutinee, SeqMap.empty))
        Branch(scrutinee(), FlatPattern.ClassLike(ref(domain), domain, N, false)(Tree.Dummy), test) ~: alternative
      case Concatenation(left, right) => (makeConsequent, alternative) =>
        makeStringPrefixMatchSplit(scrutinee, left)(
          (consumedOutput, remainingOutput, bindingsFromConsumed) =>
            makeMatchSplit(remainingOutput, right, outputNeeded)(
              (postfixOutput, bindingsFromRemaining) =>
                if outputNeeded then
                  val combinedOutput = new LazyScrut(S("concatenatedOutput"))
                  val combinedTerm = app(
                    add.safeRef,
                    tup(fld(consumedOutput()), fld(postfixOutput())),
                    "concatenated string output"
                  )
                  combinedOutput.toLet(
                    combinedTerm,
                    makeConsequent(combinedOutput, bindingsFromConsumed ++ bindingsFromRemaining)
                  ) ~~: alternative
                else
                  makeConsequent(scrutinee, bindingsFromConsumed ++ bindingsFromRemaining) ~~: alternative,
              alternative),
          alternative
        )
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
          (firstOutput, firstBindings) => makeMatchSplit(firstOutput, second, outputNeeded)(
            (secondOutput, secondBindings) => makeConsequent(secondOutput, firstBindings ++ secondBindings),
            alternative),
          alternative)
      case alias @ Alias(pattern, _) => (makeConsequent, alternative) =>
        makeMatchSplit(scrutinee, pattern, true)(
          (output, bindings) => makeConsequent(output, bindings + (alias.symbol -> output)),
          alternative)
      case Transform(pattern, parameters, transform) =>
        if !outputNeeded then
          makeMatchSplit(scrutinee, pattern, false)
        else
          // We should first create a local function that transforms the captured
          // values. So far, `pattern`'s variables should be bound to symbols.
          // Thus, we can make a parameter list from the symbols. Then, we make
          // a lambda term from the parameter list and the transform term. Because
          // `pattern` might be translated to many branches, making a lambda term
          // in advance reduces code duplication.
          val used = transformParameters(parameters, transform)
          val symbols = used.map(_._1)
          val params = used.map((_, parameterSymbol) => Param.simple(parameterSymbol))
          val lambdaSymbol = new TempSymbol(N, initErasedType = N, "transform")
          // Next, we need to elaborate the pattern into a split. Note that
          // `makeMatchSplit` returns a function that takes a split as the
          // consequence. `makeMatchSplit` also takes a list of symbols so that
          // it needs to make sure that those bindings are available in the
          // consequence split.
          (makeConsequent, alternative) => Split.Let(
            sym = lambdaSymbol,
            term = Term.erasedLambda(PlainParamList(params)(N), transform, N).mkClone,
            // Declare the lambda function at the outermost level. Even if there
            // are multiple disjunctions in the consequent, we will not need to
            // repeat the `transform` term.
            tail = makeMatchSplit(scrutinee, pattern, true)(
              // Note that the output is not used. Semantically, the `transform`
              // term can only access the matched values by bindings.
              (_output, bindings) =>
                val arguments = transformArguments(symbols, bindings)
                val resultTerm = app(lambdaSymbol.safeRef, tup(arguments*), "the transform's result")
                val resultSymbol = TempSymbol(N, initErasedType = N, "transformResult")
                Split.Let(resultSymbol, resultTerm, makeConsequent(resultSymbol.toScrut, SeqMap.empty)),
              alternative))
      case Annotated(pattern, annotations) =>
        // Currently, we only support `@compile` annotation, so here we only
        // check whether this annotation exists, and report an error for all
        // other annotations.
        val shouldCompile = annotations.foldLeft(true): (acc, termOrLoc) =>
          val res = termOrLoc match
            case R(term) => term.resolvedSym match
              case S(symbol) if symbol.asBlkMember.exists(_  is ctx.builtins.annotations.compile) => N
              case S(_) | N => S(term.toLoc)
            case L(loc) => S(loc)
          res match
            case S(loc) =>
              warn(msg"This annotation is not supported here." -> loc,
                msg"Note: Patterns only support the `@compile` annotation." -> pattern.toLoc)
              acc
            case N => true
        if shouldCompile then
          compilePattern(scrutinee, pattern, outputNeeded)
        else
          makeMatchSplit(scrutinee, pattern, outputNeeded)
      case Guarded(pattern, guard) =>
        guarded[Scrut](pattern, guard, makeMatchSplit(scrutinee, pattern, outputNeeded)):
          _.request("guardOutput")(identity)
  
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
      val outputSymbol = TempSymbol(N, initErasedType = N, "output").toScrut
      val remainingSymbol = TempSymbol(N, initErasedType = N, "remaining").toScrut
      val consequent = matchExtractions(scrutinee, patternSymbol, extractionMatches, outputSymbol):
        (output, bindings) => makeConsequent(output, remainingSymbol, bindings)
      val patternBindings = patternArguments.makePatternBindings
      val unapplyCall =
        val args = tup(patternBindings.map(_._1.safeRef) :+ scrutinee())
        app(sel(patternTerm, patternSymbol.unapplyStringPrefix), args, "result of unapplyStringPrefix")
      val split = tempLet("unapplyResult", unapplyCall): matchSuccessSymbol =>
        val outputPairSymbol = TempSymbol(N, initErasedType = N, "outputPair")
        val bindingsSymbol = TempSymbol(N, initErasedType = N, "bindings")
        Branch(
          matchSuccessSymbol.safeRef,
          matchSuccessPattern(S(outputPairSymbol :: bindingsSymbol :: Nil)),
          // Bind the `remaining` variable to the second element of the output
          // of `matchSuccess`.
          Split.Let(outputSymbol.symbol, callTupleGet(outputPairSymbol.safeRef, 0, "prefix"),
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
      val unapplyTerm = sel(parameterTerm, State.patternUnapplyStringPrefixSymbol)
      val unapplyCall = app(unapplyTerm, tup(fld(scrutinee())), s"result of unapply")
      tempLet(s"matchSuccess_${parameterSymbol.name}", unapplyCall): matchSuccessSymbol =>
        // Destruct the `MatchSuccess` produced by the `unapply` method.
        val outputPairSymbol = TempSymbol(N, initErasedType = N, "outputPair").toScrut
        val bindingsSymbol = TempSymbol(N, initErasedType = N, "bindings").toScrut
        val pattern = matchSuccessPattern(S(Ls(outputPairSymbol.symbol, bindingsSymbol.symbol)))
        // Destruct the first field of the `MatchSuccess` as a pair.
        val outputSymbol = TempSymbol(N, initErasedType = N, "output").toScrut // Denotes the pattern's output.
        val remainingSymbol = TempSymbol(N, initErasedType = N, "remaining").toScrut // Denotes the remaining value.
        // Assemble the `Split`s in order from inside to outside.
        val consequent1 = makeConsequent(outputSymbol, remainingSymbol, SeqMap.empty)
        val consequent2 = makeTupleBranch(outputPairSymbol(),
          Ls(outputSymbol.symbol, remainingSymbol.symbol), consequent1, Split.End, N)
        Branch(matchSuccessSymbol.safeRef, pattern, consequent2) ~: alternative
  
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
      Branch(scrutinee(), FlatPattern.ClassLike(ref(ctx.builtins.Str), ctx.builtins.Str, N, false)(Tree.Dummy),
        make(makeConsequent, alternative)) ~: alternative
  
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
              case _ => (makeConsequent, alternative) =>
                val nonEmptySymbol = TempSymbol(N, initErasedType = S(ErasedType.Bool), "nonEmpty")
                val nonEmptyTerm = app(
                  this.lt.safeRef,
                  tup(fld(int(0)), fld(sel(scrutinee(), "length"))),
                  "string is not empty"
                )
                val outputSymbol = TempSymbol(N, initErasedType = S(ErasedType.Str), "stringHead")
                val outputTerm = callStringGet(scrutinee(), 0, "head")
                val remainsSymbol = TempSymbol(N, initErasedType = S(ErasedType.Str), "stringTail")
                val remainsTerm = callStringDrop(scrutinee(), 1, "tail")
                Split.Let(nonEmptySymbol, nonEmptyTerm,
                  Branch(nonEmptySymbol.safeRef,
                    Split.Let(outputSymbol, outputTerm,
                      Split.Let(remainsSymbol, remainsTerm,
                        makeConsequent(outputSymbol.toScrut, remainsSymbol.toScrut, SeqMap.empty)))
                  ) ~: alternative)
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
        makeLeft(success, makeRight(success, alternative))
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
          val consumed = app(stringTake, tup(fld(scrutinee()), fld(size)), "matched prefix")
          Split.Let(prefix, consumed, makeMatchSplit(prefix.toScrut, right)(
            (rightOutput, rightBindings) =>
              val productSymbol = TempSymbol(N, initErasedType = S(ErasedType.Array), "product")
              val productTerm = tup(leftOutput() |> fld, rightOutput() |> fld)
              Split.Let(productSymbol, productTerm, makeConsequent(
                productSymbol.toScrut, leftRemains, leftBindings ++ rightBindings)),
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
    case Wildcard() => (makeConsequent, alternative) => 
      // Because the wildcard pattern always matches, we can match the entire
      // string and returns an empty string as the remaining value.
      val emptyStringSymbol = TempSymbol(N, initErasedType = S(ErasedType.Str), "emptyString")
      Split.Let(emptyStringSymbol, str(""),
        makeConsequent(scrutinee, emptyStringSymbol.toScrut, SeqMap.empty))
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
    case Range(lower: StrLit, upper: StrLit, rightInclusive) => (makeConsequent, alternative) =>
      // Check if the string is not empty. Then 
      val stringHeadSymbol = TempSymbol(N, initErasedType = S(ErasedType.Str), "stringHead")
      val stringTailSymbol = TempSymbol(N, initErasedType = S(ErasedType.Str), "stringTail")
      val nonEmptySymbol = TempSymbol(N, initErasedType = S(ErasedType.Bool), "nonEmpty")
      val nonEmptyTerm = app(this.lt.safeRef, tup(fld(int(0)), fld(sel(scrutinee(), "length"))), "string is not empty")
      Split.Let(nonEmptySymbol, nonEmptyTerm, // `0 < string.length`
        Branch(nonEmptySymbol.safeRef,
          Split.Let(stringHeadSymbol, callStringGet(scrutinee(), 0, "head"),
            Split.Let(stringTailSymbol, callStringDrop(scrutinee(), 1, "tail"),
              makeRangeTest(stringHeadSymbol.safeRef, lower, upper, rightInclusive,
                makeConsequent(stringHeadSymbol.toScrut, stringTailSymbol.toScrut, SeqMap.empty))))
        ) ~: alternative)
    // Other range patterns cannot be string prefixes.
    case Range(_, _, _) => RejectPrefixSplit
    case Concatenation(left, right) => (makeConsequent, alternative) =>
      makeStringPrefixMatchSplit(scrutinee, left)(
        (leftConsumedOutput, leftRemainingOutput, leftBindings) =>
          makeStringPrefixMatchSplit(leftRemainingOutput, right)(
            (rightConsumedOutput, rightRemainingOutput, rightBindings) =>
              val combinedOutputSymbol = LazyScrut(S("combinedOutput"))
              combinedOutputSymbol.toLet(
                app(add.safeRef, tup(fld(leftConsumedOutput()), fld(rightConsumedOutput())), "combined output"),
                makeConsequent(combinedOutputSymbol, rightRemainingOutput, leftBindings ++ rightBindings)),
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
          makeMatchSplit(firstOutput, second)(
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
    case Transform(pattern, parameters, transform) =>
      val make = makeStringPrefixMatchSplit(scrutinee, pattern)
      make.whenAccept:
        // Declare the lambda function at the outermost level. Even if there are
        // multiple disjunctions in the consequent, we will not need to repeat
        // the `transform` term.
        val used = transformParameters(parameters, transform)
        val symbols = used.map(_._1)
        val params = used.map((_, parameterSymbol) => Param.simple(parameterSymbol))
        val lambdaSymbol = new TempSymbol(N, initErasedType = N, "transform")
        (makeConsequent, alternative) => Split.Let(
          sym = lambdaSymbol,
          term = Term.erasedLambda(PlainParamList(params)(N), transform, N),
          tail = make(
            // Note that the output is not used. Semantically, the `transform`
            // term can only access the matched values by bindings.
            (_output, remains, bindings) =>
              val arguments = transformArguments(symbols, bindings)
              val resultTerm = app(lambdaSymbol.safeRef, tup(arguments*), "the transform's result")
              val resultSymbol = TempSymbol(N, initErasedType = N, "transformResult")
              Split.Let(resultSymbol, resultTerm, makeConsequent(resultSymbol.toScrut, remains, SeqMap.empty)),
            alternative))
    case Guarded(pattern, guard) =>
      val make = makeStringPrefixMatchSplit(scrutinee, pattern)
      make.whenAccept:
        val inner: SplitSequel[(Scrut, Scrut)] = (success, failure) =>
          make((output, suffix, bindings) => success((output, suffix), bindings), failure)
        val test = guarded(pattern, guard, inner): outputs =>
          (outputs.request("guardOutput")(_._1), outputs.request("guardSuffix")(_._2))
        (success, failure) => test((result, bindings) => success(result._1, result._2, bindings), failure)
    case Annotated(pattern, annotations) =>
      // Currently, we only support `@compile` annotation, so here we only
      // check whether this annotation exists, and report an error for all
      // other annotations.
      val shouldCompile = annotations.foldLeft(true): (acc, termOrLoc) =>
        val res = termOrLoc match
          case R(term) => term.resolvedSym match
            case S(symbol) if symbol is ctx.builtins.annotations.compile => N
            case S(_) | N => S(term.toLoc)
          case L(loc) => S(loc)
        res match
          case S(loc) =>
            warn(msg"This annotation is not supported here." -> loc,
              msg"Note: Patterns only support the `@compile` annotation." -> pattern.toLoc)
            acc
          case N => true
      if shouldCompile then error:
        msg"String patterns are not yet supported by efficient compilation." -> pattern.toLoc
      makeStringPrefixMatchSplit(scrutinee, pattern)
  
  /** This method handles the efficient and non-backtracking pattern compilation.
    * Note that we still have not supported accessing pattern parameters in the
    * naive pattern declaration in the efficient pattern compilation. */
  def compilePattern(scrutinee: Scrut, pattern: SP, outputNeeded: Bool): MakeSplit =
    // Fixed-point patterns — patterns piping their own output back into
    // themselves, such as `pattern S = P as S | _` — are compiled to an
    // iterative matcher machine instead of the multi-matcher scheme below
    // (see `FixedPointCompiler`). Fixed-point-shaped patterns the machine
    // compilation does not support fall back to the naive translation.
    FixedPointCompiler().compile(pattern) match
      case S(FixedPointCompiler.Outcome.Compiled(machine, outputPattern)) =>
        // A body-annotated definition is fully machine-compiled, so mirror
        // the eager diagnostics of `compilePatternImpl` here. At a match
        // site, the shorthand sub-pattern is matched naively and warns on
        // its own, and the definition itself has no extraction parameters.
        if pattern.isInstanceOf[SP.Chain] || pattern.isInstanceOf[SP.Composition] then
          warnOnDiscardedExtractionOutputs(pattern)
        makeFixedPointMatchSplit(scrutinee, machine, outputPattern, outputNeeded)
      case S(FixedPointCompiler.Outcome.Unsupported) =>
        makeMatchSplit(scrutinee, pattern, outputNeeded)
      case N => compilePatternImpl(scrutinee, pattern, outputNeeded)

  /** Embed a compiled fixed-point machine at a match site: bind the machine
    * as a local function, call it on the scrutinee, and destructure the
    * resulting `MatchSuccess`. The optional `outputPattern` comes from the
    * output-matching shorthand `x is P(Q) === x is P as Q`.
    *
    * A machine is only ever built when it fully implements the pattern (see
    * `FixedPointCompiler.unmatchedIntermediates`), so a failed run simply
    * fails the match. There is deliberately no naive retry here: it would
    * redo every rewriting step the machine already performed, which is
    * observable whenever a transformation has side effects. */
  private def makeFixedPointMatchSplit(
      scrutinee: Scrut,
      machine: FixedPointCompiler.Machine,
      outputPattern: Opt[SP],
      outputNeeded: Bool
  ): MakeSplit = (makeConsequent, alternative) =>
    val matcherSymbol = TempSymbol(N, initErasedType = N, "fixedPointMatcher")
    val matcherBody = Term.Blk(
      machine.prelude :+ Term.SynthWhile(machine.loop), machine.result)
    val callTerm = app(matcherSymbol.safeRef, tup(fld(scrutinee())), "fixed-point match result")
    Split.Let(matcherSymbol, Term.erasedLambda(machine.params, matcherBody, N),
      tempLet("fixedPointResult", callTerm): resultSymbol =>
        val outputSymbol = TempSymbol(N, initErasedType = N, "output").toScrut
        val consequent = outputPattern match
          case N => makeConsequent(outputSymbol, SeqMap.empty)
          case S(subPattern) =>
            makeMatchSplit(outputSymbol, subPattern, outputNeeded)(makeConsequent, Split.End)
        Branch(
          resultSymbol.safeRef,
          matchSuccessPattern(S(outputSymbol.symbol :: Nil)),
          consequent
        ) ~: alternative)

  private def compilePatternImpl(scrutinee: Scrut, pattern: SP, outputNeeded: Bool): MakeSplit =
  (makeConsequent, alternative) => scoped("ucs:ups:compilation"):
    warnOnDiscardedExtractionOutputs(pattern)
    // The record of bindings that the matcher returns has no field for the variables of pattern arguments.
    val variables = boundVariables(pattern)
    val outputSymbol = TempSymbol(N, initErasedType = N, "patternOutput")
    val bindingsSymbol = TempSymbol(N, initErasedType = N, "bindings")
    // The branch refers to the original alias symbols; the matcher's bindings
    // record supplies their values. Build the branch before the matcher, which
    // computes only the bindings that the branch reads: the matcher then takes
    // no slice for an unused tuple spread, for example.
    val bindings = variables.map(symbol => symbol -> new LazyScrut(S(symbol.nme)))
    val consequentWithBindings = Option.when(variables.nonEmpty):
      bindings.foldRight(makeConsequent(outputSymbol.toScrut, SeqMap.from(bindings))):
        case ((symbol, value), tail) => value.toLet(sel(bindingsSymbol.safeRef, symbol.nme), tail)
    val read = bindings.iterator.collect { case (symbol, value) if !value.isPending => symbol }.toSet
    // Instantiate the pattern and all patterns used in it.
    val instantiator = new Instantiator
    val (synonym, context) =
      instantiator(pattern, pattern.variables.varMap.valuesIterator.filter(binding => read(binding.symbol)))
    // Decide whether the compiled matcher needs to create `MatchSuccess` or can
    // represent success and failure using Boolean values.
    //
    // We must stay in `Full` mode when
    // - the surrounding branch reads aliases bound inside the pattern;
    // - the pattern explicitly matches extraction arguments, or when any
    //   reachable instantiated pattern definition has extraction slots;
    // - otherwise, if the use site needs an output, we only need `Full`
    //   mode when a successful match does have transformations.
    // 
    // When the instantiated pattern is transform-free and thus preserves the
    // original scrutinee as its output, `MatchOnly` is used and the caller can
    // obtain the scrutinee directly.
    val canReuseScrutineeOutput = synonym.preservesOriginalScrutinee(using context, summon[Raise])
    val resultMode =
      if read.nonEmpty || hasExplicitExtractionMatches(scrutinee, pattern) ||
          carriesExtractionSlots(context)
      then ResultMode.Full
      else if outputNeeded && !canReuseScrutineeOutput then ResultMode.Full
      else ResultMode.MatchOnly
    // Initiate the compilation.
    val compiler = new Compiler(using context)
    val (matcherSymbol, implementations) = compiler.buildMatcher(synonym, resultMode)
    val innermostSplit = resultMode match
      case ResultMode.MatchOnly =>
        val resultSymbol = TempSymbol(N, initErasedType = S(ErasedType.Bool), "matchSuccess")
        val resultTerm = app(matcherSymbol.safeRef, tup(fld(scrutinee())), "result of matcher function")
        // A branch that reads none of the variables can still read the output,
        // which is the scrutinee in this mode.
        val consequent = consequentWithBindings.fold(makeConsequent(scrutinee, SeqMap.empty)):
          Split.Let(outputSymbol, scrutinee(), _)
        Split.Let(resultSymbol, resultTerm, Branch(resultSymbol.safeRef, consequent) ~: alternative)
      case ResultMode.Full =>
        // 1. Bind the call result to a variable.
        val recordSymbol = TempSymbol(N, initErasedType = N, "matchRecord")
        val recordTerm = app(matcherSymbol.safeRef, tup(fld(scrutinee())), "result of matcher function")
        val f1 = Split.Let(recordSymbol, recordTerm, _)
        // 2. Check if the direct result is a `MatchSuccess` and bind the output.
        val consequent = consequentWithBindings.getOrElse(makeConsequent(outputSymbol.toScrut, SeqMap.empty))
        val pattern = matchSuccessPattern(S(outputSymbol :: bindingsSymbol :: Nil))
        val branch = Branch(recordSymbol.safeRef, pattern, consequent)
        f1(branch ~: alternative)
    implementations.iterator.foldRight(innermostSplit):
      case ((symbol, paramList, term), innerSplit) =>
        log(term.showDbg)
        Split.Let(symbol, Term.erasedLambda(paramList, term, N), innerSplit)
  
  /** Make a term like `MatchFailure(null)`. We will synthesize detailed
   *  error messages and pass them to the function. */
  private def failure: Split = Split.Else(makeMatchFailure())
  
  /**
    * Create a method from the given UCS splits. The function has a parameter
    * list that contains the pattern parameters and a parameter that represents
    * the input value.
    *
    * @param method the symbols of the method
    * @param patternParameters all pattern parameters
    * @param scrut the symbol of the input value
    * @param topmost the topmost split
    */
  private def makeMethod(
      method: PatternSymbol#Method,
      patternParameters: List[Param],
      scrut: VarSymbol,
      topmost: Split
  ): (PatternSymbol#Method, ParamList, Split) =
    // Pattern parameters are passed as objects.
    val patternInputs = patternParameters.map(p => p.copy(flags = FldFlags.empty)(p.toLoc))
    // The last parameter is the scrutinee.
    val scrutParam = Param.simple(scrut)
    val ps = PlainParamList(patternInputs :+ scrutParam)(N)
    (method, ps, topmost)
  
  /** Translate a list of extractor/matching functions for the given pattern.
   *  There are currently two functions: `unapply` and `unapplyStringPrefix`.
   *  
   *  - `unapply` is used for matching the entire scrutinee. It returns the
   *    captured/extracted values.
   *  - `unapplyStringPrefix` is used for matching the string prefix of the
   *    scrutinee. It returns the remaining string and the captured/extracted
   *    values. If the given tree does not represent a string pattern, this
   *    function will not be generated.
   *  
   *  @param pattern We will eventually generate methods from the omnipotent
   *                 `Pattern` class. Now the new `pattern` parameter and the
   *                 old `body` parameter are mixed.
   */
  def compilePattern(pd: PatternDef): Ls[(PatternSymbol#Method, ParamList, Split)] =
  trace(
    pre = s"compilePattern <<< ${pd.showDbg}",
    post = (blk: Ls[(PatternSymbol#Method, ParamList, Split)]) =>
      s"compilePattern >>> ${blk.map((method, params, split) => (method.member, params, split))}"
  ):
    // The terms of a pattern definition that use its variables are the guards and the transformations of its
    // pattern. The methods of a definition that misuses a variable of a pattern argument reject every value:
    // their translation would refer to variables that have no binding.
    val confined = confinesArgumentVariables(pd.pattern, Nil, pd.extractionParams)
    def extractedOutput(output: Scrut, bindings: BindingMap): Term =
      def getBinding(p: Param) =
        pd.pattern.variables.varMap.get(p.sym.name).flatMap(b => bindings.get(b.symbol))
          .fold(Term.Error().withLocOf(p))(_())
      pd.extractionParams match
        // A pattern without extraction parameters returns its whole output. A single parameter
        // supplies the output directly, and several form a tuple in declaration order.
        case Nil => output()
        case sole :: Nil => getBinding(sole)
        case ps => tup(ps.map(getBinding))
    val unapply = scoped("ucs:translation"):
      val inputSymbol = VarSymbol(Ident("input"), erasedType = N, mut = false)
      val topmost = if !confined then failure else makeMatchSplit(inputSymbol.toScrut, pd.pattern, true)(
        makeConsequent = (output, bindings) => Split.Else(makeMatchSuccess(extractedOutput(output, bindings))),
        alternative = failure
      )
      log(dbg"Translated `unapply`: ${topmost.prettyPrint}")
      makeMethod(pd.sym.unapply, pd.patternParams, inputSymbol, topmost)
    val unapplyStringPrefix = scoped("ucs:cp"):
      // We don't report errors here because they have been already reported in
      // the translation of `unapply` function.
      given Raise = Function.const(())
      val inputSymbol = VarSymbol(Ident("input"), erasedType = S(ErasedType.Str), mut = false)
      val topmost = if !confined then failure else makeStringPrefixMatchSplit(inputSymbol.toScrut, pd.pattern)
        ((consumedOutput, remainingOutput, bindings) => Split.Else:
          makeMatchSuccess(tup(fld(extractedOutput(consumedOutput, bindings)), fld(remainingOutput()))), failure)
      log(dbg"Translated `unapplyStringPrefix`: ${topmost.prettyPrint}")
      makeMethod(pd.sym.unapplyStringPrefix, pd.patternParams, inputSymbol, topmost)
    unapply :: unapplyStringPrefix :: Nil
  
  /** Translate an anonymous pattern into a pattern object. They are usually pattern arguments. */
  private def compileAnonymousPattern(patternParams: Ls[Param], params: Ls[Param], pattern: SP): Term = trace(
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
      val wholeInput = VarSymbol(Ident("input"), erasedType = N, mut = false)
      val matchWhole = scoped("ucs:translation"):
        val topmost = makeMatchSplit(wholeInput.toScrut, pattern, true)
          ((output, bindings) => Split.Else(makeMatchSuccess(output())), failure)
        log(dbg"Translated `unapply`: ${topmost.prettyPrint}")
        topmost
      val prefixInput = VarSymbol(Ident("input"), erasedType = S(ErasedType.Str), mut = false)
      val matchPrefix = scoped("ucs:cp"):
        // We don't report errors here because they have been already reported in
        // the translation of `unapply` function.
        given Raise = Function.const(())
        val topmost = makeStringPrefixMatchSplit(prefixInput.toScrut, pattern)
          ((consumedOutput, remainingOutput, bindings) => Split.Else:
            makeMatchSuccess(tup(fld(consumedOutput()), fld(remainingOutput()))), failure)
        log(dbg"Translated `unapplyStringPrefix`: ${topmost.prettyPrint}")
        topmost
      makePatternObject(wholeInput, matchWhole, prefixInput, matchPrefix, pattern.toLoc)
