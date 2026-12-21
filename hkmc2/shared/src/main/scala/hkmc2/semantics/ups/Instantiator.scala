package hkmc2
package semantics
package ups

import hkmc2.utils.*, shorthands.*
import Elaborator.{Ctx, State, ctx}
import Message.MessageContext, ucs.{TermSynthesizer, error, safeRef, warn}
import semantics.Pattern as SP, Pattern.*
import syntax.Tree, Tree.{Ident, StrLit}
import collection.mutable.{Map as MutMap, Queue as MutQueue}
import utils.TL
import scala.collection.immutable.SeqMap

object Instantiator:
  /** A pattern argument can also appear as a value in a guard or transformation.
    * Materialize its runtime matcher only if such a reference needs it.
    */
  final class Argument(val pattern: Pat, matcher: => Term):
    lazy val value: Term = matcher
  type Subst = Map[VarSymbol, Argument]

class Instantiator(splitCompiler: SplitCompiler, stringPosition: Bool)(using codegen.Erasure)(using tl: TL)(using Ctx, State, Raise, Config) extends TermSynthesizer:
  import tl.*
  private val budget = new PatternCompilationBudget
  
  /** Each declaration, receiver and list of pattern arguments determines
    * one substituted body. A pending instantiation has no body yet.
    */
  val progress: MutMap[Instantiation, Opt[Pat]] = MutMap.empty
  
  /** We instantiate patterns in a breadth-first manner. The queue contains all
   *  patterns that need to be instantiated. */
  private val worklist = MutQueue.empty[(Instantiation, Ls[Instantiator.Argument])]

  // Term identity participates in matcher equality. Reuse the same closure when
  // recursive calls supply the same arguments to the same source expression.
  private val closures = MutMap.empty[(Term, Ls[(VarSymbol, Pat)]), Term]

  // Clone once per selection, before substituting pattern arguments. A
  // recursive call passing a fixed transform must reuse its term identity
  // across specializations or every call will create another specialization.
  private val selectedBodies = MutMap.empty[(PatternSymbol, Term), SP]

  private def selectedReceiver(symbol: PatternSymbol, target: Term): Opt[(ClassSymbol, Term)] =
    symbol.defn.flatMap(_.owner).collect:
      case owner: ClassSymbol => owner
    .flatMap: owner =>
      val prefix = target.classHead match
        case sel: Term.NewSel => S(sel.prefix)
        case ref: Term.UnresolvedRef => ref.resolvedMembers.headOption.map(_._1)
        case _ => N
      prefix.map(_.withoutCaptures).flatMap:
        // An implicit self call shares the entry of the enclosing definition.
        case Term.SelfRef(self) if self is owner => N
        case other => S(owner -> other)

  /** Close a term over the pattern parameters it reads, including references
    * inside local functions. The matcher compiler clones the block together
    * with the body so each use gets fresh local symbols.
    */
  private def close(term: Term)(using subst: Instantiator.Subst): Term =
    if subst.isEmpty then term
    else
      val used = collection.mutable.LinkedHashSet.empty[VarSymbol]
      SplitCompiler.foreachReference(Iterator.single(term)): (symbol, _) =>
        symbol match
          case parameter: VarSymbol if subst.contains(parameter) => used += parameter
          case _ => ()
      if used.isEmpty then term
      else
        val key = used.iterator.map(sym => sym -> subst(sym).pattern).toList
        closures.getOrElseUpdate((term, key), {
          val bindings = used.iterator.flatMap: sym =>
            Iterator(LetDecl(sym, Nil)(N), DefineVar(sym, subst(sym).value)(N))
          Term.Blk(bindings.toList, term).withLocOf(term)
        })
  
  // All specializations of a structure share the same source decision.
  private val reconstruction = MutMap.empty[Identity[SP], Bool]
  private def rebuild(pattern: SP): Bool =
    reconstruction.getOrElseUpdate(Identity(pattern), !PatternAnalysis.preservesOriginalScrutinee(pattern))

  /** Select the pattern bindings that the guard reads. A Boolean
    * matcher may skip transformations supplying all other bindings.
    */
  private def guardInputs(pattern: SP, guard: Term): Ls[VarSymbol] =
    val candidates = pattern.variables.symbols
    if candidates.isEmpty then Nil
    else
      val used = SplitCompiler.referencedSymbols(Iterator.single(guard))
      candidates.filter(used.contains)

  /** Instantiate an anonymous pattern. The instantiated pattern binds the variables in `exported`, which are
    * bindings of `pattern`, and no other variable of `pattern`.
    */
  def apply(pattern: SP, exported: Iterator[SP.Binding]): (Pat, Context) = scoped("ucs:instantiation"):
    if hasGrowingRecursion(pattern) then (Never, new Context(Map.empty))
    else
      val entryPoint = inScope(pattern, exported)(using Map.empty)
      (entryPoint, runInstantiationLoop)
  
  /** Give a parameterless definition the same entry as its recursive
    * references, so one matcher can handle the root and its children.
    */
  def named(name: PatternSymbol): (Pat, Context) = scoped("ucs:instantiation"):
    val key = Instantiation(name, Nil, N)(name.toLoc)
    (Synonym(schedule(key, Nil)), runInstantiationLoop)

  /** Whether this leaf cannot match the input of a string region. */
  private def nonStringLeaf(pattern: SP): Bool = stringPosition && (pattern match
    case SP.Range(lower, upper, _) =>
      !(lower.isInstanceOf[StrLit] && upper.isInstanceOf[StrLit])
    case _: (SP.Tuple | SP.Record) => true
    case SP.Constructor(target, _) => target.resolvedSym.flatMap(_.asClsLike) match
      case S(symbol: ClassSymbol) => !(symbol is ctx.builtins.Str)
      case S(_: ModuleOrObjectSymbol) => true
      case _ => false
    case _ => false)

  /** Check finite specialization before constructing any instantiated keys.
    * An edge records a parameter passed to another definition's parameter;
    * it grows when the actual argument wraps that parameter in a pattern.
    * A cycle containing a growing edge can create unbounded argument trees.
    * Copying, permutation, and replacement by a closed pattern do not grow a
    * cycle, and remain supported. This is a syntactic compilation restriction,
    * not a claim about the regularity of the pattern's language. With eager
    * substitution over a finite set of constructors that never erase wrappers,
    * a growing cycle is exactly what makes argument depth unbounded. Without
    * one, growth can only cross finitely many acyclic parameter dependencies.
    * The check is conservative for normalized arguments: appending an empty
    * disjunction stabilizes under `Pattern.or` despite wrapping the parameter
    * in the source syntax.
    */
  private def hasGrowingRecursion(root: SP): Bool =
    case class Edge(from: VarSymbol, to: VarSymbol, grows: Bool, callee: PatternSymbol, site: SP)
    val edges = collection.mutable.ArrayBuffer.empty[Edge]
    val visited = collection.mutable.Set.empty[PatternSymbol]
    def children(pattern: SP): Ls[SP] = pattern match
      case SP.Record(fields) => fields.map(_._2)
      case SP.Guarded(inner, _) => inner :: Nil
      case _ => pattern.children.collect { case child: SP => child }.toList
    def dependencies(pattern: SP, wrapped: Bool): Ls[(VarSymbol, Bool)] =
      if nonStringLeaf(pattern) then Nil else pattern match
        case SP.Constructor(target, N) => target.resolvedSym match
          case S(symbol: VarSymbol) => (symbol, wrapped) :: Nil
          case _ => Nil
        // Annotations disappear during instantiation.
        case SP.Annotated(inner, _) => dependencies(inner, wrapped)
        case _ => children(pattern).flatMap(dependencies(_, true))
    def visit(pattern: SP, parameters: Set[VarSymbol]): Unit = if !nonStringLeaf(pattern) then
      pattern match
        case SP.Constructor(target, arguments) =>
          target.resolvedSym.flatMap(_.asPat).foreach: symbol =>
            symbol.defn.foreach: definition =>
              // Only supplied pattern arguments contribute edges. Extraction arguments follow them.
              arguments.getOrElse(Nil).lazyZip(definition.patternParams).foreach: (argument, formal) =>
                dependencies(argument, false).foreach: (parameter, grows) =>
                  if parameters.contains(parameter) then
                    edges += Edge(parameter, formal.sym, grows, symbol, pattern)
              if visited.add(symbol) then
                visit(definition.pattern, definition.patternParams.iterator.map(_.sym).toSet)
        case _ => ()
      children(pattern).foreach(visit(_, parameters))
    visit(root, Set.empty)
    val outgoing = edges.groupMap(_.from)(_.to)
    def reaches(start: VarSymbol, target: VarSymbol): Bool =
      val seen = collection.mutable.Set.empty[VarSymbol]
      val pending = collection.mutable.Stack(start)
      while pending.nonEmpty do
        val current = pending.pop()
        if current is target then return true
        if seen.add(current) then outgoing.get(current).foreach(_.foreach(pending.push(_)))
      false
    edges.find(edge => edge.grows && reaches(edge.to, edge.from)) match
      case S(edge) =>
        error(
          msg"Recursive specialization grows the arguments of pattern `${edge.callee.nme}`." -> edge.site.toLoc,
          msg"Wrapping a pattern parameter in additional patterns around a recursive cycle is not supported by pattern compilation." -> N,
          msg"Requested by this compiled pattern." -> root.toLoc)
        true
      case N => false
  
  /** Run the loop to recursively instantiate needed patterns. */
  private def runInstantiationLoop: Context =
    while worklist.nonEmpty do
      val (instantiation, arguments) = worklist.dequeue()
      val defn = instantiation.symbol.defn.get
      // Check if the number of pattern parameters and pattern arguments match.
      if defn.patternParams.size != instantiation.arguments.size then
        val parameterCount = "pattern parameter" countBy defn.patternParams.size
        val argumentCount = "pattern argument" countBy instantiation.arguments.size
        error(msg"Pattern `${instantiation.symbol.nme}` has $parameterCount." -> Loc(defn.patternParams),
          msg"But $argumentCount were provided." -> instantiation.toLoc)
        // The entire pattern will not be instantiated. Use never instead.
        progress += (instantiation -> S(Pattern.Never))
      else
        val subst = defn.patternParams.lazyZip(arguments).map((param, arg) => param.sym -> arg).toMap
        log("Instantiating " + instantiation.showDbg)
        // Bind free references to the selected instance, including in
        // recursive calls and delayed transforms. Cloning also freshens
        // aliases, so the extraction projection must use their new symbols.
        val source = instantiation.receiver match
          case N => defn.pattern
          case S((owner, receiver)) =>
            selectedBodies.getOrElseUpdate((instantiation.symbol, receiver), {
              val substitution = new SymbolSubst:
                override def receiverFor(symbol: ThisSymbol): Opt[Term] =
                  Option.when(symbol is owner)(receiver)
              Cloner(substitution).pattern(defn.pattern)
            })
        val exported = defn.extractionParams.map: param =>
          source.variables.varMap.get(param.sym.name)
        val body = inScope(source, exported.iterator.flatten)(using subst)
        // Extraction parameters select the declared bindings even when the
        // caller omits the extraction arguments. Keep this projection inside
        // the synonym so enclosing patterns see its output at every use.
        val instantiated = defn.extractionParams match
          case Nil => body
          case params =>
            val bindings = params.lazyZip(exported).map: (param, binding) =>
              binding.fold(param.sym)(_.symbol) -> VarSymbol(param.sym.id, erasedType = N, mut = false)
            val output = bindings match
              case (_, sole) :: Nil => sole.safeRef
              case several => tup(several.map(_._2.safeRef))
            Extract(body, bindings, output)
        log(dbg"Instantiated ${instantiation.showDbg}\n" +
          s"arity = ${instantiation.symbol.defn.get.patternParams.size}\n" +
          s"arguments = ${instantiation.arguments.iterator.map(_.showDbg).mkString(", ")}\n" +
          s"instantiated = ${instantiated.showDbg}")
        // Add the instantiated pattern to the progress map.
        progress += (instantiation -> S(instantiated))
    // Finally, return the synonym representing the entry point pattern and all
    // instantiated pattern definitions.
    val definitions = progress.view.mapValues:
      _.getOrElse(lastWords("The pattern is expected to be instantiated."))
    .toMap
    new Context(definitions)
  
  /** Add the instantiation to the queue if it has not been instantiated yet. */
  private def schedule(instantiation: Instantiation, arguments: Ls[Instantiator.Argument]): Instantiation =
    // Structural hashing expands shared argument DAGs. Bound its cost before
    // touching the map, even for finite but exponentially duplicated arguments.
    budget.spend(1)
    instantiation.arguments.foreach(budget.visit)
    if !progress.contains(instantiation) then
      budget.newSpecialization(progress.size)
      progress += (instantiation -> N)
      worklist.enqueue((instantiation, arguments))
    else
      log(dbg"Already instantiated ${instantiation.showDbg}")
    progress(instantiation)
    instantiation
  
  /** The matcher returns a record keyed by the names that escape this
    * scope. Project each contributing site to its final join before
    * specialization flattens disjunctions. Local aliases must not add
    * fields, even if an enclosing binding has the same name.
    */
  private def inScope(pattern: SP, exported: Iterator[SP.Binding])(using subst: Instantiator.Subst): Pat =
    val outputs = exported.flatMap: binding =>
      binding.aliases.map(alias => alias.symbol -> binding.symbol)
    loop(pattern)(using subst, outputs.toMap)

  /** Select the bindings needed by a guard or transformation in pattern order.
    * Index the reads once so a wide pattern that uses every binding takes linear time.
    */
  private def readBindings(pattern: SP, reads: Iterator[VarSymbol]): Iterator[SP.Binding] =
    val symbols = reads.toSet
    pattern.variables.varMap.valuesIterator.filter(binding => symbols.contains(binding.symbol))

  private def loop(pattern: SP)(using subst: Instantiator.Subst, outputs: Map[VarSymbol, VarSymbol]): Pat =
    budget.spend(1)
    if nonStringLeaf(pattern) then Never else pattern match
    // A term can denote a local variable whose value is a constructor.
    // Match the class selected by resolution while keeping the source path.
    case ctor @ SP.Constructor(target, arguments) =>
      (if splitCompiler.newResolution then splitCompiler.resolvedConstructor(ctor) else target.resolvedSym) match
      // Look up the corresponding pattern from the substitution.
      case S(symbol: VarSymbol) =>
        splitCompiler.validatePatternParameter[Pat](target, symbol, arguments, pattern.toLoc, Never):
          subst.get(symbol).fold[Pat](Parameter(symbol))(_.pattern)
      // Recursively instantiate the arguments of constructor patterns.
      case S(symbol) => symbol.asClsLike match
        case S(symbol: ClassSymbol) =>
          val head = ClassLikeHead(symbol, ctor.classOperand)
          val keyedArguments = symbol.defn.get.paramsOpt match
            case S(ParamList(_, params, _)) => arguments match
              case S(arguments) =>
                if params.size != arguments.size then
                  error(msg"Class `${symbol.nme}` has ${params.size} parameters." -> Loc(params),
                    msg"But ${arguments.size} arguments were provided." -> Loc(arguments))
                S(params.iterator.zip(arguments).flatMap:
                  case (param, argument) if param.flags.isVal =>
                    // The names are not from the source and are retrieved from
                    // parameters in class definitions. Therefore, no `Loc`
                    // should be attached.
                    S(new Ident(param.sym.id.name) -> loop(argument))
                  case (param, argument) =>
                    error(msg"Parameter `${param.sym.nme}` is not accessible." -> param.toLoc)
                    N
                .to(SeqMap))
              case N => N // The class has parameters but no arguments are provided.
            case N => arguments match
              case N => N // No arguments are provided.
              case S(arguments) =>
                // Do not turn an invalid application such as Str("x") into
                // an unconditional class test after reporting the error.
                error(msg"Class `${symbol.nme}` has no parameters." -> Loc(arguments))
                return Never
          ClassLike(head, keyedArguments, rebuild(pattern))
        case S(symbol: ModuleOrObjectSymbol) =>
          val head = ClassLikeHead(symbol, target)
          arguments match
            case N => ()
            case S(arguments) => error(
              msg"`${symbol.nme}` is a module, thus it cannot have arguments." -> Loc(arguments))
          ClassLike(head, N, rebuild = false)
        case S(symbol: PatternSymbol) =>
          // TODO(after we defined the semantics of pattern parameters): We need
          // to partition the arguments into pattern arguments and extraction
          // arguments here.
          def argument(source: SP): Instantiator.Argument =
            // Forwarding must keep the original closure. In particular a
            // recursive call forwarding P must not define P in terms of itself.
            val forwarded = source match
              case SP.Constructor(target, N) => target.resolvedSym match
                case S(sym: VarSymbol) => subst.get(sym)
                case _ => N
              case _ => N
            forwarded.getOrElse:
              new Instantiator.Argument(loop(source), close(splitCompiler.compileAnonymousPattern(source)))
          val args = arguments.getOrElse(Nil).map(argument)
          val receiver = selectedReceiver(symbol, target)
          val instantiation = Instantiation(symbol, args.map(_.pattern), receiver)(pattern.toLoc)
          Synonym(schedule(instantiation, args))
        case N => lastWords(s"Expected target symbol to be a Class-like Symbol, got ${symbol.getClass.getSimpleName}")
      case N if splitCompiler.newResolution => Never // Resolution reported the error.
      case N => lastWords(s"Missing symbol for constructor pattern `${target.showAsTree}`")
    case SP.Composition(true, left, right) => loop(left) or loop(right)
    case SP.Composition(false, left, right) => loop(left) and loop(right)
    case SP.Negation(pattern) => Not(loop(pattern))
    case SP.Wildcard() => Wildcard
    case SP.Literal(literal) => Literal(literal)
    case SP.Range(StrLit(lower), StrLit(upper), rightInclusive) if lower.nonEmpty && upper.nonEmpty &&
        (stringPosition || lower.length > 1 || upper.length > 1) =>
      // Keep character classes compact, splitting supplementary code points into surrogate pairs.
      codePointRange(lower.codePointAt(0), upper.codePointAt(0), rightInclusive).withLocOf(pattern)
    case SP.Range(lower, upper, rightInclusive) =>
      // A range stays one node, which tests its domain and both bounds. Expanding it into the
      // literals that it contains would make the matcher as large as the range.
      rangeDomain(lower) match
        case S(domain) => Range(ClassLikeHead(domain, ref(domain)), lower, upper, rightInclusive)
        case N =>
          error(msg"Range patterns are not supported in pattern compilation." -> pattern.toLoc)
          Never
    case SP.Concatenation(left, right) =>
      // Nested concatenations are deliberately NOT flattened into the parent
      // sequence: the output of a sequence is the left fold of its elements'
      // outputs under JS `+`, which is not associative across mixed operand
      // types, so re-associating `a ~ (b ~ c)` would change the value a
      // grouped sub-pattern produces — and flattening happened *after*
      // substitution, so the same sub-pattern used to produce one value when
      // referenced through a synonym and another when passed as a pattern
      // argument. `StringCompiler.build` recurses through nested `Concat`s.
      Concat(loop(left) :: loop(right) :: Nil).withLocOf(pattern)
    case SP.Tuple(leading, spread) =>
      val instantiatedSpread = spread.map:
        case (spreadKind, middle, trailing) =>
          (spreadKind, loop(middle), trailing.map(loop(_)))
      // A tuple pattern's location spans its brackets, which none of its sub-patterns covers.
      Tuple(leading.map(loop(_)), instantiatedSpread, rebuild(pattern)).withLocOf(pattern)
    case SP.Record(fields) =>
      val entries = fields.iterator.map((id, pattern) => (id, loop(pattern))).to(SeqMap)
      Record(entries, rebuild(pattern))
    case SP.Chain(first, second) =>
      error(msg"Pattern chaining is not supported in pattern compilation." -> pattern.toLoc)
      Never
    case alias @ SP.Alias(pattern, id) => outputs.get(alias.symbol) match
      case N => loop(pattern)
      case S(symbol) => Rename(loop(pattern), symbol)
    // Pattern arguments are accessible throughout the pattern. The variables of
    // `pattern` are visible only in the transformation, so the match computes
    // only those that it reads.
    case SP.Transform(pattern, parameters, transform) =>
      val used = SplitCompiler.transformParameters(parameters, transform)
      val exported = readBindings(pattern, used.iterator.map(_._1))
      Extract(inScope(pattern, exported), used, close(transform))
    case SP.Annotated(pattern, annotations) =>
      // Currently, we only support `@compile` annotation, so here we only
      // check whether this annotation exists, and report an error for all
      // other annotations.
      val shouldCompile = annotations.foldLeft(true): (acc, termOrLoc) =>
        val res = termOrLoc match
          case R(term) => term.resolvedSym match
            case S(symbol) if symbol.asBlkMember.exists(_ is ctx.builtins.annotations.compile) => N
            case S(_) | N => S(term.toLoc)
          case L(loc) => S(loc)
        res match
          case S(loc) =>
            warn(msg"This annotation is not supported here." -> loc,
              msg"Note: Patterns only support the `@compile` annotation." -> pattern.toLoc)
            acc
          case N => true
      loop(pattern)
    case SP.Guarded(inner, guard) =>
      // Every site of a joined binding has the same destination. A guard
      // can also read bindings that do not escape its alternative.
      val exports = inner.variables.varMap.valuesIterator.flatMap: binding =>
        outputs.get(binding.first.symbol).map(binding.symbol -> _)
      .toList
      val inputs = guardInputs(inner, guard)
      // Only the guard and the enclosing pattern read the bindings of `inner`.
      val read = readBindings(inner, inputs.iterator ++ exports.iterator.map(_._1))
      Guarded(inScope(inner, read), inputs, exports, close(guard))

  /** Compile a character range to a pattern over UTF-16 code units.
    * Two BMP bounds describe one code unit. A supplementary bound makes
    * the range match one Unicode scalar, excluding isolated surrogates.
    * A range of astral code points becomes high-surrogate/
    * low-surrogate pairs, split into at most three alternatives (a partial
    * first high surrogate, the full middle high surrogates, and a partial
    * last high surrogate) — the standard decomposition used by regular
    * expression engines. A range spanning both planes is the disjunction of
    * its two halves.
    */
  private def codePointRange(lo: Int, upper: Int, rightInclusive: Bool): Pat =
    val hi = if rightInclusive then upper else upper - 1
    def surrogates(cp: Int): (Int, Int) =
      (0xD800 + ((cp - 0x10000) >> 10), 0xDC00 + ((cp - 0x10000) & 0x3FF))
    def pairRange(highLo: Int, highHi: Int, lowLo: Int, lowHi: Int): Pat =
      Concat(CharClass(highLo, highHi) :: CharClass(lowLo, lowHi) :: Nil)
    // An empty range matches nothing. This must be a fresh node (not the
    // shared `Never` singleton) because the caller attaches a location to it.
    if hi < lo then Or(Nil)
    // Inspect the written bound even when excluding U+10000 leaves U+FFFF.
    else if upper <= 0xFFFF then CharClass(lo, hi)
    else if lo <= 0xFFFF then
      // A one-unit alternative containing a high surrogate could accept
      // half of a pair, even when the full code point exceeds the bound.
      val after = CharClass(lo.max(0xE000), 0xFFFF)
      val bmp = if lo < 0xD800 then CharClass(lo, 0xD7FF) or after else after
      if hi == 0xFFFF then bmp else bmp or codePointRange(0x10000, upper, rightInclusive)
    else
      val (loHigh, loLow) = surrogates(lo)
      val (hiHigh, hiLow) = surrogates(hi)
      if loHigh == hiHigh then pairRange(loHigh, loHigh, loLow, hiLow)
      else
        val first = pairRange(loHigh, loHigh, loLow, 0xDFFF)
        val middle =
          if hiHigh > loHigh + 1
          then pairRange(loHigh + 1, hiHigh - 1, 0xDC00, 0xDFFF) :: Nil
          else Nil
        val last = pairRange(hiHigh, hiHigh, 0xDC00, hiLow)
        Or(first :: middle ::: last :: Nil)
