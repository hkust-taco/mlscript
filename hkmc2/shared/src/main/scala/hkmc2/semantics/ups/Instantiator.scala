package hkmc2
package semantics
package ups

import hkmc2.utils.*, shorthands.*
import Elaborator.{Ctx, State, ctx}
import Message.MessageContext, ucs.{TermSynthesizer, error, safeRef, warn}
import semantics.Pattern as SP, Pattern.*
import syntax.Tree, Tree.Ident
import collection.mutable.{Map as MutMap, Queue as MutQueue}
import utils.TL
import scala.collection.immutable.SeqMap

object Instantiator:
  type Subst = Map[VarSymbol, Pat]

class Instantiator(using codegen.Erasure)(using tl: TL)(using Ctx, State, Raise) extends TermSynthesizer:
  import tl.*
  
  /** The map contains all instantiated patterns. The key is a pattern symbol
   *  paired with fully instantiated patterns as arguments. The value is the
   *  pattern symbol's definition with all parameters have been substituted.
   *  If the value is `None`, the pattern has not been instantiated yet. */
  val progress: MutMap[Instantiation, Opt[Pat]] = MutMap.empty
  
  /** We instantiate patterns in a breadth-first manner. The queue contains all
   *  patterns that need to be instantiated. */
  val worklist: MutQueue[Instantiation] = MutQueue.empty
  
  /** Select the pattern bindings that the guard reads. A Boolean
    * matcher may skip transformations supplying all other bindings.
    */
  private def guardInputs(pattern: SP, guard: Term): Ls[VarSymbol] =
    val candidates = pattern.variables.symbols
    if candidates.isEmpty then Nil
    else
      val used = collection.mutable.HashSet.empty[Symbol]
      SplitCompiler.foreachReference(Iterator.single(guard))((symbol, _) => used += symbol)
      candidates.filter(used.contains)

  /** Instantiate an anonymous pattern. */
  def apply(pattern: SP): (Pat, Context) = scoped("ucs:instantiation"):
    val entryPoint = instantiate(pattern)(using Map.empty)
    (entryPoint, runInstantiationLoop)
  
  /** Run the loop to recursively instantiate needed patterns. */
  private def runInstantiationLoop: Context =
    while worklist.nonEmpty do
      val instantiation = worklist.dequeue()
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
        val subst = defn.patternParams.iterator.map(_.sym).zip(instantiation.arguments).toMap
        log("Instantiating " + instantiation.showDbg)
        val body = instantiate(defn.pattern)(using subst)
        // Extraction parameters select the declared bindings even when the
        // caller omits the extraction arguments. Keep this projection inside
        // the synonym so enclosing patterns see its output at every use.
        val instantiated = defn.extractionParams match
          case Nil => body
          case params =>
            val bindings = params.map: param =>
              param.sym -> VarSymbol(param.sym.id, erasedType = N, mut = false)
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
  def schedule(instantiation: Instantiation): Instantiation =
    if !progress.contains(instantiation) then
      progress += (instantiation -> N)
      worklist.enqueue(instantiation)
    else
      log(dbg"Already instantiated ${instantiation.showDbg}")
    progress(instantiation)
    instantiation
  
  /** Instantiate the given pattern with a substitution map. */
  def instantiate(pattern: SP)(using subst: Map[VarSymbol, Pat]): Pat = pattern match
    case SP.Constructor(target, arguments) => target.resolvedSym match
      // Look up the corresponding pattern from the substitution.
      case S(symbol: VarSymbol) => subst(symbol)
      // Recursively instantiate the arguments of constructor patterns.
      case S(symbol) => symbol.asClsLike match
        case S(symbol: ClassSymbol) =>
          val head = ClassLikeHead(symbol, target)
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
                    S(new Ident(param.sym.id.name) -> instantiate(argument))
                  case (param, argument) =>
                    error(msg"Parameter `${param.sym.nme}` is not accessible." -> param.toLoc)
                    N
                .to(SeqMap))
              case N => N // The class has parameters but no arguments are provided.
            case N => arguments match
              case N => N // No arguments are provided.
              case S(arguments) =>
                error(msg"Class `${symbol.nme}` has no parameters." -> Loc(arguments))
                N
          ClassLike(head, keyedArguments)
        case S(symbol: ModuleOrObjectSymbol) =>
          val head = ClassLikeHead(symbol, target)
          arguments match
            case N => ClassLike(head, N)
            case S(arguments) => error(
              msg"`${symbol.nme}` is a module, thus it cannot have arguments." -> Loc(arguments))
          ClassLike(head, N)
        case S(symbol: PatternSymbol) =>
          // TODO(after we defined the semantics of pattern parameters): We need
          // to partition the arguments into pattern arguments and extraction
          // arguments here.
          val patternArguments = arguments.getOrElse(Nil).map(instantiate(_))
          val instantiation = Instantiation(symbol, patternArguments)(pattern.toLoc)
          Synonym(schedule(instantiation))
        case N => lastWords(s"Expected target symbol to be a Class-like Symbol, got ${symbol.getClass.getSimpleName}")
      case N => lastWords(s"Missing symbol for constructor pattern `${target.showAsTree}`")
    case SP.Composition(true, left, right) => instantiate(left) or instantiate(right)
    case SP.Composition(false, left, right) => instantiate(left) and instantiate(right)
    case SP.Negation(pattern) => Not(instantiate(pattern))
    case SP.Wildcard() => Wildcard
    case SP.Literal(literal) => Literal(literal)
    case SP.Range(lower, upper, rightInclusive) =>
      // A range stays one node, which tests its domain and both bounds. Expanding it into the
      // literals that it contains would make the matcher as large as the range.
      rangeDomain(lower) match
        case S(domain) => Range(ClassLikeHead(domain, ref(domain)), lower, upper, rightInclusive)
        case N =>
          error(msg"Range patterns are not supported in pattern compilation." -> pattern.toLoc)
          Never
    case SP.Concatenation(left, right) =>
      error(msg"String concatenation is not supported in pattern compilation." -> pattern.toLoc)
      Never
    case SP.Tuple(leading, spread) =>
      val instantiatedSpread = spread.map:
        case (spreadKind, middle, trailing) =>
          (spreadKind, instantiate(middle), trailing.map(instantiate(_)))
      // A tuple pattern's location spans its brackets, which none of its sub-patterns covers.
      Tuple(leading.map(instantiate(_)), instantiatedSpread).withLocOf(pattern)
    case SP.Record(fields) => Record:
      fields.iterator.map((id, pattern) => (id, instantiate(pattern))).to(SeqMap)
    case SP.Chain(first, second) =>
      error(msg"Pattern chaining is not supported in pattern compilation." -> pattern.toLoc)
      Never
    case alias @ SP.Alias(pattern, id) => alias.symbolOption match
      case N => instantiate(pattern)
      case S(symbol) => Rename(instantiate(pattern), symbol)
    // Pattern arguments are accessible throughout the pattern.
    case SP.Transform(pattern, parameters, transform) =>
      Extract(instantiate(pattern), parameters, transform)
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
      instantiate(pattern)
    case SP.Guarded(inner, guard) =>
      val exports = inner.variables.symbols.map(symbol => symbol -> symbol)
      Guarded(instantiate(inner), guardInputs(inner, guard), exports, guard)
