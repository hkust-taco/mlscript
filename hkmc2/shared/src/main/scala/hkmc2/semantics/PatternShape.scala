package hkmc2
package semantics

import hkmc2.utils.*, shorthands.*



type PatternShapePublisher = Publisher[PatternShape]
type PatternShapeHost = Host[PatternShape]


sealed abstract class PatternShape extends ValueKey:
  def showDbg(using DebugPrinter): Str


/** The head of the constructor pattern `src` names the class, module or object `cls`. The pattern
  * tests that its input is an instance of `cls` and matches the fields `fs` of this instance
  * against its sub-patterns, in the order of the parameters of `cls`. `resSym` is the site where
  * the pattern reads these fields, and `marks` the lexical path of the reference to `cls`.
  *
  * The matcher returns the input of the pattern unless a sub-pattern returns another value than
  * the field that it matches. It then returns a new instance of `cls`, made from the outputs of
  * all the sub-patterns, which `output` describes. `output` is empty if the sub-patterns are
  * known to return their fields when the head of `src` is resolved. `src` and `cls` determine it.
  */
final case class CtorPatternShape(
    cls: ClassDef | ModuleOrObjectDef,
    fs: Ls[BlockMemberSymbol -> Pattern],
    src: Pattern.Constructor,
    resSym: FlowSymbol,
    marks: Ls[Marks],
    output: Opt[RebuiltOutput[Term.New]],
) extends PatternShape:
  protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), System.identityHashCode(cls), fs.hashCode,
    System.identityHashCode(src), System.identityHashCode(resSym), marks.hashCode)
  protected def sameValue(other: ValueKey): Bool = other match
    case that: CtorPatternShape =>
      (cls eq that.cls) && fs == that.fs && (src eq that.src) && (resSym eq that.resSym) && marks == that.marks
    case _ => false
  def showDbg(using DebugPrinter): Str = src.showDbg


/** The head of the constructor pattern `src` names the pattern definition `defn`, which matches
  * the input of `src` like a function applied to this input. `marks` lists the lexical scopes
  * that a value crosses from the pattern of the definition to `src`, starting with the scope of
  * the definition, which the value leaves at the site of `src`. The input of `src` crosses them
  * the other way. `instances` are the type instances of the activation that reaches the
  * definition, which a returned value then refers to.
  */
final case class DefinedPatternShape(defn: PatternDef, src: Pattern.Constructor, marks: Ls[Marks],
    instances: TypeSubstitution) extends PatternShape:
  protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), System.identityHashCode(defn),
    System.identityHashCode(src), marks.hashCode, instances.hashCode)
  protected def sameValue(other: ValueKey): Bool = other match
    case that: DefinedPatternShape =>
      (defn eq that.defn) && (src eq that.src) && marks == that.marks && instances == that.instances
    case _ => false
  def showDbg(using DebugPrinter): Str = src.showDbg


/** The head of the constructor pattern `src` is `parameter`, which holds a pattern object. It is
  * a pattern parameter of the enclosing pattern definition, which stands for the arguments of the
  * patterns that name the definition (see `PatternParameter`), or a parameter of the method
  * `apply` of a pattern, which receives a pattern object as a value. `captures` leads from the
  * scope declaring the parameter to this occurrence, including any intervening local functions.
  * A known pattern object receives its input at this occurrence's `site`.
  */
final case class ParameterPatternShape(src: Pattern.Constructor, parameter: VarSymbol, captures: Ls[Marks],
    site: FlowSymbol) extends PatternShape:
  // These channels belong to the occurrence, even when two fields use the same parameter.
  val input = TempSymbol(N, initErasedType = N, "argument")(using parameter.getState)
  val output = TempSymbol(N, initErasedType = N, "result")(using parameter.getState)
  protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), System.identityHashCode(src))
  protected def sameValue(other: ValueKey): Bool = other match
    case that: ParameterPatternShape => src eq that.src
    case _ => false
  def showDbg(using DebugPrinter): Str = src.showDbg


/** Whether a class, tuple or record pattern returns its input. The matcher returns the input of
  * such a pattern if every sub-pattern returns the part of the input that it matches, and
  * otherwise a new value made from the outputs of the sub-patterns. Which one it does depends on
  * the definitions that the heads of the sub-patterns name, so resolution learns it as these heads
  * are resolved (see `NewResolver.listenPreservation`).
  *
  * The host receives `true` once the pattern is known to return its input, and `false` once it is
  * known to return a new value. It receives both for a pattern whose result depends on a pattern
  * that resolution does not know, such as the pattern of a definition elaborated under legacy
  * resolution.
  */
final class PatternDecision extends Host[Bool]:
  def showDbg(using DebugPrinter): Str = "pattern decision"


/** The value that the matcher makes where a class, tuple or record pattern returns another value
  * than its input.
  *
  * @param term makes the value from `slots`: an instantiation of the class of a class pattern,
  *   a tuple literal or a record literal
  * @param slots receive the outputs of the sub-patterns, in the order of the sub-patterns
  * @param decision tells whether the pattern returns its input or the value of `term`
  */
final class RebuiltOutput[+T <: Term](val term: T, val slots: Vector[TempSymbol], val decision: PatternDecision)


/** The input and the output of a pattern definition, which stand to the patterns that name the
  * definition as the parameter and the result of a function stand to its calls
  * (see `NewResolver.checkPatternDefinition`).
  *
  * @param input receives the inputs of the patterns that name the definition
  * @param extraction the term that projects declared extraction parameters, if any.
  *   Otherwise the host publishes each match result with the site whose input reached it.
  * @param objectInput the input of unknown shape that the definition receives where a term refers
  *   to the object of the pattern, whose methods match values that resolution does not follow
  */
final class PatternResults(val input: TempSymbol, val extraction: Opt[Term], val objectInput: TermShape)
    extends Host[PatternReturn]:
  def showDbg(using DebugPrinter): Str = "pattern results"


/** A match can produce a value whose lexical path carries no trace of the input,
  * such as a literal in a transformation. The entry site identifies which use
  * reached the alternative producing that value, independently of its path.
  */
final case class PatternReturn(site: Opt[FlowSymbol], result: ShapeEvent)
object PatternReturn:
  given CandidateKey[PatternReturn] with
    def apply(value: PatternReturn)(using ResolutionContext): Any =
      (value.site, ShapeIdentity.key(value.result))


/** The values that a pattern definition exchanges with the arguments of one of its pattern
  * parameters. The definition matches a value against the parameter as a function calls a
  * function that it takes as an argument: each pattern that names the definition matches the
  * value against its own argument, whose output the definition receives.
  *
  * Each published occurrence exchanges values with the supplied argument independently.
  * Only external consumers need the union of inputs, and only opaque arguments can
  * supply an output independently of the occurrence's input.
  *
  * @param inputs collects the inputs that may escape to an external matcher
  * @param externalOutputs receives the unknown results of externally supplied matchers
  * @param objectOutput the output of unknown shape that the definition receives where a term
  *   refers to the object of the pattern, whose methods take pattern objects that resolution
  *   does not follow
  */
final class PatternParameter(val inputs: TempSymbol, val externalOutputs: TempSymbol, val objectOutput: TermShape)
    extends Host[ParameterPatternShape]:
  def showDbg(using DebugPrinter): Str = "pattern parameter"
