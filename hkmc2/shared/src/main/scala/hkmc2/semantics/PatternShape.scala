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
  * all the sub-patterns. `output` is the term that makes this instance and the slots that receive
  * these outputs, in the order of `fs`. It is empty if no sub-pattern writes a transformation,
  * which alone tells that a sub-pattern returns another value. `src` and `cls` determine it.
  */
final case class CtorPatternShape(
    cls: ClassDef | ModuleOrObjectDef,
    fs: Ls[BlockMemberSymbol -> Pattern],
    src: Pattern.Constructor,
    resSym: FlowSymbol,
    marks: Ls[Marks],
    output: Opt[(Term.New, Vector[TempSymbol])],
) extends PatternShape:
  protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), System.identityHashCode(cls), fs.hashCode,
    System.identityHashCode(src), System.identityHashCode(resSym), marks.hashCode)
  protected def sameValue(other: ValueKey): Bool = other match
    case that: CtorPatternShape =>
      (cls eq that.cls) && fs == that.fs && (src eq that.src) && (resSym eq that.resSym) && marks == that.marks
    case _ => false
  def showDbg(using DebugPrinter): Str = src.showDbg


/** The head of the constructor pattern `src` names the pattern definition `defn`. A value that
  * the definition returns reaches `src` by crossing the lexical scopes of `marks`, which lists
  * the crossings from the definition to `src`. `instances` are the type instances of the
  * activation that reaches the definition, which the returned value then refers to.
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


/** The head of the constructor pattern `src` is a pattern parameter of the enclosing pattern
  * definition. It stands for the pattern objects that the uses of the definition supply.
  */
final case class ParameterPatternShape(src: Pattern.Constructor) extends PatternShape:
  protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), System.identityHashCode(src))
  protected def sameValue(other: ValueKey): Bool = other match
    case that: ParameterPatternShape => src eq that.src
    case _ => false
  def showDbg(using DebugPrinter): Str = src.showDbg


/** The results of a pattern definition, as the patterns that name the definition read them
  * (see `NewResolver.checkPatternDefinition`).
  *
  * @param returned holds a value when the pattern of the definition can return its input unchanged
  * @param produced a term whose values are the other values that the definition returns: the new
  *   values that its pattern produces or, for a definition with extraction parameters, the values
  *   that it extracts
  */
final class PatternResults(val returned: TempSymbol, val produced: Term)
