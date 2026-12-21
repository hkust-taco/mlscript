package hkmc2
package semantics

import hkmc2.utils.*, shorthands.*
import collection.immutable.HashMap, collection.mutable.Buffer
import syntax.{Keyword, SpreadKind, Tree}, Tree.{Ident, StrLit}
import Message.MessageContext, ucs.error
import scala.annotation.tailrec, util.chaining.*
import hkmc2.document.*

object Pattern:
  /** The primitive class checked before comparing range bounds. Both matchers
    * reject coercions, so a successful match supplies this interface.
    */
  def rangeDomain(bound: syntax.Literal, builtins: Elaborator.Ctx#MkBuiltins): Opt[ClassSymbol] = bound match
    case _: Tree.IntLit => S(builtins.Int)
    case _: Tree.DecLit => S(builtins.Num)
    case _: Tree.StrLit => S(builtins.Str)
    case _ => N


  /** The reason why a variable obtained from `Pattern.variables` is invalid. */
  enum InvalidReason:
    /** The variable shadowed another variable.
     *  @param previous The identifiers shadowed by the current aliases. */
    case Duplicated(previous: Ls[Ident])
    /** The variable is bound in a `Negation` pattern. */
    case Negated(negation: Pattern.Negation)
  
  import InvalidReason.*
  
  /** A name available after a successful pattern. Each written alias has
    * its own symbol. Only a disjunction can combine two bindings into one.
    */
  sealed trait Binding:
    final def symbol: VarSymbol = this match
      case alias: Alias => alias.site
      case join: Join => join
    lazy val first: Alias = this match
      case alias: Alias => alias
      case join: Join => join.left.first
    def aliases: Iterator[Alias] = this match
      case alias: Alias => Iterator.single(alias)
      case join: Join => join.left.aliases ++ join.right.aliases

  /** The value of one name after a disjunction. The two inputs are bindings
    * in the immediate alternatives, so nested disjunctions retain their
    * intermediate scopes. Both inputs contribute shapes, but only the
    * successful alternative supplies a value at runtime.
    */
  final class Join(val left: Binding, val right: Binding)
      extends VarSymbol(left.symbol.id, mut = left.symbol.mut)(using left.symbol.getState) with Binding:
    require(left.symbol.name == right.symbol.name)
    require(left.symbol.mut == right.symbol.mut)
    // Elaboration gives every site of a declared extraction the same header
    // parameter before building the join. A guard on the whole choice needs
    // that declaration to diagnose assignment to the parameter by name.
    (left.symbol.decl, right.symbol.decl) match
      case (N, N) => ()
      case (declaration @ S(l: Param), S(r: Param)) if l is r => decl = declaration
      case _ => lastWords("Joined bindings must agree on their extraction parameter")

  /** A binding whose scope ends at a disjunction. The other alternative
    * supplies no value for an extraction parameter of this name.
    */
  final case class LocalBinding(binding: Binding, missingFrom: Pattern)

  /** Bindings available after a match, bindings local to alternatives, and
    * invalid bindings. A name in `varMap` has a value on every successful path.
    */
  final case class Variables(
      varMap: HashMap[Str, Binding],
      locals: Vector[LocalBinding],
      invalidVars: Ls[(Alias, InvalidReason)]
  ):
    /** The bindings visible to a following expression or transformation. */
    def bindings: Iterator[(Str, VarSymbol)] =
      varMap.iterator.map((name, binding) => name -> binding.symbol)
    
    def symbols: Ls[VarSymbol] = varMap.valuesIterator.map(_.symbol).toList
    
    /** Add a single variable to the variable set. */
    def +(alias: Pattern.Alias): Variables =
      val name = alias.id.name
      val errors = varMap.get(name) match
        case N => invalidVars
        case S(previous) => invalidVars :+ (alias -> Duplicated(previous.aliases.map(_.id).toList))
      Variables(varMap.updated(name, alias), locals, errors)
    
    /** Union two variable sets. If the latter contains a variable that is
     *  already present in the former, the variable is considered duplicated. */
    def ++(that: Variables): Variables =
      val duplicated: Buffer[(Alias, InvalidReason)] = Buffer.empty
      Variables(
        varMap.merged(that.varMap):
          case ((name, previous), (_, binding)) =>
            val reason = Duplicated(previous.aliases.map(_.id).toList)
            duplicated ++= binding.aliases.map(_ -> reason)
            (name, binding),
        locals ++ that.locals,
        invalidVars ::: that.invalidVars ::: duplicated.toList)
    
    /** For debugging purpose only. */
    def display: Str = varMap.iterator.map:
      case (key, binding) =>
        key + " -> " + binding.aliases.map(_.id.name).mkString(", ")
    .mkString("{", "; ", "}")
    
    /** Export only names bound on both sides. Retain each group of
      * local aliases separately so a guard can use one without making
      * a same-named binding in a different alternative appear used.
      */
    def intersect(that: Variables, pattern: Pattern.Composition): Variables =
      val leftOnly = varMap.removedAll(that.varMap.keys)
      val rightOnly = that.varMap.removedAll(varMap.keys)
      Variables(
        varMap.merged(that.varMap):
          case ((name, left), (_, right)) => (name, new Join(left, right))
        .removedAll(Iterable.concat(leftOnly.keys, rightOnly.keys)),
        locals ++ that.locals ++
          leftOnly.valuesIterator.map(LocalBinding(_, pattern.right)) ++
          rightOnly.valuesIterator.map(LocalBinding(_, pattern.left)),
        invalidVars ::: that.invalidVars)
    
    /** Mark all variables in this set as invalid. */
    def invalidated(reason: InvalidReason): Variables =
      Variables(HashMap.empty, locals, invalidVars appendedAll varMap.valuesIterator.flatMap(_.aliases.map(_ -> reason)))
    
    /** Report all invalid variables. */
    def report(using Raise): Unit = invalidVars.foreach:
      case (Alias(_, id), Duplicated(previous)) => raise(ErrorReport(
        msg"Duplicated pattern variable." -> id.toLoc ::
        msg"The previous definition ${if previous.size === 1 then "is" else "are"} as follows." -> previous.head.toLoc ::
        previous.tail.map(msg"" -> _.toLoc)))
      case (Alias(pattern, id), Negated(negation)) => error(
        pattern match
          case Wildcard() => msg"This variable cannot be accessed." -> id.toLoc
          case _: Pattern => msg"This pattern cannot be bound." -> pattern.toLoc,
        msg"Because the pattern it belongs to is negated." -> negation.toLoc)
    
  object Variables:
    lazy val empty: Variables = Variables(HashMap.empty, Vector.empty, Nil)
  
  extension (patterns: IterableOnce[Pattern])
    def variables: Variables = patterns.iterator.foldLeft(Variables.empty):
      case (vars, pattern) => vars ++ pattern.variables
  
  trait TupleImpl:
    self: Pattern.Tuple =>
    // Every candidate matches the same positions. Index the patterns once,
    // in the order of the slots of a rebuilt tuple.
    private[semantics] lazy val elements: Vector[Pattern] = leading.toVector ++ spread.fold(Vector.empty):
      case (_, middle, trailing) => middle +: trailing.toVector
    private[semantics] lazy val arity: TupleLayout.Arity =
      val count = leading.length
      TupleLayout.Arity(count, count, spread.nonEmpty, spread.fold(0)(_._3.length))

  trait CompositionImpl:
    self: Pattern.Composition =>
    /** Each common name has one join at this disjunction. A conjunction
      * keeps the bindings of both operands unchanged.
      */
    def joins: Iterator[Join] =
      if !polarity then Iterator.empty
      else self.variables.varMap.valuesIterator.map:
        case join: Join => join
        case _: Alias => lastWords("An alternative cannot export an unjoined alias")

  trait ConstructorImpl extends PatternShapeHost, PossiblyErroneous:
    self: Pattern.Constructor =>
    
    var resolvedTargets: Ls[DefinitionSymbol[?] | VarSymbol] = Nil
    // A local binding holds either a constructor function or the class
    // itself. Resolution records the same projection as for a written
    // `.class` so both the instance test and a rebuild use the class.
    private[semantics] var classProjection: Opt[Term.NewSel] = N
    def classOperand: Term = classProjection.getOrElse(target)
  
import Pattern.*, InvalidReason.*

/** An inductive data type for patterns. */
enum Pattern extends AutoLocated, Describable, PatternShapePublisher:
  /** A pattern that matches a constructor and its arguments.
   *  @param target The term representing the constructor.
   *  @param arguments `None` if the pattern does not have a parameter list. The
   *      patterns that are used to destruct the constructor's arguments.
   */
  case Constructor(
      target: Term,
      arguments: Opt[Ls[Pattern]]
  ) extends Pattern with ConstructorImpl
  
  /** A pattern that is the composition of two patterns.
   *  @param polarity `true` if the pattern is a disjunction, `false` if it is
   *                  a conjunction.
   */
  case Composition(polarity: Bool, left: Pattern, right: Pattern) extends Pattern with CompositionImpl
  
  /** A pattern that is the negation of another pattern. We don't allow negation
   *  patterns to be nested. They can only be used as the top-level pattern.
   *  Also, what's the point of binding the inner pattern? 
   */
  case Negation(pattern: Pattern)
  
  /** A pattern that matches any value. It is syntically denoted by `_`. */
  case Wildcard()
  
  /** A pattern that matches the given literal. */
  case Literal(literal: syntax.Literal)
  
  /** A pattern that matches a range of values. */
  case Range(lower: syntax.Literal, upper: syntax.Literal, rightInclusive: Bool)
  
  /** A pattern that matches the concatenation of two string patterns. The
   *  concatenation of non-string patterns results in a never-match pattern. */
  case Concatenation(left: Pattern, right: Pattern)
  
  /** A pattern that matches a tuple. At most one `spread` pattern is allowed.
    * When the `spread` pattern is absent, sub-patterns should be placed in the 
    * `leading` field.
    * @param leading matches a fixed number of leading elements in the tuple.
    * @param spread matches a variable number of elements in the tuple plus
    *               the trailing elements.
    */
  case Tuple(
      leading: Ls[Pattern],
      spread: Opt[(SpreadKind, Pattern, Ls[Pattern])],
  ) extends Pattern with TupleImpl
  
  /** A pattern that matches a record consisting of a list of fields. Note that
   *  the fields are not ordered semantically. */
  case Record(fields: Ls[(Ident, Pattern)])
  
  /** Chain one pattern to another. The pattern matches the input value against
   *  the `first` pattern, and then matches its output against the `second`
   *  pattern. It fails when either of the patterns fails.
   */
  case Chain(first: Pattern, second: Pattern)
  
  /** Match the inner pattern and bind its output under the given name. */
  case Alias(pattern: Pattern, id: Ident)(val site: VarSymbol) extends Pattern with Binding
  
  /** A pattern that matches the same value as other pattern, with an additional
    * function applied to the bound variables in the pattern.
    *
    * @param pattern The pattern to be matched against.
    * @param parameters A map from the variable symbols to parameter symbols.
    * @param transform The term that should be applied to the extracted values.
   */
  case Transform(pattern: Pattern, parameters: Ls[(VarSymbol, VarSymbol)], transform: Term)
  
  /** If the term is `Error`, we add `Opt[Loc]` to the list instead. */
  case Annotated(pattern: Pattern, annotations: Vector[Opt[Loc] \/ Term])
  
  /** Test the condition with the bindings visible at this point in the pattern. */
  case Guarded(pattern: Pattern, guard: Term)
  
  // Patterns are source occurrences with their own locations and alias bindings.
  // Structurally identical aliases can bind different symbols, so equality must
  // distinguish their nodes even before those symbols have been allocated.
  final override def equals(that: Any): Bool = that match
    case that: Pattern => this eq that
    case _ => false
  final override def hashCode: Int = System.identityHashCode(this)
  
  /** Annotate the pattern using the given term. If the term is `Error`, then
    * use the location of the original tree for error reporting. */
  def annotate(annotation: Term, treeLoc: Opt[Loc]): Pattern.Annotated =
    val elem = if annotation.isInstanceOf[Term.Error] then L(treeLoc) else R(annotation)
    this match
      case Annotated(pattern, annotations) =>
        Annotated(pattern, annotations :+ elem)
      case _ => Annotated(this, Vector.single(elem))
  
  /** Collect the bindings available in this scope.
    * A transformation closes its own scope and exports only the result.
    */
  lazy val variables: Variables = this match
    case Constructor(_, arguments) => arguments.fold(Variables.empty)(_.variables)
    case Composition(false, left, right) => left.variables ++ right.variables
    case union @ Composition(true, left, right) => left.variables.intersect(right.variables, union)
    // If we only allow negation patterns to be used as the top-level pattern
    // and the arguments represent the diagnostic information of match failure,
    // then we can bind the variables in the pattern to the arguments.
    // case Negation(Constructor(_, arguments)) => arguments.variables
    // Otherwise, negation patterns should not bind any variables.
    case negation @ Negation(pattern) => pattern.variables.invalidated(Negated(negation))
    case _: (Wildcard | Literal | Range | Transform) => Variables.empty
    case Concatenation(left, right) => left.variables ++ right.variables
    case Tuple(leading, spread) => leading.variables ++ spread.fold(Variables.empty):
      case (_, middle, trailing) => middle.variables ++ trailing.variables
    case Record(fields) => fields.iterator.map(_._2).variables
    case alias @ Alias(pattern, _) => pattern.variables + alias
    case Chain(first, second) => first.variables ++ second.variables
    case Annotated(pattern, _) => pattern.variables
    case Guarded(pattern, _) => pattern.variables
  
  def show(using Scope, ShowCfg, Raise): Document = this match
    case Composition(true, left, right) => doc"${left.show} | ${right.show}"
    case Composition(false, left, right) => doc"${left.show} & ${right.show}"
    case Negation(pattern) => doc"not ${pattern.show}"
    case Wildcard() => "_"
    case Literal(literal) => literal.idStr
    case Range(lower, upper, rightInclusive) =>
      doc"${lower.idStr} ${if rightInclusive then "to" else "until"} ${upper.idStr}"
    case Concatenation(left, right) => doc"${left.show} ~ ${right.show}"
    case Tuple(leading, spread) =>
      (leading.iterator.map(_.show) ++ spread.fold(Iterator.empty):
        case (_, middle, trailing) =>
          Iterator.single(middle.show) ++ trailing.iterator.map(_.show)
      ).toList.mkDocument("[", ", ", "]")
    case Record(fields) => doc"{${fields.map((k, v) => doc"${k.name}: ${v.show}").mkString(", ")}}"
    case Chain(first, second) => doc"${first.show} >> ${second.show}"
    case al @ Alias(pattern, alias) => doc"${pattern.show} as ${al.symbol.showName}"
    case Transform(pattern, _, transform) => doc"${pattern.show} => ${transform.show}"
    case Annotated(pattern, annotations) => annotations.iterator.map:
        case L(errorLoc) => "error"
        case R(term) => term.show
      .mkString("@", " @", " ") + pattern.show
    case Guarded(pattern, guard) => pattern.show + " where " + guard.show
    case Constructor(target, arguments) =>
      target.show :: arguments.fold(doc""):
        args => doc"(${args.map(_.show).mkDocument(", ")})"
  
  def children: Vector[Located] = this match
    case Constructor(target, arguments) => target +: arguments.fold(Vector.empty)(_.toVector)
    case Composition(polarity, left, right) => Vector.double(left, right)
    case Negation(pattern) => Vector.single(pattern)
    case Wildcard() => Vector.empty
    case Literal(literal) => Vector.single(literal)
    case Range(lower, upper, rightInclusive) => Vector.double(lower, upper)
    case Concatenation(left, right) => Vector.double(left, right)
    case tuple: Tuple => tuple.elements
    case Record(fields) =>
      fields.iterator.flatMap:
        case (name, pattern) => name +: pattern.children
      .toVector
    case Chain(first, second) => Vector.double(first, second)
    case Alias(pattern, alias) => Vector.double(pattern, alias)
    case Transform(pattern, _, transform) => Vector.double(pattern, transform)
    case Annotated(pattern, annotations) => pattern +:
      annotations.iterator.collect { case R(term) => term }.toVector
    case Guarded(pattern, guard) => pattern.children :+ guard
  
  def subTerms: Vector[Term] = this match
    case Constructor(target, arguments) =>
      target +: Vector.concat(arguments.fold(Vector.empty)(_.iterator.flatMap(_.subTerms).toVector))
    case Composition(_, left, right) => left.subTerms ++ right.subTerms
    case Negation(pattern) => pattern.subTerms
    case _: (Wildcard | Literal | Range) => Vector.empty
    case Concatenation(left, right) => left.subTerms ++ right.subTerms
    case Tuple(leading, spread) => leading.iterator.flatMap(_.subTerms).toVector ++ spread.fold(Vector.empty):
      case (_, middle, trailing) => middle.subTerms ++ trailing.iterator.flatMap(_.subTerms).toVector
    case Record(fields) => fields.iterator.flatMap(_._2.subTerms).toVector
    case Chain(first, second) => first.subTerms ++ second.subTerms
    case Alias(pattern, _) => pattern.subTerms
    case Transform(pattern, _, transform) => pattern.subTerms :+ transform
    case Annotated(pattern, annotations) => pattern.subTerms ++
      annotations.iterator.collect { case R(term) => term }.toList
    case Guarded(pattern, guard) => pattern.subTerms :+ guard
  
  def describe: Str = this match
    case Constructor(_, _) => "constructor"
    case Composition(true, _, _) => "disjunction"
    case Composition(false, _, _) => "conjunction"
    case Negation(_) => "negation"
    case Wildcard() => "wildcard"
    case Literal(_) => "literal"
    case Range(_, _, _) => "range"
    case Concatenation(_, _) => "concatenation"
    case Tuple(_, _) => "tuple"
    case Record(_) => "record"
    case Chain(_, _) => "chain"
    case Alias(_, _) => "alias"
    case Transform(_, _, _) => "transform"
    case Annotated(_, _) => "annotated pattern"
    case Guarded(_, _) => "guarded pattern"
  
  private def showDbgWithPar(using DebugPrinter): Str =
    val addPar = this match
      case _: (Constructor | Wildcard | Literal | Tuple | Record | Negation | Annotated) => false
      case Alias(Wildcard(), _) => false
      case _: (Alias | Composition | Transform | Range | Concatenation | Chain | Guarded) => true
    if addPar then s"(${showDbg})" else showDbg
  
  def showDbg(using DebugPrinter): Str = this match
    case Constructor(target, arguments) =>
      target.symbol.fold(target.showDbg)(_.nme) + arguments.fold(""):
        args => s"(${args.map(_.showDbg).mkString(", ")})"
    case Composition(true, left, right) => s"${left.showDbg} ∨ ${right.showDbg}"
    case Composition(false, left, right) => s"${left.showDbg} ∧ ${right.showDbg}"
    case Negation(pattern) => s"¬${pattern.showDbgWithPar}"
    case Wildcard() => "_"
    case Literal(literal) => literal.idStr
    case Range(lower, upper, rightInclusive) =>
      s"${lower.idStr} ${if rightInclusive then "to" else "until"} ${upper.idStr}"
    case Concatenation(left, right) => s"${left.showDbg} ~ ${right.showDbg}"
    case Tuple(leading, spread) =>
      (leading.iterator.map(_.showDbg) ++ spread.fold(Iterator.empty):
        case (spreadKind, middle, trailing) =>
          Iterator.single(spreadKind.str + middle.showDbg) ++
            trailing.iterator.map(_.showDbg)).mkString("[", ", ", "]")
    case Record(fields) => s"{${fields.map((k, v) => s"${k.name}: ${v.showDbg}").mkString(", ")}}"
    case Chain(first, second) => s"${first.showDbgWithPar} >> ${second.showDbgWithPar}"
    case al @ Alias(Wildcard(), alias) => s"${alias.name}‹${al.symbol.showDbg}›"
    case al @ Alias(pattern, alias) => s"${pattern.showDbgWithPar} as ${alias.name}‹${al.symbol.showDbg}›"
    case Transform(pattern, _, transform) => s"${pattern.showDbgWithPar} => ${transform.showDbg}"
    case Annotated(pattern, annotations) => annotations.iterator.map:
        case L(errorLoc) => "error"
        case R(term) => term.showDbg
      .mkString("@", " @", " ") + pattern.showDbgWithPar
    case Guarded(pattern, guard) => pattern.showDbg + " where " + guard.showDbg
