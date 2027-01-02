package hkmc2
package typing
package logicsub

import scala.collection.mutable
import semantics.*
import hkmc2.utils.*, shorthands.*
import utils.*

/** One exact equation for a transparent application. Both bounds of the
  * rigid atom are the same body. Only the argument environment is free in
  * the equation, so opening a scheme renames that environment and interns
  * the resulting application without copying the body or following a cycle. */
private[logicsub] final class AliasName(
    val template: AliasTemplate, val bindings: Ls[(VarSymbol, TypeArg)]
)(using Elaborator.State) extends InfVarSymbol(template.definition.sym, ""):
  val reference = InfVar(bindings.iterator.map(_._2.lvl).maxOption.getOrElse(0), this, true)
  private lazy val equation = template.open(this)
  def opening: Bool = template.scope.opening(this)
  def body: Type =
    require(!opening, "An alias equation needs a constructor before unfolding a recursive reference")
    val result = equation
    template.scope.validate()
    result

  def mapped(map: TypeMap, pol: Bool): Type =
    template.apply(bindings.mapValues(map.applyArg(pol)))

  def display(show: TypeArg => Str): Str =
    val args = template.definition.tparams
    if args.isEmpty then nme else
      val supplied = bindings.toMap
      nme ++ args.iterator.map(p => show(supplied.getOrElse(p.sym, Wildcard.empty))).mkString("[", ", ", "]")

private[logicsub] object AliasName:
  def unapply(t: Type): Opt[AliasName] = t match
    case InfVar(sym = name: AliasName) => S(name)
    case _ => N

  /** Follow transparent forwarding edges only to the first constructor.
    * The resolver rejects cycles without such a guard. */
  @scala.annotation.tailrec
  def head(t: Type): Type = t.toBasic match
    case AliasName(name) if !name.opening => head(name.body)
    case _ => t

/** A write check can ask for the body of the very alias whose record is
  * being built, including through another alias. Publish all the equations
  * on the active path before solving those obligations. */
private[logicsub] final class AliasScope:
  val templates = mutable.HashMap.empty[TypeAliasSymbol, AliasTemplate]
  val opening = mutable.HashSet.empty[AliasName]
  private val patterns = mutable.HashMap.empty[AliasName, Bool]
  private val obligations = mutable.ArrayDeque.empty[() => Unit]

  /** Recursive patterns would require an unbounded runtime test. Cut a
    * cycle before inspecting its fields, and remember shared finite tests. */
  def pattern(name: AliasName): Bool = !opening(name) && patterns.getOrElse(name, {
    patterns(name) = false
    val result = name.body.closedPattern
    patterns(name) = result
    result
  })

  def check(action: => Unit): Unit =
    if opening.isEmpty then action else obligations.append(() => action)

  def validate(): Unit =
    if opening.isEmpty then while obligations.nonEmpty do obligations.removeHead()()

/** Hash-cons applications in one checking environment. A key mentions only
  * binders used by the resolved body, including lexical captures. Inference
  * variables are atoms identified by their binder, never by current bounds.
  * Boolean arguments use the resolver's free distributive lattice, so e.g.
  * iterating X | Int or X | (X & Array[X]) reaches the same key. */
private[logicsub] final class AliasTemplate(
    val scope: AliasScope, val definition: TypeDef, dependencies: Set[VarSymbol],
    interpret: Map[VarSymbol, TypeArg] => Type
)(using Elaborator.State):
  private type Formula = TypeFormula[Type]
  private val names = mutable.HashMap.empty[Ls[(VarSymbol, Formula, Formula)], AliasName]
  private val parameters = definition.tparams.map(_.sym)
  private val captures = (dependencies -- parameters).toList
  private val omitted = parameters.iterator.filterNot(dependencies).map(_ -> Wildcard.empty).toMap

  /** Project before interning. Unused formals remain available to the body
    * when it checks a syntactically supplied argument to another alias. */
  def bind(args: Ls[TypeArg])(capture: VarSymbol => TypeArg): InfVar =
    require(args.length <= parameters.length)
    val supplied = parameters.lazyZip(args.padTo(parameters.length, Wildcard.empty)).map(_ -> _)
    apply(supplied.filter(p => dependencies(p._1)) ::: captures.map(s => s -> capture(s)))

  def open(name: AliasName): Type =
    require(scope.opening.add(name))
    try interpret(omitted ++ name.bindings)
    finally scope.opening.remove(name)

  private def formula(t: Type): Formula = t.toBasic match
    case Top => TypeFormula.top
    case Bot => TypeFormula.bottom
    case Union(l, r) => formula(l).union(formula(r))
    case Inter(l, r) => formula(l).intersection(formula(r))
    case AliasName(name) if name.template.forwarding && !name.opening =>
      formula(name.body)
    case atom => TypeFormula.atom(atom)

  // A constructor already guards its operands. Unfolding it to build an
  // argument key would force the very application currently being named.
  private val forwarding = definition.rhs.exists(_.withoutCaptures match
    case _: (Term.Rcd | Term.Tup | Term.FunTy) => false
    case other => other.completedTypeSymbol.forall(_.isInstanceOf[TypeAliasSymbol]))

  def apply(bindings: Ls[(VarSymbol, TypeArg)]): InfVar =
    val key = bindings.map: (symbol, arg) =>
      val in = formula(arg.negPart)
      (symbol, in, if arg.negPart eq arg.posPart then in else formula(arg.posPart))
    names.getOrElseUpdate(key, new AliasName(this, bindings)).reference
