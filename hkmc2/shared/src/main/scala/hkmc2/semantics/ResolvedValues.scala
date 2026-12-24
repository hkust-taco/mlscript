package hkmc2
package semantics

import scala.collection.mutable
import hkmc2.utils.*, shorthands.*
import Term.*
import ResolvedValues.{InputSlot, InputSymbol}

/** Source declarations and writable field copies in an elaborated block.
  * Several declarations are outside subStatements: split bindings, handler parameters,
  * auxiliary constructor parameters, and the definitions synthesized for record fields.
  * Include them so clients see declarations that do not appear as ordinary statements.
  *
  * Variables include the temporaries that hold a split's scrutinee or save the value of `x`
  * across `set x = v in body`. These slots need the representation of the value they hold,
  * including when a match or a restored assignment reads an unboxed primitive on Wasm.
  */
private[hkmc2] final class SourceDeclarations(root: Statement):
  val statements = mutable.ArrayBuffer.empty[Statement]
  val parameters = mutable.LinkedHashMap.empty[VarSymbol, Param]
  val variables = mutable.LinkedHashSet.empty[InputSymbol]
  val copiedFields = mutable.ArrayBuffer.empty[RecordFieldSymbol]
  private val visited = mutable.Set.empty[Identity[Statement]]

  private def parameter(p: Param): Unit =
    parameters(p.sym) = p
    p.subTerms.foreach(visit)

  private def variable(sym: InputSymbol): Unit =
    variables += sym
    val declaration = sym match
      case sym: (VarSymbol | TempSymbol) => sym.decl
      case sym: TermSymbol => sym.decl
    declaration match
      case S(p: Param) => parameter(p)
      case _ => ()

  private def pattern(pat: Pattern): Unit =
    // Transform bindings are local to their pattern and absent from its exported variables.
    // Lowering still assigns them, including unused bindings, so erase every allocated alias.
    pat match
      case Pattern.Constructor(target, arguments) =>
        visit(target)
        arguments.foreach(_.foreach(pattern))
      case composition @ Pattern.Composition(_, left, right) =>
        pattern(left)
        pattern(right)
        composition.joins.foreach(variable)
      case Pattern.Negation(inner) => pattern(inner)
      case _: (Pattern.Wildcard | Pattern.Literal | Pattern.Range) => ()
      case Pattern.Concatenation(left, right) => pattern(left); pattern(right)
      case Pattern.Tuple(leading, spread) =>
        leading.foreach(pattern)
        spread.foreach: (_, middle, trailing) =>
          pattern(middle)
          trailing.foreach(pattern)
      case Pattern.Record(fields) => fields.foreach((_, inner) => pattern(inner))
      case Pattern.Chain(first, second) => pattern(first); pattern(second)
      case alias @ Pattern.Alias(inner, _) =>
        variable(alias.symbol)
        pattern(inner)
      case Pattern.Transform(inner, parameters, transform) =>
        pattern(inner)
        parameters.foreach((_, param) => variable(param))
        visit(transform)
      case Pattern.Annotated(inner, annotations) =>
        pattern(inner)
        annotations.foreach(_.foreach(visit))
      case Pattern.Guarded(inner, guard) => pattern(inner); visit(guard)

  private def split(branches: SimpleSplit): Unit = branches match
    case SimpleSplit.Cons(SimpleSplit.Head.Let(sym, _), tail) =>
      variable(sym)
      split(tail)
    case SimpleSplit.Cons(SimpleSplit.Head.Match(_, pat, consequent), tail) =>
      pattern(pat)
      split(consequent)
      split(tail)
    case SimpleSplit.Else(_) | SimpleSplit.End => ()

  private def visit(statement: Statement): Unit = if visited.add(Identity(statement)) then
    statements += statement
    statement match
      case td: TermDefinition =>
        td.params.foreach(_.foreach(parameter))
        td.signatureHeader.signatureParams.foreach(_.foreach(parameter))
        td.tparams.foreach(_.foreach(parameter))
        td.tsym.termDeclaration.foreach(_.tparams.foreach(_.foreach(parameter)))
      case cls: ClassLikeDef =>
        cls.paramsOpt.foreach(_.foreach(parameter))
        cls.auxParams.foreach(_.foreach(parameter))
        cls.ext.foreach(visit)
        cls match
          case pat: PatternDef =>
            pat.parameters.foreach(parameter)
            pattern(pat.pattern)
          case _ => ()
      case Lam(ps, _) => ps.foreach(parameter)
      case Forall(params, _, _) => params.foreach: param =>
        param.lb.foreach(visit)
        param.ub.foreach(visit)
      case Handle(_, _, _, _, definitions, _) => definitions.foreach: d =>
        variable(d.resumeSym)
        visit(d.td)
      case LetDecl(sym: InputSymbol, _) => variable(sym)
      case Ref(sym: VarSymbol) => variable(sym)
      case SimpleRef(sym: VarSymbol) => variable(sym)
      case IfLike(_, _, branches) => split(branches)
      case New(_, _, refinement) => refinement.foreach: (symbol, body) =>
        symbol.defn.fold(visit(body.blk))(visit)
      case block: Blk => block.resolvedFields.foreach: field =>
        field.origin match
          case RecordFieldSymbol.Origin.Copied(_) => copiedFields += field
          case _ => field.defn.foreach(visit)
      case Rcd(_, stats) => stats.foreach(visit)
      case field: RcdField => field.tsym.defn.foreach(visit)
      case _ => ()
    statement.subStatements.foreach(visit)
    // Legacy expansion can insert executable terms while sharing their source children.
    statement match
      case term: Resolvable => visit(term.expanded)
      case _ => ()

  visit(root)

/** The source values of the declarations of a compilation unit, which erasure reads once resolution of
  * their block has completed. These observations are local to the resolution of that block: values that a
  * later block or an importing unit delivers to a declaration are not recorded, and such a unit keeps no
  * copy of the observations (see `register`). Values from other units enter through the exposed interface,
  * and interface exposure supplies them as unknown inputs before the block completes (see InterfaceExposure). */
private[hkmc2] final class ResolvedValues:
  private val values = mutable.Map.empty[InputSlot, ResolvedValues.Snapshot]
  private var block = new Object

  private[semantics] def completeBlock(): Unit = block = new Object

  /** Collect the possible values of the block's declarations and lambda results while resolution
    * finishes. These include values admitted by the public interface and declarations discovered on demand.
    * A declared result fixes its representation. The resolver checks the body and explicit returns
    * against that type in registerDefinitionSignature or checkDeclaredResult. */
  private[semantics] def observeBlock(root: Blk, resolver: NewResolver)(resolve: => Unit)(using ResolutionContext): Unit =
    val declarations = new SourceDeclarations(root)
    def variable(sym: LocalVarSymbol): Unit =
      observeSymbol(sym, resolver)(resolver.listenTerm(SimpleRef(sym)(N)))
    declarations.parameters.values.foreach: p =>
      rctx.state.signatureParameters.get(p.sym) match
        // Erasure needs the incoming argument's representation even when the body
        // resolves uses of the parameter through a different inline annotation.
        case S(domain) => observeSymbol(p.sym, resolver)(resolver.listenTypeInstances(domain))
        case N => variable(p.sym)
    declarations.variables.foreach:
      case sym: LocalVarSymbol => variable(sym)
      case sym: TermSymbol => observeSymbol(sym, resolver)(resolver.listenMemberVariable(sym))
    declarations.statements.foreach:
      case td: TermDefinition => observeDefinition(td, resolver)
      // The function that a split definition returns for the parameter lists written after those of its
      // signature has that definition's body, including its explicit returns (see Elaborator).
      case lam: Lam if lam.declaredResult.isEmpty =>
        observeViews(lam.resultSlot, resolver)(resolver.listenResult(lam.body))
      case _ => ()

    // Interface exposure can discover new fields, and observing a field can in turn expose a value.
    // Keep this observation live until exposure has processed those values.
    def observeField(field: RecordFieldSymbol, scope: ResolutionContext): Unit =
      given ResolutionContext = scope
      field.origin match
        case RecordFieldSymbol.Origin.Copied(_) =>
          // Listen across all calls. The assignment host replays each write with its own type arguments.
          observeSymbol(field, resolver)(resolver.listenMemberVariable(field))
        case _ => field.defn.foreach(observeDefinition(_, resolver))
    root.resolvedFields = rctx.state.workspace.discoveredFields.collect(observeField)(resolve)

  private def observeSymbol(symbol: InputSymbol, resolver: NewResolver)(connect: ResolutionContext.Listener => Unit)(using ResolutionContext): Unit =
    if rctx.state.isOwnedSym(symbol) then observeViews(symbol, resolver)(connect)

  private def observeViews(slot: InputSlot, resolver: NewResolver)(connect: ResolutionContext.Listener => Unit)(using ResolutionContext): Unit =
    // Expand instances while their type substitutions are in scope.
    // A tuple already determines its erased representation. Forcing every
    // lazy slice's collection interface here would read all its elements
    // even if the only operations on the tuple are positional matches.
    register(slot)(connect)((shape, record) => shape match
      case Marked(_: TupleShape, _) => record(shape)
      case _ => resolver.listenInstanceViews(shape)(record))

  private def observeDefinition(td: TermDefinition, resolver: NewResolver)(using ResolutionContext): Unit =
    if td.sign.isDefined then return
    observeSymbol(td.tsym, resolver): publish =>
      // An async function's body produces the payload of the promise its callers receive.
      td.body.foreach(body => resolver.listenResult(body)(publish))
      // In the defining block this includes writes admitted by interface exposure. Subsequent writes
      // in importing units reach consumer-local copies of the field's assignment host, which `register` ignores.
      if resolver.isAssignableField(td) then resolver.listenMemberVariable(td.tsym)(publish)

  /** Record the values of `slot`. `connect` subscribes its argument to the sources of these values. For each
    * shape that they deliver, `views` passes the values to record to its listener.
    *
    * The subscriptions belong to the inference graph, so later blocks and importing units run them too.
    * Look up the slot in the delivering consumer before expanding a value and again when its views
    * arrive. A view can arrive after the source's block has closed. Neither subscription may retain
    * these observations, and no inference edge needs to subscribe to the collected values themselves.
    */
  private[semantics] inline def register(slot: InputSlot)(connect: ResolutionContext.Listener => Unit)
      (inline views: (TermShape, ResolutionContext.Listener) => ResolutionContext ?=> Unit)(using ResolutionContext): Unit =
    if !values.contains(slot) then
      // Even an unused/unproductive definition has a completed, empty observation.
      values(slot) = new ResolvedValues.Snapshot(block)
      connect(ResolvedValues.listener(block, slot, views))

  /** Whether resolution prepared this slot in the current compilation unit. */
  def isPrepared(slot: InputSlot): Bool = values.contains(slot)

  /** The values of this declaration when resolution of its defining block completed. */
  def observations(slot: InputSlot): Iterator[TermShape] =
    val snapshot = values.getOrElse(slot, lastWords("No resolved values were recorded for this declaration"))
    assert(snapshot.block ne block, "Reading resolved values before block completion")
    snapshot.shapes.iterator

private[hkmc2] object ResolvedValues:
  /** Symbols whose variable values or definition results supply runtime representations.
    * Elaboration temporaries include the saved value restored by a backtracking assignment.
    */
  type InputSymbol = LocalVarSymbol | TermSymbol
  type InputSlot = InputSymbol | LambdaResultSlot

  private[semantics] final class Snapshot(val block: Object):
    val shapes = new Candidates[TermShape](summon[CandidateKey[TermShape]])

  private inline def listener(block: Object, slot: InputSlot, inline views: (TermShape, ResolutionContext.Listener) => ResolutionContext ?=> Unit)
      : ResolutionContext.Listener =
    def record(shape: TermShape)(using ResolutionContext): Unit =
      val inputs = rctx.state.workspace.resolvedValues
      if inputs.block eq block then inputs.values(slot).shapes.add(shape)
    val receiver: ResolutionContext.Listener = record
    shape => if rctx.state.workspace.resolvedValues.block eq block then views(shape, receiver)

