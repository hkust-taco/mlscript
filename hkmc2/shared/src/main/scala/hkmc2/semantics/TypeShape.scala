package hkmc2
package semantics

import hkmc2.utils.*, shorthands.*

/** The interface needed from a type. Member lookup combines the fields of an intersection.
  * Comparing a provided value with a required type visits each component separately.
  * A captured argument describes what a value can provide by its output bound and what
  * an implementation must supply by its input bound.
  */
private[semantics] enum TypeView:
  case Members, Provided, Required

  def bound(argument: TypeArgument): DeclaredType = if this == Required then argument.input else argument.output

/** A proper type interpretation, separate from both type arguments and value shapes.
  * Compound types retain links to their operands so forward aliases need not be expanded eagerly.
  */
sealed abstract class TypeShape extends ValueKey

object TypeShape:
  final case class Nominal(defn: ClassLikeDef) extends TypeShape:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), System.identityHashCode(defn))
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Nominal => (defn eq that.defn)
      case _ => false
  final case class Alias(symbol: TypeAliasSymbol, rhs: Opt[TypeResolution]) extends TypeShape:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), System.identityHashCode(symbol), rhs.hashCode)
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Alias => symbol == that.symbol && rhs == that.rhs
      case _ => false
  final case class Union(left: TypeResolution, right: TypeResolution) extends TypeShape:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), System.identityHashCode(left), System.identityHashCode(right))
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Union => left == that.left && right == that.right
      case _ => false
  final case class Intersection(left: TypeResolution, right: TypeResolution) extends TypeShape:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), System.identityHashCode(left), System.identityHashCode(right))
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Intersection => left == that.left && right == that.right
      case _ => false
  // Negated interfaces remain opaque, but their dependencies must participate
  // in source validation, including the rejection of unguarded alias cycles.
  final case class Negation(base: TypeResolution) extends TypeShape:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), System.identityHashCode(base))
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Negation => base == that.base
      case _ => false
  // Substituted unions/intersections retain whole interpreted endpoints. Keeping
  // their lattice normal form prevents repeated Boolean substitutions from
  // nesting environments, without expanding bounds or changing endpoint marks.
  final case class Combined(formula: TypeFormula[DeclaredType]) extends TypeShape:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), formula.hashCode)
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Combined => formula == that.formula
      case _ => false
  final case class TupleField(tpe: TypeResolution, spread: Bool)
  final case class Tuple(fields: Ls[TupleField]) extends TypeShape:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), fields.hashCode)
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Tuple => fields == that.fields
      case _ => false
  final case class Record(source: Term.Rcd, fields: Ls[(RcdField, TypeArgumentResolution)]) extends TypeShape:
    protected val valueHash: Int =
      var hash = ValueKey.hash(ValueKey.tag(this), System.identityHashCode(source))
      var rest = fields
      while rest.nonEmpty do
        val field = rest.head
        hash = ValueKey.hash(hash, System.identityHashCode(field._1), field._2.hashCode)
        rest = rest.tail
      hash
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Record if source eq that.source =>
        var left = fields
        var right = that.fields
        while left.nonEmpty && right.nonEmpty && (left.head._1 eq right.head._1) && left.head._2 == right.head._2 do
          left = left.tail
          right = right.tail
        left.isEmpty && right.isEmpty
      case _ => false
  final case class Function(params: Term, result: TypeResolution, effect: Opt[TypeResolution]) extends TypeShape:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), System.identityHashCode(params),
      System.identityHashCode(result), effect.hashCode)
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Function => params == that.params && result == that.result && effect == that.effect
      case _ => false
  final case class Polymorphic(params: Ls[TypeQuantifier], outer: Opt[VarSymbol], body: TypeResolution) extends TypeShape:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), params.hashCode, outer.hashCode, body.hashCode)
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Polymorphic => params == that.params && outer == that.outer && body == that.body
      case _ => false
  final case class Applied(base: TypeResolution, args: Ls[TypeArgumentResolution]) extends TypeShape:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), base.hashCode, args.hashCode)
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Applied => base == that.base && args == that.args
      case _ => false
  // A transported reference retains its context before any deferred component
  // is observed. The resolver flattens these nodes and normalizes their marks.
  final case class Contextual(reference: ContextualType) extends TypeShape:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), reference.hashCode)
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Contextual => reference == that.reference
      case _ => false
  // The same third-party symbol can have different inference in two exporters.
  // Retain both originating hosts so a consumer sees the exporter's inferred values
  // and explicit bindings, including bindings added privately by an intermediate exporter.
  // `host` holds the values that reads observe: inferred candidates and the output types
  // of explicit bindings. `arguments` keeps both bounds of each binding for constraints.
  final case class Parameter(symbol: VarSymbol, host: Publisher.Data[ShapeEvent],
      arguments: Publisher.Data[TypeArgumentBinding]) extends TypeShape:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), System.identityHashCode(symbol),
      System.identityHashCode(host), System.identityHashCode(arguments))
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Parameter => symbol == that.symbol && host == that.host && arguments == that.arguments
      case _ => false
  // A qualified type member can refer to a receiver parameter whose exact type
  // is unknown. Its two bounds describe that one type independently of where the
  // member appears, including inside another function's parameter type.
  final case class CapturedArgument(argument: TypeArgument) extends TypeShape:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), argument.hashCode)
    protected def sameValue(other: ValueKey): Bool = other match
      case that: CapturedArgument => argument == that.argument
      case _ => false
  // A live source has a known identity even before it produces its first value.
  // The resolver can transport types containing it without waiting for that value.
  sealed trait ValueSource extends TypeShape:
    def host: Publisher.Data[TermShape]
  // Constraints may add values to these sources. An omitted argument can
  // also carry inferred contents, whereas a callable's domain only takes inputs.
  sealed trait Input extends ValueSource
  // An omitted argument owns one source inference node. It is not a quantified
  // binder and is never instantiated at a call site; marks distinguish its flows.
  final case class Hole(host: Publisher.Data[TermShape]) extends Input:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), System.identityHashCode(host))
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Hole => host == that.host
      case _ => false
  // A client of an escaping callable can supply its own arguments even if no
  // local call constrains the domain.
  final case class Domain(host: Publisher.Data[TermShape]) extends Input:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), System.identityHashCode(host))
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Domain => host == that.host
      case _ => false
  // Only the producer supplies results. A constraint on the consumer cannot
  // contribute a value, even when the result occurs in an invariant argument.
  final case class Results(host: Publisher.Data[TermShape]) extends ValueSource:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), System.identityHashCode(host))
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Results => host == that.host
      case _ => false
  // Synthesized generic arguments retain inferred value shapes, for example
  // the element union of the Array supertype of a tuple. Singleton annotations
  // also retain their literal shape; no implementation is inspected.
  final case class Inferred(value: TermShape) extends TypeShape:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), value.comparison.hashCode)
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Inferred => value.comparison == that.value.comparison
      case _ => false
  // An open type expression reached through a reference. Unlike Contextual,
  // its free binders still receive the observing declaration's substitution.
  // Qualified references retain the receiver's bindings and lexical path too.
  final case class Reference(base: TypeResolution, marks: Ls[Marks], bindings: Map[VarSymbol, TypeArgument], instances: TypeSubstitution) extends TypeShape:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), base.hashCode, marks.hashCode, bindings.hashCode, instances.hashCode)
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Reference => base == that.base && marks == that.marks && bindings == that.bindings && instances == that.instances
      case _ => false
  object Unit extends TypeShape:
    override def toString: Str = "Unit"
    protected val valueHash: Int = ValueKey.tag(this)
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Unit.type => true
      case _ => false
  object Dynamic extends TypeShape:
    override def toString: Str = "Dynamic"
    protected val valueHash: Int = ValueKey.tag(this)
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Dynamic.type => true
      case _ => false
  object Abstract extends TypeShape:
    override def toString: Str = "Abstract"
    protected val valueHash: Int = ValueKey.tag(this)
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Abstract.type => true
      case _ => false
  object Top extends TypeShape:
    override def toString: Str = "Top"
    protected val valueHash: Int = ValueKey.tag(this)
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Top.type => true
      case _ => false
  object Bottom extends TypeShape:
    override def toString: Str = "Bottom"
    protected val valueHash: Int = ValueKey.tag(this)
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Bottom.type => true
      case _ => false

/** Candidates are published during elaboration. Erasure reads the resulting graph; it
  * never performs lookup or resolves an alias by inspecting an elaborated definition.
  */
final class TypeResolution private (val source: Term, diagnostic: TypeResolution.Diagnostic) extends Host[TypeShape]:
  override def toString: Str = s"TypeResolution($source)"
  import TypeResolution.Validation
  private var validation = Validation.Inferred
  // The scope of the templates that a synthesized inferred-element or
  // omitted-argument host receives: the binders that reading its values through
  // a substitution can require, or N when that scope is not known. Recorded by
  // the resolver when it creates the host, in the host's owning graph.
  // The outer option distinguishes a template of unknown scope from a
  // node that never receives templates.
  private var templates: Opt[Opt[Set[VarSymbol]]] = N
  private[semantics] def templateBinders: Opt[Opt[Set[VarSymbol]]] = templates
  private[semantics] def recordTemplateBinders(binders: Opt[Set[VarSymbol]])(using ResolutionContext): Unit =
    val open = rctx.canResolve(this)
    assert(open && templates.isEmpty, "Only the creator of a type template may specify its scope")
    templates = S(binders)

  def hasErrors: Bool = validation == Validation.Reported

  /** The type checker needs the free binders of regular alias bodies even
    * after the declaring unit has released its resolution workspace. Only
    * alias roots retain this projection. A later validation error replaces
    * it with Reported, so consumers cannot unfold a rejected alias. */
  private[hkmc2] def aliasDependencies: Opt[Set[VarSymbol]] = validation match
    case Validation.RegularAlias(binders) => S(binders)
    case _ => N

  private[semantics] def recordAliasDependencies(binders: Set[VarSymbol])(using ResolutionContext): Unit =
    if rctx.canResolve(this) && !hasErrors then validation = Validation.RegularAlias(binders)

  // Interpreting a value as a possible type (e.g. a parent selection)
  // does not oblige it to denote a type. Only written types require validation.
  private[semantics] def requireType()(using ResolutionContext): Unit =
    if validation == Validation.Inferred && rctx.canResolve(this) then validation = Validation.Written
  def showDbg(using DebugPrinter): Str = s"type of ${source.showDbg}"
  def publish(shape: TypeShape)(using ResolutionContext): Unit =
    inferenceHost.publish(shape)
  def listen(listener: ShapeListener[TypeShape])(using ResolutionContext): Unit =
    subscribeToShapes(listener)
  def fail(messages: Ls[(Message, Opt[Loc])])(using ResolutionContext): Unit = if !hasErrors then
    if rctx.canResolve(this) then validation = Validation.Reported
    diagnostic match
      case TypeResolution.Diagnostic.Source => rctx.reportResolutionError(source, messages)
      case TypeResolution.Diagnostic.Derived(parent) => parent.fail(messages)
      case TypeResolution.Diagnostic.Synthesized => lastWords("A synthesized type cannot fail validation")

  // Captures and selected declarations can put a name's candidates behind
  // a chain of references. These edges only unwrap syntax or point to the
  // selected declaration. Stop at an alias, whose body can be recursive.
  @scala.annotation.tailrec
  private def target: TypeResolution =
    if shapes.size != 1 then this else shapes.head match
      case TypeShape.Reference(base = base) => base.target
      case _ => this

  /** Check one written type after the block has supplied all candidates.
    * The syntax walk checks operands, bounds and alias bodies at their own
    * locations. Following those edges here would revisit shared definitions
    * once per use and could cross into other compilation units.
    */
  private[semantics] def validate()(using ResolutionContext): Unit =
    if originalData.completed || validation == Validation.Inferred || hasErrors then return
    import TypeShape.*
    import Message.MessageContext
    val resolved = target
    val ambiguousReceiver = source.withoutCaptures match
      case ref: Term.UnresolvedRef => ref.resolvedMembers.distinct.sizeCompare(1) > 0
      case sel: Term.NewSel => sel.hasAmbiguousClassImpl
      case _ => false
    // A name already reported as missing (see NewResolver.settleUnboundReferences) needs no other error.
    val missingName = source.withoutCaptures match
      case ref: Term.UnresolvedRef => ref.isErroneous
      case _ => false
    if resolved.shapes.isEmpty then
      if !missingName then fail(msg"This type has no resolved target" -> source.toLoc :: Nil)
    else if ambiguousReceiver || resolved.shapes.sizeCompare(1) > 0 then
      def declarations(resolution: TypeResolution): Ls[(Message, Opt[Loc])] =
        resolution.shapes.toList.flatMap:
          case Nominal(defn) => msg"candidate: ${defn.sym.describeKind}" -> defn.headerLoc :: Nil
          case Alias(symbol, _) => msg"candidate: ${symbol.describeKind}" -> symbol.defn.flatMap(_.headerLoc).orElse(symbol.toLoc) :: Nil
          case Reference(base = base) => declarations(base.target)
          case _ => Nil
      val candidates = source.withoutCaptures match
        case ref: Term.UnresolvedRef => ref.resolvedMembers.distinct.map: (prefix, member) =>
          msg"candidate: ${member.describe}" -> member.headerLoc
        case _ => declarations(resolved).distinct
      fail(msg"This type is ambiguous, as it has multiple resolved targets" -> source.toLoc :: candidates)
    shapes.foreach:
      case Applied(base, args) if !base.hasErrors =>
        // Only the declaration's own parameters count. An alias can omit,
        // rearrange or duplicate arguments in its body.
        def check(defn: TypeLikeDef): Unit =
          val count = defn.tparams.length
          if args.length > count then
            fail(msg"Type '${defn.sym.nme}' accepts at most $count type ${"argument".pluralized(count)}, but got ${args.length}." ->
              source.toLoc :: (msg"The type parameters are declared here." -> defn.headerLoc) :: Nil)
        base.target.shapes.toList match
          case Nominal(defn) :: Nil => check(defn)
          case Alias(symbol, _) :: Nil => symbol.defn.foreach(check)
          case _ => ()
      case _ => ()

/** Own the identities of the resolver's type graph. A source expression can
  * have several roles (for example, the input and output of a matcher).
  * Each factory selects a table and a key for that role. Nodes that can
  * receive late bounds must be available before following recursive edges.
  */
object TypeResolution:
  private enum Validation:
    case Inferred, Written, Reported
    case RegularAlias(binders: Set[VarSymbol])

  private enum Diagnostic:
    case Source, Synthesized
    case Derived(parent: TypeResolution)

  private def at(source: Term): TypeResolution =
    new TypeResolution(source, Diagnostic.Source)

  private def derived(source: TypeResolution): TypeResolution =
    new TypeResolution(source.source, Diagnostic.Derived(source))

  /** Validating a type node that resolution synthesizes complete cannot report an error. */
  private def complete(source: Term): TypeResolution =
    new TypeResolution(source, Diagnostic.Synthesized)

  private def declared(node: TypeResolution)(using ResolutionContext): DeclaredType =
    DeclaredType(node, Map.empty, TypeSubstitution.empty, true)(N)

  private def fixed(node: TypeResolution, shape: TypeShape)(using ResolutionContext): DeclaredType =
    node.publish(shape)
    declared(node)

  // A listener can immediately replay a value which needs the same node.
  // Store the entire result before connecting any such recursive edges.
  private def connected[K, V](cache: NewResolverState.Cache[K, V], key: K)(make: => (V, () => Unit))
      (using ResolutionContext): V =
    cache.get(key) match
      case S(value) => value
      case N =>
        val (value, connect) = make
        cache(key) = value
        connect()
        value

  /** Interpret a written occurrence once. Install its node before following a
    * recursive alias. Imported legacy annotations have no stored interpretation.
    * Their inferred graph and listeners belong to this consumer.
    */
  private[semantics] def written(term: Term)(initialize: TypeResolution => Unit)(using ResolutionContext): TypeResolution =
    term.typeInterpretation.orElse(rctx.state.foreignInterpretations.get(term)) match
      case S(result) => result
      case N =>
        val result = at(term)
        if rctx.canResolve(term) then term.typeInterpretation = S(result)
        else rctx.state.foreignInterpretations(term) = result
        initialize(result)
        result

  /** Keep one declaration endpoint for each target of a qualified reference.
    * Captures and substitutions belong to the edges leading to it.
    */
  private[semantics] def selected(owner: TypeResolution, symbol: TypeSymbol)(initialize: TypeResolution => Unit)
      (using ResolutionContext): TypeResolution =
    connected(rctx.state.selectedTypes, (owner.source, symbol)):
      val base = derived(owner)
      (base, () => initialize(base))

  private[semantics] def parameter(param: TypeShape.Parameter)(using ResolutionContext): DeclaredType =
    // Written uses and declaration notes carry their own locations. The
    // canonical parameter has no source occurrence.
    rctx.state.parameterTypes.getOrElseUpdate(param, fixed(at(Term.SimpleRef(param.symbol)(N)), param))

  private[semantics] def extreme(top: Bool)(using ResolutionContext): DeclaredType =
    rctx.state.extremeTypes.getOrElseUpdate(top, {
      val node = complete(Term.Missing)
      fixed(node, if top then TypeShape.Top else TypeShape.Bottom)
    })

  /** Quantify a parameterless declaration's annotation once for its ordered binders. */
  private[semantics] def quantified(body: TypeResolution, parameters: Ls[VarSymbol])(using ResolutionContext): TypeResolution =
    rctx.state.quantifiedTypes.getOrElseUpdate((body, parameters), {
      val result = derived(body)
      result.publish(TypeShape.Polymorphic(parameters.map: parameter =>
        TypeQuantifier(rctx.typeParameter(parameter), N, N)
      , N, body))
      result
    })

  /** Each missing formal position belongs to its source type use. Keeping one
    * live host preserves late bounds without allocating a quantified parameter.
    */
  private[semantics] def omitted(source: TypeResolution, parameter: VarSymbol)(using ResolutionContext): DeclaredType =
    rctx.state.omittedTypes.getOrElseUpdate((source, parameter), {
      val resolution = derived(source)
      val bounds = new TermShapeHost
      // The hole's bounds are templates written where the type use is. An
      // unrecorded type use (a synthesized or legacy annotation) gives them no
      // fixed scope.
      resolution.recordTemplateBinders(rctx.lexicalBindersOf(source.source))
      fixed(resolution, TypeShape.Hole(bounds.inferenceHost))
    })

  // Narrowing a nominal receiver by projection does not infer the narrower
  // class's arguments. This abstract interface is distinct from an inference hole.
  // A recursive call can feed a projected field back into the same selection.
  // A fresh type host per receiver would give every pass a distinct candidate.
  private[semantics] def projection(sel: Term.NewSel)(using ResolutionContext): DeclaredType =
    rctx.state.abstractTypes.getOrElseUpdate(sel, fixed(at(sel), TypeShape.Abstract))

  /** Closed nodes share one graph identity. Preserve the current use's argument
    * witnesses and operand order when reading that identity through a different view.
    */
  private[semantics] def synthesized(shape: TypeShape.Combined | TypeShape.Contextual | TypeShape.CapturedArgument)
      (using ResolutionContext, Raise): DeclaredType =
    // A combination or captured argument has no distinguished source. Using
    // its first occurrence as a reporter would misattribute later diagnostics.
    // A scope transfer, in contrast, belongs to its operand's source.
    val cached = shape match
      case TypeShape.Combined(formula) =>
        rctx.state.combinedTypes.getOrElseUpdate(formula, DeclaredType.closed(complete(Term.Missing), shape))
      case TypeShape.CapturedArgument(argument) =>
        rctx.state.capturedArguments.getOrElseUpdate(argument, DeclaredType.closed(complete(Term.Missing), shape))
      case TypeShape.Contextual(reference) =>
        rctx.state.contextualTypes.getOrElseUpdate(reference, DeclaredType.closed(derived(reference.tpe.resolution), shape))
    cached.withInterpretation(shape)

  /** Set up an inferred type exactly once. Connecting its value flow can
    * immediately replay a candidate which asks for the same type again.
    */
  private def inferred[K](cache: NewResolverState.Cache[K, DeclaredType], key: K, source: Term,
      scope: => Opt[Set[VarSymbol]])(connect: DeclaredType => Unit)(using ResolutionContext): DeclaredType =
    connected(cache, key):
      val node = at(source)
      node.recordTemplateBinders(scope)
      val result = declared(node)
      (result, () => connect(result))

  private[semantics] def result(source: Term, instances: TypeSubstitution, scope: => Opt[Set[VarSymbol]])
      (connect: DeclaredType => Unit)(using ResolutionContext): DeclaredType =
    inferred(rctx.state.resultTypes, (source, instances), source, scope)(connect)

  private[semantics] def awaited(value: TermShape, source: Term, scope: => Opt[Set[VarSymbol]])
      (connect: DeclaredType => Unit)(using ResolutionContext): DeclaredType =
    inferred(rctx.state.awaitedValues, (ShapeIdentity.key(value), rctx.instances), source, scope)(connect)

  private[semantics] def importedParameter(symbol: VarSymbol, sign: Term)(connect: DeclaredType => Unit)
      (using ResolutionContext): Unit =
    inferred(rctx.state.signatureParameters, symbol, sign, N): result =>
      // Bottom keeps the accumulating union distinct from an immutable reference
      // that normalization could substitute away before later components arrive.
      result.resolution.publish(TypeShape.Bottom)
      connect(result)

  /** Each constructor owns a complete application template, including the
    * constructor head and a separate reference for every formal position.
    */
  private[semantics] def application(symbol: ClassSymbol | TypeAliasSymbol)
      (interpret: Term => TypeResolution)(using ResolutionContext, Elaborator.State, Raise): TypeResolution =
    connected(rctx.state.appliedTypeTemplates, symbol):
      val parameters = symbol.defn.get.tparams
      val member = symbol.defn.get.bsym
      // The constructor has no written identifier. Its arguments retain their own source origins.
      val head = Term.MemberRef(member)(N, FlowSymbol.memSym(member))
      head.resolvedTargets = symbol :: Nil
      // This head is fully applied and has no lexical binders. Reusing an argument's
      // source would misclassify it as a bare generic use in that argument's scope.
      rctx.recordLexicalBinders(head, Set.empty)
      rctx.recordAppliedTypeArguments(head, parameters.length)
      val constructor = complete(head)
      val args = parameters.map: parameter =>
        val resolution = complete(Term.SimpleRef(parameter.sym)(N))
        resolution.publish(rctx.typeParameter(parameter.sym))
        TypeArgumentResolution.Type(resolution)
      // The application has no written source either. Its root denotes the fully applied head.
      val template = complete(head)
      def connect(): Unit =
        template.publish(TypeShape.Applied(constructor, args))
        symbol match
          case cls: ClassSymbol => constructor.publish(TypeShape.Nominal(cls.defn.get))
          case alias: TypeAliasSymbol =>
            constructor.publish(TypeShape.Alias(alias, alias.defn.get.rhs.map(interpret)))
      (template, connect)

  /** A tuple's element union belongs to its canonical layout. Install the
    * parent before following fields that may refer to that same layout.
    */
  private[semantics] def tupleParent(tuple: TupleShape)(make: TypeResolution => NominalInstanceView)
      (connect: TypeResolution => Unit)(using ResolutionContext): NominalInstanceView =
    val facts = rctx.tupleFactsOf(tuple)
    facts.arrayOf(tuple) match
      case S(parent) => parent
      case N =>
        val elements = at(tuple.source)
        val parent = make(elements)
        facts.array = S(parent)
        connect(elements)
        parent

  private[semantics] def mutableArray(source: Term.Mut)(make: TypeResolution => (TermShape, () => Unit))
      (using ResolutionContext): TermShape =
    connected(rctx.state.mutableArrays, source)(make(at(source)))

  /** A deferred element type for one position of a joined tuple spread.
    * The spread listener owns this slot and supplies all of its alternatives.
    */
  private[semantics] def spreadSlot(source: Term, scope: Opt[Set[VarSymbol]])(using ResolutionContext): DeclaredType =
    val node = at(source)
    node.recordTemplateBinders(scope)
    declared(node)

  private[semantics] inline def iteration(source: Term)(inline make: TypeResolution => IterationFlow)
      (using ResolutionContext): IterationFlow =
    rctx.spreadFlow(source)(make(at(source)))

  /** The two ends of a pattern parameter are independent even though their
    * source is also the reference to the matcher object.
    */
  private[semantics] def matcher(ref: Term)(make: (TypeResolution, TypeResolution) => (InstanceShape, () => Unit))
      (using ResolutionContext, Raise): InstanceShape =
    connected(rctx.state.patternParameterValues, ref)(make(complete(ref), complete(ref)))

  private[semantics] def tested(pattern: Pattern, cls: ClassLikeDef, source: => Term)
      (using ResolutionContext): DeclaredType =
    rctx.state.patternTypes.getOrElseUpdate((pattern, cls.sym), fixed(at(source), TypeShape.Nominal(cls)))

  /** A successful test on an unknown value retains that value's diagnostic
    * witness. Recursive deliveries of the same input share both the argument
    * and the application that refers to it.
    */
  private[semantics] def refinement(ctor: Pattern.Constructor, cls: ClassLikeDef, context: Ls[Marks],
      input: TermShape, unknown: UnknownValueShape)(transport: => TermShape | NoShape)
      (using ResolutionContext): DeclaredType =
    rctx.state.patternRefinements.getOrElseUpdate((ctor, cls.sym, context, ShapeIdentity.key(input)), {
      val base = tested(ctor, cls, ctor.target).resolution
      val arg = at(unknown.source)
      // An unknown value has no dependencies.
      arg.recordTemplateBinders(S(Set.empty))
      transport match
        case value: TermShape => arg.publish(TypeShape.Inferred(value))
        case NoShape => ()
      fixed(at(ctor.target), TypeShape.Applied(base, cls.tparams.map(_ => TypeArgumentResolution.Type(arg))))
    })

  /** Literals share the interface of their class. An operator result locates
    * its provenance at its own application, even when it has the same class.
    */
  private[semantics] def primitive(cls: ClassSymbol, source: Term)(using ResolutionContext): DeclaredType =
    rctx.state.primitiveTypes.getOrElseUpdate(cls, fixed(at(source), TypeShape.Nominal(cls.defn.get)))

  private[semantics] def operatorResult(cls: ClassSymbol, site: Term.App)(using ResolutionContext): DeclaredType =
    rctx.operatorResult(site, cls)(fixed(at(site), TypeShape.Nominal(cls.defn.get)))

/** A type with its lexical type-parameter bindings. These bindings describe declared
  * interfaces, not constructor arguments or value-flow capture paths.
  * `positive` interprets substitutions in the source expression; it is not the
  * direction of a constraint subsequently applied to the interpreted type.
  */
final class DeclaredType private (private[semantics] val reference: DeclaredType.Reference,
    val bindings: Map[VarSymbol, TypeArgument])(val origin: Opt[TypeInterfaceReason],
    private[semantics] val namespaces: Opt[TypeNamespaces], private[semantics] val interpretation: Opt[TypeShape]) extends ValueKey:
  def resolution: TypeResolution = reference.resolution
  def instances: TypeSubstitution = reference.instances
  def positive: Bool = reference.positive
  override def toString: Str = s"DeclaredType($resolution, $bindings, $instances, $positive)"
  protected val valueHash: Int = reference.hashCode
  protected def sameValue(other: ValueKey): Bool = other match
    case that: DeclaredType =>
      if reference.scope eq that.reference.scope then reference eq that.reference
      else DeclaredType.equivalent(reference, that.reference)
    case _ => false

  private[semantics] def shapes(using ResolutionContext): Ls[TypeShape] =
    interpretation.fold(resolution.currentShapes.toList)(_ :: Nil)
  private[semantics] def listen(listener: ShapeListener[TypeShape])(using ResolutionContext): Unit =
    interpretation.fold(resolution.listen(listener))(listener(_))
  /** Evidence is shared only when its immediate payloads are identical. Looking
    * through bound arguments here would expand shared DAG paths on cache hits.
    * A conservative miss retains the caller's witnesses without merging them.
    */
  private[semantics] def sameUse(that: DeclaredType): Bool =
    (this is that) || this == that && (bindings is that.bindings) &&
      (origin is that.origin) && (namespaces is that.namespaces) && (interpretation is that.interpretation)
  /** Synthesized nodes share an interned source, while each use keeps its own
    * diagnostic witnesses and Boolean operand order. Those differences cannot
    * change the child types that identify the source.
    */
  private[semantics] def withInterpretation(shape: TypeShape): DeclaredType =
    val canonical = interpretation.getOrElse(lastWords("A synthesized type must have one fixed interpretation"))
    assert(canonical == shape, "An interpretation must preserve the interned type")
    val shared = (canonical, shape) match
      case (TypeShape.Contextual(previous), TypeShape.Contextual(current)) =>
        if previous.tpe.sameUse(current.tpe) then canonical else
          // Scope paths carry no diagnostic evidence. Even distinct witnesses
          // share the cached path, rather than retaining a freshly rebuilt one.
          TypeShape.Contextual(ContextualType(current.tpe, previous.marks))
      case (TypeShape.Combined(previous), TypeShape.Combined(current)) =>
        val left = previous.orderedAtoms
        val right = current.orderedAtoms
        if left.size == right.size && left.lazyZip(right).forall(_.sameUse(_)) then canonical else shape
      case (TypeShape.CapturedArgument(previous), TypeShape.CapturedArgument(current)) =>
        if previous.input.sameUse(current.input) && previous.output.sameUse(current.output) then canonical else shape
      case _ => lastWords("Only synthesized type nodes have a per-use interpretation")
    if shared is canonical then this else new DeclaredType(reference, bindings)(origin, namespaces, S(shared))
  private[semantics] def withNamespaces(plan: TypeNamespaces)(using ResolutionContext): DeclaredType =
    rebuilt(bindings, instances, positive, S(plan))
  private[semantics] def withoutNamespaces(using ResolutionContext): DeclaredType =
    if namespaces.isEmpty then this else rebuilt(bindings, instances, positive, N)
  /** Witnesses belong to this observation and do not multiply inference candidates. */
  def withOrigin(witness: Opt[TypeInterfaceReason]): DeclaredType =
    if witness.isEmpty then this else new DeclaredType(reference, bindings)(witness, namespaces, interpretation)

  private def rebuilt(bindings: Map[VarSymbol, TypeArgument], instances: TypeSubstitution, positive: Bool,
      plans: Opt[TypeNamespaces])(using ResolutionContext): DeclaredType =
    val references = rctx.state.workspace.typeReferences
    val aliases = plans.fold(Nil)(_.aliases)
    val updated = if bindings is this.bindings then references.updated(reference, instances, positive, aliases)
      else references(resolution, bindings, instances, positive, aliases)
    new DeclaredType(updated, bindings)(origin, plans, interpretation)

  /** Instantiation changes references to source binders, never expands their bounds.
    * A reference already interpreted in another call retains that interpretation.
    * The finite map contains original binders and canonical site instances only.
    */
  def instantiate(substitution: TypeSubstitution)(using ResolutionContext): DeclaredType =
    withInstances(substitution.withOverrides(instances))

  def withInstances(substitution: TypeSubstitution)(using ResolutionContext): DeclaredType =
    if substitution == instances then this
    else rebuilt(bindings, substitution, positive, namespaces)
  def withPolarity(polarity: Bool)(using ResolutionContext): DeclaredType =
    if polarity == positive then this else rebuilt(bindings, instances, polarity, namespaces)
  def withoutBinders(symbols: Iterable[VarSymbol])(using ResolutionContext): DeclaredType =
    rebuilt(bindings -- symbols, instances.without(symbols), positive, namespaces)
  def withoutOrigin: DeclaredType =
    if origin.isEmpty then this else new DeclaredType(reference, bindings)(N, namespaces, interpretation)

object DeclaredType:
  /** A closed synthesized node retains its shape directly. Cache hits can reuse
    * it without subscribing to, or looking up, its already fixed source host.
    * Only TypeResolution's memoized factories supply the node.
    */
  private[semantics] def closed(resolution: TypeResolution, shape: TypeShape)(using ResolutionContext): DeclaredType =
    resolution.publish(shape)
    new DeclaredType(rctx.state.workspace.typeReferences(resolution, Map.empty, TypeSubstitution.empty, true, Nil), Map.empty)(N, N, S(shape))

  /** Canonical bindings retain only interned references. Per-use diagnostic
    * witnesses stay on DeclaredType and cannot keep extra data in the interner.
    */
  private[semantics] final class Bindings private[DeclaredType] (val values: Map[VarSymbol, ArgumentReference]) extends ValueKey:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), ValueKey.mapHash(values)(System.identityHashCode, _.hashCode))
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Bindings => values == that.values
      case _ => false

  /** Both endpoints use this pool's canonical proper-type references. */
  private[semantics] final class ArgumentReference(val input: Reference, val output: Reference) extends ValueKey:
    protected val valueHash: Int = ValueKey.hash(input.hashCode, output.hashCode)
    protected def sameValue(other: ValueKey): Bool = other match
      case that: ArgumentReference => (input eq that.input) && (output eq that.output)
      case _ => false

  private val emptyBindings = new Bindings(Map.empty)

  private[semantics] final class Reference private[DeclaredType] (val resolution: TypeResolution, val bindings: Bindings,
      val instances: TypeSubstitution, val positive: Bool, val namespaces: Ls[TypeAliasSymbol], val scope: Object) extends ValueKey:
    protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), System.identityHashCode(resolution),
      bindings.hashCode, instances.hashCode, positive.hashCode, namespaces.hashCode)
    protected def sameValue(other: ValueKey): Bool = other match
      case that: Reference => equivalent(this, that)
      case _ => false

  /** One interning scope per consumer. Imported references are normalized into
    * it once, without writing to their defining units. A shared DAG is traversed
    * once on import and is then compared through canonical child references.
    */
  private[semantics] final class References(substitutions: scala.collection.mutable.Map[TypeSubstitution, TypeSubstitution]):
    // Canonical child identity is meaningful within one scope. A retained
    // reference must identify that scope without keeping its interning tables alive.
    private val scope = new Object
    private val bindings = scala.collection.mutable.HashMap.empty[Bindings, Bindings]
    private val references = scala.collection.mutable.HashMap.empty[Reference, Reference]
    private val imported = new java.util.IdentityHashMap[Reference, Reference]
    private[hkmc2] def size: Int = references.size
    private[hkmc2] def importedCount: Int = imported.size
    def local(reference: Reference): Reference =
      if reference.scope eq scope then reference
      else
        val known = imported.get(reference)
        if known != null then known
        else
          val children = reference.bindings.values.iterator.map((symbol, child) => symbol -> new ArgumentReference(local(child.input), local(child.output))).toMap
          val result = intern(reference.resolution, internBindings(children),
            reference.instances, reference.positive, reference.namespaces)
          imported.put(reference, result)
          result
    def apply(resolution: TypeResolution, values: Map[VarSymbol, TypeArgument], instances: TypeSubstitution,
        positive: Bool, namespaces: Ls[TypeAliasSymbol]): Reference =
      val children = if values.isEmpty then Map.empty else values.iterator.map((symbol, tpe) => symbol -> new ArgumentReference(local(tpe.input.reference), local(tpe.output.reference))).toMap
      intern(resolution, internBindings(children), instances, positive, namespaces)
    /** Polarity, instances, and local namespaces do not change bound children.
      * Reuse their canonical map, importing it once if the source is foreign.
      */
    def updated(reference: Reference, instances: TypeSubstitution, positive: Bool, namespaces: Ls[TypeAliasSymbol]): Reference =
      intern(reference.resolution, local(reference).bindings, instances, positive, namespaces)
    private def internBindings(values: Map[VarSymbol, ArgumentReference]): Bindings =
      if values.isEmpty then emptyBindings else
        val binding = new Bindings(values)
        bindings.getOrElseUpdate(binding, binding)
    private def intern(resolution: TypeResolution, bindings: Bindings, instances: TypeSubstitution,
        positive: Bool, namespaces: Ls[TypeAliasSymbol]): Reference =
      val environment = if instances.isEmpty then TypeSubstitution.empty else substitutions.getOrElseUpdate(instances, instances)
      val reference = new Reference(resolution, bindings, environment, positive, namespaces, scope)
      references.getOrElseUpdate(reference, reference)

  def apply(resolution: TypeResolution, bindings: Map[VarSymbol, TypeArgument],
      instances: TypeSubstitution, positive: Bool)(origin: Opt[TypeInterfaceReason])(using ResolutionContext): DeclaredType =
    new DeclaredType(rctx.state.workspace.typeReferences(resolution, bindings, instances, positive, Nil), bindings)(origin, N, N)

  /** Most comparisons stop at reference identity or canonical binding identity.
    * Separate units may retain equivalent DAGs: use a worklist for that boundary,
    * so two edges to a shared child never expand into two recursive traversals.
    * These comparisons only read imported data, including still-live graph nodes.
    */
  private def equivalent(left: Reference, right: Reference): Bool =
    if left eq right then true
    else if left.hashCode != right.hashCode then false
    else if left.scope eq right.scope then
      (left.resolution eq right.resolution) && (left.bindings eq right.bindings) &&
        (left.instances eq right.instances) && left.positive == right.positive && left.namespaces == right.namespaces
    else
      def sameHead(a: Reference, b: Reference): Bool =
        (a.resolution eq b.resolution) && a.positive == b.positive && a.instances == b.instances && a.namespaces == b.namespaces
      if !sameHead(left, right) then false
      else if left.bindings eq right.bindings then true
      else
        val seen = new java.util.IdentityHashMap[Reference, java.util.IdentityHashMap[Reference, java.lang.Boolean]]
        val pending = scala.collection.mutable.ArrayDeque.empty[Reference]
        pending.append(left)
        pending.append(right)
        var equal = true
        while equal && pending.nonEmpty do
          val a = pending.removeHead()
          val b = pending.removeHead()
          if a ne b then
            var partners = seen.get(a)
            if partners == null then
              partners = new java.util.IdentityHashMap
              seen.put(a, partners)
            if partners.put(b, java.lang.Boolean.TRUE) == null then
              if !sameHead(a, b) || a.bindings.values.size != b.bindings.values.size then equal = false
              else if a.bindings ne b.bindings then
                a.bindings.values.foreach: (symbol, child) =>
                  b.bindings.values.get(symbol) match
                    case S(other) =>
                      pending.append(child.input); pending.append(other.input)
                      pending.append(child.output); pending.append(other.output)
                    case N => equal = false
        equal

/** A type reference observed from a common comparison scope. The marks belong
  * to this endpoint: reversing a constraint swaps endpoints, not an expanded
  * candidate's already-normalized path.
  */
final class ContextualType(val tpe: DeclaredType, val marks: Ls[Marks]) extends ValueKey:
  override def toString: Str = s"ContextualType($tpe, $marks)"
  protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), tpe.hashCode, marks.hashCode)
  protected def sameValue(other: ValueKey): Bool = other match
    case that: ContextualType => tpe == that.tpe && marks == that.marks
    case _ => false

/** A type argument or mutable record field can specify a proper type or separate input and
  * output bounds. Each written type retains its own resolution, including forward references.
  */
enum TypeArgumentResolution:
  case Type(resolution: TypeResolution)
  case Wildcard(tree: Term, input: Opt[TypeResolution], output: Opt[TypeResolution])

  def source: Term = this match
    case Type(resolution) => resolution.source
    case Wildcard(tree, _, _) => tree

  def foreachType(f: TypeResolution => Unit): Unit = this match
    case Type(resolution) => f(resolution)
    case Wildcard(_, input, output) => input.foreach(f); output.foreach(f)

/** An unqualified argument or mutable field is interpreted separately in the two polarities;
  * these parts coincide only when substitution gives the same type in both.
  * Missing wildcard parts are Nothing on input and Any on output, never holes.
  */
final class TypeArgument(val input: DeclaredType, val output: DeclaredType) extends ValueKey:
  /** Projection fixes the type before any constraint observes it. Deferred endpoints
    * remain proper type references; their later resolution cannot change this choice.
    */
  def at(positive: Bool): DeclaredType = if positive then output else input
  def foreachBound(visit: DeclaredType => Unit): Unit =
    visit(input)
    if output isnt input then visit(output)
  def map(f: DeclaredType => DeclaredType): TypeArgument =
    val in = f(input)
    val out = if input is output then in else f(output)
    if (in is input) && (out is output) then this else TypeArgument(in, out)
  def instantiate(instances: TypeSubstitution)(using ResolutionContext): TypeArgument = map(_.instantiate(instances))
  def swap: TypeArgument = TypeArgument(output, input)
  override def toString: Str = s"TypeArgument($input, $output)"
  protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), input.hashCode, output.hashCode)
  protected def sameValue(other: ValueKey): Bool = other match
    case that: TypeArgument => input == that.input && output == that.output
    case _ => false

object TypeArgument:
  /** A type already interpreted at a scalar occurrence has the same meaning in both positions. */
  def invariant(tpe: DeclaredType): TypeArgument = TypeArgument(tpe, tpe)

/** An explicit binding at a parameter's declaration scope. `marks` records the
  * path taken into that scope, so constraints leaving through another activation
  * cannot reach this argument. Reads observe an instance of `argument.output`, which
  * NewResolver.bindTypeArguments publishes into the parameter's value host; incoming
  * constraints use `argument.input`, which a value host cannot represent.
  */
final case class TypeArgumentBinding(argument: TypeArgument, marks: Marks)

/** A quantified binder belongs to the source scheme; its bounds retain graph links
  * so mutually dependent bounds do not require expanding or copying their types.
  */
final class TypeQuantifier(val parameter: TypeShape.Parameter,
    val lower: Opt[TypeResolution], val upper: Opt[TypeResolution]) extends ValueKey:
  override def toString: Str = s"TypeQuantifier($parameter, $lower, $upper)"
  protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), parameter.hashCode, lower.hashCode, upper.hashCode)
  protected def sameValue(other: ValueKey): Bool = other match
    case that: TypeQuantifier => parameter == that.parameter && lower == that.lower && upper == that.upper
    case _ => false

/** A callable's binder and bounds interpreted in the surrounding lexical bindings. */
final class DeclaredTypeParameter(val parameter: TypeShape.Parameter,
    val lower: Opt[DeclaredType], val upper: Opt[DeclaredType]) extends ValueKey:
  override def toString: Str = s"DeclaredTypeParameter($parameter, $lower, $upper)"
  protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), parameter.hashCode, lower.hashCode, upper.hashCode)
  protected def sameValue(other: ValueKey): Bool = other match
    case that: DeclaredTypeParameter => parameter == that.parameter && lower == that.lower && upper == that.upper
    case _ => false

/** The owner is the original declaration, or a quantified annotation for an
  * anonymous callable. Applied and imported views retain this identity.
  */
final class TypeScheme(val owner: AnyDefinitionSymbol | TypeResolution, val parameters: Ls[DeclaredTypeParameter]) extends ValueKey:
  override def toString: Str = s"TypeScheme($owner, $parameters)"
  protected val valueHash: Int = ValueKey.hash(ValueKey.tag(this), System.identityHashCode(owner), parameters.hashCode)
  protected def sameValue(other: ValueKey): Bool = other match
    case that: TypeScheme => owner == that.owner && parameters == that.parameters
    case _ => false
