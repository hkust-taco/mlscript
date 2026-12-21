package hkmc2
package semantics

import scala.collection.mutable
import scala.collection.immutable.IntMap
import hkmc2.utils.*, shorthands.*
import hkmc2.Message.MessageContext
import Term.*

inline def rctx(using context: ResolutionContext): ResolutionContext = context

object NewResolverState:
  /** Tables belong to a compilation unit; a context only selects a namespace.
    * An inherited lookup is read-only. Mutable values are copied into the
    * consumer's table before use, so extending an imported graph cannot change
    * its exporter. Allocate a namespace only when it receives an entry.
    */
  final class Cache[K, V](select: NewResolverState => Cache[K, V], copy: V => V):
    // Concrete HashMap calls let Scala.js inline the by-name default on
    // each lookup. The abstract Map calls allocate a thunk even on hits.
    private val entries = mutable.HashMap.empty[ResolutionContext, mutable.HashMap[K, V]]
    // Null is only a lookup miss; stored values are non-null (including None).
    // Keep hits allocation-free despite looking up both a context and a key.
    private def own(key: K)(using context: ResolutionContext): V | Null =
      val scope = entries.getOrElse(context, null)
      if scope == null then null else scope.getOrElse(key, null)
    private def peek(key: K)(using context: ResolutionContext): V | Null =
      val value = own(key)
      if value != null then value else context.inherited match
        case S(parent) => select(parent.state).peek(key)(using parent)
        case N => null
    /** Find a component of a partially populated entry in an enclosing graph.
      * Filling another component locally must not shadow a later definition
      * of this one in the parent. Never populate the parent's cache on a read.
      */
    private[semantics] def inheritedField[A](key: K, read: V => Opt[A])(using context: ResolutionContext): Opt[A] =
      context.inherited match
        case N => N
        case S(parent) =>
          val cache = select(parent.state)
          val value = cache.own(key)(using parent)
          val field = if value == null then N else read(value.nn)
          if field.isDefined then field else cache.inheritedField(key, read)(using parent)
    private def lookup(key: K)(using context: ResolutionContext): V | Null =
      assert(this eq select(context.state), "A resolver table must belong to the current consumer")
      val value = own(key)
      if value != null then value else context.inherited match
        case S(parent) =>
          val inherited = select(parent.state).peek(key)(using parent)
          if inherited == null then null else
            val local = copy(inherited.nn)
            update(key, local)
            local
        case N => null
    def get(key: K)(using ResolutionContext): Opt[V] =
      val value = lookup(key)
      if value == null then N else S(value.nn)
    /** Entries retained by this context, excluding those visible only through an inherited lookup. */
    private[semantics] def localSize(using context: ResolutionContext): Int =
      entries.get(context).fold(0)(_.size)
    // Inline the miss path so a cache hit needs no closure for the factory.
    inline def getOrElseUpdate(key: K, inline value: => V)(using ResolutionContext): V =
      val previous = lookup(key)
      if previous != null then previous.nn else
        val result = value
        update(key, result)
        result
    def update(key: K, value: V)(using context: ResolutionContext): Unit =
      assert(this eq select(context.state), "A resolver table must belong to the current consumer")
      assert(value != null, "Resolver cache values must be non-null")
      entries.getOrElseUpdate(context, mutable.HashMap.empty)(key) = value

  /** Inputs observed by a spread and the positional summaries it has needed.
    * A copied listener inherits the same slot identities for existing lengths.
    * New lengths belong to the consumer that first observes them.
    */
  private[hkmc2] final class SpreadInputs:
    val seen = mutable.Set.empty[ShapeIdentity.Key]
    private var layouts = IntMap.empty[(TupleShape, Ls[TypeResolution])]
    def copy(): SpreadInputs =
      val result = new SpreadInputs
      result.seen ++= seen
      result.layouts = layouts
      result

    def fixed(size: Int)(make: => (TupleShape, Ls[TypeResolution])): (TupleShape, Ls[TypeResolution]) =
      layouts.getOrElse(size, {
        val result = make
        layouts = layouts.updated(size, result)
        result
      })

  /** Facts about one tuple in a consuming graph. Resolve each component only
    * on demand. In particular, a positional match needs no Array element union
    * or runtime slice signature. An importer fills in its own copy.
    */
  private[semantics] final class TupleFacts:
    // Projection needs the raw dependencies. A residual carries their
    // closure under the tuple's retained substitution. Freeze its identity
    // on the first slice, even if a forward target settles afterwards.
    var binders: Opt[Set[VarSymbol]] = N
    private var origin: Opt[TupleShape.Origin] = N
    var array: Opt[NominalInstanceView] = N
    private var slice: Opt[(ResolutionContext, InstanceShape)] = N

    def originOf(tuple: TupleShape)(make: => TupleShape.Origin)(using ResolutionContext): TupleShape.Origin =
      origin match
        case S(value) => value
        case N =>
          val value = rctx.state.tupleFacts.inheritedField(tuple, _.origin).getOrElse(make)
          origin = S(value)
          value

    def arrayOf(tuple: TupleShape)(using ResolutionContext): Opt[NominalInstanceView] =
      if array.isEmpty then array = rctx.state.tupleFacts.inheritedField(tuple, _.array)
      array

    // Two activations can slice the same layout. Each observes the helper
    // signature with its own bindings, even if it inherits the Array interface.
    private def receiver(context: ResolutionContext): Opt[(ResolutionContext, InstanceShape)] = slice match
      case S((ctx, _)) if ctx eq context => slice
      case _ => N
    def sliceOf(view: TupleShape.Slice)(make: => InstanceShape)(using ResolutionContext): InstanceShape =
      receiver(view.origin) match
        case S((_, value)) => value
        case N =>
          val entry = rctx.state.tupleFacts.inheritedField(view.layout, _.receiver(view.origin))
            .getOrElse((view.origin, make))
          slice = S(entry)
          entry._2

    def copy(): TupleFacts =
      val result = new TupleFacts
      result.binders = binders
      result.origin = origin
      result.array = array
      result.slice = slice
      result

  /** Named pattern calls visible in one inference graph. A use is recursive
    * exactly when its callee can call back into its enclosing pattern.
    * Keep the site because other uses of the same callee can be unrelated.
    */
  private[semantics] final class PatternCalls:
    private type Edge = (ResolutionBoundary, FlowSymbol)
    private var calls = Map.empty[ResolutionBoundary, Set[Edge]]
    def copy(): PatternCalls =
      val result = new PatternCalls
      result.calls = calls
      result
    private def outgoing(caller: ResolutionBoundary): Set[Edge] = calls.getOrElse(caller, Set.empty)
    // Resolve components only along paths reached by a spread. Each queried
    // node and its edges cost one visit until another call adds a target.
    // An importer shares the immutable edges but owns its traversal state.
    private final class Components extends SccAnalysis.NoopHandling[ResolutionBoundary]
        with SccAnalysis.Caching[ResolutionBoundary]:
      val recursive = mutable.Set.empty[Edge]
      protected def successors(node: ResolutionBoundary): Iterator[ResolutionBoundary] =
        outgoing(node).iterator.map(_._1)
      override protected def handleScc(group: Ls[ResolutionBoundary], id: Int): Unit =
        super.handleScc(group, id)
        val members = group.toSet
        group.foreach: caller =>
          outgoing(caller).foreach: edge =>
            if members(edge._1) then recursive += edge
    private var components: Opt[Components] = N
    def record(caller: ResolutionBoundary, callee: ResolutionBoundary, site: FlowSymbol): Unit =
      val previous = outgoing(caller)
      val next = previous + ((callee, site))
      if next ne previous then
        calls = calls.updated(caller, next)
        // A newly resolved reference can close a cycle after a negative query.
        components = N
    def isRecursive(callee: ResolutionBoundary, site: FlowSymbol, other: ResolutionBoundary): Bool =
      val edge = (callee, site)
      // The opposite endpoint may be the callee itself when an input
      // carries the result of another use of that same pattern.
      if other != callee && !outgoing(other)(edge) then false
      else if outgoing(callee)(edge) then true
      else
        val index = components.getOrElse:
          val index = new Components
          components = S(index)
          index
        index.query(callee)
        index.recursive(edge)

  final class Seen[A](select: NewResolverState => Seen[A]):
    private val entries = mutable.HashMap.empty[ResolutionContext, mutable.Set[A]]
    def apply(value: A)(using context: ResolutionContext): Bool =
      assert(this eq select(context.state), "A resolver table must belong to the current consumer")
      val scope = entries.getOrElse(context, null)
      (scope != null && scope(value)) || (context.inherited match
        case S(parent) => select(parent.state)(value)(using parent)
        case N => false)
    def add(value: A)(using context: ResolutionContext): Bool =
      if apply(value) then false else entries.getOrElseUpdate(context, mutable.Set.empty).add(value)

/** Mutable inference storage owned by one compilation unit. Activations and
  * imported callbacks use immutable ResolutionContexts referring to this store;
  * they never allocate another resolver state or another set of memo tables.
  */
final class NewResolverState(val owner: Elaborator.State):
  import NewResolverState.{Cache, PatternCalls, Seen, TupleFacts}

  private[hkmc2] val resolvedValues = new ResolvedValues
  private[semantics] val memberResults = mutable.Map.empty[TermSymbol, MemberResults]
  private[semantics] val discoveredFields = new DiscoveredFields
  val context: ResolutionContext = new ResolutionContext(this, N, N, TypeSubstitution.empty)
  def isOwnedSym(symbol: Symbol): Bool = symbol.getState is owner
  private[semantics] val contexts = mutable.Map.empty[(ResolutionContext, TypeSubstitution), ResolutionContext]
  private[semantics] var reporter: Raise | Null = null
  private[semantics] val exposureInputs = mutable.LinkedHashMap.empty[(ShapeIdentity.Key, ResolutionContext), InterfaceExposure.Input]
  /** The overridable members of extensible classes and objects that [[InterfaceExposure]] reached,
    * each with the first exposure path that reached it. Erasure, which knows the parameters an
    * override inherits, requires these members to have fully specified signatures.
    */
  private[semantics] val exposedOpenMembers = mutable.Map.empty[TermSymbol, ShapeProvenance]
  
  /** How [[InterfaceExposure]] first reached `member`, if `member` is an exposed overridable member
    * of an extensible class or object of this compilation unit.
    */
  def exposedOpenMember(member: TermSymbol): Opt[ShapeProvenance] = exposedOpenMembers.get(member)
  private[semantics] val views = mutable.Map.empty[ResolutionContext, ResolutionContext]
  private[semantics] val inheritedViews = mutable.Map.empty[(NewResolverState, ResolutionContext), ResolutionContext]
  private[semantics] val copies = mutable.Map.empty[Publisher.Data[?], Publisher.Data[?]]
  // Each publisher has its own original Data object, even when its syntax
  // has value equality. Only originals owned by this block need completion.
  private[semantics] val pending = mutable.Set.empty[Publisher.Data[?]]
  // Growth tests include synthesized hosts that a traversal of source terms
  // would miss. Count their contents at completion without retaining the hosts.
  private[semantics] var completedCandidateCount: Long = 0L
  private[semantics] var completedListenerCount: Long = 0L
  private[semantics] val resolutionProblems =
    mutable.LinkedHashMap.empty[NewSel | App, mutable.ListBuffer[() => Ls[(Message, Opt[Loc])]]]
  private[semantics] val wildcardMisses =
    mutable.LinkedHashMap.empty[UnresolvedRef, mutable.LinkedHashMap[Term, () => Ls[(Message, Opt[Loc])]]]
  // The references, selections, and instantiations written in this unit's current block,
  // in elaboration order, with the lexical scope in which each is written (see
  // ResolutionContext.checkAccess). Its references without explicit bindings are also
  // the worklist of NewResolver.settleUnboundReferences, which runs before checkAccess.
  private[semantics] val accessSites = mutable.ArrayBuffer.empty[(NewResolvable | New, SrcScope)]
  // What flow has revealed about the implicit namespaces of this unit's references
  // (see NewResolver.unresolvedRef). Unlike the block-local tables, this outlives the
  // reference's block: a later worksheet block can still reveal a namespace, which
  // must be diagnosed against the settled reference.
  private[semantics] val implicitNamespaces = mutable.HashMap.empty[UnresolvedRef, ImplicitNamespaces]
  private[semantics] val shapeIdentities = mutable.HashMap.empty[ShapeIdentity.View, ShapeIdentity.View]
  private[semantics] val substitutions = mutable.HashMap.empty[TypeSubstitution, TypeSubstitution]
  private[semantics] val typeReferences = new DeclaredType.References(substitutions)
  val membersCache: Cache[(ShapeIdentity.Key, MemberKey), (NonMarkedShape, MemberLookup)] =
    new Cache(_.membersCache, identity)
  // Shape components of cache keys use interned versions of the portable candidate keys.
  private[semantics] val spreadInputs: Cache[Object, NewResolverState.SpreadInputs] =
    new Cache(_.spreadInputs, _.copy())
  // * The `FlowSymbol`s are currently used to uniquely identify terms
  val appShapes: Cache[(ShapeIdentity.Key, FlowSymbol), AppShape] =
    new Cache(_.appShapes, identity)
  val newShapes: Cache[(ClassValueTarget, Ls[Marks], FlowSymbol, Opt[Ls[TypeArgument]]), NewShape] =
    new Cache(_.newShapes, identity)
  val constructorApplications: Seen[(NewShape, TypeSubstitution)] =
    new Seen(_.constructorApplications)
  // Canonical producers anchor synthesized inference hosts (for example a
  // tuple's Array parent); their identities must survive reconstruction. Tuple and
  // record views are keyed by their effective binder substitution, so the same
  // view has one identity whichever sequence of substitutions produced it.
  private[semantics] val tupleShapes: Cache[(Term, Ls[TupleShape.Element], TypeSubstitution, Opt[TupleShape.Collection]), TupleShape] =
    new Cache(_.tupleShapes, identity)
  // Canonicalize direct edges only. The children already identify their
  // entire provenance, including any dependencies hidden by slicing.
  private[semantics] val tupleProvenances: Cache[(Term, Ls[TupleProvenance.Edge]), TupleProvenance] =
    new Cache(_.tupleProvenances, identity)
  private[semantics] val recordShapes: Cache[(Term.Rcd, Ls[RecordShape.Element], TypeSubstitution), RecordShape] =
    new Cache(_.recordShapes, identity)
  // Canonical types include local alias annotations and annotated argument references,
  // so projecting a field cannot reuse another alias's namespace interpretation.
  private[semantics] val instanceShapes: Cache[DeclaredType, InstanceShape] =
    new Cache(_.instanceShapes, identity)
  // Views constructed by this consumer, for allocation/growth regressions.
  // Adopted canonical producers are not newly allocated (see canonical).
  private[semantics] var allocatedShapeViews: Int = 0
  private[semantics] var largestShapeViewSubstitution: Int = 0
  // Stable iteration observations and joined elements for each spread operand.
  private[semantics] val spreadElements: Cache[Term, IterationFlow] =
    new Cache(_.spreadElements, identity)
  val introShapes: Cache[IntroTerm, IntroShape] =
    new Cache(_.introShapes, identity)
  val symShapes: Cache[(BlockMemberSymbol, FlowSymbol, Ls[Marks]), CoreSymShape] =
    new Cache(_.symShapes, identity)
  // Member `let`s have no TermDefinition body. Their initializers and subsequent
  // assignments feed this host, just as assignments feed a local variable.
  // Assignable fields also have such a host, which holds only their assigned
  // values (see NewResolver.writeField): their initializers are their bodies.
  // Keep the host in resolver state so imported observations use the existing
  // consumer-local publisher machinery rather than mutating the source symbol.
  private[semantics] val memberVariables: Cache[TermSymbol, ShapeHost] =
    new Cache(_.memberVariables, identity)
  // An assignment's lookups can reach the same field through the same path from
  // several receivers (see NewResolver.assignField); subscribe to its values once.
  val fieldAssignments: Seen[(Identity[Term], Identity[Term], TermSymbol, Ls[Marks])] =
    new Seen(_.fieldAssignments)
  // The same assignment can also encounter several declared write interfaces. Retain each substituted
  // input once per activation; callbacks assigned through it must satisfy that input, not the read type.
  val fieldAssignmentTypes: Seen[(Identity[Term], Identity[Term], DeclaredType)] =
    new Seen(_.fieldAssignmentTypes)
  val declaredSymShapes: Cache[(BlockMemberSymbol, FlowSymbol, Ls[Marks], Map[VarSymbol, TypeArgument]), DeclaredSymShape] =
    new Cache(_.declaredSymShapes, identity)
  val selfShapes: Cache[InnerSymbol, BaseShape] =
    new Cache(_.selfShapes, identity)
  // An object is one instance of its class. Every read of the object leaves the class body at this
  // site, which tells the object apart from the instances that `new` expressions create at their own sites.
  // The object of a pattern leaves the scope of the definition of the pattern at such a site as well.
  val singletonSites: Cache[ModuleOrObjectSymbol | PatternSymbol, FlowSymbol] =
    new Cache(_.singletonSites, identity)
  val defnShapes: Cache[DefinitionSymbol[?], DefnShape] =
    new Cache(_.defnShapes, identity)
  // Parameterless definition bodies share a result node before following their
  // references. Keep distinct generic activations separate, and inherit the host
  // identity so imported listeners use the consumer's private publisher data.
  val byNameResults: Cache[(TermSymbol, TypeSubstitution), ShapeHost] =
    new Cache(_.byNameResults, identity)
  // Async payloads are deferred type edges, not snapshots of the body's current
  // candidates. Register each host before following recursive function results.
  val resultTypes: Cache[(Term, TypeSubstitution), DeclaredType] =
    new Cache(_.resultTypes, identity)
  // Keyed like inference candidates (see ShapeIdentity), so each candidate has one awaited type.
  val awaitedValues: Cache[(ShapeIdentity.Key, TypeSubstitution), DeclaredType] =
    new Cache(_.awaitedValues, identity)
  val typeInterpretations: Cache[Term, TypeResolution] =
    new Cache(_.typeInterpretations, identity)
  // Qualification can deliver the same declaration in several environments.
  // Its open source type is shared before any environment observes the body.
  val selectedTypes: Cache[(Term, TypeSymbol), TypeResolution] =
    new Cache(_.selectedTypes, identity)
  // Recorded before elaborating a declaration's members, including in legacy
  // exporters. Nominal interfaces may use any enclosing explicit type binder.
  // Term definitions record the binders enclosing their definition too, without
  // their own binders, which every application or specialization binds afresh.
  val lexicalTypeBinders: Cache[AnyDefinitionSymbol, Set[VarSymbol]] =
    new Cache(_.lexicalTypeBinders, identity)
  // The explicit type binders in scope where a term is written, for the terms
  // listed at Elaborator.withTypeBinders. The elaborator records them when
  // it creates the term, before any listener can build the term's shape, and
  // binds the term's inference owner at the same time; the resolver reads them
  // through that owner (see NewResolver.lexicalBinders), so an unowned term is
  // one that was never recorded. A synthesized record standing in for a tuple's
  // named fields is recorded by the resolver when it creates the record.
  private[semantics] val lexicalTermBinders: Cache[Term, Set[VarSymbol]] =
    new Cache(_.lexicalTermBinders, identity)
  // The explicit type binders in scope at the site a flow symbol identifies,
  // for every site where a by-name definition can be instantiated: a reference
  // or selection (recorded with its lexicalTermBinders), a type application, a
  // constructor pattern, or a structural field projection. A symbol shape keeps
  // its selection's flow symbol wherever the value flows, so the term observing
  // the shape is not the instantiation site. Recorded in, and read through, the
  // unit that creates the flow symbol (see ResolutionContext.siteBindersOf).
  private[semantics] val siteBinders: Cache[FlowSymbol, Set[VarSymbol]] =
    new Cache(_.siteBinders, identity)
  // Recorded with lexicalTypeBinders: the resolution scopes enclosing a type
  // definition. Declared members are located at their class's definition.
  val lexicalBoundaries: Cache[AnyDefinitionSymbol, Set[ResolutionBoundary]] =
    new Cache(_.lexicalBoundaries, identity)
  val typeDependencies: Cache[TypeResolution, Set[VarSymbol]] =
    new Cache(_.typeDependencies, identity)
  // Like typeDependencies, but following the references of synthesized nodes;
  // N when not fixed by the source graph (see NewResolver.instanceDependencies).
  val typeInstanceDependencies: Cache[TypeResolution, Opt[Set[VarSymbol]]] =
    new Cache(_.typeInstanceDependencies, identity)
  // How many type arguments a type reference receives where it is the base of
  // a type application, recorded when the application is interpreted. A generic
  // reference without a record is a bare use. Either is intrinsic to the
  // reference, so a cached dependency summary of its resolution does not depend
  // on which traversal reached it first (see NewResolver.dependencies). Read
  // through the reference's owning graph, like lexicalTermBinders.
  private[semantics] val appliedTypeArguments: Cache[Term, Int] =
    new Cache(_.appliedTypeArguments, identity)
  // The scope of the templates that a synthesized inferred-element or
  // omitted-argument host receives: the binders that reading its values through
  // a substitution can require, or N when that scope is not known. Recorded by
  // the resolver when it creates the host, in the host's owning graph.
  private[semantics] val templateBinders: Cache[TypeResolution, Opt[Set[VarSymbol]]] =
    new Cache(_.templateBinders, identity)
  val unguardedTypeDependencies: Cache[TypeResolution, Set[VarSymbol]] =
    new Cache(_.unguardedTypeDependencies, identity)
  val regularTypes: Cache[TypeResolution, Bool] =
    new Cache(_.regularTypes, identity)
  // Every use of the same formula shares one source-free combination (see TypeResolution.synthesized).
  val combinedTypes: Cache[TypeFormula[DeclaredType], DeclaredType] =
    new Cache(_.combinedTypes, identity)
  val capturedArguments: Cache[TypeArgument, DeclaredType] =
    new Cache(_.capturedArguments, identity)
  val pendingTypeDependencies: Cache[TypeResolution, TypeDependencyHost] =
    new Cache(_.pendingTypeDependencies, identity)
  val dependencySubscriptions: Seen[(TypeResolution, TypeResolution)] =
    new Seen(_.dependencySubscriptions)
  val quantifiedTypes: Cache[(TypeResolution, Ls[VarSymbol]), TypeResolution] =
    new Cache(_.quantifiedTypes, identity)
  val instantiatedCallables: Cache[(ShapeIdentity.Key, FlowSymbol, Ls[Marks]), CallableTypeShape] =
    new Cache(_.instantiatedCallables, identity)
  // The listener that delivers argument tuples to one arrow of an intersection, at one call and caller
  // activation (see NewResolver.Overload). Argument layouts can arrive incrementally, including in a
  // consumer of a copied graph. The first use of an arrow at the call installs its result flow and
  // records the listener here; later tuples for the same arrow reuse it.
  private[semantics] val overloadInputs:
      Cache[(ShapeIdentity.Key, FlowSymbol, TypeSubstitution), ShapeListener[(TupleShape, Marks)]] =
    new Cache(_.overloadInputs, identity)
  val contextualSymbols: Cache[(CoreSymShape, TypeSubstitution), ContextualSymShape] =
    new Cache(_.contextualSymbols, identity)
  val inferredInstantiations: Seen[(AnyDefinitionSymbol, FlowSymbol, TypeSubstitution, Ls[Marks])] =
    new Seen(_.inferredInstantiations)
  // Views of the same source scheme share its instances at a site. An inherited signature
  // also depends on which overriding method supplies the binders for its type parameters.
  private[semantics] val typeInstances: Cache[(TypeInstantiationOwner, FlowSymbol), TypeSubstitution] =
    new Cache(_.typeInstances, identity)
  private[semantics] var allocatedTypeInstances: Int = 0
  private[semantics] val typeApplicationSites: Cache[TyApp, FlowSymbol] =
    new Cache(_.typeApplicationSites, identity)
  private[semantics] val fieldProjectionSites: Cache[BlockMemberSymbol, FlowSymbol] =
    new Cache(_.fieldProjectionSites, identity)
  val typeViews: Cache[(DeclaredType | ContextualType, TypeView), TermShapeHost] =
    new Cache(_.typeViews, identity)
  val patternTypes: Cache[(Pattern, InnerSymbol), DeclaredType] =
    new Cache(_.patternTypes, identity)
  // A pattern's unknown output has one source identity across repeated inputs.
  // Rebuilding its synthetic term on every match would create fresh candidates
  // in recursive pattern calls, where hosts compare source identities.
  private[semantics] val patternOutputs: Cache[Pattern, UnknownValueShape] =
    new Cache(_.patternOutputs, identity)
  // A pattern argument has one unknown input, for the same reason.
  private[semantics] val patternArgumentInputs: Cache[Pattern, UnknownValueShape] =
    new Cache(_.patternArgumentInputs, identity)
  // Each rebuilt tuple has one positional layout. Its fields receive the outputs of
  // individual sub-patterns, so alternatives never form a product of tuple candidates.
  private[semantics] val tuplePatternOutputs: Cache[Pattern.Tuple | Pattern.Composition, RebuiltOutput[Tup]] =
    new Cache(_.tuplePatternOutputs, identity)
  // Each rebuilt record has one set of fields, for the same reason.
  private[semantics] val recordPatternOutputs: Cache[Pattern.Record, RebuiltOutput[Rcd]] =
    new Cache(_.recordPatternOutputs, identity)
  // The results of each pattern definition, which its own unit records when it elaborates the
  // definition (see NewResolver.checkPatternDefinition).
  private[semantics] val patternResults: Cache[PatternSymbol, PatternResults] =
    new Cache(_.patternResults, identity)
  // Removing a field can trigger another match. A rebuilt tuple can
  // likewise reach its own spread through a function call. Break both
  // callback chains even when the number of alternatives is small.
  // Only the outermost caller drains jobs, including imported callbacks.
  private val matchesAndSpreads = mutable.Queue.empty[() => Unit]
  private[semantics] def runMatchOrSpread(job: () => Unit): Unit =
    matchesAndSpreads.enqueue(job)
    if matchesAndSpreads.size == 1 then
      try while matchesAndSpreads.nonEmpty do
        matchesAndSpreads.front()
        matchesAndSpreads.dequeue()
      finally matchesAndSpreads.clear()
  // A result host supplies all successful matches to the same destination
  // and activation. Replaying it per input would pair every prefix with every suffix.
  private[semantics] val patternSubscriptions:
      Seen[(Pattern.Transform | DefinedPatternShape | RebuiltOutput[Term], FlowSymbol | TempSymbol, TypeSubstitution)] =
    new Seen(_.patternSubscriptions)
  // One call graph per resolution context, copied on first use like the
  // hosts of the resolved constructors that supply its edges.
  private[semantics] val patternCalls: Cache[Unit, PatternCalls] =
    new Cache(_.patternCalls, _.copy())
  // Several spreads can share a layout, including an empty layout whose
  // dependency graph has exponentially more paths than nodes.
  private[semantics] val tupleSpreadDependencies: Cache[(TupleProvenance, ResolutionBoundary), Bool] =
    new Cache(_.tupleSpreadDependencies, identity)
  // A range skips repeated traversal of long suffixes. The field set
  // also shares listeners across independent ranges and rebuilt prefixes.
  private[semantics] val recursiveSpreadStarts: Cache[(IterationFlow, TupleLayout.Endpoint, Marks, TypeSubstitution), Int] =
    new Cache(_.recursiveSpreadStarts, identity)
  private[semantics] val joinedSpreadFields: Seen[(TypeResolution, TupleShape.Fixed, Marks, TypeSubstitution)] =
    new Seen(_.joinedSpreadFields)
  // The values that each pattern parameter exchanges with its arguments, recorded before
  // the definition's guards and transformations can refer to the parameter.
  private[semantics] val patternParameters: Cache[VarSymbol, PatternParameter] =
    new Cache(_.patternParameters, identity)
  // Multiple observations of a reference to a pattern object must share its type arguments.
  private[semantics] val patternParameterValues: Cache[Term, InstanceShape] =
    new Cache(_.patternParameterValues, identity)
  // The deferred fields that each position of a tuple pattern reads, with the marks of the
  // matched tuple. The layouts of several candidates can place one field at the same position,
  // and a single subscription feeds that position's bindings and output slot (see
  // NewResolver.matchShapePat). The key includes the substitution of the subscribing context.
  // Every context that an activation inherits entries from has an empty substitution, so an
  // activation never reuses the subscriptions of its base context: its own subscription reads
  // typed fields through its substitution and publishes the resulting bindings for itself.
  private[semantics] val tuplePatternFields: Seen[(Pattern.Tuple, Int, TupleShape.Fixed, Marks, TypeSubstitution)] =
    new Seen(_.tuplePatternFields)
  // The site and diagnostic source of the field reads of each record pattern, recorded by
  // the elaborator, which knows the type binders in scope (see NewResolver.matchShapePat).
  private[semantics] val recordPatternReads: Cache[Pattern.Record, (FlowSymbol, Term)] =
    new Cache(_.recordPatternReads, identity)
  // Repeated refinement of one input must reuse its synthesized type hosts.
  // Constructor paths distinguish references to the same captured class.
  val patternRefinements: Cache[(Pattern.Constructor, InnerSymbol, Ls[Marks], ShapeIdentity.Key), DeclaredType] =
    new Cache(_.patternRefinements, identity)
  val primitiveTypes: Cache[ClassSymbol, DeclaredType] =
    new Cache(_.primitiveTypes, identity)
  private[semantics] val operatorResults: Cache[(App, ClassSymbol), DeclaredType] =
    new Cache(_.operatorResults, identity)
  val extremeTypes: Cache[Bool, DeclaredType] =
    new Cache(_.extremeTypes, identity)
  val abstractTypes: Cache[NewSel, DeclaredType] =
    new Cache(_.abstractTypes, identity)
  val omittedTypes: Cache[(TypeResolution, VarSymbol), DeclaredType] =
    new Cache(_.omittedTypes, identity)
  val exposedTypeHoles: Seen[(DeclaredType, ShapeIdentity.Key)] =
    new Seen(_.exposedTypeHoles)
  val signatureParameters: Cache[VarSymbol, DeclaredType] =
    new Cache(_.signatureParameters, identity)
  // Keep explicit bindings in their own hosts: two arguments can have the same
  // readable output, which the parameter's value host merges, and different input
  // obligations. Publisher data supplies the same consumer-local copying and deferred
  // delivery as inferred parameter values.
  private[semantics] val typeArgumentBindings: Cache[VarSymbol, Host[TypeArgumentBinding]] =
    new Cache(_.typeArgumentBindings, identity)
  // Synthesized applications share their type graph, including the symbolic arguments.
  val appliedTypeTemplates: Cache[ClassSymbol | TypeAliasSymbol, TypeResolution] =
    new Cache(_.appliedTypeTemplates, identity)
  val contextualTypes: Cache[ContextualType, DeclaredType] =
    new Cache(_.contextualTypes, identity)
  private[semantics] val tupleFacts: Cache[TupleShape, TupleFacts] =
    new Cache(_.tupleFacts, _.copy())
  val parameterTypes: Cache[TypeShape.Parameter, DeclaredType] =
    new Cache(_.parameterTypes, identity)
  val mutableArrays: Cache[Term.Mut, TermShape] =
    new Cache(_.mutableArrays, identity)
  // Named tuple fields have stable property identities, shared with consumers
  // through the tuple's original graph rather than allocated per spread candidate.
  val namedTupleRecords: Cache[Tup | CtxTup, Rcd] =
    new Cache(_.namedTupleRecords, identity)
  // A record has a field of its own for each field that it copies from a record that it spreads, and an
  // intersection of record types has one for two fields that its components declare under the same key
  // (see RecordFieldSymbol). Like named tuple fields, they have stable property identities, shared with
  // consumers through the original graph of the record literal or record type that has them.
  val copiedFields: Cache[(Rcd, RcdSpread, RecordFieldSymbol), RcdField] =
    new Cache(_.copiedFields, identity)
  val mergedFields: Cache[Set[RecordFieldSymbol], RecordFieldSymbol] =
    new Cache(_.mergedFields, identity)
  // The target of a selection that reads one of several fields that are the same member (see
  // RecordFieldAlternativesSymbol). The set of these fields identifies it.
  val alternativeFields: Cache[Set[RecordFieldSymbol], RecordFieldAlternativesSymbol] =
    new Cache(_.alternativeFields, identity)
  // A registered literal starts with one path through its fields. Each
  // additional operand choice forks that path. Importers inherit the count
  // with their prefix listeners and can widen without affecting the exporter.
  private[semantics] val aggregateProducers: Cache[Tup | CtxTup | Rcd, Int] =
    new Cache(_.aggregateProducers, identity)
  // Whether a binder is supplied is fixed by its authoritative syntactic site.
  // Each definition/site has its own parameter instances; marks distinguish the
  // enclosing activations of their bounds, not whether the slot is explicit.
  // A method projection or nested constraint can change the observation scope
  // without changing this property. Missing supplied positions remain inferred.
  private[semantics] val explicitTypeArguments = mutable.Set.empty[VarSymbol]
  private[semantics] val typeConstraints: Seen[(DeclaredType, ShapeIdentity.Key, Ls[Marks], Bool)] =
    new Seen(_.typeConstraints)
  val arrayIndexErrors: Seen[Term] =
    new Seen(_.arrayIndexErrors)

object ResolutionContext:
  type Listener = TermShape => ResolutionContext ?=> Unit

/** The graph being observed and the active generic substitution. All contexts
  * of a consumer share its mutable state. The source records the import path,
  * including intermediate exporters' private inference, while contextBase
  * keeps substitution changes flat rather than building activation chains.
  */
final class ResolutionContext private[semantics] (
    val state: NewResolverState, private val source: Opt[ResolutionContext],
    private val contextBase: Opt[ResolutionContext], val instances: TypeSubstitution):
  import NewResolverState.Cache

  private given ResolutionContext = this
  def owner: Elaborator.State = state.owner
  private[semantics] def inherited: Opt[ResolutionContext] = contextBase.orElse(source)
  import state.*
  /** Activations share the consuming unit's hosts and memoized source graph.
    * Only the finite substitution varies; composing views never adds a parent
    * context or changes either endpoint's originating graph.
    */
  def withInstances(substitution: TypeSubstitution): ResolutionContext =
    if substitution eq instances then return this
    val base = contextBase.getOrElse(this)
    val canonical = TypeSubstitution.canonical(substitution)
    if canonical.isEmpty then base
    else state.contexts.getOrElseUpdate((base, canonical),
      new ResolutionContext(state, source, S(base), canonical))
  def withReporter(raise: Raise): this.type =
    state.reporter = raise
    this
  def report(diagnostic: Diagnostic): Unit =
    assert(state.reporter != null, "Resolution requires a diagnostic collector")
    state.reporter.nn(diagnostic)
  def reportResolutionError(src: Term | Pattern, messages: Ls[(Message, Opt[Loc])]): Unit =
    src match
      // Only the defining block type-checks the call. A later activation
      // can report an arity mismatch but must leave completed syntax and
      // the search for non-callable targets unchanged.
      case app: (App | TyApp) if canResolve(app) => app.isErroneous = true
      case _ => ()
    report(ErrorReport(msg"Resolution error in ${src.describe}" -> src.toLoc :: messages, source = Diagnostic.Source.Compilation))

  // Annotation constraints record escaping implementations in the consuming
  // unit, including their activation context. The block's exposure pass drains
  // these roots before sealing resolution; they are neither copied from imports
  // nor retained across worksheet blocks. One witness suffices for each value.
  def exposeValue(shape: TermShape, provenance: ShapeProvenance): Unit =
    state.exposureInputs.getOrElseUpdate((ShapeIdentity.key(shape), this), InterfaceExposure.Input(shape, this)(provenance))
  def takeExposureInputs(): Ls[InterfaceExposure.Input] =
    val inputs = state.exposureInputs.values.toList
    state.exposureInputs.clear()
    inputs

  // A listener carries its defining graph, not its defining mutable resolver.
  // Views share the consumer's host copies, but consult the source's bindings and
  // memoized nodes individually. Creating a view never traverses a source map.
  private[hkmc2] def inGraph(graph: ResolutionContext): ResolutionContext =
    if graph eq this then this
    else rebase(graph.contextBase.getOrElse(graph), state).withInstances(instances)
  private def rebase(graph: ResolutionContext, destination: NewResolverState): ResolutionContext =
    // A callback registered in this consuming unit already names its graph.
    // Sending it through the current import view would create X(Y(X(...)))
    // when an imported callback invokes a consumer callback and returns.
    if graph.state eq state then graph
    else
      val origin = source.fold(graph)(_.rebase(graph, destination))
      if origin.state eq state then origin
      else if state eq destination then
        state.views.getOrElseUpdate(origin, new ResolutionContext(state, S(origin), N, TypeSubstitution.empty))
      else state.views.get(origin).getOrElse:
        // A previously unused path can require a view of an intermediate exporter.
        // Memoize that read-only view in the consumer, never in the exporter.
        destination.inheritedViews.getOrElseUpdate((state, origin),
          new ResolutionContext(state, S(origin), N, TypeSubstitution.empty))

  private[hkmc2] def local[A](ref: Publisher.Data[A]): Publisher.Data[A] =
    // Explicit references (notably type parameters) need the same intermediate
    // exporter lookup as references through their syntax or symbol host.
    val origin = sourceReference(ref)
    if origin.isOpenIn(state) then origin
    else
      // Each key and its copy share A; recover that type when looking up the
      // heterogeneous graph-node map.
      state.copies.getOrElseUpdate(origin, origin.copy(state)).asInstanceOf[Publisher.Data[A]]

  private def sourceReference[A](ref: Publisher.Data[A]): Publisher.Data[A] = source match
    case N => ref
    case S(parent) => parent.peekReference(ref)

  private def peekReference[A](ref: Publisher.Data[A]): Publisher.Data[A] =
    val origin = sourceReference(ref)
    state.copies.get(origin).fold(origin)(_.asInstanceOf[Publisher.Data[A]])

  // Bind originals on first use. Symbols stay live across worksheet blocks.
  // Complete only syntax and auxiliary hosts when the block finishes.
  private def bind[A](host: Publisher[A]): Publisher.Data[A] =
    val original = host.initialData(state)
    if original.isOpenIn(state) && !host.isInstanceOf[Symbol] then state.pending += original
    original

  /** Whether this block may change the host's resolution. A private inference
    * copy never grants permission to change the original syntax.
    */
  def canResolve(host: Publisher[?]): Bool = bind(host).isOpenIn(state)

  private[hkmc2] def data[A](publisher: Publisher[A]): Publisher.Data[A] =
    local(bind(publisher))

  /** Number of lazily copied graph nodes, for isolation/scale regressions. */
  private[hkmc2] def copiedHostCount: Int = state.copies.size

  // A candidate can lack a member or be non-callable while another candidate
  // supplies a target later in inference. Retain lazy witnesses by use site,
  // including later activations of completed syntax, and report them together
  // at block completion. Eager problems invalidate the use immediately;
  // delaying their report lets the same error include every relevant witness.
  def resolutionProblem(term: NewSel | App, eager: Bool)(messages: => Ls[(Message, Opt[Loc])]): Unit =
    // Collect every witness for a problem first seen in this block, even
    // when an eager witness has already marked the syntax. A previous arity
    // error must not hide a non-callable candidate.
    val invalid = term match
      case app: App => app.hasInvalidTarget
      case sel: NewSel => sel.isErroneous
    if !invalid || state.resolutionProblems.contains(term) then
      if eager then markError(term)
      state.resolutionProblems.getOrElseUpdate(term, mutable.ListBuffer.empty) += (() =>
        // Keep this observation's graph: an intermediate exporter can have
        // callable witnesses in its private copy of a third file's application.
        val unresolved = term match
          case selection: NewSel =>
            selection.resolvedTargets.isEmpty && !selection.hasDynamicTarget && selection.tupleIndex.isEmpty
          case application: App => application.callableTargets.currentShapes(using this).isEmpty
        if eager || unresolved then messages else Nil)

  /** A wildcard source can publish a matching alternative after its first miss.
    * Keep one witness per reference and imported source until the block completes;
    * a source with no matching alternatives contributes nothing to the lookup.
    * Only eager lookup records these misses. Unknown public inputs retain their
    * separate error path, even when a different source supplies a candidate.
    */
  def missingWildcardMember(ref: UnresolvedRef, prefix: Term)(messages: => Ls[(Message, Opt[Loc])]): Unit =
    if !ref.isErroneous then
      state.wildcardMisses.getOrElseUpdate(ref, mutable.LinkedHashMap.empty)
        .getOrElseUpdate(prefix, () => messages)

  /** Seal the decisions and original host data read by erasure/lowering. The
    * inference graph keeps private, live host data and all its listeners, so
    * later calls can still transport arguments and results through these nodes.
    * This boundary is per block, even when a worksheet reuses its symbol state.
    * Legacy blocks also need sealing: new-resolution consumers may import their
    * syntax concurrently, so no consumer may claim an unowned original host.
    */
  def completeBlock(block: Statement): Unit =
    val visited = mutable.Set.empty[Identity[Statement]]
    def pattern(pat: Pattern): Unit =
      pat match
        case ctor: Pattern.Constructor => bind(ctor)
        case _ => ()
      pat.children.foreach:
        case child: Pattern => pattern(child)
        case term: Term => visit(term)
        case _ => ()
    def split(branches: SimpleSplit): Unit = branches match
      case SimpleSplit.Cons(SimpleSplit.Head.Match(_, pat, consequent), tail) =>
        pattern(pat)
        split(consequent)
        split(tail)
      case SimpleSplit.Cons(_, tail) => split(tail)
      case _ => ()
    def visit(statement: Statement): Unit = if visited.add(new Identity(statement)) then
      statement match
        // Bind even unused syntax to this unit. Otherwise its first consumer
        // could become the owner of an imported node's original listener buffer.
        case term: Term => bind(term)
        case _ => ()
      statement match
        case application: App => bind(application.callableTargets)
        case cls: ClassLikeDef =>
          cls.ext.foreach(visit)
          cls.auxParams.foreach(_.subTerms.foreach(visit))
          cls match
            case pat: PatternDef => pattern(pat.pattern)
            case _ => ()
        case IfLike(_, _, branches) => split(branches)
        case Rcd(_, stats) => stats.foreach(visit)
        case Forall(params, _, _) =>
          params.foreach: param =>
            param.lb.foreach(visit)
            param.ub.foreach(visit)
        case New(_, _, refinement) => refinement.foreach(r => visit(r._2.blk))
        case _ => ()
      statement.subStatements.foreach(visit)
      // Validate each written name and application once, after its children.
      // A constructor must resolve unambiguously before it can impose an arity.
      statement match
        case term: Term => term.typeInterpretation.foreach(_.validate())
        case _ => ()
    visit(block)
    state.wildcardMisses.foreach: (ref, sources) =>
      if !ref.isErroneous then
        val messages = sources.iterator.flatMap: (prefix, witness) =>
          if ref.resolvedMembers.exists(_._1 eq prefix) || ref.dynamicPrefixes.exists(_ eq prefix)
          then witness() else Nil
        .toList.distinct
        if messages.nonEmpty then
          markError(ref)
          reportResolutionError(ref, messages)
    state.wildcardMisses.clear()
    state.resolutionProblems.foreach: (term, problems) =>
      val messages = problems.iterator.flatMap(_()).toList.distinct
      if messages.nonEmpty then
        markError(term)
        reportResolutionError(term, messages)
    state.resolutionProblems.clear()
    state.accessSites.foreach: (term, scope) =>
      checkAccess(term, scope)
      // Access checks can insert already-resolved key expressions. Bind their
      // hosts to this unit before sealing, just like the written source terms.
      term match
        case ref: NewResolvable => ref.keyAccess.foreach(visit)
        case nw: New if nw.args.isEmpty && nw.rft.isEmpty => checkPartialInstantiation(nw)
        case _ => ()
    state.accessSites.clear()
    state.pending.foreach: host =>
      state.completedCandidateCount += host.shapes.size
      state.completedListenerCount += host.listeners.size
      host.completed = true
    state.pending.clear()

  /** Check the accessibility of the definitions that `term`, written in `scope`, refers to once
    * its block is complete, as its targets are only final then (see checkAccess). The elaborator
    * records the references, selections, and instantiations written in the source.
    */
  def recordAccessSite(term: NewResolvable | New, scope: SrcScope): Unit =
    state.accessSites += ((term, scope))

  /** The references without explicit bindings written in the current block, in elaboration
    * order (see NewResolver.settleUnboundReferences). */
  def unboundReferences: Ls[Term.UnresolvedRef] = state.accessSites.iterator.collect:
    case (ref: Term.UnresolvedRef, _) => ref
  .toList

  /** Check written instantiations once their aliases and forward references have
    * resolved. Using the per-block source sites avoids repeating the warning when
    * generic functions are instantiated or their inference is imported elsewhere. */
  private def checkPartialInstantiation(term: New): Unit = if !term.isErroneous then
    ClassValueShape.targetsOf(term).map(ClassValueShape.definitionOf).distinct match
      case cls :: Nil =>
        (cls.paramsOpt.toList ::: cls.auxParams) match
          case params :: Nil if params.paramCountLB == 0 && !params.flags.ctx =>
            val construction = term.toLoc.fold(s"new ${cls.sym.nme}"): loc =>
              loc.origin.fph.blockStr.slice(loc.spanStart, loc.spanEnd)
            report(WarningReport(
              msg"This 'new' expression partially applies class '${cls.sym.nme}' instead of constructing an instance." -> term.toLoc ::
              msg"Use `$construction()` to construct an instance, or `=> $construction()` to create an explicit zero-argument lambda." -> N ::
              msg"The constructor accepts an empty argument list." -> params.toLoc :: Nil))
          case _ => ()
      case _ => ()

  /** Private members are only accessible from within their owner and its companion (see
    * SrcScope.canAccessPrivatesOf); member lookups performed elsewhere skip them in favor of
    * inherited members (see MemberLookup.visibleFrom), so a reference written there only
    * targets a private member when there is no such alternative, which is an error.
    * Likewise, a private constructor is only accessible from within its class and its companion.
    * Both referring to the class's constructor function and instantiating the class with `new`,
    * including in another class's `extends` clause, access its constructor. Instantiating
    * a class through a variable also accesses the constructor of each class that the variable
    * may hold; calling a constructor function held by a variable does not, as the reference
    * that produced this function already did.
    * Finally, a reference that may target an accessible private member must target only that member:
    * see checkPrivateMix below.
    */
  private def checkAccess(term: NewResolvable | New, scope: SrcScope): Unit = if !term.isErroneous then
    val loc = term match
      case ref: MemberRef => ref.toLoc
      case sel: NewSel => sel.id.toLoc
      case ref: UnresolvedRef => ref.id.toLoc
      case sup: Super => sup.id.toLoc
      case nw: New => nw.toLoc
    def declaredAt(definition: Definition): Opt[Loc] = definition match
      case td: TermDefinition => td.tsym.toLoc
      case _ => definition.sym.toLoc
    def checkPrivate(kind: Str, definition: Definition, owner: Opt[InnerSymbol]): Ls[Diagnostic] =
      if definition.visibility isnt Visibility.Private then Nil else owner match
        // File-private definitions are handled by compilation-unit exports.
        case N => Nil
        case S(owner) => owner.asDefnSym.defn match
          case S(ownerDefn) if !scope.canAccessPrivatesOf(ownerDefn) =>
            ErrorReport(msg"Cannot access private $kind '${definition.bsym.nme}' outside its declaring owner" -> loc ::
              msg"private $kind declared here" -> declaredAt(definition) :: Nil,
              source = Diagnostic.Source.Compilation) :: Nil
          case _ => Nil
    /** The definition of `target` if it is a member stored privately at runtime,
      * along with a description of its kind. */
    def privateMember(target: DefinitionSymbol[?]): Opt[(Str, Definition)] =
      codegen.MemberStorage.sourcePrivateDefinition(target).map: definition =>
        val kind = target match
          case ctor: ClassCtorSymbol => ctor.associatedCls.describeKind
          case _: TermSymbol => "member"
          case _ => target.describeKind
        kind -> definition
    /** Lowering compiles a reference with several targets, or with a receiver of unknown shape, to a property access
      * (see Lowering.newSelection and Lowering.wildcardImportSelection). That access cannot reach private storage, so it would
      * silently select another member for the receivers whose private member is accessible.
      * Since private members are never overridden, no other target can stand for a private target either. */
    def checkPrivateMix(ref: NewResolvable): Ls[Diagnostic] =
      val targets = ref.resolvedTargets.distinct
      val (privates, others) = targets.partitionMap(target => privateMember(target).toLeft(target))
      val dynamic = ref match
        case sel: NewSel => sel.hasDynamicTarget
        case ref: UnresolvedRef => ref.dynamicPrefixes.nonEmpty
        case _ => false
      if privates.isEmpty || targets.sizeIs == 1 && !dynamic then Nil
      else
        ErrorReport(
          msg"This reference may target a private member, which cannot be selected together with other members" -> loc ::
          privates.map((kind, definition) => msg"private $kind '${definition.bsym.nme}' declared here" -> declaredAt(definition)) :::
          others.map(target => msg"other target: ${target.describeKind} '${target.nme}'" -> target.toLoc) :::
          (if dynamic then msg"The receiver may also have a shape whose members are unknown" -> N :: Nil else Nil),
          source = Diagnostic.Source.Compilation) :: Nil
    def checkConstructor(cls: ClassDef): Ls[Diagnostic] = cls.privateCtor match
      case S(modifier) if !scope.canAccessPrivatesOf(cls) =>
        ErrorReport(msg"Cannot access the private constructor of class '${cls.sym.nme}' outside the class" -> loc ::
          msg"private constructor declared here" -> modifier.toLoc :: Nil, source = Diagnostic.Source.Compilation) :: Nil
      case _ => Nil
    val accessViolations = term match
      case nw: New =>
        ClassValueShape.targetsOf(nw).map(ClassValueShape.definitionOf).distinct.flatMap:
          case cls: ClassDef => checkConstructor(cls)
          case _: ModuleOrObjectDef => Nil
      case ref: NewResolvable => ref.resolvedTargets.distinct.flatMap:
        case ctor: ClassCtorSymbol => ctor.associatedCls.defn.toList.flatMap: cls =>
          checkPrivate("class", cls, cls.owner) ::: checkConstructor(cls)
        case member: TermSymbol => member.defn.toList.flatMap(checkPrivate("member", _, member.owner))
        case member: InnerSymbol => member.asDefnSym.defn.toList.flatMap: definition =>
          checkPrivate(member.asDefnSym.describeKind, definition, definition.owner)
        case _ => Nil
    // An inaccessible private target, reported above, already explains why the reference is rejected.
    val violations =
      if accessViolations.nonEmpty then accessViolations
      else term match
        case ref: NewResolvable => checkPrivateMix(ref)
        case _: New => Nil
    if violations.nonEmpty then
      markError(term)
      violations.foreach(report)
    else term match
      case ref: NewResolvable =>
        // Overrides can have several targets but still share one property key.
        // Keep those targets and their flows; recover only their common operand.
        ref.resolvedTargets.map(_.asTrm.flatMap(_.defn).flatMap(MemberKey.symbol)).distinct match
          case S(key) :: Nil =>
            AccessPath.symbolKey(scope, key)(using state.owner) match
              case R(path) => ref.keyAccess = S(path)
              case L(AccessPath.Failure.PrivateMember(member)) =>
                markError(ref)
                report(ErrorReport(
                  msg"Cannot use @jsSymbol key '${key.name}' here: private member '${member.nme}' belongs to another file." -> loc ::
                    msg"The private member is declared here." -> member.toLoc ::
                    ref.resolvedTargets.distinct.map(target =>
                      msg"The keyed member '${target.nme}' is defined here." -> target.toLoc),
                  source = Diagnostic.Source.Compilation))
              case L(AccessPath.Failure.OutOfScope) =>
                markError(ref)
                report(ErrorReport(
                  msg"Cannot use @jsSymbol key '${key.name}' here: '${key.path.head.nme}' is not in scope." -> loc ::
                    msg"The key's root binding is defined here." -> key.path.head.toLoc :: Nil,
                  source = Diagnostic.Source.Compilation))
          case keys if keys.exists(_.nonEmpty) =>
            markError(ref)
            report(ErrorReport(
              msg"This reference has targets with different property keys." -> loc ::
                ref.resolvedTargets.distinct.map(target => msg"Candidate '${target.nme}' is declared here." -> target.toLoc),
              source = Diagnostic.Source.Compilation))
          case _ => ()
      case _: New => ()

  def markError(host: Publisher[?] & PossiblyErroneous): Unit =
    if canResolve(host) then
      host.isErroneous = true
      host match
        case app: App => app.hasInvalidTarget = true
        case _ => ()

  /** Inference may refine an imported result, but the imported code has already
    * been compiled. Its member/constructor targets must remain unchanged.
    */
  def recordResolution(host: Publisher[?], unchanged: Bool)(update: => Unit): Unit =
    if !unchanged then
      assert(canResolve(host), "Inference changed a completed reference target")
      update

  private[semantics] def shapeView[A](substitution: TypeSubstitution)(make: => A): A =
    if substitution.nonEmpty then
      state.allocatedShapeViews += 1
      state.largestShapeViewSubstitution = state.largestShapeViewSubstitution.max(substitution.size)
    make
  /** Number of shape views (substituted tuples, records, instances, interface
    * views, and contextual wrappers) newly constructed in the consuming unit. */
  private[hkmc2] def allocatedShapeViewCount: Int = state.allocatedShapeViews
  /** The largest binder substitution retained by any of those views. */
  private[hkmc2] def largestRetainedSubstitution: Int = state.largestShapeViewSubstitution
  /** Number of activation contexts created by withInstances in the consuming unit. */
  private[hkmc2] def activationContextCount: Int = state.contexts.size
  /** Activation views share their consumer's hosts, so they must also share its
    * canonical shapes. As for type instances, adopt an inherited shape before
    * constructing one, and record either result in the consumer's cache.
    * A shape built from another unit's syntax is looked up through that syntax's
    * owning graph, as for named tuple records, so importers reuse the exporter's
    * shape instead of adding an equal copy to imported hosts.
    */
  private inline def canonical[K, V](origin: Publisher[?] | Null, inline cache: NewResolverState => Cache[K, V],
      key: K)(inline make: => V): V =
    cache(state).getOrElseUpdate(key, {
      // Only a miss in the consumer can need an imported graph. If both
      // contexts coincide the first lookup has already ruled out a hit.
      val graph = if origin == null then null else origin.originalData.owner
      val defining = if graph == null then this else inGraph(graph.context)
      val inherited = if defining eq state.context then N else cache(defining.state).get(key)(using defining)
      inherited.getOrElse(make)
    })(using state.context)
  inline def canonicalTuple(key: (Term, Ls[TupleShape.Element], TypeSubstitution, Opt[TupleShape.Collection]))
      (inline make: => TupleShape): TupleShape =
    canonical(key._1, _.tupleShapes, key)(shapeView(key._3)(make))
  private[semantics] def tupleProvenance(source: Term, edges: Ls[TupleProvenance.Edge]): TupleProvenance =
    canonical(source, _.tupleProvenances, (source, edges))(new TupleProvenance(edges))
  private[semantics] def tupleFactsOf(tuple: TupleShape): NewResolverState.TupleFacts =
    state.tupleFacts.getOrElseUpdate(tuple, new NewResolverState.TupleFacts)
  def canonicalRecord(key: (Term.Rcd, Ls[RecordShape.Element], TypeSubstitution))(make: => RecordShape): RecordShape =
    canonical(key._1, _.recordShapes, key)(shapeView(key._3)(make))
  /** The field that the record literal `record` has for its copy of `origin`, a field of a record that it
    * spreads (see RcdField.copied). The unit that first looks the copy up creates it in its own tables, unless
    * the unit of `record` already has it: a completed unit gets no new symbol.
    */
  def copiedField(record: Term.Rcd, spread: RcdSpread, origin: RcdField): RcdField =
    canonical(record, _.copiedFields, (record, spread, origin.tsym)):
      val copy = RcdField.copied(origin, record.mut, spread)(using owner)
      // A copied field's declaration is read in the scope where its original was written.
      definitionBindersOf(origin.tsym).foreach(state.lexicalTypeBinders.update(copy.tsym, _)(using state.context))
      if copy.tsym.mutable then state.discoveredFields.add(copy.tsym)(using state.context)
      copy
  /** The property denoted by `key` in a structural record view. Intersections with the same declarations
    * denote the same property regardless of their order or grouping. */
  def recordTypeField(source: Term, key: MemberKey, fields: Vector[RcdField]): RecordFieldSymbol =
    if fields.sizeIs == 1 then fields.head.tsym else
      val declarations = fields.iterator.map(_.tsym).toList
      canonical(source, _.mergedFields, declarations.toSet)(RcdField.mergedSymbol(key, declarations, source)(using owner))
  /** The target of a selection whose receiver has one of `fields`, several fields that are the same member
    * (see RecordFieldAlternativesSymbol). The set of these fields identifies it.
    * Lowering asks for it once resolution is complete, and the unit that lowers the selection keeps it:
    * the fields can come from several units.
    */
  def alternativeField(fields: Ls[RecordFieldSymbol]): RecordFieldAlternativesSymbol =
    canonical(null, _.alternativeFields, fields.toSet)(new RecordFieldAlternativesSymbol(fields)(using owner))
  inline def canonicalInstance(tpe: DeclaredType)(inline make: => InstanceShape): InstanceShape =
    canonical(tpe.resolution, _.instanceShapes, tpe)(shapeView(tpe.instances)(make))
  /** All activations of a builtin application observe the same primitive result classes. */
  private[semantics] def operatorResult(site: App, cls: ClassSymbol)(make: => DeclaredType): DeclaredType =
    canonical(site, _.operatorResults, (site, cls))(make)
  inline def spreadFlow(spread: Term)(inline make: => IterationFlow): IterationFlow =
    canonical(spread, _.spreadElements, spread)(make)
  private[hkmc2] def spreadInputsOf(key: Object): NewResolverState.SpreadInputs =
    state.spreadInputs.getOrElseUpdate(key, new NewResolverState.SpreadInputs)
  def typeParameter(symbol: VarSymbol): TypeShape.Parameter =
    val values = symbol.inferenceHost
    val bindings = canonical(symbol, _.typeArgumentBindings, symbol)(new Host[TypeArgumentBinding]:
      def showDbg(using DebugPrinter): Str = s"type arguments for ${symbol.nme}"
    )
    TypeShape.Parameter(symbol, values, bindings.inferenceHost)
  def memberVariable(symbol: TermSymbol): ShapeHost =
    state.memberVariables.getOrElseUpdate(symbol,
      symbol.getState.newResolverState.memberVariables.get(symbol)(using symbol.getState.newResolverState.context).getOrElse(
        new Host[ShapeEvent]:
          def showDbg(using DebugPrinter): Str = s"assignments to ${symbol.nme}"
      ))(using state.context)
  def recordLexicalBinders(term: Term, binders: Set[VarSymbol]): Unit =
    term.initialData(state)
    state.lexicalTermBinders.update(term, binders)(using state.context)
    // A reference or selection is also the site where it invokes a by-name definition.
    val site = term match
      case ref: MemberRef => S(ref.resSym)
      case sel: NewSel => S(sel.resSym)
      case ref: UnresolvedRef => S(ref.resSym)
      case sup: Super => S(sup.resSym)
      case _ => N
    site.foreach(recordSiteBinders(_, binders))
  private[semantics] def lexicalBindersOf(term: Term): Opt[Set[VarSymbol]] =
    val graph = term.originalData.owner
    if graph == null then N else lexicalTermBinders.get(term)(using inGraph(graph.context))
  def recordSiteBinders(site: FlowSymbol, binders: Set[VarSymbol]): Unit =
    assert(site.getState is owner, "A site's binders belong to the unit that creates its flow symbol")
    state.siteBinders.update(site, binders)(using state.context)
  private[semantics] def siteBindersOf(site: FlowSymbol): Opt[Set[VarSymbol]] =
    val graph = site.getState.newResolverState
    graph.siteBinders.get(site)(using graph.context)
  /** The type binders enclosing a definition, recorded in its own unit before its
    * members are elaborated (see Elaborator.recordDefinitionScope), even when the
    * definition is reached through an imported reference. */
  private[semantics] def definitionBindersOf(symbol: AnyDefinitionSymbol): Opt[Set[VarSymbol]] =
    val graph = symbol.getState.newResolverState
    graph.lexicalTypeBinders.get(symbol)(using graph.context)
  def recordAppliedTypeArguments(base: Term, count: Int): Unit =
    state.appliedTypeArguments.update(base, count)(using state.context)
  private[semantics] def appliedTypeArgumentsOf(base: Term): Opt[Int] =
    val graph = base.originalData.owner
    (if graph == null then N else appliedTypeArguments.get(base)(using inGraph(graph.context))).orElse(appliedTypeArguments.get(base))
  def recordTemplateBinders(host: TypeResolution, binders: Opt[Set[VarSymbol]]): Unit =
    host.initialData(state)
    state.templateBinders.update(host, binders)(using state.context)
  private[semantics] def templateBindersOf(host: TypeResolution): Opt[Opt[Set[VarSymbol]]] =
    val graph = host.originalData.owner
    if graph == null then N else templateBinders.get(host)(using inGraph(graph.context))
  private[hkmc2] def allocatedTypeInstanceCount: Int = state.allocatedTypeInstances
  /** A type application consumes a scheme even when no term argument follows.
    * Its site is shared across observations and activation views of the source.
    */
  def typeApplicationSite(application: TyApp): FlowSymbol =
    state.typeApplicationSites.getOrElseUpdate(application, typeApplicationSites.get(application).getOrElse:
      val site = FlowSymbol("type application")(using owner)
      lexicalBindersOf(application).foreach(recordSiteBinders(site, _))
      site
    )(using state.context)
  /** A structural field constraint is a static projection site. Recursive
    * observations share it across substitution views; ordinary receiver marks
    * distinguish activations, as they do for a written member selection.
    */
  def fieldProjectionSite(field: BlockMemberSymbol): FlowSymbol =
    state.fieldProjectionSites.getOrElseUpdate(field, fieldProjectionSites.get(field).getOrElse:
      val site = FlowSymbol.memSym(field)(using owner)
      // The projection reads the field where its record type is written.
      field.tsym.flatMap(definitionBindersOf).foreach(recordSiteBinders(site, _))
      site
    )(using state.context)
  private[hkmc2] def instantiateTypeParameters(scheme: TypeInstantiationOwner,
      site: FlowSymbol, parameters: Ls[VarSymbol], siteBinders: Opt[Set[VarSymbol]]): TypeSubstitution =
    require(parameters.distinct.length == parameters.length, "A scheme cannot bind a parameter twice")
    val origin = scheme match
      case constructor: ClassCtorSymbol => constructor.associatedCls
      case original => original
    val key = (origin, site)
    // Graph views in one consumer must agree even when they reach the same
    // source definition through different imports. Adopt an inherited group
    // before allocating, and put either result in the consumer's canonical cache.
    val instances = state.typeInstances.getOrElseUpdate(key, typeInstances.get(key).getOrElse {
      // Construct the complete group without activating constraints. Recursive
      // subscribers may use it only after the cache contains every binder.
      val result = parameters.map: parameter =>
        new TypeParameterInstance(parameter, siteBinders)(using owner)
      state.allocatedTypeInstances += result.length
      TypeSubstitution(result)
    })(using state.context)
    assert(instances.keySet == parameters.toSet, "A source scheme's binders must remain stable")
    instances
  def patternOutput(pattern: Pattern)(make: => UnknownValueShape): UnknownValueShape =
    canonical(pattern, _.patternOutputs, pattern)(make)
  /** The unknown input of the pattern argument `argument` (see NewResolver.argumentInput). */
  def patternArgumentInput(argument: Pattern)(make: => UnknownValueShape): UnknownValueShape =
    canonical(argument, _.patternArgumentInputs, argument)(make)
  /** Give a conjunction its result pair, or a tuple pattern the tuple literal that its matcher
    * constructs when a sub-pattern changes an element. A tuple has one field per leading and trailing sub-pattern and,
    * between them, a spread of the middle pattern's output with the pattern's spread kind. The
    * fields read slots that receive the sub-patterns' outputs, listed in the order of the
    * sub-patterns. Allocate them once at the pattern site with the decision that tells whether
    * the pattern returns its input (see `RebuiltOutput`). The caller elaborates the returned
    * tuple in the scope of the pattern's type parameters.
    */
  def recordTuplePatternOutput(pattern: Pattern.Tuple | Pattern.Composition): RebuiltOutput[Tup] =
    pattern.initialData(state)
    def slot(): TempSymbol = TempSymbol(N, initErasedType = N, "element")(using owner)
    val (leading, rest) = pattern match
      case tuple: Pattern.Tuple =>
        val rest = tuple.spread.map((kind, _, trailing) => (kind, slot(), trailing.map(_ => slot())))
        (tuple.leading.map(_ => slot()), rest)
      case conjunction: Pattern.Composition =>
        // A conjunction always returns a pair, including when either operand is another conjunction.
        assert(!conjunction.polarity)
        (slot() :: slot() :: Nil, N)
    val fields = leading.iterator.map(slot => PlainFld(SimpleRef(slot)(N))) ++ rest.iterator.flatMap: (kind, middle, trailing) =>
      Iterator.single(Spd(kind, SimpleRef(middle)(N), false)) ++ trailing.iterator.map(slot => PlainFld(SimpleRef(slot)(N)))
    val slots = leading.iterator ++ rest.iterator.flatMap((_, middle, trailing) => middle :: trailing)
    val tuple = new Tup(fields.toList)(syntax.Tree.DummyTup).withLocOf(pattern)
    val output = RebuiltOutput(tuple, slots.toVector, new PatternDecision)
    state.tuplePatternOutputs.update(pattern, output)(using state.context)
    output
  /** The output that recordTuplePatternOutput gave `pattern`, if `pattern` has one.
    * A unit that matches a pattern of an imported definition gets that of the defining unit.
    */
  def tuplePatternOutput(pattern: Pattern.Tuple | Pattern.Composition): Opt[RebuiltOutput[Tup]] =
    val graph = pattern.originalData.owner
    val defining = if graph == null then this else inGraph(graph.context)
    defining.state.tuplePatternOutputs.get(pattern)(using defining)
  /** Give a record pattern the record literal that its matcher constructs where a sub-pattern
    * returns another value than its field: one immutable field per field of the pattern, which no
    * source declares. The fields read slots that receive the outputs of the sub-patterns, listed
    * in the order of the pattern's fields. Allocate them once at the pattern site, in the scope
    * of its type parameters, with the decision that tells whether the pattern returns its input
    * (see `RebuiltOutput`).
    */
  def recordRecordPatternOutput(pattern: Pattern.Record, binders: Set[VarSymbol]): Unit =
    pattern.initialData(state)
    val slots = pattern.fields.map(_ => TempSymbol(N, initErasedType = N, "field")(using owner))
    val fields = pattern.fields.lazyZip(slots).map: (entry, slot) =>
      val name = Term.Lit(syntax.Tree.StrLit(entry._1.name)).withLocOf(entry._1)
      val field = RcdField(name, SimpleRef(slot)(N))(using owner)
      // A selection of the field is resolved in the scope of the pattern, as for a written record.
      state.lexicalTypeBinders.update(field.tsym, binders)(using state.context)
      field
    val record: Rcd = Rcd(false, fields)
    record.withLocOf(pattern)
    recordLexicalBinders(record, binders)
    state.recordPatternOutputs.update(pattern, RebuiltOutput(record, slots.toVector, new PatternDecision))(using state.context)
  /** The output that recordRecordPatternOutput gave `pattern`, if `pattern` has one.
    * A unit that matches a pattern of an imported definition gets that of the defining unit.
    */
  def recordPatternOutput(pattern: Pattern.Record): Opt[RebuiltOutput[Rcd]] =
    val graph = pattern.originalData.owner
    val defining = if graph == null then this else inGraph(graph.context)
    defining.state.recordPatternOutputs.get(pattern)(using defining)
  /** Record `results` as the results of the definition of `pattern`, which this unit elaborates. */
  def recordPatternResults(pattern: PatternSymbol, results: PatternResults): Unit =
    assert(pattern.getState is owner, "The unit that defines a pattern records its results")
    results.initialData(state)
    state.patternResults.update(pattern, results)(using state.context)
  /** The results of the definition of `pattern`, which the unit of the definition records. A
    * definition elaborated under legacy resolution has none.
    */
  def patternResultsOf(pattern: PatternSymbol): Opt[PatternResults] =
    val graph = pattern.getState.newResolverState
    graph.patternResults.get(pattern)(using graph.context)
  /** Allocate the channels for a pattern parameter before elaborating its definition's body. */
  def recordPatternParameter(parameter: VarSymbol): Unit =
    assert(parameter.getState is owner, "The unit that defines a pattern records its parameters")
    def host(name: Str): TempSymbol = TempSymbol(N, initErasedType = N, name)(using owner)
    val flow = PatternParameter(host("argument"), host("result"))
    flow.initialData(state)
    state.patternParameters.update(parameter, flow)(using state.context)
  /** The values that `parameter` exchanges with its arguments, if it is a pattern parameter of a
    * pattern definition elaborated under new resolution. The parameters of the method `apply` of
    * a pattern have none: they hold pattern objects that the calls of the method supply as values.
    */
  def patternParameterOf(parameter: VarSymbol): Opt[PatternParameter] =
    val graph = parameter.getState.newResolverState
    graph.patternParameters.get(parameter)(using graph.context)
  /** Record where the record pattern `pattern` reads its fields, written where `binders` are in scope. */
  def recordPatternReads(pattern: Pattern.Record, binders: Set[VarSymbol]): Unit =
    pattern.initialData(state)
    val site = FlowSymbol.pat()(using owner)
    recordSiteBinders(site, binders)
    state.recordPatternReads.update(pattern, (site, Term.Error().withLocOf(pattern)))(using state.context)
  /** Imported definitions match their patterns in their consumers too: read through the
    * pattern's own graph, like canonical. */
  def patternReads(pattern: Pattern.Record): Opt[(FlowSymbol, Term)] =
    val graph = pattern.originalData.owner
    val defining = if graph == null then this else inGraph(graph.context)
    defining.state.recordPatternReads.get(pattern)(using defining)
  def markExplicitTypeArgument(symbol: VarSymbol): Unit =
    state.explicitTypeArguments += symbol
  def hasExplicitTypeArgument(symbol: VarSymbol): Bool =
    state.explicitTypeArguments(symbol) || source.exists(_.hasExplicitTypeArgument(symbol))
  /** Whether this constraint is new; values are keyed like inference candidates.
    * Install each constraint edge before subscribing: callback parameter/result
    * flow can revisit it immediately. Distinct instantiations retain their marks.
    */
  def addTypeConstraint(tpe: DeclaredType, value: TermShape, marks: Ls[Marks], fulfilled: Bool): Bool =
    typeConstraints.add((tpe, ShapeIdentity.key(value), marks, fulfilled))
  def hasTypeConstraint(tpe: DeclaredType, value: TermShape, marks: Ls[Marks]): Bool =
    typeConstraints((tpe, ShapeIdentity.key(value), marks, false))

/** A source scheme, or a base method interpreted in one particular overriding declaration. */
private[hkmc2] type TypeInstantiationOwner = AnyDefinitionSymbol | TypeResolution | (TermSymbol, TermSymbol)

/** One pair of call sites per spread source. Incoming alternatives share these
  * observations and the element host, so their Cartesian product is never built.
  * Publisher storage and listeners remain owned by the consuming resolution graph.
  */
private[semantics] final class IterationFlow(
    val elements: TypeResolution, val operand: TupleShape, val iterator: Term.App, val next: Term.App,
    val iteratorMember: FlowSymbol, val nextMember: FlowSymbol, val doneMember: FlowSymbol, val valueMember: FlowSymbol)

/** What resolution knows about the implicit namespaces of a reference written in `scope`
  * (see NewResolver.unresolvedRef).
  */
private[semantics] final class ImplicitNamespaces(val scope: SrcScope):
  /** The namespaces consulted for the reference, in the order in which consultation began.
    * Whether a namespace provides a candidate of the reference does not depend on why it is
    * consulted, so each is decided once (see NewResolver.consultNamespace). */
  val consulted = mutable.LinkedHashMap.empty[ModuleOrObjectSymbol, Namespace]
  /** Repeated observations must not repeat subscriptions (see NewResolver.typeNamespaces).
    * Observations include the arguments of deferred applications. Required types constrain
    * probes, whereas provided types also follow inference inputs, hence the direction flag. */
  val observedTypes = mutable.HashSet.empty[(DeclaredType, Bool)]
  val observedClasses = mutable.HashSet.empty[ClassLikeDef]
  /** Whether the reference fell back to its wildcard imports when its block was elaborated
    * because no namespace was known then. A namespace found later cannot override them. */
  var fellBack: Bool = false
  /** Whether the reference's block was elaborated, deciding between namespaces and wildcard imports. */
  var settled: Bool = false
  /** Whether the reference is the head of a constructor pattern, whose namespaces are those of
    * its scrutinees rather than of the types required of its value. */
  var scrutinized: Bool = false
  /** Diagnostic provenance indexed by candidate path. Build this only when reporting an error:
    * resolution already stores each selection in `consulted`, and compiled terms need no index. */
  def selectedOrigins: Map[Term, (ModuleOrObjectSymbol, Namespace)] =
    consulted.iterator.flatMap: (module, namespace) =>
      namespace.status.selectedPath.map(path => path -> (module, namespace))
    .toMap

/** A namespace consulted for a reference, first because `witness` names `definition`, of
  * which the namespace is the companion (if `companion` holds) or the declaring module. */
private[semantics] final class Namespace(val witness: NamespaceWitness, val definition: TypeLikeDef, val companion: Bool):
  var status: Namespace.Status = Namespace.Status.Pending

object Namespace:
  enum Status:
    /** The namespace is not defined yet. */
    case Pending
    /** The namespace provides no accessible member with the reference's name. */
    case Missing
    /** The namespace provides such a member, but no path reaches it from the reference. */
    case Inaccessible
    /** The namespace provides a candidate of the reference, reached through `path`. */
    case Selected(path: Term)
    /** The namespace provides `member`, found after the reference was settled. */
    case Late(member: BlockMemberSymbol)
    def provides: Bool = this match
      case Selected(_) | Late(_) => true
      case Pending | Missing | Inaccessible => false
    def selectedPath: Opt[Term] = this match
      case Selected(path) => S(path)
      case _ => N

/** Why a namespace was consulted for a reference. */
private[semantics] enum NamespaceWitness:
  /** A written type: required of the reference's value, or of its scrutinee. */
  case Written(tpe: Term)
  /** An instance of a class, which reaches the scrutinee of the reference's pattern at `site`. */
  case Instance(cls: ClassLikeDef, site: Opt[Loc])
  def toLoc: Opt[Loc] = this match
    case Written(tpe) => tpe.toLoc
    case Instance(cls, site) => site.orElse(cls.headerLoc)

/** Reports the named-tuple properties and writable spread copies created while resolving one block.
  * These fields have no declaration in the written block. Some exist before source-value observation
  * starts, and exposing an exported value can create more. Each needs observation in its declaring
  * scope before resolution finishes; erasure later needs the field symbols belonging to this block. */
private[semantics] final class DiscoveredFields:
  private val entries = mutable.ArrayBuffer.empty[(RecordFieldSymbol, ResolutionContext)]
  private var observer: Opt[(RecordFieldSymbol, ResolutionContext) => Unit] = N

  def add(field: RecordFieldSymbol)(using scope: ResolutionContext): Unit =
    // One declaration covers every invocation, including when a generic caller first discovers it.
    val declaration = scope.withInstances(TypeSubstitution.empty)
    // Both producers report a freshly allocated symbol on a lookup miss.
    entries += field -> declaration
    observer.foreach(_(field, declaration))

  /** Visit existing fields and those discovered during `resolve`, returning their symbols in discovery order. */
  def collect(visit: (RecordFieldSymbol, ResolutionContext) => Unit)(resolve: => Unit): Ls[RecordFieldSymbol] =
    require(observer.isEmpty, "Field discovery already has an observer for this block")
    observer = S(visit)
    try
      // Visiting an entry can create another field. add delivers it immediately, so replay only the initial range.
      (0 until entries.size).foreach: i =>
        val (field, scope) = entries(i)
        visit(field, scope)
      resolve
      entries.iterator.map(_._1).toList
    finally
      observer = N
      entries.clear()

/** Values that a virtual member can return, retaining the implementation that returned each value
  * so interface exposure can follow it in its defining scope. */
private[semantics] final case class MemberResult(member: TermDefinition, value: TermShape)
private[semantics] object MemberResult:
  given CandidateKey[MemberResult] with
    def apply(result: MemberResult)(using ResolutionContext): Any = (result.member.tsym, ShapeIdentity.key(result.value))

private[semantics] final class MemberResults extends Host[MemberResult]:
  def showDbg(using DebugPrinter): Str = "override results"

private[semantics] final class TermShapeHost extends Host[TermShape]:
  def showDbg(using DebugPrinter): Str = "instance views"
  def publish(shape: TermShape)(using ResolutionContext): Unit =
    inferenceHost.publish(shape)
  def listen(listener: ResolutionContext.Listener)(using ResolutionContext): Unit =
    subscribeToShapes(listener)

private[semantics] final class TypeDependencyHost extends Host[Set[VarSymbol]]:
  def showDbg(using DebugPrinter): Str = "type dependencies"
  def publish(binders: Set[VarSymbol])(using ResolutionContext): Unit =
    inferenceHost.publish(binders)
  def listen(listener: ShapeListener[Set[VarSymbol]])(using ResolutionContext): Unit =
    subscribeToShapes(listener)
