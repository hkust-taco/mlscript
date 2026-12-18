package hkmc2
package semantics

import scala.collection.mutable
import hkmc2.utils.*, shorthands.*
import Term.*


object ResolutionWorkspace:
  enum DependencyMode:
    case Bindings, UnguardedBindings, Instances

  /** One answer per graph path and activation. A miss may repeat a pure
    * computation. Producer identity and installed edges must live elsewhere.
    */
  final class Memo[K, V]:
    private val entries = mutable.Map.empty[(ResolutionContext, K), V]
    private[semantics] def localSize(using context: ResolutionContext): Int =
      entries.keysIterator.count(_._1 eq context)
    def get(key: K)(using context: ResolutionContext): Opt[V] = entries.get((context, key))
    def update(key: K, value: V)(using context: ResolutionContext): Unit = entries((context, key)) = value
    def getOrElseUpdate(key: K, value: => V)(using context: ResolutionContext): V =
      entries.getOrElseUpdate((context, key), value)

  /** A forward type can delay several uses in the same graph and activation.
    * Share one retry per unresolved dependency until the summary is available.
    * These subscriptions never propagate inference to an importer.
    */
  final class PendingDependencies(origin: ResolutionContext):
    private val listeners = mutable.ArrayBuffer.empty[ShapeListener[Set[VarSymbol]]]
    private val watched = mutable.Set.empty[TypeResolution]
    private val detach = mutable.ArrayBuffer.empty[() => Unit]
    private var completed = false
    def listen(listener: ShapeListener[Set[VarSymbol]]): Unit = listeners += listener
    def watch(dependency: TypeResolution)(retry: => Unit): Unit =
      if !completed && watched.add(dependency) then
        val cancel = dependency.inferenceHost(using origin).observe(_ => retry)(using origin)
        // Immediate replay can complete the search before observe returns.
        if completed then cancel() else detach += cancel
    def isPending: Bool = !completed
    def cancel(): Unit =
      completed = true
      detach.foreach(_())
      detach.clear()
      watched.clear()
      listeners.clear()
    def complete(binders: Set[VarSymbol]): Unit =
      val callbacks = listeners.toList
      cancel()
      callbacks.foreach[Unit](listener => listener(binders)(using origin))

/** Data needed only while compiling one unit. Block completion seals syntax
  * and observations, but erasure and lowering still consume the results.
  * A graph callback must obtain this workspace from the delivering context.
  * Capturing the workspace or one of its collections can keep the pass alive.
  *
  * Temporary storage also needs justification. Identify the failure or complexity
  * bound, rule out duplication, and check whether a traversal or block can own
  * the data. Review allocation and peak size as well as retained memory.
  */
private[hkmc2] final class ResolutionWorkspace(owner: Elaborator.State):
  private[hkmc2] val resolvedValues = new ResolvedValues
  private[semantics] val memberResults = mutable.Map.empty[TermSymbol, MemberResults]
  private[semantics] val discoveredFields = new DiscoveredFields
  private[semantics] val contexts = mutable.Map.empty[(ResolutionContext, TypeSubstitution), ResolutionContext]
  private[semantics] var reporter: Raise | Null = null
  private[semantics] var traceLogger: TraceLogger = TraceLogger.silent(using new DebugPrinter(S(owner)))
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
  private[semantics] val inheritedViews = mutable.Map.empty[(NewResolverState, ResolutionContext), ResolutionContext]
  // Each publisher has its own original Data object, even when its syntax
  // has value equality. Only originals owned by this block need completion.
  private[semantics] val pending = mutable.Set.empty[Publisher.Data[?]]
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
  private[semantics] val substitutions = mutable.HashMap.empty[TypeSubstitution, TypeSubstitution]
  private[semantics] val typeReferences = new DeclaredType.References(substitutions)
  private[semantics] val pendingDependencies =
    mutable.Map.empty[(ResolutionContext, TypeResolution), ResolutionWorkspace.PendingDependencies]
  import ResolutionWorkspace.*
  // A member lookup can follow shared ancestors and spread paths. Cache the
  // original receiver too so another use can supply its own diagnostic witness.
  val membersCache = new Memo[(ShapeIdentity.Key, MemberKey), (NonMarkedShape, MemberLookup)]
  // The three modes solve different equations on the same shared type DAG.
  // Only instance support can be unbounded, represented by N.
  val dependencySummaries = new Memo[(TypeResolution, DependencyMode), Opt[Set[VarSymbol]]]
  val regularTypes = new Memo[TypeResolution, Bool]
  // Several spreads can share a layout, including an empty layout whose
  // dependency graph has exponentially more paths than nodes.
  val tupleSpreadDependencies = mutable.Map.empty[(TupleProvenance, ResolutionBoundary), Bool]
  // The target of a selection that reads one of several fields that are the same member (see
  // RecordFieldAlternativesSymbol). The set of these fields identifies it.
  val alternativeFields = mutable.Map.empty[Set[RecordFieldSymbol], RecordFieldAlternativesSymbol]
