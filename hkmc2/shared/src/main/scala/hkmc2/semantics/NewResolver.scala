package hkmc2
package semantics

import scala.collection.mutable
import scala.annotation.tailrec

import hkmc2.utils.*, shorthands.*
import hkmc2.Message.MessageContext
import syntax.*
import Term.*

import Elaborator.*


/** Best-effort name, member, and call resolution, not a type checker.
  * Shape propagation helps find targets and diagnose obvious mistakes; it does
  * not prove type safety, even in strict mode. Leave complicated or expensive
  * compatibility checks to a later type-checking pass and accept those cases
  * leniently. This does not permit dropping flows: selections and ambiguity
  * detection need every possible target. Approximate complicated relationships
  * by joining their flows, even when lengths or correlations are lost.
  */
final class NewResolver(prelude: Ctx, config: Config):
  // Exported shapes and their listeners keep these operations. Only the
  // consumer delivering an event can supply its diagnostics and graph owner.
  private given (using ResolutionContext): TraceLogger = rctx.trace
  private given (using ResolutionContext): Raise = rctx.diagnosticReporter
  private given (using ResolutionContext): Elaborator.State = rctx.owner
  private val newResolution = config.language.useNewResolution
  private val unit: Term.UnitVal = Term.UnitVal()
  import ResolutionContext.Listener
  import ResolutionWorkspace.DependencyMode
  import ShapeListener.{direct, Direct}
  import hkmc2.semantics.{TupleArity as Arity}
  import ShapeObserver.{ValueListener, ProbeListener}
  
  private def appShapes(using rs: ResolutionContext) = rs.state.appShapes
  private def newShapes(using rs: ResolutionContext) = rs.state.newShapes
  private def introShapes(using rs: ResolutionContext) = rs.state.introShapes
  private def symShapes(using rs: ResolutionContext) = rs.state.symShapes
  private def declaredSymShapes(using rs: ResolutionContext) = rs.state.declaredSymShapes
  private def selfShapes(using rs: ResolutionContext) = rs.state.selfShapes
  // Tuple and record AST nodes for which we have subscribed to spread operands.
  // Each node owns its shapes and listeners. Comparing nodes by structural equality
  // would skip subscriptions for a second equal expression, leaving its listeners
  // without results; compare their identities instead.
  private def aggregateProducers(using rs: ResolutionContext) = rs.state.aggregateProducers
  private def defnShapes(using rs: ResolutionContext) = rs.state.defnShapes
  // These results carry no value flow or lexical context. Reuse one immutable
  // shape so repeated subscriptions do not manufacture distinct unit candidates.
  private lazy val unitResultShape = IntroShape(unit, N)

  /** Whether assignments can replace the value of the field that `td` defines: a mutable field (`mut val`,
    * including a mutable constructor parameter) or a record field. A record field that is not mutable gets no
    * assigned value (see `resolveFieldWrite`), but its representation gets those assigned to its mutable copies
    * (see codegen.Erasure.observations).
    */
  private[semantics] def isAssignableField(td: TermDefinition): Bool =
    (td.k is syntax.MutVal) || (td.k is syntax.RecordField)
  
  /** Interpret types through completed symbolic candidates, independently of term overloads. */
  def typeResolution(term: Term)(using rs: ResolutionContext): TypeResolution =
    TypeResolution.written(term):
      result =>
        def selectInto(symbol: TypeSymbol, publish: ShapeListener[TypeShape])(using ResolutionContext): Unit =
          term.withoutCaptures match
            case ref: NewResolvable =>
              rctx.recordResolution(ref, ref.resolvedTargets.contains(symbol))(ref.resolvedTargets ::= symbol)
            case _ => ()
          def definition(defn: Definition)(using ResolutionContext): Unit = defn match
            case cls: ClassLikeDef => publish(TypeShape.Nominal(cls))
            // Nothing admits no values. In particular, a rejected promise must
            // not contribute an unknown fulfillment alternative to catch or any.
            case alias: TypeDef if alias.sym is prelude.builtins.Nothing => publish(TypeShape.Bottom)
            case alias: TypeDef =>
              publish(TypeShape.Alias(alias.sym, alias.rhs.map(typeResolution)))
              // Validate unused annotations too, once their forward source graph
              // is complete. Interface observation uses the same gate below.
              withCanonicalType(DeclaredType(result, Map.empty, TypeSubstitution.empty, true)(N))(_ => ())
            case _ => publish(TypeShape.Abstract)
          symbol.whenDefined(definition)
        def select(symbol: TypeSymbol)(using ResolutionContext): Unit = selectInto(symbol, result.publish)
        def selectReference(symbol: TypeSymbol, shape: SymShape)(using ResolutionContext): Unit =
          val (source, instances) = shape match
            case contextual: ContextualSymShape => (contextual.source, contextual.instances)
            case source: CoreSymShape => (source, TypeSubstitution.empty)
          val bindings = source match
            case declared: DeclaredSymShape => declared.bindings.view.mapValues(captureReceiverArgument).toMap
            case _ => Map.empty[VarSymbol, TypeArgument]
          if shape.markss.isEmpty && bindings.isEmpty && instances.isEmpty then select(symbol)
          else
            // A symbol identity determines erasure, but not the environment of
            // its free binders. Keep the selected declaration at its own endpoint
            // and transport it just as a syntactic Capture transports a type.
            val base = TypeResolution.selected(result, symbol): target =>
              selectInto(symbol, target.publish)
            result.publish(TypeShape.Reference(base, shape.markss, bindings, instances))
        def reject(shape: Shape)(using ResolutionContext): Unit =
          result.fail(msg"${shape.describe.capitalize} cannot be used as a type" -> shape.toLoc :: Nil)
          result.publish(TypeShape.Abstract)
        def selectMember(member: BlockMemberSymbol)(using ResolutionContext): Unit = member.onComplete: () =>
          member.asTpe.orElse(member.asModOrObj) match
            case S(symbol) => select(symbol)
            case N =>
              result.fail(msg"${member.describe.capitalize} cannot be used as a type" -> member.headerLoc :: Nil)
              result.publish(TypeShape.Abstract)
        term match
          // Imported declarations can still contain legacy references.
          case Ref(symbol: TypeSymbol) => select(symbol)
          case Ref(member: BlockMemberSymbol) => selectMember(member)
          // Imported parent declarations can contain legacy synthesized selections.
          // Their identities were fixed by the old resolver; do not reinterpret
          // their term syntax or consult unfinished new-resolution candidates.
          case ref: (SynthSel | Sel | Resolved) => ref.legacyResolvedSym match
            case S(symbol: TypeSymbol) => select(symbol)
            case S(ctor: ClassCtorSymbol) => select(ctor.associatedCls)
            case S(member: BlockMemberSymbol) => selectMember(member)
            case _ =>
              result.fail(msg"This reference does not denote a type." -> ref.toLoc :: Nil)
              result.publish(TypeShape.Abstract)
          // An alias's lexical qualification substitutes type references; it
          // does not cross an invocation boundary. Captured function and class
          // parameters still retain their actual value-scope crossings.
          case Capture(base, _: TypeAliasSymbol) => typeResolution(base).listen(result.publish)
          case Capture(base, thru) => result.publish(TypeShape.Reference(typeResolution(base),
            EntryMark(ResolutionBoundary(thru), N, NoMarks) :: Nil, Map.empty, TypeSubstitution.empty))
          case TyApp(base, args) =>
            rctx.recordAppliedTypeArguments(base.withoutCaptures, args.length)
            result.publish(TypeShape.Applied(typeResolution(base), args.map(typeArgumentResolution)))
          case Constrained(constraints, body) =>
            constraints.foreach(_.subTerms.foreach(typeResolution))
            typeResolution(body).listen(result.publish)
          case Forall(params, outer, body) =>
            result.publish(TypeShape.Polymorphic(params.map: param =>
              TypeQuantifier(rctx.typeParameter(param.sym),
                param.lb.map(typeResolution), param.ub.map(typeResolution))
            , outer, typeResolution(body)))
          case CompType(left, right, union) =>
            val l = typeResolution(left)
            val r = typeResolution(right)
            result.publish(if union then TypeShape.Union(l, r) else TypeShape.Intersection(l, r))
            // Bare refinement keys select the public interface of the base.
            // Resolve before adding the new row to avoid self-justifying names.
            right match
              case Rcd(_, stats) if !union =>
                val references = stats.collect:
                  case field: RcdField if field.refinesMember && field.key.isDefined => field
                if references.nonEmpty then listenTypeViews(declaredType(l, Map.empty)): base =>
                  references.foreach: field =>
                    def reject(reason: Message) = result.fail(
                      msg"Cannot refine '${field.sym.nme}' because ${reason}." -> field.field.toLoc ::
                        msg"The base type is here." -> left.toLoc :: Nil)
                    base.getMember(field.key.get).visibleFrom(_ => false, reportInaccessible = false) match
                      case MemberLookup.Missing => reject(msg"the base type has no such public member")
                      // A type parameter, for example, stands for types whose members are not known here.
                      case _: MemberLookup.Unknown => reject(msg"the members of the base type are unknown")
                      case _ => ()
              case _ => ()
          case Neg(base) => result.publish(TypeShape.Negation(typeResolution(base)))
          case DynTy() => result.publish(TypeShape.Dynamic)
          case FunTy(params, ret, eff) => result.publish(TypeShape.Function(params, typeResolution(ret), eff.map(typeResolution)))
          case UnitVal() => result.publish(TypeShape.Unit)
          case _: WildcardTy => lastWords("Input and output bounds must be resolved separately")
          case SimpleRef(sym: VarSymbol) if sym.decl.exists(_.isInstanceOf[TyParam]) =>
            result.publish(rctx.typeParameter(sym))
          case Ref(sym: VarSymbol) if sym.decl.exists(_.isInstanceOf[TyParam]) =>
            result.publish(rctx.typeParameter(sym))
          case Tup(fields) => result.publish:
            TypeShape.Tuple:
              fields.map:
                case Fld(_, sign, _) => TypeShape.TupleField(typeResolution(sign), spread = false)
                case Spd(_, sign, _) => TypeShape.TupleField(typeResolution(sign), spread = true)
          case record: Rcd =>
            val fields = record.stats.collect { case field: RcdField => field }
            if fields.length != record.stats.length || fields.exists(_.key.isEmpty)
            then
              result.fail(msg"A record type requires statically named fields." -> record.toLoc :: Nil)
              result.publish(TypeShape.Abstract)
            else
              fields.foreach(_.readEffect.foreach(typeResolution))
              result.publish(TypeShape.Record(record,
                fields.reverse.distinctBy(_.key).reverse.map(field => field -> typeArgumentResolution(field.rhs))))
          // Signed numeric literals use operator applications in the syntax tree.
          // Their primitive interface is not recovered from these applications yet.
          case App(op: AnyRef_, Tup(Fld(_, Lit(_: Tree.IntLit | _: Tree.DecLit), _) :: Nil))
              if op.sym.isInstanceOf[BuiltinSymbol] && (op.sym.nme === "-" || op.sym.nme === "+") =>
            result.publish(TypeShape.Abstract)
          // Ignore undefined in annotations: `T | undefined` has the same
          // resolution candidates as T.
          case Lit(Tree.UnitLit(false)) => result.publish(TypeShape.Bottom)
          case literal: Lit =>
            // Singleton annotations retain literal values, which read no binders.
            result.recordTemplateBinders(S(Set.empty))
            listenTerm(literal)(shape => result.publish(TypeShape.Inferred(shape)))
          case Missing | Error() =>
            result.publish(TypeShape.Abstract)
          case _ => listen(term, discardMarks = true):
            case shape: SymShape => shape.sym.onComplete: () =>
              shape.sym.asTpe.orElse(shape.sym.asModOrObj) match
                case S(symbol) => selectReference(symbol, shape)
                case N => reject(shape)
            case shape: TermShape => reject(shape)

  /** Wildcard syntax never enters the proper-type graph. Forward references within
    * either bound still use the ordinary type resolver.
    */
  private def typeArgumentResolution(term: Term)(using ResolutionContext): TypeArgumentResolution = term match
    case WildcardTy(input, output) =>
      TypeArgumentResolution.Wildcard(term, input.map(typeResolution), output.map(typeResolution))
    case _ => TypeArgumentResolution.Type(typeResolution(term))

  private def interpretArgument(argument: TypeArgumentResolution, positive: Bool)
      (interpret: (TypeResolution, Bool) => DeclaredType)(using ResolutionContext): TypeArgument = argument match
    case TypeArgumentResolution.Type(resolution) => TypeArgument(interpret(resolution, !positive), interpret(resolution, positive))
    case TypeArgumentResolution.Wildcard(source, input, output) =>
      TypeArgument(input.fold(extremeType(false))(interpret(_, !positive)),
        output.fold(missingOutput(source))(interpret(_, positive)))

  /** Bind a term's explicit type argument in the caller's scope. A proper type supplies both
    * bounds unchanged, while a wildcard supplies its bounds separately. Keeping the written
    * type lets interface exposure visit even the arguments an alias drops on expansion.
    */
  private def suppliedArgument(term: Term)(using ResolutionContext): TypeArgument =
    def written(resolution: TypeResolution, positive: Bool): DeclaredType =
      DeclaredType(resolution, Map.empty, rctx.instances, positive)(N)
    typeArgumentResolution(term) match
      case TypeArgumentResolution.Type(resolution) => TypeArgument.invariant(written(resolution, true))
      case wildcard => interpretArgument(wildcard, true)(written)

  /** Register complete signatures while resolution can still publish candidates. Arrow operands
    * need their own interpretations: erasure may consume the arrows as physical parameter lists.
    */
  def registerSignature(sign: Term)(using ResolutionContext): Unit =
    typeResolution(sign).requireType()
    sign match
      case Constrained(_, body) => registerSignature(body)
      case Forall(params, _, body) =>
        params.foreach: param =>
          param.lb.foreach(registerSignature)
          param.ub.foreach(registerSignature)
        registerSignature(body)
      case FunTy(lhs, rhs, _) =>
        lhs match
          case Tup(fields) => fields.foreach(field => registerSignature(field.term))
          case single => registerSignature(single)
        registerSignature(rhs)
      case _ => ()

  /** Retain the root of an alias body even if no expression observes its
    * interface. Later consumers need the completed dependency projection and
    * regularity result for this root, including for a forward declaration. */
  def registerAlias(body: Term)(using ResolutionContext): Unit =
    val resolution = typeResolution(body)
    resolution.requireType()
    withTypeDependencies(resolution): binders =>
      if regularType(resolution) then resolution.recordAliasDependencies(binders)

  // Guard and dependency analysis inspect the declaration behind a capture;
  // its value-scope marks do not change whether it supplies a type constructor.
  private def typeApplicationTarget(base: TypeResolution)(using ResolutionContext): Opt[TypeShape] =
    @tailrec
    def loop(base: TypeResolution, seen: Set[TypeResolution]): Opt[TypeShape] =
      if seen(base) then N else base.currentShapes.toList match
        case TypeShape.Reference(inner, _, _, _) :: Nil => loop(inner, seen + base)
        case shape :: Nil => S(shape)
        case _ => N
    loop(base, Set.empty)

  /** Compute free binders on the finite source graph, not on substituted types.
    * Each edge can hide binders introduced by an alias or quantifier. Iterating
    * finite binder sets reaches a fixed point even for mutually recursive types.
    * An unresolved target is a dependency still to discover, never a closed type.
    * Valid written types have one target (validation rejects ambiguity). The
    * synthetic nodes that can receive more candidates use no ambient bindings.
    * The unguarded variant uses the same equations but stops dependencies at
    * structural constructors, to distinguish forwarding and guarding aliases.
    */
  private def typeDependencies(resolution: TypeResolution)(using ResolutionContext)
      : Either[Set[TypeResolution], Set[VarSymbol]] = typeDependencies(resolution, false)

  private def typeDependencies(resolution: TypeResolution, unguardedOnly: Bool)(using ResolutionContext)
      : Either[Set[TypeResolution], Set[VarSymbol]] =
    dependencies(resolution, if unguardedOnly then DependencyMode.UnguardedBindings else DependencyMode.Bindings).map(_.getOrElse(
      lastWords("Binding dependencies are finite: only template hosts are unbounded")))

  /** The binders whose call-site instances an observation of the type can read,
    * or N when the source graph does not fix them. These are the free binders
    * above, plus those of the references retained by the synthesized nodes: such
    * a node reads no ambient binding, but it does instantiate its retained
    * reference with the ambient instances, so the reference's own free binders
    * count (see instantiateShape). An inferred-element or omitted-argument host
    * contributes the scope of its templates (TypeResolution.templateBinders).
    */
  private def instanceDependencies(resolution: TypeResolution)(using ResolutionContext)
      : Either[Set[TypeResolution], Opt[Set[VarSymbol]]] = dependencies(resolution, DependencyMode.Instances)

  // All three queries solve the same source-graph equations, but only instance
  // support follows retained references and only guardedness stops at constructors.
  // N is the unbounded set: binding dependencies never produce it.
  private type Binders = Opt[Set[VarSymbol]]
  private def union(left: Binders, right: => Binders): Binders =
    left.flatMap(binders => right.map(binders ++ _))
  private def hide(binders: Binders, bound: Set[VarSymbol]): Binders = binders.map(_ -- bound)

  private def dependencies(resolution: TypeResolution, mode: DependencyMode)(using ResolutionContext)
      : Either[Set[TypeResolution], Binders] =
    val throughReferences = mode == DependencyMode.Instances
    val unguardedOnly = mode == DependencyMode.UnguardedBindings
    def cached(res: TypeResolution)(using ResolutionContext): Opt[Binders] =
      rctx.state.workspace.dependencySummaries.get((res, mode))
    def store(res: TypeResolution, binders: Binders)(using ResolutionContext): Unit =
      rctx.state.workspace.dependencySummaries((res, mode)) = binders
    cached(resolution) match
    case S(binders) => R(binders)
    case N =>
      val graph = mutable.LinkedHashMap.empty[TypeResolution, (Binders, Ls[(TypeResolution, Set[VarSymbol])])]
      val argumentUses = mutable.Map.empty[TypeResolution, Ls[(TypeResolution, VarSymbol, TypeResolution)]]
      val pending = mutable.Set.empty[TypeResolution]
      // Instance mode: a generic type use that omits arguments expands them to
      // holes (see omittedType) whose bounds are templates written where the
      // use is, so the use's scope counts. Whether a reference is bare or the
      // base of an application, and with how many arguments, was recorded when
      // the application was interpreted: it is intrinsic to the reference, so
      // this summary does not depend on which traversal reached the node first.
      def omitsArguments(res: TypeResolution, formals: Int)(using ResolutionContext): Bool =
        formals > 0 && rctx.appliedTypeArgumentsOf(res.source.withoutCaptures).forall(_ < formals)
      def useScope(res: TypeResolution)(using ResolutionContext): Binders = rctx.lexicalBindersOf(res.source)
      def visit(res: TypeResolution): Unit = if !graph.contains(res) then
        graph(res) = (S(Set.empty), Nil)
        cached(res) match
          case S(binders) => graph(res) = (binders, Nil)
          case N =>
            val shapes = res.currentShapes.toList
            if shapes.isEmpty then pending += res
            // A host of templates reads the binders of their scope (instance mode).
            val templates = if throughReferences then res.templateBinders else N
            var direct: Binders = templates.getOrElse(S(Set.empty))
            var edges = List.empty[(TypeResolution, Set[VarSymbol])]
            def edge(child: TypeResolution, hidden: Set[VarSymbol]): Unit =
              edges ::= child -> hidden
              visit(child)
            def child(res: TypeResolution): Unit = edge(res, Set.empty)
            // All modes discover the whole source graph. Guardedness alone
            // stops propagating dependencies across a structural constructor.
            def guardedChild(res: TypeResolution): Unit = if unguardedOnly then visit(res) else child(res)
            // Binding endpoints can share whole subgraphs. Source-node visitation
            // alone does not stop the recursive walk through their binding maps.
            // Keep this set per source node: each node needs its own dependency edges.
            val references = mutable.Set.empty[DeclaredType]
            def reference(tpe: DeclaredType): Unit = if references.add(tpe) then
              if throughReferences then
                child(tpe.resolution)
                // Reading through the instances the reference already retains
                // reads the templates written at their sites (see closure).
                direct = tpe.instances.values.foldLeft(direct)((acc, instance) => union(acc, instance.siteBinders))
              else visit(tpe.resolution)
              tpe.bindings.values.foreach(_.foreachBound(reference))
            shapes.foreach:
              case TypeShape.Parameter(symbol = symbol) => symbol match
                // A reference to an already selected instance reads the
                // templates written at its site; no ambient binding selects it.
                case instance: TypeParameterInstance if throughReferences => direct = union(direct, instance.siteBinders)
                case _ => direct = union(direct, S(Set(symbol)))
              case TypeShape.Nominal(defn) =>
                // This immutable declaration metadata belongs to the original
                // graph, even when the type was reached through an imported AST.
                // An unrecorded declaration (reported by lexicalBinders) has an
                // unknown scope. Binding dependencies must stay finite: they then
                // omit the enclosing binders, which may drop a needed binding.
                if !unguardedOnly then
                  direct = union(direct, lexicalBinders(defn.sym).orElse(if throughReferences then N else S(Set.empty)))
                if throughReferences && omitsArguments(res, defn.tparams.length) then direct = union(direct, useScope(res))
              case TypeShape.Alias(symbol, rhs) =>
                val bound = symbol.defn.get.tparams.map(_.sym).toSet
                rhs.foreach(edge(_, bound))
                if throughReferences && omitsArguments(res, bound.size) then direct = union(direct, useScope(res))
              case TypeShape.Reference(base, _, bindings, instances) =>
                edge(base, bindings.keySet)
                bindings.values.foreach(_.foreachBound(reference))
                if throughReferences then
                  direct = instances.values.foldLeft(direct)((acc, instance) => union(acc, instance.siteBinders))
              case TypeShape.Applied(base, args) =>
                child(base)
                // An alias argument contributes dependencies only if the body
                // uses its formal. Solve this with the other equations: a cycle
                // such as Loop[A] = {next: Loop[Array[A]]} has no use of A.
                typeApplicationTarget(base) match
                  case S(TypeShape.Alias(symbol, S(rhs))) =>
                    visit(rhs)
                    val formals = symbol.defn.get.tparams
                    args.zipWithIndex.foreach: (arg, index) =>
                      formals.lift(index) match
                        case S(formal) =>
                          arg.foreachType: part =>
                            visit(part)
                            argumentUses(res) = (rhs, formal.sym, part) :: argumentUses.getOrElse(res, Nil)
                        case N => arg.foreachType(child)
                  case S(TypeShape.Nominal(_)) => args.foreach(_.foreachType(guardedChild))
                  // An abstract constructor could forward an argument unchanged.
                  case _ => args.foreach(_.foreachType(child))
              case TypeShape.Tuple(fields) => fields.foreach: field =>
                if field.spread then child(field.tpe) else guardedChild(field.tpe)
              case TypeShape.Record(_, fields) => fields.foreach: (field, arg) =>
                arg.foreachType(guardedChild)
                field.readEffect.foreach(e => guardedChild(typeResolution(e)))
              case TypeShape.Function(params, result, effect) =>
                guardedChild(typeResolution(params))
                guardedChild(result)
                // An alias parameter used only in the effect must survive
                // projection even though it has no member lookup interface.
                effect.foreach(guardedChild)
              case TypeShape.Polymorphic(params, _, body) =>
                val bound = params.map(_.parameter.symbol).toSet
                params.foreach: param =>
                  param.lower.foreach(edge(_, bound))
                  param.upper.foreach(edge(_, bound))
                edge(body, bound)
              case TypeShape.Union(left, right) => child(left); child(right)
              case TypeShape.Intersection(left, right) => child(left); child(right)
              case TypeShape.Negation(base) => child(base)
              // These synthesized nodes retain their own interpreted references
              // or inference hosts; none reads the surrounding binding map.
              case TypeShape.Combined(formula) => formula.orderedAtoms.foreach(reference)
              case TypeShape.Contextual(context) => reference(context.tpe)
              case TypeShape.CapturedArgument(arg) => arg.foreachBound(reference)
              case TypeShape.Inferred(_) | _: TypeShape.ValueSource =>
                if throughReferences && templates.isEmpty then
                  lastWords(s"Template host for ${res.source.describe} must record its scope")
              case TypeShape.Unit | TypeShape.Dynamic | TypeShape.Abstract | TypeShape.Top | TypeShape.Bottom => ()
            graph(res) = (direct, edges)
      visit(resolution)
      if pending.nonEmpty then L(pending.toSet) else
        val dependencies = mutable.Map.from(graph.iterator.map((res, node) => res -> node._1))
        var changed = true
        while changed do
          changed = false
          graph.foreach: (res, node) =>
            val direct = argumentUses.getOrElse(res, Nil).foldLeft(node._1): (acc, use) =>
              // An unbounded body may use the formal.
              if dependencies(use._1).forall(_(use._2)) then union(acc, dependencies(use._3)) else acc
            val next = node._2.foldLeft(direct): (acc, edge) =>
              union(acc, hide(dependencies(edge._1), edge._2))
            if next != dependencies(res) then
              dependencies(res) = next
              changed = true
        dependencies.foreach((res, binders) => store(res, binders))
        R(dependencies(resolution))

  /** Visit the immediate components of a resolved type as written, including alias bodies,
    * explicit arguments and both bounds of wildcards. A formal parameter is a leaf.
    */
  private[semantics] def foreachTypeComponent(shape: TypeShape)(visit: TypeResolution => Unit)(using ResolutionContext): Unit = shape match
    case TypeShape.Alias(_, rhs) => rhs.foreach(visit)
    case TypeShape.Reference(base, _, _, _) => visit(base)
    case TypeShape.Applied(base, args) => visit(base); args.foreach(_.foreachType(visit))
    case TypeShape.Tuple(fields) => fields.foreach(field => visit(field.tpe))
    case TypeShape.Record(_, fields) => fields.foreach: (field, arg) =>
      arg.foreachType(visit)
      field.readEffect.foreach(e => visit(typeResolution(e)))
    case TypeShape.Function(params, result, effect) =>
      visit(typeResolution(params))
      visit(result)
      effect.foreach(visit)
    case TypeShape.Polymorphic(params, _, body) =>
      params.foreach: param =>
        param.lower.foreach(visit)
        param.upper.foreach(visit)
      visit(body)
    case TypeShape.Union(left, right) => visit(left); visit(right)
    case TypeShape.Intersection(left, right) => visit(left); visit(right)
    case TypeShape.Negation(base) => visit(base)
    case TypeShape.Combined(formula) => formula.orderedAtoms.foreach(atom => visit(atom.resolution))
    case TypeShape.Contextual(reference) => visit(reference.tpe.resolution)
    case TypeShape.CapturedArgument(arg) => arg.foreachBound(tpe => visit(tpe.resolution))
    case _ => ()

  /** Check guarded recursion and substitutions on the finite source graph, before observing
    * structural children can generate an unbounded sequence of environments.
    * Edges connect original formal parameters, and record whether their argument
    * puts the source formal underneath a non-Boolean constructor. A growing edge
    * is forbidden only when its destination can reach its source: constants and
    * resets break dependency cycles, while permutations do not add constructors.
    * Alias and Boolean reduction is shared with ordinary argument interpretation.
    * This is a conservative sufficient condition, not an exact regularity test:
    * argument-part selection and absorption across recursive steps can make a
    * rejected cycle finite. Do not describe rejection as proof of non-regularity.
    */
  private def regularType(root: TypeResolution)(using ResolutionContext): Bool = rctx.state.workspace.regularTypes.get(root) match
    case S(result) => result
    case N =>
      val visited = mutable.LinkedHashSet.empty[TypeResolution]
      val applications = mutable.ArrayBuffer.empty[(TypeResolution, TypeAliasSymbol, TypeResolution, Ls[TypeArgumentResolution])]
      def alias(base: TypeResolution): Opt[(TypeAliasSymbol, TypeResolution)] =
        typeApplicationTarget(base) match
          case S(TypeShape.Alias(symbol, S(rhs))) => S(symbol -> rhs)
          case _ => N
      def visit(res: TypeResolution): Unit = if visited.add(res) then
        res.currentShapes.foreachGrowing: shape =>
          shape match
            case TypeShape.Applied(base, args) => alias(base).foreach: (symbol, rhs) =>
              applications += ((res, symbol, rhs, args))
            case _ => ()
          foreachTypeComponent(shape)(visit)
      visit(root)
      // Check source cycles before substitution or Boolean normalization can
      // hide an unguarded occurrence. Alias applications are transparent, but
      // their arguments are followed only through unguarded formal uses:
      // Id[Loop] is unguarded, whereas RecordWrapper[Loop] can be guarded.
      val checked = mutable.Set.empty[TypeResolution]
      var guarded = true
      def checkGuarded(res: TypeResolution, path: Ls[TypeResolution]): Unit =
        if path.contains(res) then
          val cycle = res :: path.takeWhile(_ != res)
          cycle.iterator.flatMap(node => node.currentShapes.collect:
            case TypeShape.Alias(symbol, S(rhs)) => (node, symbol, rhs)
          ).nextOption().foreach: (reference, symbol, rhs) =>
            guarded = false
            rhs.fail(msg"Unguarded recursive type alias '${symbol.nme}'." -> reference.source.toLoc ::
              (msg"Recursive references must pass through a record, tuple, function, or nominal type." -> symbol.toLoc) :: Nil)
        else if checked.add(res) then
          val next = res :: path
          def follow(child: TypeResolution): Unit = checkGuarded(child, next)
          res.currentShapes.foreachGrowing:
            case TypeShape.Alias(_, rhs) => rhs.foreach(follow)
            case TypeShape.Reference(base, _, _, _) => follow(base)
            case TypeShape.Applied(base, args) =>
              follow(base)
              typeApplicationTarget(base) match
                case S(TypeShape.Alias(symbol, S(rhs))) =>
                  val uses = typeDependencies(rhs, true) match
                    case R(binders) => binders
                    case L(_) => lastWords("Guardedness requires a completed source dependency graph")
                  symbol.defn.get.tparams.zip(args).foreach: (formal, argument) =>
                    if uses(formal.sym) then argument.foreachType(follow)
                case S(TypeShape.Nominal(_)) => ()
                case _ => args.foreach(_.foreachType(follow))
            case TypeShape.Union(left, right) => follow(left); follow(right)
            // A spread splices its operand into this tuple; it does not place
            // that operand under a tuple field that could guard recursion.
            case TypeShape.Tuple(fields) => fields.filter(_.spread).foreach(field => follow(field.tpe))
            case TypeShape.Intersection(left, right) => follow(left); follow(right)
            case TypeShape.Negation(base) => follow(base)
            case TypeShape.Polymorphic(params, _, body) =>
              params.foreach: param =>
                param.lower.foreach(follow)
                param.upper.foreach(follow)
              follow(body)
            case TypeShape.Combined(formula) => formula.orderedAtoms.foreach(atom => follow(atom.resolution))
            case TypeShape.Contextual(reference) => follow(reference.tpe.resolution)
            case TypeShape.CapturedArgument(arg) => arg.foreachBound(tpe => follow(tpe.resolution))
            case _ => ()
      // Structural children start fresh paths, so every cycle is checked even
      // when an enclosing interface guards the use of an invalid alias.
      visited.foreach(checkGuarded(_, Nil))
      if !guarded then
        rctx.state.workspace.regularTypes(root) = false
        return false
      def dependencies(res: TypeResolution): Set[VarSymbol] = typeDependencies(res) match
        case R(binders) => binders
        case L(_) => lastWords("Regularity requires a completed source dependency graph")
      def uses(tpe: DeclaredType, wrapped: Bool, seen: Set[DeclaredType], aliases: Set[TypeAliasSymbol]): Set[(VarSymbol, Bool)] =
        if seen(tpe) then Set.empty else
          val next = seen + tpe
          def bound(symbol: VarSymbol, inside: Bool): Set[(VarSymbol, Bool)] = tpe.bindings.get(symbol) match
            case S(argument) => uses(argument.at(tpe.positive), inside, next, aliases)
            case N => Set(symbol -> inside)
          tpe.shapes match
          case TypeShape.Parameter(symbol = symbol) :: Nil => bound(symbol, wrapped)
          case TypeShape.Combined(formula) :: Nil => formula.atoms.flatMap(uses(_, wrapped, next, aliases))
          case TypeShape.Contextual(reference) :: Nil => uses(reference.tpe, wrapped, next, aliases)
          case TypeShape.CapturedArgument(arg) :: Nil => uses(arg.input, wrapped, next, aliases) ++ uses(arg.output, wrapped, next, aliases)
          case TypeShape.Applied(base, args) :: Nil => alias(base) match
            case S((symbol, rhs)) if !aliases(symbol) =>
              // Constructor analysis ignores scope crossings, but still follows
              // the alias's substitution. The guard bounds body expansion;
              // substitution values are finite immutable reference DAGs.
              val substitutions = aliasBindings(tpe, typeApplication(args, tpe), symbol.defn.get.tparams, tpe.positive)
              uses(declaredType(rhs, substitutions, tpe.positive), wrapped, next, aliases + symbol)
            case S(_) => dependencies(tpe.resolution).flatMap(bound(_, wrapped))
            case N => dependencies(tpe.resolution).flatMap(bound(_, true))
          case _ => dependencies(tpe.resolution).flatMap(bound(_, true))
      val edges = applications.toList.flatMap: (source, symbol, rhs, args) =>
        symbol.defn.get.tparams.zip(args).flatMap: (formal, argument) =>
          if !dependencies(rhs)(formal.sym) then Nil
          else
            def occurrences(tpe: DeclaredType) = uses(tpe, false, Set.empty, Set.empty)
            val origins = argument match
              case TypeArgumentResolution.Type(resolution) => occurrences(declaredType(resolution, Map.empty))
              case _: TypeArgumentResolution.Wildcard =>
                val parts = interpretArgument(argument, true)((part, positive) => declaredType(part, Map.empty, positive))
                occurrences(parts.input) ++ occurrences(parts.output)
            origins.toList.map:
              case (origin, growing) => (origin, formal.sym, growing, source, symbol)
      val successors = edges.groupMap(_._1)(_._2)
      def reaches(current: VarSymbol, target: VarSymbol, seen: Set[VarSymbol]): Bool =
        current == target || (!seen(current) && successors.getOrElse(current, Nil).exists(reaches(_, target, seen + current)))
      val invalid = edges.filter: (origin, target, growing, _, _) =>
        growing && reaches(target, origin, Set.empty)
      invalid.foreach: (_, formal, _, source, symbol) =>
        source.fail(msg"Recursive type '${symbol.nme}' is not supported by the current regularity check." -> source.source.toLoc ::
          (msg"Type parameter '${formal.nme}' occurs under a type constructor on a recursive dependency cycle." -> formal.toLoc) :: Nil)
      val result = invalid.isEmpty
      // Failure belongs to this reachable graph, not to unrelated children in
      // it. A later root may observe a regular subgraph of a rejected alias.
      rctx.state.workspace.regularTypes(root) = result
      result

  /** Wait for the source graph before observing a substituted interface. The
    * retained environment is projected only after every forward dependency has
    * a target. Subscriptions and completed summaries are shared by source node;
    * callbacks and their hosts remain private to each consuming inference graph.
    */
  private def withCanonicalType(tpe: DeclaredType)(listener: ShapeListener[DeclaredType])(using ResolutionContext): Unit =
    withTypeDependencies(tpe.resolution): binders =>
      if regularType(tpe.resolution) then
        val normalized = if tpe.interpretation.nonEmpty then tpe else
          declaredType(tpe.resolution, tpe.bindings.filter((symbol, _) => binders(symbol)), tpe.positive)
        val observed = inheritNamespaces(normalized, tpe.namespaces)
        listener(observed.instantiate(tpe.instances).withOrigin(tpe.origin))

  /** Discover binders without normalizing the type. Parent annotations must
    * receive their bindings at the original lexical endpoint: normalization
    * can move captures into references with their own closed environments.
    */
  private def withTypeDependencies(resolution: TypeResolution)(listener: ShapeListener[Set[VarSymbol]])
      (using ResolutionContext): Unit =
    typeDependencies(resolution) match
      case R(binders) => listener(binders)
      case L(_) =>
        val origin = rctx
        val key = (origin, resolution)
        rctx.state.workspace.pendingDependencies.get(key) match
          case S(pending) => pending.listen(listener)
          case N =>
            val pending = new ResolutionWorkspace.PendingDependencies(origin)
            rctx.state.workspace.pendingDependencies(key) = pending
            pending.listen(listener)
            def retry(): Unit = if pending.isPending then
              typeDependencies(resolution)(using origin) match
                case R(binders) =>
                  origin.state.workspace.pendingDependencies.remove(key)
                  pending.complete(binders)
                case L(unresolved) => unresolved.foreach: dependency =>
                  pending.watch(dependency)(retry())
            retry()

  /** Substitute a bound parameter before storing an argument. Otherwise recursive
    * interfaces such as Tree[A] = Node[A] | Empty would accumulate equivalent
    * A-to-A environments every time a recursive field is selected.
    */
  private[semantics] def declaredType(resolution: TypeResolution, bindings: Map[VarSymbol, TypeArgument])(using ResolutionContext): DeclaredType =
    declaredType(resolution, bindings, true)

  private def declaredType(resolution: TypeResolution, bindings: Map[VarSymbol, TypeArgument], positive: Bool)
      (using ResolutionContext): DeclaredType =
    declaredType(resolution, bindings, positive, Set.empty)

  /** `expanding` are the aliases whose bodies this normalization interprets on behalf of an
    * enclosing expansion: normalization does not expand them again (see typeFormula). */
  private def declaredType(resolution: TypeResolution, bindings: Map[VarSymbol, TypeArgument], positive: Bool,
      expanding: Set[TypeAliasSymbol])(using ResolutionContext): DeclaredType =
    // Splitting each argument visits both polarities. Share work within this
    // traversal so nested alias applications do not repeatedly normalize the
    // same source and environment along an exponential number of paths.
    val normalized = mutable.Map.empty[(TypeResolution, Map[VarSymbol, TypeArgument], Set[TypeAliasSymbol], Bool), DeclaredType]
    def loop(resolution: TypeResolution, bindings: Map[VarSymbol, TypeArgument], aliases: Set[TypeAliasSymbol], positive: Bool): DeclaredType =
      normalized.getOrElseUpdate((resolution, bindings, aliases, positive),
        interpret(resolution, bindings, aliases, positive))
    def interpret(resolution: TypeResolution, bindings: Map[VarSymbol, TypeArgument], aliases: Set[TypeAliasSymbol], positive: Bool): DeclaredType =
      def relevant: Map[VarSymbol, TypeArgument] = if bindings.isEmpty then bindings else typeDependencies(resolution) match
        case R(binders) => bindings.filter((symbol, _) => binders(symbol))
        case L(_) => bindings
      def retain: DeclaredType = DeclaredType(resolution, relevant, TypeSubstitution.empty, positive)(N)
      resolution.currentShapes.toList match
        case TypeShape.Parameter(symbol = symbol) :: Nil if bindings.contains(symbol) => bindings(symbol).at(positive)
        case (reference: TypeShape.Reference) :: Nil =>
          transportType(loop(reference.base, bindings ++ reference.bindings, aliases, positive)
            .instantiate(reference.instances), reference.marks)
        case TypeShape.Union(left, right) :: Nil =>
          combinedType(resolution, loop(left, bindings, aliases, positive), loop(right, bindings, aliases, positive), true, aliases)
        case TypeShape.Intersection(left, right) :: Nil =>
          combinedType(resolution, loop(left, bindings, aliases, positive), loop(right, bindings, aliases, positive), false, aliases)
        case TypeShape.Applied(base, arguments) :: Nil =>
          def applyAlias(base: DeclaredType, arguments: => TypeApplication, seen: Set[TypeResolution]): Opt[DeclaredType] =
            lazy val supplied = arguments
            if seen(base.resolution) then N else base.shapes match
              case TypeShape.Alias(symbol, S(rhs)) :: Nil if !aliases(symbol) =>
                val parameters = symbol.defn.get.tparams
                if supplied.arguments.length > parameters.length then N else
                  // Omitted formals use the same source holes as deferred
                  // interpretation. Retaining a partial forwarding application
                  // would nest its environment at each recursive projection.
                  val result = loop(rhs, aliasBindings(base, supplied, parameters, positive), aliases + symbol, positive)
                  S(aliasNamespaces(result, symbol.defn.get, NamespaceWitness.Written(resolution.source)))
              case TypeShape.Contextual(reference) :: Nil =>
                // Use exactly the interpreter's application rule: move caller
                // arguments to the template endpoint, substitute there, then
                // transport the result back. A wildcard exit followed by entry
                // is not cancelled; transportType retains its ordinary marks.
                applyAlias(reference.tpe.instantiate(base.instances).withOrigin(base.origin),
                  supplied.move(inverseMarks(reference.marks)), seen + base.resolution)
                  .map(transportType(_, reference.marks))
              case _ => N
          // Reduce arguments in their caller environment before binding formals.
          // The alias guard grows only on body expansion, so nested Identity
          // applications reduce while unproductive recursive aliases stop.
          lazy val supplied = TypeApplication(arguments.map: res =>
            appliedTypeArgument(res, N)((part, occurrence) => loop(part, bindings, aliases, occurrence)))
          applyAlias(loop(base, bindings, aliases, positive), supplied, Set.empty).getOrElse(retain)
        case _ => retain
    loop(resolution, bindings, expanding, positive)

  /** Preserve both occurrences of an unqualified argument before substitution
    * can select either bound. Applications compose these with their polarity;
    * aliasBindings also accounts for the alias body's local substitution scope.
    */
  private[semantics] def declaredArgument(resolution: TypeArgumentResolution, context: DeclaredType, positive: Bool)
      (using ResolutionContext): TypeArgument =
    withOutputOrigin(interpretArgument(resolution, positive)(argumentPart(context)), context.origin)

  private def argumentPart(context: DeclaredType)(part: TypeResolution, polarity: Bool)(using ResolutionContext): DeclaredType =
    declaredType(part, context.bindings, polarity).instantiate(context.instances)

  private def withOutputOrigin(parts: TypeArgument, origin: Opt[TypeInterfaceReason]): TypeArgument =
    if origin.isEmpty then parts else TypeArgument(parts.input, parts.output.withOrigin(origin))

  /** Split a field before substitution selects either endpoint. Flipping an already substituted read type
    * cannot recover its write type: mut {f: A} under A = in S out T has input S and output T.
    * The enclosing polarity also applies inside explicit bounds and function types.
    */
  private def declaredField(resolution: TypeArgumentResolution, context: DeclaredType, mutable: Bool)
      (using ResolutionContext): TypeArgument =
    val argument = declaredArgument(resolution, context, context.positive)
    if mutable then argument else TypeArgument(extremeType(false), argument.output)

  /** Normalize Boolean combinations without observing an atom's candidates.
    * Transport distributes over components using the ordinary transportType
    * operation; no exit/entry cancellation is introduced by normalization.
    * The aliases in `expanding` already have their bodies interpreted by an enclosing
    * expansion, and remain atoms.
    */
  private def typeFormula(tpe: DeclaredType, expanding: Set[TypeAliasSymbol])(using ResolutionContext): TypeFormula[DeclaredType] =
    tpe.shapes match
      case (parameter: TypeShape.Parameter) :: Nil if !tpe.bindings.contains(parameter.symbol) =>
        // Different written occurrences of A are the same lattice atom. Limit
        // this canonicalization to combinations, so ordinary annotation and
        // storage references retain their precise diagnostic source location.
        val canonical = parameterType(parameter).withPolarity(tpe.positive).withOrigin(tpe.origin).instantiate(tpe.instances)
        TypeFormula.atom(tpe.namespaces.fold(canonical)(canonical.withNamespaces))
      case TypeShape.Combined(formula) :: Nil =>
        formula.map(atom => inheritNamespaces(atom.instantiate(tpe.instances), tpe.namespaces))
      case TypeShape.Contextual(reference) :: Nil =>
        typeFormula(reference.tpe.instantiate(tpe.instances).withOrigin(tpe.origin), expanding).map: atom =>
          val moved = transportType(atom, reference.marks)
          inheritNamespaces(moved, tpe.namespaces)
      case TypeShape.Alias(symbol, _) :: Nil if symbol is prelude.builtins.Any => TypeFormula.top
      case TypeShape.Alias(symbol, S(rhs)) :: Nil if symbol.defn.exists(_.tparams.isEmpty) && !expanding(symbol) =>
        // Recognize aliases of the lattice identities without replacing the
        // written witness of an alias whose body still contributes an atom.
        // Normalization otherwise retains unapplied aliases as atoms, so this is the
        // only expansion of their bodies: the body of an unguarded recursive alias
        // (which regularType rejects) reaches the alias again, which stays an atom.
        val inner = expanding + symbol
        val body = declaredType(rhs, aliasBindings(tpe, noTypeArguments, Nil, tpe.positive), tpe.positive, inner)
        val formula = typeFormula(body, inner)
        if formula.orderedAtoms.isEmpty then formula else TypeFormula.atom(tpe)
      case TypeShape.Top :: Nil => TypeFormula.top
      case TypeShape.Bottom :: Nil => TypeFormula.bottom
      case _ => TypeFormula.atom(tpe)

  /** An alias contributes only its own priority step. Its body remains the
    * type on which lookup continues, so no parallel graph of fallback targets
    * or namespace-only dependencies is necessary.
    */
  private def aliasNamespaces(tpe: DeclaredType, alias: TypeDef, witness: NamespaceWitness)
      (using ResolutionContext): DeclaredType =
    if ownNamespaces(alias).isEmpty then tpe else
      tpe.withNamespaces(tpe.namespaces.fold(TypeNamespaces.single(alias.sym, witness))(_.through(alias.sym, witness)))

  private def inheritNamespaces(tpe: DeclaredType, outer: Opt[TypeNamespaces])(using ResolutionContext): DeclaredType =
    outer.fold(tpe): namespaces =>
      tpe.withNamespaces(tpe.namespaces.fold(namespaces)(_.precededBy(namespaces)))

  /** `expanding` are the aliases whose bodies enclose the combination (see typeFormula). */
  private def combinedType(source: TypeResolution, left: DeclaredType, right: DeclaredType, union: Bool,
      expanding: Set[TypeAliasSymbol])(using ResolutionContext): DeclaredType =
    val lhs = typeFormula(left, expanding)
    val rhs = typeFormula(right, expanding)
    val formula = if union then lhs.union(rhs) else lhs.intersection(rhs)
    if formula.clauses.isEmpty then extremeType(false)
    else if formula.clauses.contains(Set.empty) then
      // A top operand can explain a top result after Boolean normalization has
      // erased its atom. Do not blame an opaque operand when a union/intersection
      // instead simplifies to a more precise type that still has an interface.
      val witness = (if lhs.clauses.contains(Set.empty) then left.origin else N)
        .orElse(if rhs.clauses.contains(Set.empty) then right.origin else N)
      extremeType(true).withOrigin(witness.orElse(S(TypeInterfaceReason.Unrestricted(source.source))))
    else
      if formula.clauses.size == 1 && formula.orderedAtoms.size == 1 then formula.orderedAtoms.head
      else
        // Keyed by its formula alone, the combination is shared by every use of the same atoms.
        TypeResolution.synthesized(TypeShape.Combined(formula))

  private def declaredType(resolution: TypeResolution, context: DeclaredType)(using ResolutionContext): DeclaredType =
    declaredType(resolution, context.bindings, context.positive).instantiate(context.instances).withOrigin(context.origin)

  private def instanceType(instance: TypeParameterInstance)(using ResolutionContext): DeclaredType =
    parameterType(rctx.typeParameter(instance))

  private def parameterType(parameter: TypeShape.Parameter)(using ResolutionContext): DeclaredType =
    TypeResolution.parameter(parameter)

  /** Bind a qualified type member to its receiver's particular type argument. For
    * `family.Element` with `type Element = T`, the argument for `T` stays fixed wherever
    * `family.Element` appears. Reads use its output bound and writes use its input bound.
    */
  private def captureReceiverArgument(argument: TypeArgument)(using ResolutionContext): TypeArgument =
    if argument.input == argument.output then argument else
      TypeArgument.invariant(TypeResolution.synthesized(TypeShape.CapturedArgument(argument)))

  private def extremeType(top: Bool)(using ResolutionContext): DeclaredType =
    TypeResolution.extreme(top)

  private def missingOutput(source: Term)(using ResolutionContext): DeclaredType =
    extremeType(true).withOrigin(S(TypeInterfaceReason.MissingOutput(source)))

  /** Apply the declaration variance of `parameter` to a plain argument (see variantArguments).
    * The argument has already been interpreted in both polarities; declaration variance keeps
    * the appropriate endpoint and supplies an extreme for the unused one.
    */
  private[semantics] def argumentType(argument: TypeArgument, parameter: TyParam, source: Term)(using ResolutionContext): TypeArgument =
    parameter.vce match
      case N => argument
      case S(true) => TypeArgument(extremeType(false), argument.output)
      case S(false) => TypeArgument(argument.input, extremeType(true).withOrigin(
        S(TypeInterfaceReason.ContravariantParameter(parameter, source))))

  private def effectiveBindings(tpe: DeclaredType)(using ResolutionContext): Map[VarSymbol, TypeArgument] =
    tpe.instances.map((parameter, instance) => parameter -> TypeArgument.invariant(instanceType(instance))) ++
      tpe.bindings.map((parameter, bound) => parameter -> bound.instantiate(tpe.instances))

  /** A parameterless generic declaration returns a polymorphic value. Keep its
    * binders around the annotation until the value's interface is observed.
    */
  private def quantifiedType(tpe: DeclaredType, parameters: Ls[VarSymbol])(using ResolutionContext): DeclaredType =
    if parameters.isEmpty then tpe else
      declaredType(TypeResolution.quantified(tpe.resolution, parameters), tpe)

  private def typeViews(using rs: ResolutionContext) = rs.state.typeViews
  /** Save both interpretations before traversing the template reference. Each
    * interpretation is itself an input/output argument pair, interpreted in the
    * caller's scope. Applications choose their polarity before applying variance;
    * aliasBindings reorients new formals for lookup inside the alias body without
    * changing the bindings of captured enclosing parameters.
    *
    * Supplied arguments belong to the application scope and move back to the
    * template's endpoint before substitution. Omitted arguments instead belong
    * to the source type reference: all views must read and constrain their shared
    * host in that same scope. Rebasing an omitted host with each observation's
    * path would reinterpret its bounds in unrelated callers' lexical scopes.
    *
    * `source` retains the written argument for diagnostics and for deciding whether
    * its `in`/`out` modifiers override declaration variance (see variantArguments).
    */
  private case class AppliedTypeArgument(source: TypeArgumentResolution, negative: TypeArgument, positive: TypeArgument):
    def at(polarity: Bool): TypeArgument = if polarity then positive else negative
    def move(marks: Ls[Marks])(using ResolutionContext): AppliedTypeArgument =
      AppliedTypeArgument(source, negative.map(transportType(_, marks)), positive.map(transportType(_, marks)))

  /** An argument interpreted in both caller polarities, as written at `res`. */
  private def appliedTypeArgument(res: TypeArgumentResolution, origin: Opt[TypeInterfaceReason])
      (interpret: (TypeResolution, Bool) => DeclaredType)(using ResolutionContext): AppliedTypeArgument =
    val negative = interpretArgument(res, false)(interpret)
    // A plain argument uses the same two endpoints in reverse order. Normalize
    // each polarity once, then attach the diagnostic witness to each read.
    // A wildcard can name different types for its input and output.
    val positive = res match
      case TypeArgumentResolution.Type(_) => negative.swap
      case _: TypeArgumentResolution.Wildcard => interpretArgument(res, true)(interpret)
    AppliedTypeArgument(res, withOutputOrigin(negative, origin), withOutputOrigin(positive, origin))

  private case class TypeApplication(arguments: Ls[AppliedTypeArgument]):
    def move(marks: Ls[Marks])(using ResolutionContext): TypeApplication =
      TypeApplication(arguments.map(_.move(marks)))
  private val noTypeArguments = TypeApplication(Nil)

  private def typeApplication(arguments: Ls[TypeArgumentResolution], context: DeclaredType)(using ResolutionContext): TypeApplication =
    TypeApplication(arguments.map(res => appliedTypeArgument(res, context.origin)(argumentPart(context))))

  /** A step of the interpretation of a type applied to arguments, which the type interpreters
    * share: `tpe` applied to `args` is what the interpreted type denotes. `marks` are the scope
    * entries that the step crosses, across which it moved the arguments (see
    * TypeShape.Contextual), and `alias` is the alias whose body the step expands.
    */
  private case class TypeReduction(tpe: DeclaredType, args: TypeApplication, marks: Ls[Marks], alias: Opt[TypeDef])

  /** Interpret `shape` of `current`, applied to `args`, if it only leads to another type: a
    * reference, a contextual reference, an application, an alias with a body, or a bound
    * parameter. The interpreters handle the other shapes, such as their structural leaves.
    */
  private def reduceType(current: DeclaredType, args: TypeApplication, shape: TypeShape)
      (using ResolutionContext): Opt[TypeReduction] = shape match
    case reference: TypeShape.Reference => S(TypeReduction(referenceType(reference, current), args, Nil, N))
    case TypeShape.Contextual(reference) =>
      S(TypeReduction(reference.tpe.instantiate(current.instances).withOrigin(current.origin),
        args.move(inverseMarks(reference.marks)), reference.marks, N))
    case TypeShape.Applied(base, params) =>
      S(TypeReduction(declaredType(base, current), typeApplication(params, current), Nil, N))
    case TypeShape.Alias(symbol, S(rhs)) =>
      val alias = symbol.defn.get
      S(TypeReduction(declaredType(rhs, aliasBindings(current, args, alias.tparams, current.positive), current.positive),
        noTypeArguments, Nil, S(alias)))
    case TypeShape.Parameter(symbol = symbol) if current.bindings.contains(symbol) =>
      S(TypeReduction(current.bindings(symbol).instantiate(current.instances).at(current.positive),
        noTypeArguments, Nil, N))
    case _ => N

  /** Visit the inference holes introduced by missing arguments at this written type use. */
  private[semantics] def foreachOmittedArgument(use: TypeResolution, shape: TypeShape)
      (visit: (TyParam, DeclaredType) => Unit)(using ResolutionContext): Unit =
    val params = shape match
      case TypeShape.Nominal(cls) => cls.tparams
      case TypeShape.Alias(symbol, _) => symbol.defn.map(_.tparams).getOrElse(Nil)
      case _ => Nil
    if params.nonEmpty then
      val supplied = rctx.appliedTypeArgumentsOf(use.source.withoutCaptures).getOrElse(0)
      params.drop(supplied).foreach(param => visit(param, TypeResolution.omitted(use, param.sym)))

  private def omittedArgument(source: DeclaredType, parameter: TyParam)(using ResolutionContext): TypeArgument =
    TypeArgument.invariant(TypeResolution.omitted(source.resolution, parameter.sym).instantiate(source.instances))

  /** The arguments of `application` for `parameters`, with the declaration variance of each
    * parameter applied to them. A plain written argument, such as `Item` in `Box[Item]` where
    * `Box` declares `out T`, becomes `in Nothing out Item` (see argumentType), and so does an
    * omitted argument. A written wildcard, which has `in`/`out` modifiers, keeps the bounds
    * written: they override the declaration. This decides on the argument as written, since
    * the interpretation of `Item` in both polarities is the same pair as that of `in Item out Item`.
    */
  private def variantArguments(source: DeclaredType, application: TypeApplication, parameters: Ls[TyParam], positive: Bool)
      (using ResolutionContext): Ls[TypeArgument] =
    parameters.iterator.zipWithIndex
      .map: (parameter, index) =>
        application.arguments.lift(index) match
        case S(argument) if argument.source.isInstanceOf[TypeArgumentResolution.Wildcard] => argument.at(positive)
        case S(argument) => argumentType(argument.at(positive), parameter, argument.source.source)
        case N => argumentType(omittedArgument(source, parameter), parameter, source.resolution.source)
      .toList

  /** Interpret arguments in the caller's polarity, but select their bounds
    * relative to the alias body. The body retains the caller's polarity for its
    * captured binders; reverse the new formal bindings under a negative caller
    * so the enclosing domain does not also reverse which bound they select.
    * Thus `Source[in Nothing out A]` still reads A from `{item: T}` under a
    * domain. Both declaration variance and written bounds use this same rule.
    */
  private def aliasBindings(source: DeclaredType, arguments: TypeApplication, parameters: Ls[TyParam], positive: Bool)
      (using ResolutionContext): Map[VarSymbol, TypeArgument] =
    effectiveBindings(source) ++ parameters.lazyZip(variantArguments(source, arguments, parameters, positive)).map: (parameter, bound) =>
      parameter.sym -> (if positive then bound else bound.swap)

  /** Visit the immediate components of a declared type in their scopes. These include
    * explicit arguments, inferred arguments, and any actual type already bound to a formal.
    * Visiting an alias's arguments and body separately keeps recursive types finite.
    */
  private[semantics] def foreachInterfaceComponent(tpe: DeclaredType, shape: TypeShape)
      (visit: (DeclaredType, Ls[Marks]) => Unit)(using ResolutionContext): Unit =
    foreachOmittedArgument(tpe.resolution, shape)((_, hole) => visit(hole.instantiate(tpe.instances), Nil))
    // declaredType normalizes alias applications. Keep a reference to the written occurrence.
    def children(outer: DeclaredType): Unit = foreachTypeComponent(shape): res =>
      visit(DeclaredType(res, outer.bindings, outer.instances, outer.positive)(outer.origin), Nil)
    shape match
      case ref: TypeShape.Reference =>
        visit(DeclaredType(ref.base, tpe.bindings ++ ref.bindings,
          tpe.instances.withOverrides(ref.instances), tpe.positive)(tpe.origin), ref.marks)
      case TypeShape.Contextual(ref) => visit(ref.tpe.instantiate(tpe.instances), ref.marks)
      case TypeShape.CapturedArgument(arg) => arg.foreachBound(bound => visit(bound.instantiate(tpe.instances), Nil))
      case TypeShape.Combined(formula) => formula.orderedAtoms.foreach(atom => visit(atom.instantiate(tpe.instances), Nil))
      case TypeShape.Parameter(symbol = sym) =>
        // Either bound can name a class or an omitted argument in the exposed interface.
        tpe.bindings.get(sym).foreach(_.foreachBound(bound => visit(bound.instantiate(tpe.instances), Nil)))
      case TypeShape.Alias(symbol, _) => children(tpe.withoutBinders(symbol.defn.toList.flatMap(_.tparams.map(_.sym))))
      case TypeShape.Polymorphic(params = params) => children(tpe.withoutBinders(params.map(_.parameter.symbol)))
      case _ => children(tpe)

  /** Admit an external value at each omitted argument or inferred domain in an input type.
    * A written binder still denotes its declared type, including after partial application.
    */
  private[semantics] def exposeTypeHoles(tpe: DeclaredType, unknown: TermShape)
      (using ResolutionContext): Unit =
    if rctx.state.exposedTypeHoles.add(tpe -> ShapeIdentity.key(unknown)) then
      tpe.listen:
        case input: TypeShape.Input => input.host.publish(unknown)
        case shape => foreachInterfaceComponent(tpe, shape): (part, path) =>
          unknown.enter(path) match
            case value: TermShape => exposeTypeHoles(part, value)
            case NoShape => ()

  /** An annotation is an abstraction boundary, even when its implementation is
    * available. Subscribe to the type graph, never to values flowing into it.
    * Shared hosts retain subscriptions for forward and recursive type references.
    */
  def listenTypeInstances(sign: Term)(listener: Listener)(using ResolutionContext): Unit =
    listenTypeInstances(declaredType(typeResolution(sign), Map.empty))(listener)

  /** Instances of a type are compared by identity (see ShapeIdentity). The type
    * is first projected onto its support, so instances that differ only in
    * bindings the type cannot observe share one shape (see instantiateShape).
    */
  private[semantics] def instanceShape(tpe: DeclaredType)(using ResolutionContext): InstanceShape =
    InstanceShape(tpe)(this)

  private[semantics] def listenTypeInstances(tpe: DeclaredType)(listener: Listener)(using ResolutionContext): Unit =
    listener(instanceShape(tpe.instantiate(rctx.instances)))

  /** Expanding a type is an observation, not a type-argument constraint. Cache
    * observations before following parameters so recursive interfaces reach the
    * same graph nodes instead of allocating fresh inference variables.
    * Supply a lambda or stable listener so dispatch can inline it at delivery.
    */
  private[semantics] inline def listenInstanceViews(value: TermShape)(inline listener: ValueListener)(using ResolutionContext): Unit =
    listenInstanceFlowDirect(value, TypeView.Members)(direct(shape => ShapeObserver.dispatch(shape)(listener, _ => ())))

  /** A namespace probe (see NamespaceProbe) is not a value, wherever it arrives: as a value,
    * or as the view of a type variable that it reached. Consumers of actual values ignore it.
    * The chains of selections, applications, and instantiations pass it on (`probe`), and
    * constraints observe it (see inferTypeArguments), whereas type views must retain it:
    * their hosts are shared by all their consumers.
    */
  private def listenInstanceViewsOrProbe(value: TermShape)(listener: ValueListener, probe: ProbeListener)(using ResolutionContext): Unit =
    listenInstanceFlowDirect(value, TypeView.Members)(direct(shape => ShapeObserver.dispatch(shape)(listener, probe)))

  private def listenConstraintViews(value: TermShape)(listener: ValueListener)(using ResolutionContext): Unit =
    listenInstanceFlowDirect(value, TypeView.Provided)(direct(shape => ShapeObserver.dispatch(shape)(listener, _ => ())))

  private def listenInstanceFlow(value: TermShape, view: TypeView)(listener: Listener)(using ResolutionContext): Unit =
    listenInstanceFlowDirect(value, view)(direct(listener))

  // Keep both arguments together through projection and replay. A single
  // annotation can supply many values to every consumer of its inferred type.
  private def listenInstanceFlowDirect(value: TermShape, view: TypeView)(listener: Direct[TermShape])
      (using ResolutionContext): Unit = value match
    case Marked(intersection: IntersectionView, marks) if view != TypeView.Members =>
      intersection.values.foreach: value =>
        transportShape(value, marks :: Nil) match
          case value: TermShape => listenInstanceFlowDirect(value, view)(listener)
          case NoShape => ()
    case instance: InstanceShape => listenTypeViewsDirect(instance.tpe, view)(listener)
    case Marked(tuple: TupleShape, marks) => tuple.receiver match
      case S(slice: InstanceShape) =>
        // Select members on the complete collection interface, even when a
        // constraint observes the tuple. The layout and its collection live
        // in the same scope, so the outer marks apply to the tuple only once.
        listenTypeViews(slice.tpe): receiver =>
          listener(Marked(TupleShape.lazySlice(tuple, receiver)(this), marks), rctx)
      case _ => listener(value, rctx)
    case Marked(instance: InstanceShape, marks) =>
      // A field such as Box[T].content keeps its declared type until the caller
      // observes it. Observing it here only needs the source and the composed
      // path. Synthesizing another TypeResolution for every such path would
      // retain a type host and dependency tables for each cached observation.
      typeEndpoint(instance.tpe, marks :: Nil) match
        case direct: DeclaredType => listenTypeViewsDirect(inheritNamespaces(direct, instance.tpe.namespaces), view)(listener)
        case reference: ContextualType => listenProjectedViews(reference, view)(listener)
    case _ => listener(value, rctx)

  private def listenTermViews(term: Term)(listener: ValueListener)(using ResolutionContext): Unit =
    listenTermViewsOrProbe(term)(listener, _ => ())

  private def listenTermViewsOrProbe(term: Term)(listener: ValueListener, probe: ProbeListener)(using ResolutionContext): Unit =
    listenTerm(term)(shape => listenInstanceViewsOrProbe(shape)(listener, probe))

  /** Apply a value's binder substitution without copying the source inference
    * graph, allocating parameter instances, or consuming a callable's scheme.
    * Deferred children inherit the flat map; existing captures take precedence
    * over incoming entries. Each representation stores the view in its own form
    * (DeclaredType, aggregate fields, or ContextualShape), preserving outer marks.
    * Receiver activation is separate and is attached by publishActivated.
    *
    * Only the part of `instances` that the value can observe is retained (its
    * binder support, see shapeSupport), and bindings the value already captured
    * take precedence over the ambient ones. Substitutions therefore stay bounded
    * by the value's own dependencies, however many activations a value passes
    * through: a value produced in a non-generic scope keeps its identity across
    * every generic caller, instead of becoming a distinct candidate per caller
    * environment. Semantic keys describe the effective substitution rather than
    * the sequence of substitutions. Tuple and record producers also retain their
    * canonical object identity because they anchor synthesized inference hosts.
    */
  private[semantics] def instantiateShape(value: TermShape, instances: TypeSubstitution)(using ResolutionContext): TermShape =
    if instances.isEmpty then value else
      val Marked(source, marks) = value
      val instantiated: NonMarkedShape = source match
        case contextual: ContextualShape => contextualView(contextual, contextual.source, contextual.instances, instances)
        case instance: InstanceShape => instanceShape(instantiateType(instance.tpe, instances))
        case rigid: RigidTypeShape => instances.get(rigid.parameter).fold[NonMarkedShape](rigid)(p => instanceShape(instanceType(p)))
        case tuple: TupleShape =>
          val projected = project(instances, shapeDependencies(tuple), tuple.instances)
          if projected.isEmpty then tuple else TupleShape.view(tuple, projected.withOverrides(tuple.instances))(this)
        case record: RecordShape =>
          val projected = project(instances, recordDependencies(record), record.instances)
          if projected.isEmpty then record else RecordShape.view(record, projected.withOverrides(record.instances))
        case nominal: NominalInstanceView =>
          val projected = project(instances, shapeDependencies(nominal), TypeSubstitution.empty)
          if projected.isEmpty then nominal else rctx.shapeView(projected):
            // Own arguments are already bound; only enclosing binders acquire
            // new entries. Other dependencies instantiate the retained arguments.
            val lexical = lexicalBinders(nominal.defn.sym)
            val bindings = projected.iterator.filter((parameter, _) => lexical.forall(_(parameter))).map((parameter, instance) => parameter -> TypeArgument.invariant(instanceType(instance))).toMap ++
              nominal.bindings.map((parameter, bound) => parameter -> bound.map(instantiateType(_, projected)))
            NominalInstanceView(nominal.defn, bindings, nominal.parent.map(instantiateShape(_, projected)))(nominal.annotation, nominal.provenance)(this)
        case record: RecordTypeShape =>
          val projected = project(instances, shapeDependencies(record), TypeSubstitution.empty)
          if projected.isEmpty then record else rctx.shapeView(projected):
            RecordTypeShape(record.fields.map((name, tpe) => name -> tpe.map(instantiateType(_, projected))),
              record.mutable, record.aliases)(record.source, record.components)
        case view: IntersectionView =>
          IntersectionView(view.values.map(instantiateShape(_, instances)))
        case specialized: SpecializedShape =>
          val projected = project(instances, shapeDependencies(specialized), specialized.instances)
          if projected.isEmpty then specialized else rctx.shapeView(projected):
            SpecializedShape(specialized.declaration, specialized.arguments.map(_.map(instantiateType(_, projected))),
              projected.withOverrides(specialized.instances))
        case callable: CallableTypeShape =>
          // A callable's own quantified parameters are bound at its instantiation site.
          val captured = project(instances.without(callable.tparams.map(_.parameter.symbol)), shapeDependencies(callable), TypeSubstitution.empty)
          if captured.isEmpty then callable else rctx.shapeView(captured):
            def instantiate(tpe: DeclaredType): DeclaredType = instantiateType(tpe, captured)
            val scheme = callable.scheme.map: scheme =>
              TypeScheme(scheme.owner, scheme.parameters.map: parameter =>
                DeclaredTypeParameter(parameter.parameter, parameter.lower.map(instantiate), parameter.upper.map(instantiate)))
            CallableTypeShape(callable.source, callable.paramLists.ne_map: params =>
              params.mapTypes(instantiate)
            , callable.result.map(instantiate), scheme, callable.supplied, callable.declaration, callable.wrappedResult)
        case literal: IntroShape if !literal.trm.isInstanceOf[Lam] => literal
        case _: (UnknownValueShape | DynShape | OpaqueTypeShape | ErrShape | NamespaceProbe) => source
        case source: ContextualSource => contextualView(source, source, TypeSubstitution.empty, instances)
      if instantiated eq source then value else marks match
        case NoMarks => instantiated
        case marks: SomeMarks => MarkedShape(instantiated, marks)

  /** The view of `source` through `captured` and the observable part of `incoming`;
    * `original` is the existing view of `source` through `captured` alone.
    */
  private def contextualView(original: NonMarkedShape, source: ContextualSource, captured: TypeSubstitution,
      incoming: TypeSubstitution)(using ResolutionContext): NonMarkedShape =
    val projected = project(incoming, shapeDependencies(source), captured)
    if projected.isEmpty then original else
      val effective = projected.withOverrides(captured)
      rctx.shapeView(effective)(ContextualShape(source, effective))

  /** The part of an ambient substitution that a value with the given
    * dependencies can observe and that its `captured` substitution does not
    * already bind: the dependencies are closed over the instances that
    * `captured`, then `incoming`, select for them. Unbounded dependencies (N)
    * retain every binding not already captured.
    */
  private def project(incoming: TypeSubstitution, dependencies: Binders,
      captured: TypeSubstitution): TypeSubstitution =
    closure(dependencies, binder => captured.get(binder).orElse(incoming.get(binder))) match
      case N => incoming.without(captured.keysIterator)
      case S(relevant) => incoming.restrictTo(relevant -- captured.keySet)

  /** The ambient binders a value with the given dependencies still needs once
    * it retains `captured`: the dependencies closed over the instances that
    * `captured` selects, without the binders `captured` binds. This is the
    * support of a nested value; see shapeSupport.
    */
  private def ambientSupport(dependencies: Binders, captured: TypeSubstitution): Binders =
    closure(dependencies, captured.get).map(_ -- captured.keySet)

  /** Close a set of binders over the sites of the instances that a
    * substitution selects for them. The bounds of an instance are templates
    * written at its site: a supplied type argument, or an argument shape
    * observed there, can mention any binder in scope at that site, and is
    * instantiated with the same substitution when the instance is read. An
    * instance of an unknown site makes the result unbounded.
    */
  private def closure(binders: Binders, instanceOf: VarSymbol => Opt[TypeParameterInstance]): Binders =
    @tailrec def loop(relevant: Set[VarSymbol], frontier: Ls[VarSymbol]): Binders = frontier match
      case Nil => S(relevant)
      case binder :: rest => instanceOf(binder) match
        case N => loop(relevant, rest)
        case S(instance) => instance.siteBinders match
          case N => N
          case S(site) =>
            val fresh = site -- relevant
            loop(relevant ++ fresh, fresh.toList ::: rest)
    binders.flatMap(binders => loop(binders, binders.toList))

  /** The substitution a shape already retains; see shapeSupport. */
  private def retainedSubstitution(shape: NonMarkedShape): TypeSubstitution = shape match
    case contextual: ContextualShape => contextual.instances
    case tuple: TupleShape => tuple.instances
    case record: RecordShape => record.instances
    case specialized: SpecializedShape => specialized.instances
    case instance: InstanceShape => instance.tpe.instances
    case _ => TypeSubstitution.empty

  /** The ambient binders a deferred observation of `shape` can still read, as a
    * value nested in another shape or type: its dependencies (shapeDependencies)
    * closed over the substitution it already retains (retainedSubstitution),
    * without the binders that substitution binds. `N` means the set is not
    * fixed and no binding may be dropped.
    *
    * Two questions are kept apart. Which of its retained bindings a view must
    * keep is answered by closing its dependencies over the retained substitution
    * alone (projectType). Which further ambient bindings it needs is answered
    * here and by project: the same closure continued through the ambient
    * substitution, minus what is retained. Reading a retained instance reads the
    * templates written at that instance's site, so its site binders are ambient
    * requirements of the enclosing value, however deeply the instance is saved:
    * in a captured substitution, a tuple view's field, a bound type, or a direct
    * reference to the instance (see dependencies).
    */
  private def shapeSupport(shape: TermShape)(using ResolutionContext): Binders = shape match
    case MarkedShape(inner, _) => shapeSupport(inner)
    case shape: NonMarkedShape => ambientSupport(shapeDependencies(shape), retainedSubstitution(shape))

  /** The original type binders whose call-site instances can change what a
    * deferred observation of `shape` sees, before the substitution the shape
    * itself retains is considered: the members it exposes, the fields it
    * stores, the arguments already bound to its parameters, or the body it runs
    * when called. Nested values contribute their support, so their retained
    * substitutions are already accounted for.
    *
    * This is a conservative lexical analysis, not a free-variable analysis of the
    * value: it never inspects inference candidates or parameter bounds, and it
    * retains every binder in scope whether or not the value mentions it.
    *
    * - A lambda, tuple, record, application, or construction reads its source
    *   expression, so every explicit type binder in scope where that expression
    *   is written counts (the elaborator records them, see lexicalBinders).
    * - A constructed instance, or a partial application, also depends on the
    *   binders of the class or function applied: the arguments were bound to its
    *   parameter symbols in the activation carrying this application's own
    *   instances of those binders, and its fields, methods, and remaining
    *   parameter lists are read back through that activation. The class's
    *   binders are not in scope at the application site, so the site's lexical
    *   scope alone would drop them; likewise a synthesized aggregate view carries
    *   values whose dependencies its source term does not describe, so contents
    *   contribute their own support.
    * - A definition value depends on the binders enclosing its definition; its own
    *   binders are excluded since every application or specialization binds them
    *   afresh, and an inherited binding for them is always overridden. A class
    *   base (a this-value) does include them: its inherited members are
    *   interpreted through them without another instantiation.
    * - A declared type depends on the free binders of its finite source graph and
    *   on the types bound to its formals (typeDependencySet), and on the scopes of
    *   the templates it reads: the bounds of the binder instances it selects, the
    *   elements of an inferred host, and the bounds of an omitted-argument hole
    *   are all written at a site whose binders the reader must supply.
    */
  private def shapeDependencies(shape: TermShape)(using ResolutionContext): Binders = shape match
    case MarkedShape(inner, _) => shapeDependencies(inner)
    case contextual: ContextualShape => shapeDependencies(contextual.source)
    case _: (UnknownValueShape | DynShape | OpaqueTypeShape | ErrShape | NamespaceProbe) => S(Set.empty)
    case rigid: RigidTypeShape => S(Set(rigid.parameter))
    case intro: IntroShape => intro.trm match
      case lam: Lam => lexicalBinders(lam)
      case _ => S(Set.empty)
    case definition: DefnShape =>
      union(lexicalBinders(definitionSymbol(definition.defn)), definition.ext.fold(S(Set.empty))(shapeSupport))
    case base: BaseShape =>
      union(lexicalBinders(base.defn.sym).map(_ ++ ownBinders(base.defn)), base.ext.fold(S(Set.empty))(shapeSupport))
    case application: AppShape =>
      union(lexicalBinders(application.src).map(_ ++ headBinders(application)), shapeSupport(application.receiver))
    case construction: NewShape =>
      union(lexicalBinders(construction.src).map(_ ++ ownBinders(construction.cls.defn.get)), shapeSupport(construction.receiver))
    case tuple: TupleShape =>
      // A forward target can refine N later. Only settled dependencies
      // can be reused when projecting another substitution.
      val facts = rctx.tupleFactsOf(tuple)
      facts.binders match
        case known @ S(_) => known
        case N =>
          val result = tupleDependencies(tuple)
          facts.binders = result
          result
    case record: RecordShape => recordDependencies(record)
    case specialized: SpecializedShape =>
      specialized.arguments.foldLeft(shapeSupport(specialized.declaration))((acc, argument) => union(acc, argumentSupport(argument)))
    case instance: InstanceShape => typeDependencySet(instance.tpe)
    case nominal: NominalInstanceView =>
      // Member signatures may use the binders enclosing the class; the class's
      // own formals are always bound by the view's bindings.
      val declared = nominal.bindings.values.foldLeft[Binders](lexicalBinders(nominal.defn.sym))((acc, bound) => union(acc, argumentSupport(bound)))
      union(declared, nominal.parent.fold(S(Set.empty))(shapeSupport))
    case record: RecordTypeShape =>
      record.fields.values.foldLeft[Binders](S(Set.empty))((acc, field) => union(acc, union(typeSupport(field.input), typeSupport(field.output))))
    case view: IntersectionView =>
      view.values.foldLeft[Binders](S(Set.empty))((acc, value) => union(acc, shapeSupport(value)))
    case callable: CallableTypeShape =>
      val types = callable.paramLists.flatMap(params => params.allParams.flatMap(_.tpe)) :::
        callable.result.toList ::: callable.supplied.toList.flatten.flatMap(arg => arg.input :: arg.output :: Nil) :::
        callable.scheme.toList.flatMap(_.parameters.flatMap(parameter => parameter.lower.toList ::: parameter.upper.toList))
      types.foldLeft[Binders](S(Set.empty))((acc, tpe) => union(acc, typeSupport(tpe)))
        .map(_ -- callable.tparams.map(_.parameter.symbol))

  private def headBinders(application: AppShape): Set[VarSymbol] = application.applicationHead._1 match
    case definition: DefnShape => ownBinders(definition.defn)
    case _ => Set.empty

  /** The binders a definition instantiates at each of its applications. */
  private def ownBinders(defn: Definition): Set[VarSymbol] = defn match
    case td: TermDefinition => definitionBinders(td).toSet
    case td: TypeLikeDef => td.tparams.iterator.map(_.sym).toSet

  private def definitionSymbol(defn: Definition): AnyDefinitionSymbol = defn match
    case td: TermDefinition => td.tsym
    case cls: ClassLikeDef => cls.sym
    case alias: TypeDef => alias.sym

  /** The spread history and ambient binders a slice inherits from its
    * source, after accounting for the substitution that source retains.
    */
  private[semantics] def restOrigin(tuple: TupleShape)(using ResolutionContext): TupleShape.Origin =
    rctx.tupleFactsOf(tuple).originOf(tuple):
      TupleShape.Origin(tuple.provenance, shapeSupport(tuple).toRight(tuple))

  private def tupleDependencies(tuple: TupleShape)(using ResolutionContext): Binders =
    // Rest views and spreads retain their fields' original tuple sources.
    def segmentSupport(segment: TupleShape.Segment): Binders = segment match
      case TupleShape.Field(_, _) => lexicalBinders(tuple.source)
      case TupleShape.ValueField(value, _) => shapeSupport(value)
      case TupleShape.TypedField(bounds, _) => argumentSupport(bounds)
      case TupleShape.UnknownField(_, _) => S(Set.empty)
      case TupleShape.ViewedField(source, instances, _) => ambientSupport(segmentSupport(source), instances)
      case TupleShape.Unknown(_, element) => segmentSupport(element)
    // Runtime.Tuple.lazySlice[A] has no free parameters besides the element
    // argument. Its template has precisely the support of the sliced layout.
    val collection = tuple.collection match
      case S(slice: TupleShape.Slice) => shapeSupport(slice.layout)
      case S(receiver: TermShape) => shapeSupport(receiver)
      case N => S(Set.empty[VarSymbol])
    tuple.elements.foldLeft(collection): (acc, element) =>
      union(acc, element match
        case segment: TupleShape.Segment => segmentSupport(segment)
        case TupleShape.Spread(shape, _) => shapeSupport(shape)
        case TupleShape.Rest(origin, layout) =>
          val support = origin.support match
            case L(parent) => shapeSupport(parent)
            case R(binders) => S(binders)
          layout match
            case _: TupleLayout.Exact => union(support, lexicalBinders(tuple.source))
            case _ => layout.fields.foldLeft(support)((acc, rest) => union(acc, segmentSupport(rest))))

  private def recordDependencies(record: RecordShape)(using ResolutionContext): Binders =
    record.elements.foldLeft[Binders](S(Set.empty)): (acc, element) =>
      union(acc, element match
        case RecordShape.Field(_) => lexicalBinders(record.source)
        case RecordShape.Spread(shape, _) => shapeSupport(shape)
        case _ => S(Set.empty))

  /** The binders a declared type reads before the instances it retains are
    * considered: the free binders of its source graph (instanceDependencies),
    * or N while a forward source target is still unresolved, and the support of
    * the types bound to its formals. The formals themselves need no instance.
    */
  private def typeDependencySet(tpe: DeclaredType)(using ResolutionContext): Binders =
    // Input and output endpoints often share nested binding maps. Compute each
    // reference's support once per query, including its retained instances; a
    // source-only key would merge endpoints that capture different binders.
    // Keep results local so later bounds and other consumers see their own graph.
    val supports = mutable.Map.empty[DeclaredType, Binders]
    def support(current: DeclaredType): Binders = supports.getOrElseUpdate(current,
      ambientSupport(dependencies(current), current.instances))
    def dependencies(current: DeclaredType): Binders = instanceDependencies(current.resolution) match
      case L(_) => N
      case R(binders) =>
        // Synthesized children already contribute through instanceDependencies.
        // Per-use interpretations preserve their canonical types, changing only
        // witnesses and operand order; revisiting them expands shared DAG paths.
        current.bindings.valuesIterator.foldLeft(binders): (acc, bound) =>
          union(acc, union(support(bound.input), support(bound.output)))
    dependencies(tpe)

  /** The ambient binders a type nested in another value can still read; see shapeSupport. */
  private def argumentSupport(argument: TypeArgument)(using ResolutionContext): Binders =
    val input = typeSupport(argument.input)
    if argument.input is argument.output then input else union(input, typeSupport(argument.output))

  private def typeSupport(tpe: DeclaredType)(using ResolutionContext): Binders =
    ambientSupport(typeDependencySet(tpe), tpe.instances)

  /** `tpe` instantiated by the observable part of an ambient substitution. */
  private def instantiateType(tpe: DeclaredType, instances: TypeSubstitution)(using ResolutionContext): DeclaredType =
    val projected = project(instances, typeDependencySet(tpe), tpe.instances)
    if projected.isEmpty then tpe else tpe.instantiate(projected)

  /** `tpe` without the retained instances it cannot observe. */
  private[semantics] def projectType(tpe: DeclaredType)(using ResolutionContext): DeclaredType =
    if tpe.instances.isEmpty then tpe else closure(typeDependencySet(tpe), tpe.instances.get) match
      case N => tpe
      case S(support) =>
        val relevant = tpe.instances.restrictTo(support)
        if relevant.size == tpe.instances.size then tpe else tpe.withInstances(relevant)

  /** The explicit type binders in scope where `term` is written. The elaborator
    * records them for every term whose scope resolution reads, before it can
    * observe the term (see Elaborator.withTypeBinders), so a missing record is a
    * compiler bug. The scope is then unknown (N), which retains every binding.
    */
  private def lexicalBinders(term: Term)(using ResolutionContext): Binders =
    val binders = rctx.lexicalBindersOf(term)
    softAssert(binders.nonEmpty, s"${term.describe.capitalize} must record its enclosing type binders before it is observed")
    binders

  /** The type binders enclosing a definition, recorded by the elaborator before
    * its members (see Elaborator.recordDefinitionScope); N if missing, as above.
    * A class and its constructor share one definition site (see ResolutionBoundary).
    */
  private def lexicalBinders(symbol: AnyDefinitionSymbol)(using ResolutionContext): Binders =
    val origin = symbol match
      case ctor: ClassCtorSymbol => ctor.associatedCls
      case symbol => symbol
    val binders = rctx.definitionBindersOf(origin)
    softAssert(binders.nonEmpty, s"Definition ${origin.nme} must record its enclosing type binders")
    binders

  /** Decode outer views only. ContextualSource excludes views and marked shapes;
    * SpecializedShape contains a DefnShape; AppShape receivers are CoreTermShapes.
    * After peeling outer marks, at most one view remains; application receivers
    * cannot hide another view. MarkedShape preserves the decoded core's type.
    * Keep applications intact: their consumed term lists are not view wrappers.
    */
  private[semantics] def shapeParts(value: TermShape): ShapeParts =
    val Marked(source, marks) = value
    source match
      case ContextualShape(source, instances) => ShapeParts(Marked(source, marks), instances, N)
      case SpecializedShape(declaration, arguments, instances) =>
        ShapeParts(Marked(declaration, marks), instances, S(arguments))
      case source: CoreShape => ShapeParts(Marked(source, marks), TypeSubstitution.empty, N)

  /** Inspect the shape under any substitution without rebuilding an already
    * marked core. Consumers that need the substitution use shapeParts.
    */
  private def coreValue(value: TermShape): TermShape = value match
    case Marked(_: CoreShape, _) => value
    case _ => shapeParts(value).value

  /** Merge only the outer fields, retaining symbolic references at every depth.
    * Shared names use the same interned Boolean combinations as written types;
    * recursively selecting a merged field therefore returns to existing typeViews.
    * No merged shape is embedded in another or used as a new type atom. A finite
    * set of regular field references yields finitely many normalized field types.
    * The enclosing typeViews host caches the observation, and combinedTypes caches
    * field combinations; a separate cache keyed by whole record sets is unnecessary.
    */
  private def intersectViews(values: Ls[TermShape], source: Term)(publish: Listener)(using ResolutionContext): Unit =
    val flattened = values.flatMap:
      case Marked(view: IntersectionView, marks) => view.values.flatMap(value => transportShape(value, marks :: Nil) match
        case value: TermShape => S(value)
        case NoShape => N)
      case value => value :: Nil
    val records = flattened.collect:
      case Marked(record: RecordTypeShape, marks) =>
        RecordTypeShape(record.fields.map((name, tpe) => name -> tpe.map(transportType(_, marks :: Nil))),
          record.mutable, record.aliases)(record.source, record.components)
    val merged = records.headOption.map: first =>
      val merged = records.tail.foldLeft(first): (left, right) =>
        val fields = right.fields.foldLeft(left.fields):
          case (fields, (name, tpe)) => fields.updated(name, fields.get(name).fold(tpe)(previous =>
            // Both interfaces can write the field, while a read must satisfy both output types.
            TypeArgument(combinedType(previous.input.resolution, previous.input, tpe.input, true, Set.empty),
              combinedType(previous.output.resolution, previous.output, tpe.output, false, Set.empty))))
        val aliases = right.aliases.foldLeft(left.aliases):
          case (aliases, (name, keys)) => aliases.updated(name, aliases.getOrElse(name, Set.empty) ++ keys)
        // Keep each written declaration once. Field lookup uses its origins for symbol identity and diagnostics.
        val components = (left.components ++ right.components).distinctBy(_.source)
        RecordTypeShape(fields, left.mutable ++ right.mutable, aliases)(source, components)
      merged
    val components = merged.toList ::: flattened.filter:
      case Marked(_: RecordTypeShape, _) => false
      case _ => true
    components.distinctBy(ShapeIdentity.key) match
      case value :: Nil => publish(value)
      case Nil => ()
      case values => publish(IntersectionView(values))

  private def listenTypeViews(tpe: DeclaredType)(listener: Listener)(using ResolutionContext): Unit =
    listenTypeViews(tpe, TypeView.Members)(listener)

  /** Observe the value interfaces that `input` provides or requires. The view determines
    * which bound of a captured argument applies and whether to merge intersected records
    * for member lookup. Constraint propagation visits every intersection component separately.
    */
  private def listenTypeViews(input: DeclaredType, view: TypeView)(listener: Listener)(using ResolutionContext): Unit =
    listenTypeViewsDirect(input, view)(direct(listener))

  private def listenTypeViewsDirect(input: DeclaredType, view: TypeView)(listener: Direct[TermShape])(using ResolutionContext): Unit =
    // Formula arms can inherit instances that only another arm reads. Project
    // before caching so those ambient activations share one observation graph.
    input.interpretation match
      case S(TypeShape.Contextual(reference)) =>
        // An already stored transfer and an immediate observation of the same
        // endpoint must share a host, including when following a recursive type.
        val base = projectType(reference.tpe.instantiate(input.instances).withOrigin(input.origin))
        val endpoint = if base is reference.tpe then reference else ContextualType(base, reference.marks)
        listenProjectedViews(endpoint, view)(listener)
      case _ => listenProjectedViews(projectType(input), view)(listener)

  private def listenProjectedViews(endpoint: DeclaredType | ContextualType, view: TypeView)
      (listener: Direct[TermShape])(using ResolutionContext): Unit =
    val tpe = endpoint match
      case direct: DeclaredType => direct
      case reference: ContextualType => reference.tpe
    // Equal types can be observed through different input-only arguments. Reuse
    // their semantic host, but report this observation's witness rather than the
    // parameter declaration retained by the host's first subscriber.
    def observe(shape: TermShape)(using ResolutionContext): Unit = shape match
      case Marked(opaque: OpaqueTypeShape, marks) =>
        // Only opaque views use a replacement witness. Concrete views need no
        // diagnostic lookup in the type's source graph on each delivery.
        val origin = tpe.origin.orElse:
          if tpe.resolution.currentShapes.exists(_ == TypeShape.Top) then S(TypeInterfaceReason.Unrestricted(tpe.resolution.source)) else N
        origin match
          case S(reason) => listener(Marked(OpaqueTypeShape(opaque.source)(reason), marks), rctx)
          case N => listener(shape, rctx)
      case _ => listener(shape, rctx)
    val key = (endpoint, view)
    val receive = direct[TermShape](observe)
    typeViews.get(key) match
      case S(host) => host.subscribeDirect(receive)
      case N =>
        val host = new TermShapeHost
        typeViews(key) = host
        host.subscribeDirect(receive)
        def transfer(shape: TermShape, marks: Ls[Marks], publish: Listener)(using ResolutionContext): Unit = shape.exit(marks) match
          case value: TermShape => publish(value)
          case NoShape => ()
        def follow(current: DeclaredType, args: TypeApplication, aliases: Set[TypeResolution], source: Term,
            publish: Listener)(using ResolutionContext): Unit =
          current.listen: shape =>
            def next(res: TypeResolution)(using ResolutionContext): Unit =
              follow(declaredType(res, current), noTypeArguments, aliases, res.source, publish)
            // Each type can expose several union alternatives. Form products
            // within a conjunction, never across separate union clauses.
            // Each component is also its own diagnostic witness. Aliases and
            // applications preserve that witness while following their definition.
            // Observe components through their cached views: a raw `follow`
            // neither deduplicates a component's views nor shares them between the
            // formulas that contain it, and re-delivered views multiply in products.
            // A cycle that reaches a component again ends at its cached host, so
            // the component starts without the `aliases` of this observation.
            def conjunction(remaining: Ls[DeclaredType], values: Ls[TermShape])(using ResolutionContext): Unit = remaining match
              // A singleton clause already has its complete view. Rebuilding a
              // record would move its outer marks into every field and prevent
              // subsequent scope crossings from filtering the whole candidate.
              case head :: Nil if values.isEmpty => listenTypeViews(head, view)(publish)
              case head :: tail => listenTypeViews(head, view): value =>
                conjunction(tail, value :: values)
              case Nil => intersectViews(values.reverse, source)(publish)
            shape match
              case TypeShape.Dynamic => publish(DynShape())
              case TypeShape.Top => publish(OpaqueTypeShape(source)(
                current.origin.getOrElse(TypeInterfaceReason.Unrestricted(source))))
              case TypeShape.Bottom => ()
              case TypeShape.CapturedArgument(arg) =>
                listenTypeViews(view.bound(arg).instantiate(current.instances), view)(publish)
              case TypeShape.Inferred(value) => listenInstanceFlow(instantiateShape(value, current.instances), view)(publish)
              case source: TypeShape.ValueSource => source.host.subscribe: value =>
                listenInstanceFlow(instantiateShape(value, current.instances), view)(publish)
              case TypeShape.Nominal(defn) =>
                val enclosing = lexicalBinders(defn.sym)
                val captured = effectiveBindings(current).filter((param, _) => enclosing.forall(_(param)))
                val arguments = variantArguments(current, args, defn.tparams, current.positive)
                val bindings = captured ++ defn.tparams.lazyZip(arguments).iterator.map((param, arg) => param.sym -> arg)
                defn.ext match
                  case N => publish(NominalInstanceView(defn, bindings, implicitParent(defn))(S(source), ShapeProvenance.empty)(this))
                  case S(parent) =>
                    // Only the parent's declared type is relevant here. Evaluating
                    // its constructor arguments would reintroduce implementation flow.
                    // Restrict substitution before capturing: a recursive field
                    // can supply an argument already inside this class. A parent
                    // that does not use it must not attempt that scope crossing.
                    val parentType = typeResolution(parent.cls)
                    withTypeDependencies(parentType): dependencies =>
                      val local = captureNominalBindings(defn, bindings.filter((symbol, _) => dependencies(symbol)))
                      listenTypeViews(declaredType(parentType, local), view): ext =>
                        publish(NominalInstanceView(defn, bindings, S(ext))(S(source), ShapeProvenance.empty)(this))
              case TypeShape.Alias(symbol, _) if symbol is prelude.builtins.Awaited =>
                val arguments = variantArguments(current, args, symbol.defn.get.tparams, current.positive)
                softAssert(arguments.length == 1)
                listenTypeViews(arguments.head.output)(value => listenAwaitedValue(value, source)(publish))
              case TypeShape.Alias(symbol, rhs) =>
                // Revisiting the same alias reference without reaching a structural
                // shape supplies no additional interface. Track
                // references, not symbols: Id[Id[T]] has two distinct references.
                if aliases(current.resolution) then publish(OpaqueTypeShape(source)(TypeInterfaceReason.RecursiveAlias(symbol)))
                else rhs match
                  case S(rhs) => follow(declaredType(rhs, aliasBindings(current, args, symbol.defn.get.tparams, current.positive), current.positive), noTypeArguments,
                    aliases + current.resolution, source, publish)
                  case N => publish(OpaqueTypeShape(source)(TypeInterfaceReason.AbstractDeclaration(symbol, source)))
              case TypeShape.Applied(base, params) =>
                follow(declaredType(base, current), typeApplication(params, current), aliases, source, publish)
              case parameter: TypeShape.Parameter => current.bindings.get(parameter.symbol) match
                case S(bound) => follow(bound.instantiate(current.instances).at(current.positive), noTypeArguments, aliases, source, publish)
                case N =>
                  val target = current.instances.get(parameter.symbol).fold(parameter)(rctx.typeParameter)
                  if view == TypeView.Required && rctx.hasExplicitTypeArgument(target.symbol) then
                    target.arguments.subscribe: supplied =>
                      val bound = supplied.argument.input.instantiate(current.instances)
                      listenTypeViews(transportType(bound, supplied.marks :: Nil), view)(publish)
                  else listenTypeParameterValues(target): value =>
                    // Report the use of an abstract parameter in a signature, not
                    // just its declaration. This survives substitution through
                    // generic members and nested tuple or function annotations.
                    val annotated = value match
                      case Marked(rigid: RigidTypeShape, marks) =>
                        UnknownValueShape(rigid.source, fromPublicInterface = false)(rigid.provenance.withTypeOrigin(source)).exit(marks)
                      case Marked(unknown: UnknownValueShape, marks) =>
                        UnknownValueShape(unknown.source, unknown.fromPublicInterface)(unknown.provenance.withTypeOrigin(source)).exit(marks)
                      case _ => value
                    annotated match
                      case value: TermShape => listenInstanceFlow(instantiateShape(value, current.instances), view)(publish)
                      case NoShape => ()
              case reference: TypeShape.Reference =>
                follow(referenceType(reference, current), args, aliases, source, publish)
              case TypeShape.Contextual(reference) =>
                // Arguments belong to the application scope, whereas the
                // template belongs to the reference's source scope. Move the
                // arguments back before substitution, then transport the result.
                val base = reference.tpe.instantiate(current.instances).withOrigin(current.origin)
                val deliver: Listener = transfer(_, reference.marks, publish)
                // Share the source's interpretation across transported references.
                // Its cached host also stops cycles before adding subscriptions.
                // Applications still bind arguments at the template's endpoint.
                if args.arguments.isEmpty then listenTypeViews(base, view)(deliver)
                else follow(base, args.move(inverseMarks(reference.marks)), aliases, source, deliver)
              case TypeShape.Function(params, ret, _) =>
                val ps = params match
                  case Tup(fields) =>
                    def parameter(fld: Fld) =
                      DeclaredParam(S(declaredType(typeResolution(fld.term), current.withPolarity(!current.positive))), fld.flags)
                    // Elaboration reports function types with several variadic parameters.
                    val (leading, variadic) = fields.span(_.isInstanceOf[Fld])
                    val leadingFlds = leading.collect { case fld: Fld => fld }
                    DeclaredParams(leadingFlds.map(parameter), variadic match
                      case (spd: Spd) :: trailing =>
                        val trailingFlds = trailing.collect { case fld: Fld => fld }
                        S(Variadic(DeclaredParam(S(declaredType(typeResolution(spd.term), current.withPolarity(!current.positive))),
                          FldFlags.empty.copy(droppable = spd.droppable)), trailingFlds.map(parameter)))
                      case _ => N)
                  case single =>
                    DeclaredParams(DeclaredParam(S(declaredType(typeResolution(single), current.withPolarity(!current.positive))),
                      FldFlags.empty) :: Nil, N)
                publish(CallableTypeShape(source, ps ne_:: Nil,
                  S(declaredType(ret, current)), N, N, N, N))
              case TypeShape.Polymorphic(params, _, body) =>
                val symbols = params.map(_.parameter.symbol)
                val lexical = current.withoutBinders(symbols)
                val binders = params.map: param =>
                  DeclaredTypeParameter(param.parameter,
                    param.lower.map(declaredType(_, lexical)),
                    param.upper.map(declaredType(_, lexical)))
                follow(declaredType(body, lexical), args, aliases, source, shape => shape match
                  case Marked(callable: CallableTypeShape, marks) =>
                    callable.copy(scheme = S(TypeScheme(current.resolution, binders ::: callable.tparams))).exit(marks) match
                      case value: TermShape => publish(value)
                      case NoShape => ()
                  case _ => publish(shape))
              case TypeShape.Tuple(fields) =>
                def expand(rest: Ls[TypeShape.TupleField], reversed: Ls[TupleShape.Element])(using ResolutionContext): Unit = rest match
                  case Nil => publish(TupleShape(current.resolution.source, reversed.reverse)(this))
                  case TypeShape.TupleField(field, false) :: tail =>
                    expand(tail, TupleShape.TypedField(TypeArgument.invariant(declaredType(field, current)), Nil) :: reversed)
                  case TypeShape.TupleField(field, true) :: tail =>
                    listenTypeViews(declaredType(field, current), TypeView.Provided):
                      case Marked(tuple: TupleShape, marks) =>
                        expand(tail, TupleShape.Spread(tuple, marks) :: reversed)
                      case Marked(array: NominalInstanceView, marks) if arrayElementType(array).nonEmpty =>
                        // Copied positions use the source's output for both reads and checking supplied values.
                        val output = arrayElementType(array).get.output
                        val element = TupleShape.TypedField(TypeArgument.invariant(output), marks :: Nil)
                        expand(tail, TupleShape.Unknown(field.source, element) :: reversed)
                      case shape @ Marked(_: DynShape | _: UnknownValueShape | _: OpaqueTypeShape, _) =>
                        expand(tail, TupleShape.Unknown(field.source, TupleShape.ValueField(shape, Nil)) :: reversed)
                      case shape =>
                        field.fail(msg"A tuple type spread requires an Array or tuple interface." -> field.source.toLoc ::
                          shape.diagnostic(msg"This type does not supply an array interface."))
                expand(fields, Nil)
              case TypeShape.Record(source, fields) =>
                val aliases = fields.flatMap:
                  case (field @ RcdField(Lit(Tree.StrLit(name)), _, _), _) => field.key.collect:
                    case key: SymbolKey => name -> Set(key)
                  case _ => N
                val declaration = RecordTypeShape.Declaration(source, fields.map((field, _) => field.key.get -> field).toMap)
                publish(RecordTypeShape(fields.map((field, sign) =>
                  field.key.get -> declaredField(sign, current, field.tsym.mutable)).toMap,
                  fields.collect { case (field, _) if field.tsym.mutable => field.key.get }.toSet, aliases.toMap)(
                  source, Vector(declaration)))
              case TypeShape.Union(left, right) => next(left); next(right)
              case TypeShape.Intersection(left, right) if view != TypeView.Members => next(left); next(right)
              case TypeShape.Intersection(left, right) =>
                conjunction(declaredType(left, current) :: declaredType(right, current) :: Nil, Nil)
              case TypeShape.Combined(formula) if view != TypeView.Members =>
                formula.orderedAtoms.foreach: atom =>
                  val component = atom.instantiate(current.instances)
                  follow(component, noTypeArguments, aliases, component.resolution.source, publish)
              case TypeShape.Combined(formula) =>
                // Choose witnesses in source order, independently of set hashing.
                val clauses = formula.clauses.toList.sortWith((left, right) =>
                  formula.orderedAtoms.find(atom => left(atom) != right(atom)).exists(left))
                clauses.foreach: clause =>
                  conjunction(formula.orderedAtoms.filter(clause).map(_.instantiate(current.instances)).toList, Nil)
              case TypeShape.Negation(_) => publish(OpaqueTypeShape(source)(TypeInterfaceReason.Negated(current.resolution.source)))
              case TypeShape.Unit =>
                // Unit interpretations originate at a literal; alias captures
                // can forward that interpretation with the capture as its source.
                current.resolution.source.withoutCaptures match
                  case unit: UnitVal => listenTerm(unit)(publish)
                  case _ => lastWords("A Unit type interpretation must retain its literal source")
              case TypeShape.Abstract =>
                publish(OpaqueTypeShape(source)(TypeInterfaceReason.Unavailable(current.resolution.source)))
        endpoint match
          case reference: ContextualType =>
            val publish: Listener = host.publish
            listenTypeViewsDirect(tpe, view)(direct(transfer(_, reference.marks, publish)))
          case _: DeclaredType => withCanonicalType(tpe)(follow(_, noTypeArguments, Set.empty, tpe.resolution.source, host.publish))

  // Calls and overrides read the domains of the separate signature, including for
  // parameters whose implementation annotations describe a different type.
  private def signatureParameters(using rs: ResolutionContext) = rs.state.signatureParameters
  /** Install the implementation's parameter types before its body is elaborated. Once the body
    * is available, resolve its result using the same correspondence between method binders. */
  def registerDefinitionSignature(symbol: TermSymbol, paramLists: Ls[ParamList], own: Ls[VarSymbol],
      declared: Ls[ParamList], sign: Term, headerLoc: Opt[Loc])(using ResolutionContext): Unit =
    val checking = symbol.termDeclaration.fold(TypeSubstitution.empty): decl =>
      instantiateMethodSignature(decl, symbol, own, signatureSite(decl), Nil, checkingBody = true)
    if symbol.termDeclaration.nonEmpty || declared.nonEmpty then
      codegen.OverrideLayout.correspondingParameters(paramLists, declared) match
        case Right(pairs) => pairs.foreach: (target, formal) =>
          val domain = declaredType(typeResolution(formal.sign.get), Map.empty, positive = false)
          signatureParameters(target.sym) = domain
          if target.sign.isEmpty then listenTypeInstances(domain.instantiate(checking))(publishParameter(target.sym, _))
        case Left(failure) =>
          // Calls use the declared lists, but the implementation binds incompatible parameters.
          // Mark the definition when elaboration publishes it so lowering skips it and its references.
          symbol.whenDefined(_.isErroneous = true)
          val hint = Option.when(paramLists.lengthIs < declared.length)(
            msg"The body can write the missing lists as an immediate function literal. Parenthesize the result type to return a function value." -> N)
          rctx.report(ErrorReport(
            msg"Implementation of '${symbol.nme}' ${failure.message}" -> failure.toLoc.orElse(headerLoc) ::
            msg"The signature is declared here" -> sign.toLoc :: hint.toList))
    symbol.whenDefined: definition =>
      if definition.k is syntax.MutVal then writtenSignature(definition).foreach: sign =>
        listenTypeInstances(sign)(publishActivated(rctx.memberVariable(symbol), _))
      definition.body.foreach: body =>
        val ownResult = symbol.termDeclaration.flatMap(_ => definition.writtenType)
        ownResult.orElse(memberSignature(definition)).foreach: result =>
          val expected = declaredType(typeResolution(result), Map.empty)
            .instantiate(if ownResult.nonEmpty then TypeSubstitution.empty else checking)
          listenResult(body)(value => inferTypeArguments(expected.instantiate(rctx.instances), value, Nil, S(body)))

  /** Recover parameter types when importing a legacy unit. Its declaration has only the
    * full type, and an alias can supply a callable domain after the import is resolved. */
  private def registerLegacyParameterDomains(sign: Term, paramLists: Ls[ParamList])
      (using ResolutionContext): Unit =
    paramLists.iterator.flatMap(_.allParams).foreach: param =>
      // Aliases can supply additional callable components after this parameter is observed.
      // Keep one accumulating union whose template can mention any component's quantified binders.
      TypeResolution.importedParameter(param.sym, sign): tpe =>
        if param.sign.isEmpty then listenTypeInstances(tpe)(publishParameter(param.sym, _))
    matchParameterTypes(sign, paramLists): (param, component) =>
      signatureParameters.get(param.sym).get.resolution.publish(TypeShape.Combined(TypeFormula.atom(component)))

  /** The written type of a member, including a separate function signature or a constructor field's parameter type. */
  private[semantics] def writtenSignature(td: TermDefinition): Opt[Term] = td.tsym.decl match
    case S(p: Param) => p.sign
    case _ => td.sign

  /** A split method imported from a legacy unit can take physical arguments from an alias.
    * Its producer retained the full type and the implementation's lists, without a declared layout. */
  private def importedLegacySignature(td: TermDefinition)(using ResolutionContext): Opt[Term] =
    if td.params.isEmpty || rctx.state.isOwnedSym(td.tsym) then N
    else td.tsym.termDeclaration.filter(_.signatureParams.isEmpty).flatMap(_.writtenType)

  /** Read an imported legacy method's result after its written lists have been applied. */
  private def listenLegacyResult(tpe: DeclaredType, lists: Ls[ParamList], view: TypeView)
      (receive: ShapeListener[DeclaredType])(using ResolutionContext): Unit = lists match
    case Nil => receive(tpe)
    case _ :: rest => listenTypeViews(tpe, view):
      case Marked(callable: CallableTypeShape, marks) =>
        callable.result.foreach(ret => listenLegacyResult(transportType(ret, marks :: Nil), rest, view)(receive))
      case _ => ()

  /** The public result in the member's binders. Reading a field exposes its entire read type. */
  private[semantics] def memberSignature(td: TermDefinition): Opt[Term] =
    if td.k is syntax.Fun then td.resultSignature else writtenSignature(td)

  /** Normalize paths with ordinary value transport. An unobserved bottom instance
    * is a reusable carrier that retains scope exits, unlike self-contained shapes.
    * Its type is independent of the transported reference, so composing marks
    * does not intern that reference just to discard the resulting shape.
    */
  private def markCarrier(using ResolutionContext): InstanceShape = instanceShape(extremeType(false))

  /** Materialize a deferred value result as a type edge, preserving the value's
    * lexical marks until its consumer leaves the definition scope. In particular,
    * observing an async result must not mix payloads from separate generic calls.
    * The result is produced by terms written where the binders `scope` are in
    * scope (N if unknown). The host stays specific to the activation `instances`, because
    * parameters deliver each activation's own arguments to the body.
    */
  private def resultType(source: Term, scope: Binders, instances: TypeSubstitution)(connect: Listener => Unit)
      (using ResolutionContext): DeclaredType =
    // Reading a payload value can require the binders in `scope`. A declared
    // result arrives already instantiated by `instances` or by the observing
    // activation, so reading it also reads the sites of the instances these
    // select for those binders (see closure).
    TypeResolution.result(source, instances,
      closure(scope, binder => instances.get(binder).orElse(rctx.instances.get(binder)))): result =>
      connect(value => result.resolution.publish(TypeShape.Inferred(value)))

  private def promiseShape(annotation: Annot.Async, payload: DeclaredType)(using ResolutionContext): NominalInstanceView =
    val cls = prelude.builtins.Promise.defn.get
    softAssert(cls.tparams.length == 1 && cls.ext.isEmpty,
      "The builtin Promise must have one fulfillment parameter and the implicit Object parent")
    val provenance = ShapeProvenance(
      msg"This async annotation wraps the body's result in a promise." -> N :: Nil).withTypeOrigin(annotation)
    NominalInstanceView(cls, Map(cls.tparams.head.sym -> TypeArgument.invariant(awaitedType(payload))), implicitParent(cls))(N, provenance)(this)

  /** A generator call returns an iterator over its yielded values. Neither the yielded
    * values nor the body's final payload are tracked, so the iterator yields `Any`.
    * The structural interface also admits library implementations without nominal inheritance.
    */
  private def iteratorShape(using ResolutionContext): InstanceShape =
    instanceShape(appliedType(prelude.builtins.Iterator, new ::(TypeArgument.invariant(extremeType(true)), Nil)))

  /** The object that replaces a function's result once all its written parameter lists are applied. */
  private def wrapperShape(annotation: Annot.Async | Annot.Generator, payload: DeclaredType)
      (using ResolutionContext): TermShape = annotation match
    case annotation: Annot.Async => promiseShape(annotation, payload)
    case _: Annot.Generator => iteratorShape

  /** Reify the projection before observing its operand. Expanding an inferred
    * body's type parameter here would freeze the declaration's abstract view
    * before a caller can substitute its own type argument.
    */
  private def awaitedType(tpe: DeclaredType)(using ResolutionContext): DeclaredType =
    appliedType(prelude.builtins.Awaited, new ::(TypeArgument.invariant(tpe), Nil))

  private def listenAwaitedValue(value: TermShape, source: Term)(listener: Listener)(using ResolutionContext): Unit =
    listenInstanceViews(value)(view => listenAwaitedView(view, source)(listener))

  private def listenAwaitedView(value: TermShape, source: Term)(listener: Listener)(using ResolutionContext): Unit =
    // Intern before following nested promises, so recursive fulfillment edges
    // share a host and late candidates still reach the existing consumers.
    // The fulfillment values are the value itself, unknown values, or are read
    // from its promise payload, so they observe at most the value's own support.
    val tpe = TypeResolution.awaited(value, source, shapeSupport(value)):
      result =>
        def publish(value: TermShape)(using ResolutionContext): Unit = result.resolution.publish(TypeShape.Inferred(value))
        if !listenPromisePayload(value)(payload => listenAwaitedValue(payload, source)(publish)) then
          value.applicationHead._1 match
            case _: (DynShape | UnknownValueShape | OpaqueTypeShape | RigidTypeShape) => publish(value)
            // JavaScript may adopt a structural thenable instead of returning
            // the object itself. Until its callback interface can be inferred,
            // preserve uncertainty rather than exposing the object's fields.
            // Awaiting a value only calls its public `then` method.
            case _ => value.getMember("then").visibleFrom(_ => false, reportInaccessible = false) match
              case MemberLookup.Missing => publish(value)
              case _ => publish(UnknownValueShape(source, fromPublicInterface = false)(ShapeProvenance(
                msg"This value may be a thenable; its fulfillment interface is not known." -> value.toLoc :: Nil)))
    listenTypeViews(tpe)(listener)

  /** Result annotations constrain the body before async lowering. Consumers of
    * the function observe Promise[Awaited[result]], including explicit returns.
    * Consumers of a generator observe an iterator, whatever its body returns.
    * Inferred values retain their lexical endpoint until callers leave the scope.
    */
  private[semantics] def listenDefinitionResult(td: TermDefinition, instances: TypeSubstitution)(listener: Listener)(using ResolutionContext): Unit =
    def bodyResult(listener: Listener): Unit =
      val legacy = importedLegacySignature(td)
      legacy.orElse(memberSignature(td)) match
        case S(sign) =>
          val result = declaredType(typeResolution(sign), Map.empty).instantiate(instances)
          if legacy.isEmpty then listenTypeInstances(result)(listener)
          else listenLegacyResult(result, td.params, TypeView.Provided)(listenTypeInstances(_)(listener))
        case N => td.body.foreach(body => listenResult(body)(listener))
    td.resultWrapperAnnotation match
      case S(annotation: Annot.Async) =>
        val source = td.sign.orElse(td.body).get
        // The body and signature are written inside the definition, where its own binders are in scope.
        val scope = lexicalBinders(td.tsym).map(_ ++ definitionBinders(td))
        listener(promiseShape(annotation, resultType(source, scope, instances)(bodyResult)))
      case S(_: Annot.Generator) => listener(iteratorShape)
      case N => bodyResult(listener)

  /** Observe one application of a declared callable. Partial application keeps
    * the async or generator wrapper pending, even across the nested arrows of a full signature.
    */
  private[semantics] def listenCallableResult(callable: CallableTypeShape)(listener: Listener)(using ResolutionContext): Unit =
    callable.wrappedResult match
      case S(WrappedResult(annotation, 1)) =>
        softAssert(callable.paramLists.tail.isEmpty)
        // A nominal member without a result annotation still returns its wrapper,
        // but its interface must not recover a payload type from the hidden body.
        listener(wrapperShape(annotation, callable.result.getOrElse(extremeType(true))))
      case pending =>
        val remaining = pending.map(info => WrappedResult(info.annotation, info.remainingLists - 1))
        val declaration = callable.declaration.flatMap(_.afterApplication)
        callable.paramLists.tail match
          case tail: NELs[DeclaredParams] => listener(callable.copy(paramLists = tail, declaration = declaration, wrappedResult = remaining))
          case Nil => callable.result match
            case S(tpe) if remaining.nonEmpty || declaration.nonEmpty => listenTypeViews(tpe):
              case Marked(next: CallableTypeShape, marks) => listener(Marked(next.copy(
                declaration = declaration.orElse(next.declaration), wrappedResult = remaining.orElse(next.wrappedResult)), marks))
              case other => listener(other)
            case S(tpe) => listenTypeInstances(tpe)(listener)
            case N => listener(UnknownValueShape.at(callable.source))

  /** Retain a scope transfer on the reference, including deferred fields and
    * both argument parts. Flatten existing transfers before interning, so a
    * recursive projection cannot build a tower of transport wrappers.
    */
  private[semantics] def transportType(bound: DeclaredType, marks: Ls[Marks])(using ResolutionContext): DeclaredType =
    val result = typeEndpoint(bound, marks) match
      case direct: DeclaredType => direct
      case reference: ContextualType =>
        TypeResolution.synthesized(TypeShape.Contextual(reference)).withOrigin(reference.tpe.origin)
    inheritNamespaces(result, bound.namespaces)

  /** Compose a type's lexical path before either storing or observing the reference.
    * Namespace priorities belong to the use and are kept outside the semantic path.
    */
  private def typeEndpoint(bound: DeclaredType, marks: Ls[Marks])(using ResolutionContext): DeclaredType | ContextualType =
    // A recursive spread can supply many alternatives. Only a singleton
    // can be a contextual reference, so avoid copying the union at each use.
    val (base, previous) = bound.interpretation.orElse(bound.resolution.currentShapes.single) match
      case S(TypeShape.Contextual(reference)) =>
        (reference.tpe.instantiate(bound.instances).withOrigin(bound.origin), reference.marks)
      case _ => (bound.withoutNamespaces, Nil)
    softAssert(!base.resolution.currentShapes.exists:
      case TypeShape.Contextual(_) => true
      case _ => false
    , "Contextual references must be flattened before they are interned")
    // A wildcard exit followed by an entry is not an identity: the exit
    // consumes a candidate's entry site and the new entry supplies its own.
    // Deferred references use exactly the same transport as ordinary values.
    // The nested trace shows the carrier standing in for `base` (see markCarrier).
    rctx.trace.trace[DeclaredType | ContextualType](dbg"transportType ${base.resolution.showDbg} (previous = ${previous.map(_.showDbg)}, marks = ${marks.map(_.showDbg)})"):
      markCarrier.exit(previous).exit(marks) match
        case Marked(_, NoMarks) => base
        case Marked(_, path: SomeMarks) =>
          // Project before interning: doing so only when creating InstanceShape
          // leaves a distinct node for every irrelevant ambient substitution.
          // Unknown dependencies retain all entries, including future site bounds.
          ContextualType(projectType(base), path :: Nil)
        case NoShape => extremeType(false)

  private def inverseMarks(marks: Ls[Marks])(using ResolutionContext): Ls[Marks] =
    // Reverse directions using ordinary mark operations, not a reordered list
    // of scopes. This is not an inverse on candidates: a wildcard exit can lose
    // a call-site ID, which the reversed path cannot reconstruct.
    markCarrier.enter(marks) match
      case Marked(_, NoMarks) => Nil
      case Marked(_, path: SomeMarks) => path :: Nil
      case NoShape => lastWords("Inverting a scope path cannot reject a candidate")

  private def referenceType(reference: TypeShape.Reference, context: DeclaredType)(using ResolutionContext): DeclaredType =
    transportType(declaredType(reference.base, context.bindings ++ reference.bindings, context.positive)
      .instantiate(context.instances.withOverrides(reference.instances)).withOrigin(context.origin), reference.marks)

  private[semantics] def captureType(bound: DeclaredType, scope: AnyDefinitionSymbol)(using ResolutionContext): DeclaredType =
    transportType(bound, EntryMark(ResolutionBoundary(scope), N, NoMarks) :: Nil)

  /** Finish a projection on the deferred reference before delivering it to a
    * caller. Leaving a wildcard entry outside InstanceShape would let a later
    * call exit cancel it before the reference's own path had been composed.
    */
  private def transportShape(value: TermShape, marks: Ls[Marks])(using ResolutionContext): TermShape | NoShape = value match
    case Marked(instance: InstanceShape, inner) =>
      instanceShape(transportType(instance.tpe, inner :: marks))
    case _ => value.exit(marks)

  private def isStoredValue(sym: AnyDefinitionSymbol): Bool = sym match
    case sym: TermSymbol => sym.k.isInstanceOf[ValLike]
    case _ => false

  /** The scope crossings that locate a receiver, in traversal order. `exitSite` selects the
    * invocation at each exit. Entry sites locate captured values and retain their identity. */
  private def receiverPath(marks: Ls[Marks])(exitSite: (ResolutionBoundary, Opt[FlowSymbol]) => Opt[FlowSymbol]): Ls[Marks] =
    @tailrec def crossings(path: Marks, tail: Ls[Marks]): Ls[Marks] = path match
      case ExitMark(scope, site, rest) => crossings(rest, ExitMark(scope, exitSite(scope, site), NoMarks) :: tail)
      case EntryMark(scope, site, rest) => crossings(rest, EntryMark(scope, site, NoMarks) :: tail)
      case NoMarks => tail
    marks.foldRight(Nil: Ls[Marks])(crossings)

  private def listenDeclaredMember(member: BlockMemberSymbol, bindings: Map[VarSymbol, TypeArgument], flow: FlowSymbol,
      source: Term, annotation: Opt[Term], selected: ShapeListener[DefinitionSymbol[?]], receiver: Bool,
      receiverMarks: Ls[Marks], specialization: Opt[(FlowSymbol, Ls[TypeArgument])])(listener: Listener)(using ResolutionContext): Unit =
    member.onComplete: () =>
      valueTarget(member, receiver) match
        case S(symbol: TermSymbol) if !symbol.isInstanceOf[ClassCtorSymbol] =>
          selected(symbol)
          val td = symbol.defn.get
          val crossesValueScope = !(td.k is syntax.RecordField) && !td.tsym.decl.exists(_.isInstanceOf[Param])
          val callerInstances = rctx.instances
          // A selected generic method binds its own parameters anew. Receiver
          // bindings can mention an earlier call of that same source method in
          // their values, but cannot bind the new method's local names.
          val capturedBindings = bindings -- definitionBinders(td)
          val instances = if isByName(td) then instantiateByName(td, flow,
            ExitMark(ResolutionBoundary(td.tsym), S(flow), NoMarks) :: receiverMarks, specialization, capturedBindings) else callerInstances
          def publish(shape: TermShape)(using ResolutionContext): Unit =
            val Marked(interface, context) = shape
            val generic = interface match
              case callable: CallableTypeShape if !isByName(td) =>
                val parameters = td.signatureHeader.tparams.toList.flatten.map(p => declaredParameter(p.sym, capturedBindings)) :::
                  callable.tparams
                CallableTypeShape(callable.source, callable.paramLists, callable.result,
                  if parameters.isEmpty then N else S(TypeScheme(td.tsym, parameters)), callable.supplied,
                  S(CallableDeclaration(td, td.publicParams, TypeSubstitution.empty)),
                  td.resultWrapperAnnotation.map(WrappedResult(_, td.publicParams.length)))
              case instance: InstanceShape if !isByName(td) =>
                instanceShape(quantifiedType(instance.tpe, td.signatureHeader.typeParamSymbols))
              case _ => interface
            // Constructor fields keep their parameter scope; structural fields
            // follow their written type directly. Other members leave their own
            // definition scope when their declared interface is selected.
            val path = context :: (if crossesValueScope then
              ExitMark(ResolutionBoundary(td.tsym), S(flow), NoMarks) :: Nil else Nil)
            val exited = transportShape(generic, path)
            exited match
              case value: TermShape => listener(instantiateShape(value, instances))(using rctx.withInstances(callerInstances))
              case NoShape => ()
          def signature(sign: Term, polarity: Bool)(using ResolutionContext): DeclaredType =
            val tpe = declaredType(typeResolution(sign), capturedBindings, polarity)
            if isByName(td) then tpe.instantiate(instances) else tpe
          def result = memberSignature(td).map(signature(_, polarity = true))
          val full = td.fullSignature
          if full.nonEmpty && (td.k is syntax.Fun) && !isByName(td) then
            listenTypeViews(signature(full.get, polarity = true))(publish)
          else td.params match
            case params: NELs[ParamList] => publish(CallableTypeShape(source,
              params.ne_map: ps =>
                def parameter(p: Param) = DeclaredParam(p.sign.map(signature(_, polarity = false)), p.flags)
                DeclaredParams(ps.params.map(parameter), ps.variadic.map(_.map(parameter)))
              ,
              result, N, N, N, N))
            case Nil if td.asyncAnnotation.nonEmpty =>
              publish(promiseShape(td.asyncAnnotation.get, result.getOrElse(extremeType(true))))
            case Nil => result match
              case S(tpe) => listenTypeInstances(tpe)(publish)
              case N =>
                // Keep the missing constructor annotation on the unknown value so
                // later selections and calls can explain why argument flow is hidden.
                val unknown = td.tsym.decl match
                  case S(param: Param) => UnknownValueShape(source, fromPublicInterface = false)(ShapeProvenance(
                    (msg"Constructor parameter '${param.sym.nme}' has no type annotation." -> param.toLoc) ::
                    annotation.toList.map(sign =>
                      msg"This type annotation does not provide a type for field '${member.nme}'." -> sign.toLoc)))
                  case _ => UnknownValueShape.at(source)
                publish(unknown)
        case _ =>
          // A nested nominal declaration denotes its statically selected symbol;
          // selecting it does not inspect an instance field or method body.
          fromBMSAt(member, flow, Nil, listener, source, selected, receiver, specialization)

  def resolError(src: Term | Pattern, msgs: Ls[(Message, Opt[Loc])])(using rs: ResolutionContext): Unit =
    rs.reportResolutionError(src, msgs)
  
  def registerTypeParameters(owner: AnyDefinitionSymbol, params: Ls[VarSymbol])(using State, ResolutionContext): Unit =
    if params.nonEmpty then
      // Check every generic body under an abstract activation, including private
      // definitions and non-strict worksheets. Its fresh entry site cannot match
      // a real caller's exit, so identity-like results still substitute the actual
      // type argument without leaking this abstract candidate into the caller.
      val site = FlowSymbol("generic interface")
      params.foreach: param =>
        val ref = SimpleRef(param)(N)
        val unknown = RigidTypeShape(param, ref)
        publishParameter(param, MarkedShape.enter(unknown, ResolutionBoundary(owner), S(site)))

  /** Read the values of a type parameter: its inferred candidates and the output types of
    * its explicit bindings, which bindTypeArguments publishes into the same host. The host
    * delivers an output shared by several bindings once; the input bounds of those bindings
    * remain in `parameter.arguments` for constraints (see inferTypeArguments).
    */
  private[semantics] def listenTypeParameterValues(parameter: TypeShape.Parameter)(listener: Listener)(using ResolutionContext): Unit =
    parameter.host.subscribe:
      case value: TermShape => listener(value)
      case _ => softAssert(false, "A type parameter's value host cannot contain activation envelopes")

  private[semantics] def publishParameter(symbol: VarSymbol, shape: TermShape | NoShape)(using ResolutionContext): Unit =
    shape match
      case value: TermShape if !symbol.decl.exists(_.isInstanceOf[TyParam]) => publishActivated(symbol, value)
      case _ => publishParameter(symbol.inferenceHost, shape)

  private[semantics] def publishParameter(host: Publisher.Data[ShapeEvent], shape: TermShape | NoShape)(using ResolutionContext): Unit = shape match
    case value: TermShape => host.publish(value)
    case _ => ()

  /** The type parameter `symbol` of a selected member, with the bounds that its header declares.
    * `bindings` gives the type arguments of the receiver: a bound can name a parameter of the
    * class that declares the member, as the types of the member's parameters and result can. */
  private def declaredParameter(symbol: VarSymbol, bindings: Map[VarSymbol, TypeArgument])
      (using ResolutionContext): DeclaredTypeParameter =
    symbol.decl match
      case S(p: TyParam) =>
        DeclaredTypeParameter(rctx.typeParameter(symbol), p.lower.map(t => declaredType(typeResolution(t), bindings)),
          p.upper.map(t => declaredType(typeResolution(t), bindings)))
      case _ => DeclaredTypeParameter(rctx.typeParameter(symbol), N, N)

  private[semantics] def bindTypeArguments(parameters: Ls[TypeShape.Parameter], marks: Ls[Marks], arguments: Ls[TypeArgument])
      (using ResolutionContext): Unit =
    // Establish every supplied position before publication can replay body
    // constraints or trigger observations of a mutually dependent parameter.
    // Missing supplied positions remain inferred; excess arguments are diagnosed
    // at the application, so only the common prefix has bindings here.
    parameters.zip(arguments).foreach((p, _) => rctx.markExplicitTypeArgument(p.symbol))
    markCarrier.enter(marks) match
      case Marked(_, context) => parameters.zip(arguments).foreach: (parameter, argument) =>
        val projected = argument.map(projectType)
        parameter.arguments.publish(TypeArgumentBinding(projected, context))
        // Reads observe only the output bound. Publishing it once here lets every read
        // subscribe to the value host directly (see listenTypeParameterValues).
        publishParameter(parameter.host, Marked(instanceShape(projected.output), context))
      case NoShape => ()

  /** Bounds constrain the instantiated references, never the shared checking
    * binders. Install them after suppliedness is recorded, so a lower bound is
    * checked against an explicit argument rather than widening its interface.
    * Recursive and mutually dependent bounds reuse the ordinary relation graph.
    */
  private def constrainQuantifiedBounds(parameters: Ls[DeclaredTypeParameter], substitution: TypeSubstitution)
      (using ResolutionContext): Unit =
    parameters.foreach: parameter =>
      val instance = ContextualType(parameterType(parameter.parameter).instantiate(substitution), Nil)
      parameter.lower.foreach(bound => constrainTypes(ContextualType(bound.instantiate(substitution), Nil), instance, N))
      parameter.upper.foreach(bound => constrainTypes(instance, ContextualType(bound.instantiate(substitution), Nil), N))

  /** Consume the scheme at its authoritative site. Specialized values and curried
    * tails carry instantiated references and no scheme, so later calls reuse it.
    */
  private def instantiateCallable(callable: CallableTypeShape, site: FlowSymbol, siteBinders: Opt[Set[VarSymbol]],
      marks: Ls[Marks])(using ResolutionContext): CallableTypeShape = callable.scheme match
    case N => callable
    case S(scheme) =>
      val key = (ShapeIdentity.key(callable), site, marks)
      rctx.state.instantiatedCallables.get(key) match
        case S(instantiated) => instantiated
        case N =>
          val substitution = rctx.instantiateTypeParameters(scheme.owner, site, scheme.parameters.map(_.parameter.symbol), siteBinders)
          def instantiate(tpe: DeclaredType): DeclaredType = tpe.instantiate(substitution)
          val instantiated = CallableTypeShape(callable.source,
            callable.paramLists.ne_map: params =>
              params.mapTypes(instantiate)
            , callable.result.map(instantiate), N, N, callable.declaration.map(_.copy(instances = substitution)), callable.wrappedResult)
          // Reentrant observations must find the view before supplied arguments
          // can publish candidates or trigger another observation of this call.
          rctx.state.instantiatedCallables(key) = instantiated
          callable.supplied.foreach: arguments =>
            val parameters: Ls[TypeShape.Parameter] = scheme.parameters.map: parameter =>
              val instance = substitution(parameter.parameter.symbol)
              rctx.typeParameter(instance)
            bindTypeArguments(parameters, marks, arguments)
          constrainQuantifiedBounds(scheme.parameters, substitution)
          instantiated

  def checkAscription(body: Term, sign: Term)(using ResolutionContext): Unit =
    constrainBy(sign, body)(listenTerm(body))

  /** Constrain the values that the function body `body` returns, including those of its explicit returns,
    * by the result type `sign` that its function declares. */
  def checkDeclaredResult(body: Term, sign: Term)(using ResolutionContext): Unit =
    constrainBy(sign, body)(listenResult(body))

  /** Register the written type `sign` and constrain by it each value that `values` delivers to its argument.
    * `site` is the term that produces these values, where diagnostics report them. */
  private def constrainBy(sign: Term, site: Term)(values: Listener => Unit)(using ResolutionContext): Unit =
    val resolution = typeResolution(sign)
    resolution.requireType()
    val expected = declaredType(resolution, Map.empty)
    values(shape => inferTypeArguments(expected.instantiate(rctx.instances), shape, Nil, S(site)))

  /** The results that callers of the function `lam` observe: instances of its declared result type, which is
    * an abstraction boundary as a definition's result annotation is, or the values that its body returns. */
  private[semantics] def listenLambdaResult(lam: Lam)(listener: Listener)(using ResolutionContext): Unit =
    lam.declaredResult match
      case S(sign) => listenTypeInstances(sign)(listener)
      case N => listenResult(lam.body)(listener)

  /** The lower endpoint is an ordinary observed value. inferTypeArguments installs
    * the edge before following either endpoint, including still-unbounded parameters.
    */
  private[semantics] def constrainTypes(lower: ContextualType, upper: ContextualType, site: Opt[Term])(using ResolutionContext): Unit =
    instanceShape(lower.tpe).exit(lower.marks).enter(upper.marks) match
      case value: TermShape => inferTypeArguments(upper.tpe, value, upper.marks, site)
      case NoShape => ()

  /** Constraints carry the uses of nested arguments as well as their interfaces. One
    * observation key covers both inference and namespace probes; a separate semantic
    * relation cache would discard a later use's namespaces before projecting its fields.
    * Diagnostic sites stay outside that key. Probes can reach the constraint directly or
    * through a type variable, and expose namespaces without supplying concrete structure.
    */
  private def inferTypeArguments(tpe: DeclaredType, value: TermShape, marks: Ls[Marks],
      site: Opt[Term])(using ResolutionContext): Unit =
    constrainValue(tpe, value, marks, site, fulfilled = false)

  /** Constrain a value observed at a written type. For the fulfillment of an async call, each
    * enclosing Promise in the written result contributes its payload's interface. */
  private def constrainValue(tpe: DeclaredType, value: TermShape, marks: Ls[Marks], site: Opt[Term],
      fulfilled: Bool)(using ResolutionContext): Unit =
    if !rctx.addTypeConstraint(tpe, value, marks, fulfilled) then return
    def observeValue(listener: ValueListener)(using ResolutionContext): Unit =
      listenInstanceFlow(value, TypeView.Provided)(ShapeObserver(listener, requireTypeNamespaces(_, tpe)))
    // Structural constraints already observe the lower endpoint. Bare parameters
    // and holes forward it symbolically, including probes arriving later, without
    // expanding its interface. An alias can contribute a namespace even when its
    // body only forwards a parameter, so it independently demands this observation.
    def observeNamespaces(using ResolutionContext): Unit =
      listenInstanceFlow(value, TypeView.Provided)(ShapeObserver.probes(requireTypeNamespaces(_, tpe)))
    val annotation = tpe.resolution.source
    def follow(tpe: DeclaredType, args: TypeApplication, captures: Ls[Marks],
        seen: Set[TypeResolution])(using ResolutionContext): Unit = if !seen(tpe.resolution) then
      val next = seen + tpe.resolution
      if tpe.namespaces.nonEmpty then observeNamespaces
      def observe(listener: (TermShape, Ls[Marks]) => ResolutionContext ?=> Unit)(using ResolutionContext): Unit =
        observeValue: actual =>
          actual.enter(captures) match
            // Structural children now live at the type's endpoint. Include the path back to
            // the annotation before the caller's path, so an explicit child argument returns
            // to its binding scope without crossing the enclosing function a second time.
            case actual: TermShape => listener(actual, captures ::: marks)
            case NoShape => ()
      def observeConcrete()(using ResolutionContext): Unit = value match
        // A concrete target stays fixed, but must receive bounds that arrive
        // through a symbolic source later. Concrete mismatch reporting is
        // separate from retaining this obligation in the graph.
        case Marked(_: InstanceShape, _) => observeValue(constrainValue(tpe, _, marks, site, fulfilled))
        case _ => ()
      def leaf(shape: TypeShape)(using ResolutionContext): Unit = shape match
        case TypeShape.CapturedArgument(arg) => follow(arg.input.instantiate(tpe.instances), noTypeArguments, captures, next)
        case parameter: TypeShape.Parameter =>
          val symbol = parameter.symbol
          val target = tpe.instances.get(symbol)
          val destination = target.fold(parameter)(rctx.typeParameter)
          val lower = value.enter(captures)
          if rctx.hasExplicitTypeArgument(target.getOrElse(symbol)) then
            destination.arguments.subscribe: supplied =>
              // Compare in the caller's scope, retaining the supplied
              // reference's endpoint for any further parameter constraint.
              val bound = supplied.argument.input.instantiate(tpe.instances)
              Marked(instanceShape(bound), supplied.marks).exit(captures).exit(marks) match
                case Marked(instance: InstanceShape, context) =>
                  val endpoint = if context == NoMarks then Nil else context :: Nil
                  value.exit(marks).enter(context) match
                    case actual: TermShape => constrainValue(instance.tpe, actual, endpoint, site, fulfilled)
                    case NoShape => ()
                case _ => ()
          else publishParameter(destination.host, lower)
        case input: TypeShape.Input => value.enter(captures) match
          case value: TermShape => input.host.publish(value)
          case NoShape => ()
        case TypeShape.Tuple(_) => observe((actual, context) => constrainTuple(tpe, actual, context, site))
        case TypeShape.Union(left, right) =>
          follow(declaredType(left, tpe), noTypeArguments, captures, next)
          follow(declaredType(right, tpe), noTypeArguments, captures, next)
        case TypeShape.Intersection(left, right) =>
          follow(declaredType(left, tpe), noTypeArguments, captures, next)
          follow(declaredType(right, tpe), noTypeArguments, captures, next)
        // Resolution approximates an upper union by constraining every component.
        // This supplies bounds without choosing branches or retaining alternative
        // constraint sets. Lower intersections likewise contribute independent
        // candidates through listenConstraintViews, avoiding candidate products.
        case TypeShape.Combined(formula) =>
          formula.orderedAtoms.foreach(atom => follow(atom.instantiate(tpe.instances), noTypeArguments, captures, next))
        case TypeShape.Record(_, fields) => observe((actual, context) => constrainRecord(fields.map((field, sign) =>
          (field, declaredField(sign, tpe, field.tsym.mutable), field.tsym.mutable)), actual, context, site))
        case _: TypeShape.Function => observe((actual, context) => constrainFunction(tpe, actual, context, site))
        case TypeShape.Polymorphic(_, _, body) =>
          follow(declaredType(body, tpe), args, captures, next)
        case TypeShape.Nominal(cls) if fulfilled && (cls.sym is prelude.builtins.Promise) =>
          fulfillment(cls.tparams)
        case TypeShape.Alias(sym, _) if fulfilled && (sym is prelude.builtins.Awaited) =>
          fulfillment(sym.defn.get.tparams)
        case TypeShape.Nominal(cls) => observeValue: value =>
          // A written Pattern interface hides the concrete receiver of subsequent calls.
          if State.runtimeSymbolsInitialized && (cls.sym is State.patternClsSymbol) then admitObjectInput(value)
          // Erasing a callback's signature must not erase the obligation to
          // check its implementation. Its unannotated inputs can receive any
          // value, independently of the calls observed through Function.
          listenTypeViews(tpe):
            case Marked(nominal: NominalInstanceView, _) if nominal.isInstanceOfClass(prelude.builtins.Function.defn.get) =>
              value.enter(captures) match
                case actual: TermShape =>
                  val provenance = ShapeProvenance(msg"The 'Function' type does not specify parameter types." -> N :: Nil)
                    .withTypeOrigin(annotation)
                  rctx.exposeValue(instantiateShape(actual, rctx.instances), provenance)
                case NoShape => ()
            case _ => ()
          val arguments = variantArguments(tpe, args, cls.tparams, tpe.positive).map(_.map(transportType(_, captures)))
          def constrainNominal(value: TermShape)(using ResolutionContext): Unit =
            val ShapeParts(actual, instances, _) = shapeParts(value)
            val (head, context) = actual.applicationHead
            def constrain(bound: TypeArgument, expected: TypeArgument)(using ResolutionContext): Unit =
              val actual = bound.instantiate(instances)
              constrainTypes(ContextualType(actual.output, context), ContextualType(expected.output, Nil), site)
              constrainTypes(ContextualType(expected.input, Nil), ContextualType(actual.input, context), site)
            def originalParameters()(using ResolutionContext): Unit = cls.tparams.zip(arguments).foreach: (param, pattern) =>
              val bound = parameterType(rctx.typeParameter(param.sym))
              constrain(argumentType(TypeArgument.invariant(bound), param, bound.resolution.source), pattern)
            def parent(ext: TermShape)(using ResolutionContext): Unit =
              // Parent arguments live at the parent's endpoint, which can cross
              // both class and enclosing scopes. Preserve those marks together
              // with the child's substitution on every step of the ancestry.
              transportShape(instantiateShape(ext, instances), context) match
                case value: TermShape => constrainNominal(value)
                case NoShape => ()
            head match
              case _: UnknownValueShape =>
                arguments.foreach: argument =>
                  inferTypeArguments(argument.output, value, marks, site)
              case ds: DefnShape =>
                if ds.clsDef.contains(cls) then originalParameters() else ds.ext.foreach(parent)
              case base: BaseShape =>
                if base.defn is cls then originalParameters() else base.ext.foreach(parent)
              case nominal: NominalInstanceView =>
                if nominal.defn is cls then cls.tparams.zip(arguments).foreach: (param, pattern) =>
                  nominal.bindings.get(param.sym).foreach(constrain(_, pattern))
                else nominalParent(nominal).foreach(parent)
              case tuple: TupleShape => parent(tuple.runtimeParent)
              case _ => ()
          // The ancestry traversal relates corresponding type arguments. A monomorphic target
          // has no such constraints, including when it is one alternative of a nominal union.
          if arguments.nonEmpty then constrainNominal(value)
        case TypeShape.Alias(_, N) => observeNamespaces
        case TypeShape.Top => ()
        // A tuple's Array parent publishes one Inferred candidate per distinct
        // element. As an upper bound the whole union has one obligation on the
        // symbolic source, independent of the candidate. Its first subscription
        // receives later source values too. Repeating it for every element would
        // replay every source value against every element before deduplication.
        case _: TypeShape.Inferred if tpe.interpretation.isEmpty =>
          tpe.resolution.currentShapes.head match
            case first: TypeShape.Inferred if first ne shape => ()
            case _ => observeConcrete()
        case _ => observeConcrete()
      def fulfillment(params: Ls[TyParam])(using ResolutionContext): Unit =
        softAssert(params.length == 1, "Promise and Awaited each declare one payload parameter")
        val payload = variantArguments(tpe, args, params, tpe.positive).head.output
        constrainValue(transportType(payload, captures), value, marks, site, fulfilled = true)
      tpe.listen: shape =>
        reduceType(tpe, args, shape).fold(leaf(shape)): step =>
          if step.alias.nonEmpty then observeNamespaces
          follow(step.tpe, step.args, step.marks ::: captures, next)
    // Alias expansion guards only unproductive cycles. Descending into a tuple,
    // nominal argument, or arrow installs another edge with its own cycle guard.
    withCanonicalType(tpe)(follow(_, noTypeArguments, Nil, Set.empty))

  /** Expose the results clients can obtain from a member, including later writes and overrides.
    * Use the receiver's type arguments from the current scope and its selection path in `marks`.
    * A member reached through its declaring class admits every invocation of that class.
    */
  private[semantics] def exposeMemberResult(td: TermDefinition, marks: Ls[Marks], path: ShapeProvenance)(using ResolutionContext): Unit =
    assert(rctx.state.isOwnedSym(td.tsym))
    val instances = rctx.instances
    memberResults(td).subscribeToShapes: result =>
      val source = result.member
      val (exits, at) = if source.tsym is td.tsym then (marks, path)
        else (InterfaceExposure.declarationExits(source, N), overrideExposure(source, path))
      instantiateShape(result.value, instances).exit(exits) match
        case value: TermShape =>
          val returned = source.body.filter(_ => (source.k is Fun) && memberSignature(source).isEmpty)
          rctx.withInstances(instances).exposeValue(value, returned.fold(at)(body => at.via(msg"This value is returned here." -> body.toLoc)))
        case NoShape => ()

  private def overrideExposure(td: TermDefinition, base: ShapeProvenance): ShapeProvenance =
    base.via(msg"Member '${td.tsym.nme}' overrides the exposed member here." -> td.headerLoc)

  private def inheritedExposure(base: TermDefinition): ShapeProvenance =
    ShapeProvenance.empty.via(msg"Member '${base.tsym.nme}' is inherited from another compilation unit." -> base.headerLoc)

  private enum MemberSlot:
    case Parameter(param: Param)
    case Result
    // A declared receiver supplies the arguments of its nominal type. A constructed receiver
    // carries its class arguments in the lookup's TypeSubstitution.
    case FieldWrite(bindings: Opt[Map[VarSymbol, TypeArgument]])

  private def slotSignature(td: TermDefinition, slot: MemberSlot)(using ResolutionContext): Opt[DeclaredType] = slot match
    case MemberSlot.Result => memberSignature(td).map(t => declaredType(typeResolution(t), Map.empty))
    case MemberSlot.FieldWrite(bindings) =>
      writtenSignature(td).map(t => declaredType(typeResolution(t), bindings.getOrElse(Map.empty), positive = false))
    case MemberSlot.Parameter(p) => parameterSignature(p).orElse:
      importedLegacySignature(td).flatMap: full =>
        registerLegacyParameterDomains(full, td.params)(using rctx.state.context)
        parameterSignature(p)

  /** Read the slot in the receiver and method scope where its type is needed. */
  private def listenDeclaredSlot(td: TermDefinition, slot: MemberSlot, project: DeclaredType => DeclaredType)
      (receive: ShapeListener[Opt[DeclaredType]])(using ResolutionContext): Unit =
    val legacy = if slot == MemberSlot.Result then importedLegacySignature(td) else N
    legacy match
      case S(full) =>
        listenLegacyResult(project(declaredType(typeResolution(full), Map.empty)), td.params, TypeView.Required)(r => receive(S(r)))
      case N => receive(slotSignature(td, slot).map(project))

  /** The site that reads a member's signature independently of calls to its implementation. */
  private def signatureSite(td: TermDefinition)(using ResolutionContext): Opt[FlowSymbol] =
    S(rctx.fieldProjectionSite(td.bsym))

  /** Interpret a written parameter, field, or result type in the class that declares or inherits the member. */
  private def projectSlot(td: TermDefinition, tpe: DeclaredType, marks: Ls[Marks],
      instances: TypeSubstitution, site: Opt[FlowSymbol])(using ResolutionContext): DeclaredType =
    // A constructor field's annotation belongs to the constructor parameter's scope.
    val path = if td.tsym.decl.exists(_.isInstanceOf[Param]) then marks
      else ExitMark(ResolutionBoundary(td.tsym), site, NoMarks) :: marks
    transportType(tpe.instantiate(instances), path)

  /** Instantiate a signature with the implementation's type parameters in order. A class
    * override supplies the path between method scopes. A split signature shares the member's
    * scope with its implementation. Calls can infer unpaired signature parameters. A body must
    * work for every choice of those parameters, so it reads their declared types.
    */
  private def instantiateMethodSignature(base: TermDefinition, implementation: TermSymbol,
      own: => Ls[VarSymbol], methodSite: => Opt[FlowSymbol], path: => Ls[Marks], checkingBody: Bool)
      (using ResolutionContext): TypeSubstitution =
    val formals = definitionBinders(base)
    if formals.isEmpty then return TypeSubstitution.empty
    val parameters = own
    if checkingBody && parameters.isEmpty then return TypeSubstitution.empty
    methodSite.fold(TypeSubstitution.empty): site =>
      val binders = union(lexicalBinders(implementation).map(_ ++ parameters), rctx.siteBindersOf(site))
      // One selection can reach several implementations of the same generic base.
      val group = rctx.instantiateTypeParameters((base.tsym, implementation), site, formals, binders)
      val arguments = parameters.map(p => TypeArgument.invariant(parameterType(rctx.typeParameter(p))))
      bindTypeArguments(formals.map(p => rctx.typeParameter(group(p))), path, arguments)
      if checkingBody && formals.lengthIs > parameters.length then group.without(formals.drop(parameters.length)) else group

  /** Interpret a base method's type parameters in the receiver and method scopes of its override. */
  private def overrideInstances(base: TermDefinition, overriding: TermDefinition, path: Ls[Marks],
      instances: TypeSubstitution, methodSite: TermDefinition => ResolutionContext ?=> Opt[FlowSymbol], checkingBody: Bool)(using ResolutionContext): TypeSubstitution =
    instances.withOverrides(instantiateMethodSignature(base, overriding.tsym, definitionBinders(overriding), methodSite(overriding),
      ExitMark(ResolutionBoundary(base.tsym), methodSite(base), NoMarks) ::
        (path :+ EntryMark(ResolutionBoundary(overriding.tsym), N, NoMarks)), checkingBody))

  /** Find the type a member declares or inherits for a parameter, a field, or a method result.
    * Start at `td` and use the nearest matching annotation on each override path. Parameters
    * correspond by position. A result selects the field's type or the method's final result.
    * A field write selects the input bound of the field's type at the receiver of the write.
    *
    * Call `receive` with the declaring member and its type in the lookup scope given by `marks`
    * and `instances`, applying the type arguments from each intervening parent clause. A path
    * with no matching annotation supplies its last member and `N`. A forward declaration can
    * supply a result after this call returns. `methodSite` selects the invocation of the declaring
    * method to read. When checking a body, unmatched binders stay abstract on every override edge.
    */
  private def listenDeclaredOrInheritedType(td: TermDefinition, slot: MemberSlot, marks: Ls[Marks],
      instances: TypeSubstitution, methodSite: TermDefinition => ResolutionContext ?=> Opt[FlowSymbol], checkingBody: Bool)
      (receive: (TermDefinition, Opt[DeclaredType]) => ResolutionContext ?=> Unit)(using ResolutionContext): Unit =
    def visit(td: TermDefinition, slot: MemberSlot, marks: Ls[Marks], instances: TypeSubstitution,
        seen: Set[TermSymbol])(emit: (TermDefinition, Opt[DeclaredType]) => ResolutionContext ?=> Unit)(using ResolutionContext): Unit =
      listenDeclaredSlot(td, slot, projectSlot(td, _, marks, instances, methodSite(td))): declared =>
        (declared, td.owner) match
        case (N, S(owner)) if !td.tsym.isPrivate && !seen(td.tsym) =>
          def inherit(parent: TermDefinition, path: Ls[Marks], substitution: TypeSubstitution,
              nominal: Opt[Map[VarSymbol, TypeArgument]])(using ResolutionContext): Unit =
            def fromSlot(slot: MemberSlot): Unit =
              val inherited = overrideInstances(parent, td, path, substitution, methodSite, checkingBody)
              visit(parent, slot, path, inherited, seen + td.tsym): (origin, tpe) =>
                emit(origin, tpe.map(t => transportType(t.instantiate(instances), marks)))
            slot match
              case MemberSlot.FieldWrite(_) => fromSlot(MemberSlot.FieldWrite(nominal))
              case MemberSlot.Result => fromSlot(MemberSlot.Result)
              case MemberSlot.Parameter(p) =>
                val source = codegen.OverrideLayout.correspondingParameters(td.publicParams, parent.publicParams).toOption
                  .flatMap(_.collectFirst { case (target, inherited) if target.sym is p.sym => inherited })
                source.fold(emit(td, N))(p => fromSlot(MemberSlot.Parameter(p)))
          def inherited(lookup: MemberLookup)(using ResolutionContext): Unit =
            var found = false
            lookup.visibleFrom(_ => false, reportInaccessible = false).foreachClassMember(rctx.instances): (name, path, substitution, nominal) =>
              found = true
              name.onComplete: () =>
                name.asTrm.flatMap(_.defn) match
                  case S(parent) if Inheritance.isOpen(parent) && !Inheritance.changesMemberKind(td, parent) =>
                    inherit(parent, path, substitution, nominal)
                  case _ => emit(td, N)
            if !found then emit(td, N)
          // A forward parent can still be elaborating its own body when its subclass
          // discovers this member. Its currently empty override links are inconclusive.
          owner.asDefnSym.whenDefined: cls =>
            (slot, cls.ext) match
              case (MemberSlot.FieldWrite(S(bindings)), S(parent)) =>
                // In `Middle[T] extends Slot[T]`, interpret the parent clause with the
                // arguments of the receiver whose field is being written.
                listenTypeViews(declaredType(typeResolution(parent.cls), bindings)): view =>
                  inherited(view.getMember(td.bsym.nme))
              case _ => listenInheritedMember(cls, td.bsym.nme)(inherited)
        case _ => emit(td, declared)
    visit(td, slot, marks, instances, Set.empty)(receive)

  /** Resolve an override's unannotated parameters, result and mutable field against the
    * inherited interface. An untyped base can also supply inputs observed at calls and writes.
    */
  private def inheritMemberSignature(base: TermDefinition, overriding: TermDefinition, parameters: Ls[(Param, Param)],
      inheritedMarks: Ls[Marks], instances: TypeSubstitution)(using ResolutionContext): Unit =
    lazy val checking = overrideInstances(base, overriding, inheritedMarks, instances, signatureSite, checkingBody = true)
    def exposeOmitted(tpe: DeclaredType)(using ResolutionContext): Unit =
      val source = tpe.resolution.source
      val path = ShapeProvenance.empty
        .via(msg"Member '${base.tsym.nme}' is declared here." -> base.headerLoc)
        .via(msg"This overriding annotation leaves a type argument unspecified." -> source.toLoc)
      exposeTypeHoles(tpe, UnknownValueShape(source, fromPublicInterface = true)(path))
    // The parent clause names one receiver. A call or write through any receiver of
    // the base can reach the override, including one from a different allocation site.
    lazy val baseExit = ExitMark(ResolutionBoundary(base.tsym), N, NoMarks) ::
      receiverPath(inheritedMarks)((_, _) => N)
    def forwardInputs(host: ShapeHost, slot: MemberSlot, foreignInput: ResolutionContext ?=> TermShape)(receive: Listener): Unit =
      def forward(input: TermShape, path: Ls[Marks])(using ResolutionContext): Unit =
        val value = instantiateShape(input, rctx.instances.withOverrides(instances))
        transportShape(value, path) match
          case value: TermShape => receive(value)(using rctx.withInstances(TypeSubstitution.empty))
          case NoShape => ()
      listenValueHost(host)(forward(_, baseExit))
      // An imported declaration may have no recorded external inputs in its producer.
      if !rctx.state.isOwnedSym(base.tsym) then
        listenDeclaredOrInheritedType(base, slot, Nil, TypeSubstitution.empty, signatureSite, checkingBody = true): (_, tpe) =>
          forward(tpe.fold(foreignInput)(instanceShape), inheritedMarks)
    if base.k is syntax.MutVal then
      slotSignature(overriding, MemberSlot.Result) match
        case S(tpe) => exposeOmitted(tpe)
        case N =>
          def foreignWrite(using ResolutionContext): TermShape =
            val ref = MemberRef(base.bsym)(N, rctx.fieldProjectionSite(base.bsym))
            InterfaceExposure.fieldInput(base.tsym, ref, inheritedExposure(base))
          forwardInputs(rctx.memberVariable(base.tsym), MemberSlot.Result, foreignWrite)(writeField(overriding.tsym, _, Nil))
    else if parameters.nonEmpty then
      val scope = ResolutionBoundary(overriding.tsym)
      val entry = signatureSite(overriding)
      parameters.foreach: (target, inherited) =>
        parameterSignature(target) match
          case S(tpe) => exposeOmitted(tpe)
          case N =>
            def admit(value: TermShape)(using ResolutionContext): Unit =
              publishParameter(target.sym, MarkedShape.enter(value, scope, entry))
            val slot = MemberSlot.Parameter(inherited)
            slotSignature(base, slot) match
              case S(tpe) =>
                // The base parameter's value host can contain binders private to its body.
                // The override inherits the public domain in its own method scope.
                admit(instanceShape(transportType(tpe.instantiate(checking), baseExit)))
              case N =>
                val rest = base.publicParams.exists(_.variadic.exists(_.param.sym is inherited.sym))
                def foreignArgument(using ResolutionContext): TermShape =
                  InterfaceExposure.parameterInput(inherited, rest, inheritedExposure(base))(this)._2
                forwardInputs(inherited.sym, slot, foreignArgument)(admit)

    if writtenSignature(overriding).isEmpty then
      listenDeclaredOrInheritedType(base, MemberSlot.Result, inheritedMarks, checking, signatureSite, checkingBody = true): (origin, declared) =>
        declared.filter(_ => origin.generatorAnnotation.isEmpty).foreach: result =>
          val expected = captureType(result, overriding.tsym)
          overriding.body.foreach: body =>
            listenDefinitionResult(overriding, TypeSubstitution.empty): value =>
              val target = expected.instantiate(rctx.instances)
              if origin.asyncAnnotation.nonEmpty then
                // JavaScript adopts returned promises before a caller receives the fulfillment.
                listenAwaitedValue(value, body)(constrainValue(target, _, Nil, S(body), fulfilled = true))
              else inferTypeArguments(target, value, Nil, S(body))

  /** The possible results of calls or field reads through `td`, across its invocations and overrides. */
  private def memberResults(td: TermDefinition)(using caller: ResolutionContext): MemberResults =
    // The declaration has one result host. Each reader applies its own receiver's bindings and exits.
    given ResolutionContext = caller.withInstances(TypeSubstitution.empty)
    rctx.state.workspace.memberResults.get(td.tsym) match
      case S(results) => results
      case N =>
        val results = new MemberResults
        // Replaying the body of a recursive member can request its results again.
        rctx.state.workspace.memberResults(td.tsym) = results
        results.inferenceHost
        def returned(shape: TermShape)(using ResolutionContext): Unit =
          results.inferenceHost.publish(MemberResult(td, instantiateShape(shape, rctx.instances)))
        val written = memberSignature(td).nonEmpty
        if written || (td.body.nonEmpty && !Inheritance.isExternal(td)) then
          listenDefinitionResult(td, TypeSubstitution.empty)(returned)
        if !written && isAssignableField(td) then listenMemberVariable(td.tsym)(returned)
        results

  /** Expand fixed tuple spreads before matching positions. Unknown-length
    * segments share the remaining middle elements, as with declared parameter
    * lists; their symbolic fields retain both input and output type arguments.
    */
  private def constrainTuple(expected: DeclaredType, actual: TermShape, marks: Ls[Marks],
      site: Opt[Term])(using ResolutionContext): Unit =
    listenTypeViews(expected, TypeView.Required):
      case Marked(tuple: TupleShape, context) =>
        def constrain(field: TupleShape.Fixed, value: TermShape)(using ResolutionContext): Unit =
          listenTupleFieldArgument(field): argument =>
            argument.foreach(bound => inferTypeArguments(transportType(bound.input, context :: Nil), value, marks, site))
        val (leading, rest) = tuple.layout.segments.span(_.isInstanceOf[TupleShape.Fixed])
        val (trailing, middle) = rest.reverse.span(_.isInstanceOf[TupleShape.Fixed])
        val positions = leading ::: trailing.reverse
        actual match
          case unknown @ Marked(_: UnknownValueShape, _) =>
            tuple.layout.fields.foreach(constrain(_, unknown))
          case Marked(supplied: TupleShape, suppliedContext) =>
            val arity = Arity(leading.length, leading.length, middle.nonEmpty, trailing.length)
            zipTupleShapes(Nil, arity, supplied, suppliedContext): (index, shape) =>
              shape match
                case value: TermShape if arity.hasRest && index == leading.length =>
                  listenArrayElements(value): element =>
                    middle.foreach(segment => constrain(segment.element, element))
                case value: TermShape =>
                  val position = if arity.hasRest && index > leading.length then index - 1 else index
                  constrain(positions(position).element, value)
                case NoShape => ()
          case _ =>
            listenArrayElements(actual): element =>
              tuple.layout.fields.foreach(constrain(_, element))
      case _ => ()

  /** Structural constraints follow declared fields only. This supplies generic
    * argument inference and callback checking without refining the annotation
    * with additional properties from an actual record.
    * The values that a record type describes can be assigned values of the input types of its `mutable` fields
    * (see RcdField) through it, so the actual value's assignable field receives them, just like the
    * parameters of an actual callback receive values of their declared types (see `constrainFunction`).
    * Its other fields receive no input: `assignField` rejects the assignments through them.
    * An actual record can supply a field that is not mutable where the record type requires a `mutable` one.
    * No input reaches such a field, and this is not reported here: an expected union constrains the actual
    * value against each of its components, so `{x: 1}` reaches the component `{mut x: Int}` of
    * `{mut x: Int} | {x: Int}` although it is a valid value of the union. Type checking is to reject the
    * actual records that satisfy no component.
    * Writes through structural interfaces need not contribute their individual values to
    * concrete fields, but still constrain assigned callbacks against the input type (see `assignField`).
    */
  private def constrainRecord(fields: Ls[(RcdField, TypeArgument, Bool)],
      actual: TermShape, marks: Ls[Marks], site: Opt[Term])(using ResolutionContext): Unit =
    fields.foreach: (field, expected, mutable) =>
      val flow = rctx.fieldProjectionSite(field.sym)
      def receive(value: TermShape)(using ResolutionContext): Unit = inferTypeArguments(expected.output, value, marks, site)

      actual match
        case Marked(_: UnknownValueShape, _) => receive(actual)
        case _ =>
          // Operations through the record type lose the receiver of this member.
          admitMemberInput(actual, field.key.get)
          // A structural interface only describes public members.
          val lookup = actual.getMember(field.key.get).visibleFrom(_ => false, reportInaccessible = false)
          listenMemberValue(lookup, flow, field.rhs, TypeSubstitution.empty, () => ())(receive)
          if mutable then resolveFieldWrite(lookup)((target, inner) =>
            listenTypeInstances(expected.input)(writeField(target, _, inner))
          ): input =>
            listenTypeInstances(expected.input)(inferTypeArguments(input, _, marks, site))

  /** Read a member using the same declaration and scope rules for ordinary
    * constraints and implicit protocol observations. The caller decides whether
    * a missing/opaque member contributes uncertainty or no new constraint.
    */
  private[semantics] def listenMemberValue(info: MemberLookup, flow: FlowSymbol, source: Term,
      instances: TypeSubstitution, unresolved: () => ResolutionContext ?=> Unit)(receive: Listener)
      (using ResolutionContext): Unit = info match
    case MemberLookup.All(members) => members.foreach(listenMemberValue(_, flow, source, instances, unresolved)(receive))
    case MemberLookup.Contextual(nested, substitution) => listenMemberValue(nested, flow, source, instances.withOverrides(substitution), unresolved)(receive)
    case MemberLookup.Found(member, inner) =>
      def read(value: TermShape)(using ResolutionContext): Unit = receive(instantiateShape(value, instances))
      def initial(sym: BlockMemberSymbol, path: Ls[Marks]): Unit =
        fromBMS(sym, flow, path, read, source, _ => (), false)(using rctx.withInstances(instances))
      member match
        case member: RecordMember => member.readSources(inner)(initial, (field, path) =>
          listenAssignedValues(field, flow, path)(read)(using rctx.withInstances(instances)))
        case sym: BlockMemberSymbol => initial(sym, inner)
    case declared: MemberLookup.Declared => listenDeclaredValue(declared, flow, source, instances)(receive)
    case MemberLookup.Typed(tpe = tpe, marks = inner) =>
      receive(instanceShape(transportType(instantiateType(tpe.output, instances), inner)))
    case MemberLookup.Dynamic(inner) => DynShape().exit(inner) match
      case value: TermShape => receive(value)
      case NoShape => ()
    case MemberLookup.Indexed(fields, inner) => fields.foreach: field =>
      listenTupleField(field): value =>
        transportShape(instantiateShape(value, instances), inner) match
          case value: TermShape => receive(value)
          case NoShape => ()
    case _ => unresolved()

  /** Read a member through its declared interface in the receiver's scope.
    * Keep the type deferred so callers can specialize it before observing its members.
    */
  private def listenDeclaredValue(declared: MemberLookup.Declared, flow: FlowSymbol, source: Term, instances: TypeSubstitution)
      (receive: Listener)(using ResolutionContext): Unit =
    val MemberLookup.Declared(member, bound, inner, annotation) = declared
    listenDeclaredMember(member, bound, flow, source, annotation, _ => (), receiver = false, inner, N): value =>
      transportShape(instantiateShape(value, instances), inner) match
        case value: TermShape => receive(value)
        case NoShape => ()

  /** Function constraints reverse the parameter flow and preserve result flow.
    * Read an implementation only while checking it against its declared interface;
    * calls through that interface continue to expose only the declared result.
    */
  private[semantics] def constrainFunction(expected: DeclaredType, source: TermShape, marks: Ls[Marks],
      site: Opt[Term])(using ResolutionContext): Unit =
    val ShapeParts(actual, instances, _) = shapeParts(source)
    // `mismatched` is the location of the parameter list that does not fit `expected`. The function that
    // writes this list can be a callback or a function that a definition returns for a parameter list
    // written after those of its signature, so the message names neither.
    def arityError(expected: DeclaredType, mismatched: Opt[Loc])(using ResolutionContext): Unit =
      val messages =
        msg"Parameter list does not match its declared function type." -> mismatched ::
        msg"The expected function type is declared here." -> expected.resolution.source.toLoc :: Nil
      // A use site tells where a function meets its expected type, as an argument for example. When the site
      // is the function literal that writes the mismatched list, directly or as one of its curried lists, there
      // is no other use to report, and `mismatched` locates the list. This is the case of a definition body
      // checked against its signature, including the lists that `fun f(x)(y)` writes after those of the signature.
      val function = actual.applicationHead._1 match
        case intro: IntroShape => S(intro.trm)
        case _ => N
      def writes(literal: Term): Bool = function.exists(_ is literal) || (literal match
        case Lam(_, body) => writes(body)
        case _ => false)
      site.filterNot(writes) match
        case S(use) => resolError(use, messages)
        case N => rctx.report(ErrorReport(messages))
    actual match
      case Marked(_: InstanceShape, _) =>
        listenConstraintViews(actual)(constrainFunction(expected, _, marks, site))
        return
      case _ => ()
    val context = actual.applicationHead._2
    def results(listener: Listener)(using ResolutionContext): Unit = actual.applicationHead._1 match
      case intro: IntroShape => intro.trm match
        case lam: Lam => listenLambdaResult(lam)(shape => listener(instantiateShape(shape, instances)))(using rctx.withInstances(instances))
        case _ => ()
      case ds: DefnShape => ds.defn match
        case td: TermDefinition => listenDefinitionResult(td, instances)(shape =>
          listener(instantiateShape(shape, instances)))(using rctx.withInstances(instances))
        case _ => ()
      case _ => ()
    def matchLists(expected: DeclaredType, remaining: Ls[(ParamList, Ls[Marks])])(using ResolutionContext): Unit =
      listenTypeViews(expected, TypeView.Required):
        case Marked(callable: CallableTypeShape, expectedContext) => remaining match
          case (params, _) :: tail =>
            val declared = callable.paramLists.head
            if callbackArityMismatch(Arity(params), declared) then
              arityError(expected, params.toLoc.orElse(actual.toLoc))
            // Diagnostics must not disconnect parameter or result constraints.
            val allParams = params.allParams
            zipCallbackArguments(context, Arity(params), declared, callable.source, expectedContext)(
              (index, shape) => constrainParameterIn(allParams(index), shape, context, instances, site, S(actual)))
            callable.result.foreach: ret =>
              tail match
                case Nil => results: shape =>
                  shape.exit(context).enter(expectedContext) match
                    case value: TermShape => inferTypeArguments(ret, value, marks, site)
                    case NoShape => ()
                case _ => matchLists(ret, tail)
          case Nil => ()
        case Marked(record: RecordTypeShape, _) =>
          // The type and the mutability of a field of intersected record types already combine all its
          // declarations, so one constraint per key suffices. The first declaration only locates it: its
          // symbol identifies the site of the read, and its term is where a failed read is reported.
          val fields = record.fields.iterator.flatMap: (name, tpe) =>
            record.declarations(name).headOption.map((_, tpe, record.mutable(name)))
          constrainRecord(fields.toList, actual, marks, site)
        case _ => ()
    actual match
      case Marked(_: UnknownValueShape, _) =>
        listenTypeViews(expected, TypeView.Required):
          case Marked(callable: CallableTypeShape, _) =>
            callable.result.foreach(ret => inferTypeArguments(ret, actual, marks, site))
          case _ => ()
      case Marked(givenType: CallableTypeShape, actualContext) =>
        listenTypeViews(expected, TypeView.Required):
          case Marked(wanted: CallableTypeShape, expectedContext) =>
            val domain = givenType.paramLists.head
            val expectedDomain = wanted.paramLists.head
            if callbackArityMismatch(Arity(domain), expectedDomain) then
              arityError(expected, actual.toLoc)
            patternApplication(givenType, actualContext) match
              case S((pattern, results, outer)) =>
                // The method applies the matcher of a pattern object to the inputs of the expected
                // type, at calls that resolution does not see. These inputs enter the definition at
                // the site of the object, with its other untracked inputs (see `admitObjectInput`),
                // so their results stay apart from those of the calls that resolution follows.
                val path = ExitMark(ResolutionBoundary(pattern.sym), S(singletonSite(pattern.sym)), NoMarks) :: outer
                zipCallbackArguments(path, Arity(domain), expectedDomain, wanted.source, expectedContext): (_, input) =>
                  input match
                    case value: TermShape => publishActivated(results.input, value)(using rctx.withInstances(instances))
                    case NoShape => ()
                wanted.result.foreach: ret =>
                  listenPatternResult(results, path): output =>
                    transportShape(output, path) match
                      case value: TermShape => value.enter(expectedContext) match
                        case value: TermShape => inferTypeArguments(ret, value, marks, site)
                        case NoShape => ()
                      case NoShape => ()
              case N =>
                val allParams = domain.allParams
                zipCallbackArguments(actualContext :: Nil, Arity(domain), expectedDomain, wanted.source, expectedContext)(
                  (index, shape) => allParams(index).tpe.foreach: tpe =>
                    shape match
                      case value: TermShape => inferTypeArguments(tpe, value, context, site)
                      case NoShape => ()
                  )
                wanted.result.foreach: ret =>
                  def receive(shape: TermShape)(using ResolutionContext): Unit = shape.exit(actualContext).enter(expectedContext) match
                    case value: TermShape => inferTypeArguments(ret, value, marks, site)
                    case NoShape => ()
                  listenCallableResult(givenType)(receive)
          case _ => ()
      case _ => matchLists(expected, actual.unappliedParams)

  /** Match a callable's written domains to implementation parameters, across curried lists
    * and separate signatures. Types arrive at the use site with the receiver's bindings.
    * A separate signature also diagnoses an incompatible layout when it specifies a single arrow.
    * Compound signatures contribute all their input types without selecting a calling convention.
    */
  private def matchParameterTypes(signature: Term, lists: Ls[ParamList])(
      receive: (Param, DeclaredType) => ResolutionContext ?=> Unit)(using ResolutionContext): Unit =
    def singleArrow(tpe: DeclaredType, args: TypeApplication, seen: Set[TypeResolution])(using ResolutionContext): Bool =
      if seen(tpe.resolution) then false else
        val next = seen + tpe.resolution
        tpe.shapes match
          case (_: TypeShape.Function) :: Nil => true
          case TypeShape.Polymorphic(params, _, body) :: Nil =>
            singleArrow(declaredType(body, tpe.withoutBinders(params.map(_.parameter.symbol))), args, next)
          case TypeShape.CapturedArgument(arg) :: Nil => singleArrow(arg.input.instantiate(tpe.instances), args, next)
          case shape :: Nil => reduceType(tpe, args, shape).exists(step => singleArrow(step.tpe, step.args, next))
          case _ => false
    def loop(value: TermShape, remaining: Ls[ParamList], checkLayout: Bool)(using ResolutionContext): Unit = remaining match
      case Nil => ()
      case params :: tail => listenInstanceFlow(value, TypeView.Required):
        case Marked(callable: CallableTypeShape, marks) =>
          val declared = callable.paramLists.head
          val check = checkLayout && (value match
            case Marked(instance: InstanceShape, _) => singleArrow(instance.tpe, noTypeArguments, Set.empty)
            case _ => false)
          if check && Arity(params) != Arity(declared) then
            rctx.report(ErrorReport(
              msg"Implementation parameter list does not match its separate signature." -> params.toLoc ::
              msg"The signature has different required, optional, variadic, or trailing parameter positions." -> signature.toLoc :: Nil))
          val all = params.allParams
          zipDeclaredParameters(Arity(params), declared): (index, tpe) =>
            receive(all(index), transportType(tpe, marks :: Nil))
          if tail.nonEmpty then listenCallableResult(callable): result =>
            transportShape(result, marks :: Nil) match
              case shape: TermShape => loop(shape, tail, check)
              case NoShape => ()
        case _ => ()
    loop(instanceShape(declaredType(typeResolution(signature), Map.empty)), lists, checkLayout = true)

  /** Check obvious arity and droppability mismatches. Different variadic layouts
    * need not agree: a callback may collect trailing arguments in its rest parameter
    * or take fixed interface arguments from the end. More involved compatibility
    * questions belong to type checking, rather than a structural-equality check.
    * For fixed callbacks, diagnose trailing inputs that remain out of reach even
    * when callers omit all optional leading and variadic arguments.
    */
  private def callbackArityMismatch(actual: Arity, expected: DeclaredParams): Bool =
    val trailingCapacity = (actual.leading - expected.leadingRequired).max(0)
    actual.required > Arity(expected).required
      || !actual.hasRest && expected.variadic.exists(!_.param.flags.droppable)
      || !actual.hasRest && expected.params.drop(actual.leading).exists(!_.flags.droppable)
      || !actual.hasRest && expected.trailing.drop(trailingCapacity).exists(!_.flags.droppable)

  /** Approximate a declared argument list without choosing a compound signature's
    * branch or enumerating spread lengths. Equal layouts retain whole parameter
    * annotations. Otherwise align a guaranteed prefix and suffix, and join all
    * remaining flows at every possible middle position. In particular, an unknown
    * position must not erase a known element type or a symbolic inference endpoint.
    * Each position receives one value type. Extracted array elements use their output
    * bound; a rest parameter retains both element bounds inside its Array type.
    */
  private def zipDeclaredParameters(arity: Arity, declared: DeclaredParams)(
      publish: (Int, DeclaredType) => ResolutionContext ?=> Unit)(using ResolutionContext): Unit =
    def assign(index: Int, param: DeclaredParam): Unit = param.tpe.foreach(tpe => publish(index, tpe))
    def rest(tpe: DeclaredType)(using ResolutionContext): Unit = publish(arity.leading, tpe)
    if arity == Arity(declared) then
      declared.allParams.zipWithIndex.foreach((sign, index) => assign(index, sign))
    else
      val sharedTail = arity.trailing.min(declared.trailing.length)
      val alignedTail = arity.trailing == declared.trailing.length
      val prefix = if alignedTail then arity.leading.min(declared.params.length)
        else arity.leadingRequired.min(declared.leadingRequired)
      declared.params.take(prefix).zipWithIndex.foreach((sign, index) => assign(index, sign))
      declared.trailing.takeRight(sharedTail).zipWithIndex.foreach: (sign, index) =>
        assign(arity.leading + 1 + arity.trailing - sharedTail + index, sign)
      val positions = (prefix until arity.leading) ++
        (arity.leading + 1 until arity.leading + 1 + arity.trailing - sharedTail)
      val middle = declared.params.drop(prefix) ::: declared.trailing.dropRight(sharedTail)
      middle.foreach(sign => positions.foreach(assign(_, sign)))
      def restElement(element: TypeArgument, marks: Marks)(using ResolutionContext): Unit =
        val argument = element.map(transportType(_, marks :: Nil))
        positions.foreach(index => publish(index, argument.output))
        if arity.hasRest then rest(arrayType(argument))
      declared.rest.foreach: rest =>
        listenTypeViews(rest, TypeView.Provided):
          case Marked(array: NominalInstanceView, marks) =>
            arrayElementType(array).foreach(restElement(_, marks))
          case Marked(tuple: TupleShape, marks) =>
            tuple.layout.fields.foreach: field =>
              listenTupleFieldArgument(field):
                case S(argument) => restElement(argument, marks)
                case N => arrayElementType(tuple.arrayParent).foreach(restElement(_, marks))
          case _ => ()
      if arity.hasRest then
        // Slicing can change a tuple-typed rest's length. Keep its element types
        // above, but widen the length to avoid false arity errors on forwarding.
        // Scalar middle inputs likewise contribute an Array of their declared type.
        middle.flatMap(_.tpe).foreach(tpe => rest(arrayType(TypeArgument.invariant(tpe))))
        if middle.flatMap(_.tpe).isEmpty then
          // Even an empty or still-unresolved rest supplies the Array interface.
          rest(arrayType(TypeArgument.invariant(extremeType(false))))

  /** Resolve the collection interface on first observation. Positional
    * matches and spreads read the layout directly. They need no union of
    * the values of every field in every suffix.
    */
  private[semantics] def sliceReceiver(slice: TupleShape.Slice)(using caller: ResolutionContext): InstanceShape =
    given ResolutionContext = caller.inGraph(slice.origin).withInstances(slice.origin.instances)
    rctx.tupleFactsOf(slice.layout).sliceOf(slice):
      val element = arrayElementType(slice.layout.arrayParent).get
      instanceShape(lazySliceType(element))

  /** Instantiate the declared result of Runtime.Tuple.lazySlice at the element
    * type of the middle. The runtime imports its implementation from JavaScript,
    * so its body alone would allow arbitrary member selections.
    */
  private def lazySliceType(element: TypeArgument)(using ResolutionContext): DeclaredType =
    val helper = State.tupleLazySliceSymbol.defn.get
    (helper.typeParamSymbols, memberSignature(helper)) match
      case (parameter :: Nil, S(signature)) =>
        // The signature refers to the helper's type parameter in its own scope.
        // Bring the element type in before moving the result back out.
        val argument = element.map(captureType(_, helper.tsym))
        // Keep the written result until the view is requested. Normalizing this
        // intersection here embeds the element host in its dependency graph.
        // An empty slice never publishes an element, so the resolver would wait
        // forever before exposing even length or at.
        val result = DeclaredType(typeResolution(signature), Map(parameter -> argument), TypeSubstitution.empty, true)(N)
        transportType(result, ExitMark(ResolutionBoundary(helper.tsym), N, NoMarks) :: Nil)
      case _ => lastWords("Runtime.Tuple.lazySlice must declare one element type parameter and a result type")

  private def arrayType(element: TypeArgument)(using ResolutionContext): DeclaredType =
    appliedType(prelude.builtins.Array, new ::(element, Nil))

  /** Synthesized applications need stable resolution identities: reference interning
    * cannot merge newly allocated TypeResolution nodes. One template per constructor
    * reads its symbolic arguments through ordinary bindings. Each application supplies
    * its own observed arguments, so caching the template cannot capture the first use's
    * namespaces. Inference inputs remain symbolic and retain later flows.
    * For the same reason, no node of the template has the source term or the error reporter
    * of an application: a diagnostic about an application must cite its arguments and its
    * own witnesses, not the first application of the same constructor. The template is
    * complete by construction, so validating it cannot report an error.
    */
  private def appliedType(symbol: ClassSymbol | TypeAliasSymbol, arguments: NELs[TypeArgument])
      (using ResolutionContext): DeclaredType =
    val parameters = symbol.defn.get.tparams
    val template = TypeResolution.application(symbol)(typeResolution)
    softAssert(parameters.length == arguments.length, "A synthesized type application must supply every parameter")
    declaredType(template, parameters.iterator.map(_.sym).zip(arguments).toMap)

  /** Fixed callback interfaces describe an ordinary argument tuple. Variable
    * layouts use the same flow approximation as separate signatures.
    */
  private def zipCallbackArguments(mss: Ls[Marks], arity: Arity, declared: DeclaredParams, source: Term, marks: Marks)(
      publish: (Int, TermShape | NoShape) => ResolutionContext ?=> Unit)(using ResolutionContext): Unit =
    def fields(params: Ls[DeclaredParam]): Ls[TupleShape.Fixed] = params.map: param =>
      param.tpe match
        case S(tpe) => TupleShape.TypedField(TypeArgument.invariant(tpe), Nil)
        case N => TupleShape.UnknownField(source, Nil)
    if !declared.hasRest && declared.leadingRequired == declared.params.length && arity.required <= declared.params.length then
      zipTupleShapes(mss, arity, TupleShape(source, fields(declared.params))(this), marks)(publish)
    else
      zipDeclaredParameters(arity, declared): (index, tpe) =>
        listenTypeInstances(tpe)(shape => publish(index, shape.exit(marks).enter(mss)))
  
  /** An immutable tuple exposes the union E of its field types through `Array[out E]`.
    * Mutable literals have their own invariant Array interface.
    * Cache the parent before following fields because a recursive field may require that same interface.
    */
  private[semantics] def tupleArrayParent(tuple: TupleShape)(using ResolutionContext): NominalInstanceView =
    TypeResolution.tupleParent(tuple) { elements =>
      val cls = prelude.builtins.Array.defn.get
      softAssert(cls.tparams.length == 1, "The builtin Array must have one element type parameter")
      // The elements are the tuple's own contents, observed in its scope and
      // through the substitution the tuple retains.
      elements.recordTemplateBinders(shapeSupport(tuple))
      val element = TypeArgument(extremeType(false), declaredType(elements, Map.empty))
      NominalInstanceView(cls, Map(cls.tparams.head.sym -> element), implicitParent(cls))(N, ShapeProvenance.empty)(this)
    } { elements =>
      tuple.layout.fields.foreach: field =>
        listenTupleField(field): value =>
          elements.publish(TypeShape.Inferred(value))
    }

  /** Mutable literals share Array's existing element parameter, with an allocation
    * mark to keep distinct arrays and enclosing call activations independent.
    * Seed the interface before following elements so empty and recursive arrays
    * can receive writes. No positions or lengths survive this conversion.
    */
  private def mutableArray(source: Term.Mut, underlying: Tup)(using ResolutionContext): TermShape =
    TypeResolution.mutableArray(source):
      elements =>
        val cls = prelude.builtins.Array.defn.get
        softAssert(cls.tparams.length == 1, "The builtin Array must have one element type parameter")
        val param = cls.tparams.head.sym
        val site = FlowSymbol("mutable array")(using rctx.owner)
        val context = ExitMark(ResolutionBoundary(cls.sym), S(site), NoMarks)
        // The parameter host receives this allocation's elements as templates
        // written at the literal, distinguished from other allocations by marks.
        elements.recordTemplateBinders(lexicalBinders(underlying))
        elements.publish(rctx.typeParameter(param))
        // A nominal interface lives at the literal's use site. Its element
        // reference points back into the allocation; putting the allocation exit
        // on the whole interface would also exit a selected method's class scope
        // twice, once here and once in NominalInstanceView.getMemberImpl.
        val element = transportType(declaredType(elements, Map.empty), context :: Nil)
        val shape = NominalInstanceView(cls, Map(param -> TypeArgument.invariant(element)), implicitParent(cls))(N, ShapeProvenance.empty)(this)
        def connect(): Unit =
          listenTerm(underlying): tuple =>
            listenArrayElements(tuple): element =>
              publishParameter(param, element.enter(context :: Nil))
        (shape, connect)

  /** A module's members cross no instance boundary of their own. Class and object members
    * leave their instance scope through the receiver (see `OuterCtx.resolutionBoundary`). */
  private def sharesEnclosingScope(sym: DefinitionSymbol[?]): Bool = sym.asMod.isDefined

  /** The site at which every read of the object `obj` leaves the body of its class. The object is one
    * stored instance of that class: its reads share this site, as the reads of a variable that holds an
    * instance share the site of the `new` expression that created it. The object of a pattern is the
    * one instance of the definition of the pattern, whose scope its reads leave. */
  private def singletonSite(obj: ModuleOrObjectSymbol | PatternSymbol)(using ResolutionContext): FlowSymbol =
    rctx.state.singletonSites.getOrElseUpdate(obj, FlowSymbol(s"object ${obj.nme}")(using rctx.owner))

  /** Member lookup on a declared nominal interface reached through `receiver`.
    *
    * A member's signature is interpreted at its class's definition: its Capture
    * nodes cross from the member into the class's enclosing scopes. The receiver
    * path, however, starts where the value was created or annotated, which can be
    * nested more deeply. For example, in
    * `fun mk(xs) = xs.map((x, ...) => mk([x]))`, the tuple `[x]` is created in
    * one activation of `mk` and passed to another, so its path is `↘mk ↗mk`,
    * whereas `mk([1])` passes a tuple with path `↘mk`. The innermost exits of
    * scopes that do not enclose the class's definition (here, the first `↗mk`,
    * since `Array` is global) are the value's provenance. They transport the
    * class's type-argument bindings, but do not move the member's scope.
    * Appending the whole path to the member instead places the scope of `map`
    * inside `mk` for one receiver and outside it for the other. Both receivers
    * share the `U` instance of the same `map` selection. Candidates published
    * through one path then cross the same scope twice when they are read
    * through the other path.
    */
  private[semantics] def nominalMember(view: NominalInstanceView, name: MemberKey, receiver: Marks)(using ResolutionContext): MemberLookup =
    val defn = view.defn
    // References to modules introduce no value invocation boundary.
    val scope = if sharesEnclosingScope(defn.sym) then N else S(ResolutionBoundary(defn.sym))
    def inherited: MemberLookup =
      (MemberKey.index(name), arrayElementType(view)) match
        // An element's value keeps its whole path, including its provenance.
        case (S(index), S(element)) if index >= 0 =>
          MemberLookup.Indexed(TupleShape.TypedField(element, Nil) :: Nil, Nil).withMarks(receiver :: Nil)
        case _ =>
          // The parent is referenced inside the class, like its own members'
          // annotations: `class Int extends Num` captures `Num` into Int's
          // scope. An inherited member exits that scope before the receiver
          // path applies, just like an own member.
          val parentMember = nominalParent(view).fold[MemberLookup](MemberLookup.Missing): parent =>
            val Marked(parentView, inner) = parent
            markCarrier.exit(inner).exit(receiver) match
              case Marked(_, path) => parentView.getMemberThrough(name, path)
              // The parent interface is not reachable through this receiver;
              // applying these marks to its members yields no candidates.
              case NoShape => parentView.getMember(name).withMarks(inner :: receiver :: Nil)
          parentMember.withAnnotation(view.annotation)
    MemberKey.own(defn, name) match
      case S(member) =>
        val (location, provenance) = splitReceiverPath(defn, receiver)
        // Supplied arguments are outside the class; its parameter annotations
        // are inside. Enclosing binders keep their own lexical contexts and
        // enter the class through the annotation's explicit Capture nodes.
        val transported = view.bindings.map: (symbol, bound) =>
          val argument = provenance match
            case NoMarks => bound
            case provenance: ExitMark => bound.map(transportType(_, provenance :: Nil))
          symbol -> argument
        val local = captureNominalBindings(defn, transported)
        MemberLookup.own(defn, member,
          MemberLookup.Declared(member, local, scope.toList.map(ExitMark(_, N, NoMarks)), view.annotation)
            .withMarks(location match
              case NoMarks => Nil
              case location: SomeMarks => location :: Nil),
          inherited)
      case N => inherited

  /** Supplied class arguments are outside the instance scope. Both member and
    * parent annotations refer to those parameters from inside that scope.
    * Enclosing binders instead enter through their own explicit Capture nodes.
    */
  private def captureNominalBindings(defn: ClassLikeDef, bindings: Map[VarSymbol, TypeArgument])
      (using ResolutionContext): Map[VarSymbol, TypeArgument] =
    val parameters = defn.tparams.map(_.sym).toSet
    bindings.map: (symbol, bound) =>
      symbol -> (if parameters(symbol) && !sharesEnclosingScope(defn.sym)
        then bound.map(captureType(_, defn.sym)) else bound)

  /** A nominal value lives outside its class's instance scope, but its parent
    * annotation is resolved inside that scope. Leave it before applying the
    * value's caller path, both for inherited members and ancestor constraints.
    * Constructed shapes already carry this exit in their constructor context;
    * adding it to those shapes would cross the same boundary twice.
    */
  private[semantics] def nominalParent(view: NominalInstanceView)(using ResolutionContext): Opt[TermShape] =
    view.parent.flatMap: parent =>
      val exited = if sharesEnclosingScope(view.defn.sym) then parent
        else transportShape(parent, ExitMark(ResolutionBoundary(view.defn.sym), N, NoMarks) :: Nil)
      exited match
        case parent: TermShape => S(parent)
        case NoShape => N

  /** Split a receiver path into the path from `defn`'s definition to the consumer,
    * and the innermost exits of scopes not enclosing that definition. Exits are
    * applied innermost first, so once a path leaves an enclosing scope of `defn`,
    * it cannot leave a scope that does not enclose `defn`.
    */
  private def splitReceiverPath(defn: ClassLikeDef, receiver: Marks)(using ResolutionContext): (Marks, ExitMarks) =
    val enclosing = defn.sym.getState.newResolverState.definitions.get(defn.sym).map(_.boundaries).getOrElse(
      lastWords(s"Nominal declaration ${defn.sym.nme} must record its enclosing resolution scopes"))
    def exits(path: ExitMarks): (ExitMarks, ExitMarks) = path match
      case ExitMark(boundary, id, rest) if enclosing(boundary) =>
        val (location, provenance) = exits(rest)
        (ExitMark(boundary, id, location), provenance)
      case provenance =>
        softAssert(!enclosing.exists(provenance.hasExit),
          "A receiver path cannot leave an enclosing scope of its class before a nested scope")
        (NoMarks, provenance)
    def go(path: Marks): (Marks, ExitMarks) = path match
      case EntryMark(boundary, id, rest) =>
        val (location, provenance) = go(rest)
        (EntryMark(boundary, id, location), provenance)
      case path: ExitMarks => exits(path)
    go(receiver)

  /** A checked index `prefix.[idx]` reads an element of an array. The index is
    * evaluated at runtime, so every element is a candidate, as for a spread.
    * Unlike a dynamic access `prefix![idx]`, it does not authorize dynamic
    * operations on the result: only a dynamic array has dynamic elements.
    * Like other selections, it passes on the probe of its prefix (see NamespaceProbe).
    */
  private def listenArrayIndex(sel: DynSel, prefix: Term)(listener: Listener)(using ResolutionContext): Unit =
    listenTermViewsOrProbe(prefix)(receiver =>
      if !listenArrayElements(receiver)(listener) then receiver match
        case Marked(_: DynShape, _) => listener(receiver)
        case Marked(unknown: UnknownValueShape, marks) =>
          UnknownValueShape(sel, unknown.fromPublicInterface)(unknown.provenance.via(msg"This array index has no known element shape." -> sel.toLoc))
            .exit(marks) match
              case value: TermShape => listener(value)
              case NoShape => ()
        case _ =>
          // Suppress only the report. A later receiver can supply elements to this same index.
          if !sel.isErroneous then
            rctx.markError(sel)
            resolError(sel, receiver.diagnostic(msg"${receiver.describe.capitalize} does not support checked array indexing.") :::
              (msg"Use '![...]' for a dynamic access." -> N) :: Nil)
    , listener)

  private[semantics] def arrayElementType(array: NominalInstanceView): Opt[TypeArgument] =
    val cls = prelude.builtins.Array.defn.get
    array.ancestor(cls).flatMap(_.bindings.get(cls.tparams.head.sym))

  /** Element writes constrain the same declared parameter as Array's methods.
    * An annotated element type receives input constraints without exposing
    * additional members from the assigned value.
    */
  private[semantics] def assignArrayElement(lhs: Term, rhs: Term)(using ResolutionContext): Unit =
    val receiver = lhs match
      case NewSel(prefix, id, N) if MemberKey.index(id.name).exists(_ >= 0) => S(prefix)
      // Dynamic writes also reach the elements that checked indexing reads.
      case DynSel(prefix, _, true, _) => S(prefix)
      case _ => N
    receiver.foreach: prefix =>
      listenTermViews(prefix): array =>
        val (head, context) = array.applicationHead
        head match
          case nominal: NominalInstanceView => arrayElementType(nominal).foreach: element =>
            listenTerm(rhs): value =>
              value.enter(context) match
                case value: TermShape => inferTypeArguments(element.input, value, context, S(rhs))
                case NoShape => ()
          case _ => ()

  private[semantics] def listenTupleField(field: TupleShape.Fixed)(listener: Listener)(using ResolutionContext): Unit =
    listenTupleFieldContents(field)(listener, argument => listener(instanceShape(argument.output)))

  /** Constraints on a declared field use its input bound. A field whose contents
    * come from value flow has a type interface only if it retains an InstanceShape;
    * other values contribute no declared input and may require the caller's fallback.
    */
  private def listenTupleFieldArgument(field: TupleShape.Fixed)(listener: ShapeListener[Opt[TypeArgument]])
      (using ResolutionContext): Unit =
    listenTupleFieldContents(field)({
      case Marked(instance: InstanceShape, marks) =>
        listener(S(TypeArgument.invariant(transportType(instance.tpe, marks :: Nil))))
      case _ => listener(N)
    }, argument => listener(S(argument)))

  /** Field declarations retain their bounds until a read or constraint chooses a
    * direction. Share substitution and scope transport for both operations, including
    * fields reached through a tuple view; only the value callback carries TermShapes.
    */
  private def listenTupleFieldContents(field: TupleShape.Fixed)(value: Listener, argument: ShapeListener[TypeArgument])
      (using ResolutionContext): Unit =
    def receive(shape: TermShape)(using ResolutionContext): Unit = transportShape(shape, field.marks) match
      case shape: TermShape => value(shape)
      case NoShape => ()
    def declared(bound: TypeArgument)(using ResolutionContext): Unit =
      argument(bound.map(tpe => transportType(projectType(tpe), field.marks)))
    field match
      case TupleShape.Field(field, _) => listenTermDirect(field.term)(direct(receive))
      case TupleShape.TypedField(bounds, _) => declared(bounds.instantiate(rctx.instances))
      case TupleShape.UnknownField(source, _) => receive(UnknownValueShape.at(source))
      case TupleShape.ValueField(shape, _) => receive(shape)
      case TupleShape.ViewedField(source, instances, _) =>
        listenTupleFieldContents(source)(
          shape => receive(instantiateShape(shape, instances)),
          bound => declared(bound.instantiate(instances)))(using rctx.withInstances(instances))

  /** Observe Array's element bound for patterns, spreads and rest parameters.
    * Constructor arguments cannot supply the elements because arrays are
    * mutable and the one-number constructor creates empty slots.
    */
  private[semantics] def listenArrayElements(shape: TermShape)(listener: Listener)(using ResolutionContext): Bool =
    shape.applicationHead._1 match
      case tuple: TupleShape =>
        listenArrayElements(tuple.arrayParent)(element =>
          transportShape(element, shape.applicationHead._2) match
            case value: TermShape => listener(value)
            case NoShape => ())
      case _ => listenClassArgument(shape, prelude.builtins.Array.defn.get)(listener)

  /** Does spreading this tuple feed a pattern's result back into its own construction?
    * Distinct, non-recursive applications of the same pattern retain exact positions.
    */
  private def recursivePatternSpread(tuple: TupleShape, marks: Marks)(using ResolutionContext): Bool = marks match
    case EntryMark(into, entry, ExitMark(from, exit, _))
        if into.symbol.isInstanceOf[PatternSymbol] && from.symbol.isInstanceOf[PatternSymbol] =>
      // A result may feed the same use directly (e.g. `Reduce as Parse`).
      // Otherwise look up the use that brought this value into the pattern.
      // A capture returns from a nested call, so its site is on the exit.
      // Require a spread dependency too, keeping independent base cases exact.
      def recursive(callee: ResolutionBoundary, site: FlowSymbol, other: ResolutionBoundary): Bool =
        rctx.state.patternCalls.get(()).exists(_.isRecursive(callee, site, other))
      val feedback = entry match
        case S(site) => (into == from && exit.contains(site)) || recursive(into, site, from)
        case N => into == from || exit.exists(recursive(from, _, into))
      feedback && tuple.provenance.spreadsFrom(into)
    case _ => false

  /** Follow the actual iteration protocol. Each spread owns stable selection and
    * application sites; all operand alternatives contribute to one element host.
    * Unknown steps stay permissive and never replace already-known element flows.
    */
  private def iterationFlow(source: Term, tuple: Tup | CtxTup)(using caller: ResolutionContext): IterationFlow =
    // These listeners serve every activation of the operand. A request made
    // with the first caller's substitution would reject later iterator results.
    given ResolutionContext = caller.withInstances(TypeSubstitution.empty)
    TypeResolution.iteration(source): elements =>
      // Only the first observation builds the iteration sites. Read their
      // lexical scope from the caller before registering any callbacks.
      val scope = lexicalBinders(tuple)(using caller)
      def site(name: Str): FlowSymbol = FlowSymbol(name)(using rctx.owner)
      val empty = Tup(Nil)(Tree.Tup(Nil)).withLocOf(source)
      scope.foreach(rctx.recordLexicalBinders(empty, _))
      def call(name: Str): App =
        val tree = new Tree.App(Tree.Ident(name), Tree.Tup(Nil))
        tree.withLocOf(source)
        val result = new App(Term.Missing, empty)(tree, N, site(name))
        scope.foreach(rctx.recordLexicalBinders(result, _))
        result
      elements.recordTemplateBinders(scope)
      // All prefixes spread the same live element host. Construct the
      // operand while that host is empty so later observations never
      // normalize the growing union of inferred elements.
      val element = TupleShape.TypedField(TypeArgument.invariant(declaredType(elements, Map.empty)), Nil)
      val operand = TupleShape(source, TupleShape.Unknown(source, element) :: Nil)(this)
      val flow = new IterationFlow(elements, operand, call("iterator"), call("next"),
        site("iterator member"), site("next member"), site("iteration done"), site("iteration value"))
      def select(value: TermShape, key: MemberKey, site: FlowSymbol)(receive: Listener)(using ResolutionContext): Unit =
        listenInstanceViews(value): view =>
          listenMemberValue(view.getMember(key).visibleFrom(_ => false, reportInaccessible = false),
            site, source, TypeSubstitution.empty, () => receive(UnknownValueShape.spread(source, view)))(receive)
      listenTerm(flow.iterator): iterator =>
        select(iterator, "next", flow.nextMember)(applyShape(_, empty, flow.next, checked = false))
      listenTerm(flow.next): step =>
        select(step, "done", flow.doneMember): done =>
          val completed = done match
            case Marked(intro: IntroShape, _) => intro.trm match
              case Lit(Tree.BoolLit(true)) => true
              case _ => false
            case _ => false
          if !completed then
            select(step, "value", flow.valueMember)(value => elements.publish(TypeShape.Inferred(value)))
      flow

  private def listenIterableElements(value: TermShape, flow: IterationFlow)(using ResolutionContext): Unit =
    // The built-in Array[T] iterator yields T. Feed the same shared operand
    // from its declared bound, preserving substitutions and receiver marks.
    // Other receivers can supply their own iterator, including via inheritance.
    value match
      case Marked(array: NominalInstanceView, _) if array.defn is prelude.builtins.Array.defn.get =>
        if listenArrayElements(value)(element => flow.elements.publish(TypeShape.Inferred(element))) then return
      case _ => ()
    val symbols = prelude.builtins.SymbolModule
    // This expression is a diagnostic witness; lookup uses the canonical path.
    val module = Term.MemberRef(symbols.bms)(N, FlowSymbol.memSym(symbols.bms))
    val iterator = Term.NewSel(module, Tree.Ident("iterator"), N)(FlowSymbol.synthSel("iterator"))
    val iteratorKey = SymbolKey(symbols.module :: symbols.iterator :: Nil)(
      iterator)
    listenInstanceViews(value): view =>
      listenMemberValue(view.getMember(iteratorKey).visibleFrom(_ => false, reportInaccessible = false),
        flow.iteratorMember, flow.elements.source, TypeSubstitution.empty,
        () => flow.elements.publish(TypeShape.Inferred(UnknownValueShape.spread(flow.elements.source, view)))):
          method => applyShape(method, flow.iterator.rhs, flow.iterator, checked = false)

  private[semantics] def listenPromisePayload(shape: TermShape)(listener: Listener)(using ResolutionContext): Bool =
    listenClassArgument(shape, prelude.builtins.Promise.defn.get)(listener)

  /** Read the sole type argument of a nominal instance or an inferred construction.
    * Marks leave the allocation and enclosing scopes before the payload is observed.
    */
  private def listenClassArgument(shape: TermShape, cls: ClassLikeDef)(listener: Listener)(using ResolutionContext): Bool =
    softAssert(cls.tparams.length == 1, "The observed class must have one type parameter")
    val param = cls.tparams.head.sym
    val ShapeParts(source, instances, _) = shapeParts(shape)
    val head = source.applicationHead._1
    val context = source.applicationHead._2
    def receive(element: TermShape)(using ResolutionContext): Unit = transportShape(element, context) match
      case value: TermShape => listener(value)
      case NoShape => ()
    head match
      case nominal: NominalInstanceView => nominal.ancestor(cls) match
        case S(instance) =>
          instance.bindings.get(param) match
            case S(bound) =>
              listenTypeInstances(bound.output.instantiate(instances))(receive)
              true
            case N => false
        case N => false
      case defn: DefnShape if defn.clsDef.contains(cls) && source.isInstanceOfClass(cls) =>
        val parameter = instances.getOrElse(param, param)
        listenTypeParameterValues(rctx.typeParameter(parameter))(receive)
        true
      case _ => false

  /** Subscribe once to complete argument-tuple candidates. A pending spread is not
    * an argument, nor evidence of an arity mismatch; each resolved combination is.
    */
  def zipArgs(mss: Ls[Marks], ps: ParamList, args: Term, src: App | New, funSh: TermShape)(using ResolutionContext): Unit =
    zipArgsIn(mss, ps, args, src, funSh, rctx.instances)

  private def zipArgsIn(mss: Ls[Marks], ps: ParamList, args: Term, src: App | New, funSh: TermShape,
      instances: TypeSubstitution)(using ResolutionContext): Unit =
    val params = ps.allParams
    zipArgumentShapes(mss, Arity(ps), args, src, funSh)(
      (index, shape) => constrainParameterIn(params(index), shape, mss, instances, S(src), S(funSh)))

  private[semantics] def constrainParameter(p: Param, shape: TermShape | NoShape, marks: Ls[Marks])(using ResolutionContext): Unit =
    constrainParameterIn(p, shape, marks, rctx.instances, N, N)

  private def constrainParameterIn(p: Param, shape: TermShape | NoShape, marks: Ls[Marks],
      instances: TypeSubstitution, site: Opt[Term], callee: Opt[TermShape])(using ResolutionContext): Unit = shape match
    case NoShape => ()
    case sh: TermShape =>
      def publish(value: TermShape): Unit = publishParameter(p.sym, value)(using rctx.withInstances(instances))
      parameterSignature(p) match
        case S(tpe) => inferTypeArguments(tpe.instantiate(instances), sh, marks, site)
        case N =>
          val method = callee.map(_.applicationHead._1).flatMap:
            case ds: DefnShape => S(ds.defn)
            case callable: CallableTypeShape => callable.declaration.map(_.definition)
            case _ => N
          listenInheritedParameterType(method, p, marks):
            case S(tpe) =>
              // Two calls through the same saved method can supply different type arguments.
              publishParameter(p.sym, instanceShape(tpe))(using rctx.withInstances(TypeSubstitution.empty))
              inferTypeArguments(tpe.instantiate(instances), sh, marks, site)
            case N => publish(sh)

  /** Find the type an unannotated parameter inherits, in the parameter's scope at the
    * selection identified by `marks`. A parameter with no matching base annotation receives
    * its values directly from callers. */
  private[semantics] def listenInheritedParameterType(method: Opt[Definition], param: Param, marks: Ls[Marks])
      (receive: ShapeListener[Opt[DeclaredType]])(using ResolutionContext): Unit = method match
    case S(td: TermDefinition) if newResolution && td.owner.nonEmpty &&
        !td.tsym.isPrivate && !td.tsym.isInstanceOf[ClassCtorSymbol] =>
      val scope = ResolutionBoundary(td.tsym)
      lazy val selection = markCarrier.enter(marks) match
        case Marked(_, EntryMark(`scope`, id, _)) => id
        case _ => N
      listenDeclaredOrInheritedType(td, MemberSlot.Parameter(param), Nil, TypeSubstitution.empty, _ => selection, checkingBody = false): (_, tpe) =>
        receive(tpe.map(transportType(_, EntryMark(scope, selection, NoMarks) :: Nil)))
    case _ => receive(N)

  /** The parameter type used at calls and inherited by overrides. A separate signature
    * expresses it in the member's public binders, even when the body declares its own.
    */
  private[semantics] def parameterSignature(p: Param)(using ResolutionContext): Opt[DeclaredType] =
    signatureParameters.get(p.sym)
      .orElse(p.sym.getState.newResolverState.signatureParameters.get(p.sym)(using p.sym.getState.newResolverState.context))
      .orElse(p.sign.map(sign => declaredType(typeResolution(sign), Map.empty)))

  /** Publish the shapes of the arguments matching each parameter position, where index
    * `arity.leading` denotes the variadic parameter and the following indices its trailing parameters,
    * as in `ParamList.allParams`. Optional parameters already include null at their declarations. */
  private def zipArgumentShapes(mss: Ls[Marks], arity: Arity,
      args: Term, src: App | New, funSh: TermShape)(publish: (Int, TermShape | NoShape) => ResolutionContext ?=> Unit)(using ResolutionContext): Unit =
    checkArgumentArity(args, arity, src, funSh):
      case (tuple, marks) => zipTupleShapes(mss, arity, tuple, marks)(publish)

  private def zipTupleShapes(mss: Ls[Marks], arity: Arity, tuple: TupleShape, marks: Marks)(
      publish: (Int, TermShape | NoShape) => ResolutionContext ?=> Unit)(using ResolutionContext): Unit =
    tuple.assign(arity)(
      (index, field) => listenTupleField(field)(sh => publish(index, sh.exit(marks).enter(mss))),
      rest => publish(arity.leading, rest.exit(marks).enter(mss)))

  private def checkArgumentArity(args: Term, arity: Arity, src: App | New,
      callable: TermShape)(matched: ShapeListener[(TupleShape, Marks)])(using ResolutionContext): Unit =
    listenArgumentTuples(args, src):
      case input @ (tuple, _) =>
        val layout = tuple.layout
        if !layout.accepts(arity) then
          // The arguments of a function application go to the declared parameters of the callee, so the
          // application remains meaningful code: it runs as in JavaScript, or fails a runtime arity check.
          // A constructor arity error invalidates the entire `new` expression. Lowering replaces it
          // with a runtime error before the constructor can run with the wrong arguments.
          // This only catches statically known mismatches. A spread of unknown length can supply
          // extra arguments, so constructors cannot reserve argument positions for internal use.
          // A spread can produce several tuple lengths. Suppress further
          // diagnostics here while letting matching tuples reach the parameters.
          if !src.isErroneous then
            src match
              case nw: Term.New => rctx.markError(nw)
              case _: App => ()
            val count = argumentCount(layout)
            resolError(src, callable.arityDiagnostic(msg"${callable.describe.capitalize} expected ${arity.describe}, but got ${count}"))
        else matched(input)

  private def argumentCount(layout: TupleLayout): Message =
    if layout.variable then msg"at least ${layout.known}" else msg"${layout.known}"

  private def listenArgumentTuples(args: Term, src: App | New)(receive: ShapeListener[(TupleShape, Marks)])
      (using ResolutionContext): Unit =
    listenTermViews(args):
      case Marked(tuple: TupleShape, marks) => receive((tuple, marks))
      case _ => resolError(src, msg"Expected an argument tuple." -> args.toLoc :: Nil)
  
  /** Resolve every constructor pattern through the same symbolic interpretation.
    * A class overload takes precedence over its term companion in this context.
    * Keep every candidate so lowering can diagnose ambiguity independently of
    * the order in which definitions and receiver shapes become available. */
  def constructorPattern(res: Pattern.Constructor)(using ResolutionContext, SrcScope): Unit = if newResolution then
    val lhs = res.target
    // The namespaces of a pattern head come from its scrutinees (see scrutineeNamespaces).
    chainRoot(lhs).foreach(ref => rctx.state.workspace.implicitNamespaces.get(ref).foreach(_.scrutinized = true))
    def select(sym: DefinitionSymbol[?])(using ResolutionContext): Bool =
      lhs.withoutCaptures match
        case trm: NewResolvable =>
          rctx.recordResolution(trm, trm.resolvedTargets.contains(sym))(trm.resolvedTargets ::= sym)
        case _ => ()
      if res.resolvedTargets.contains(sym) then false
      else
        rctx.recordResolution(res, false)(res.resolvedTargets ::= sym)
        true
    def reject(sh: ShapeObserver.Value)(using ResolutionContext): Unit =
      rctx.markError(res)
      resolError(res, sh.diagnostic(msg"${sh.describe.capitalize} cannot be used as a constructor pattern."))
    def classPattern(cls: ClassDef | ModuleOrObjectDef)(using ResolutionContext): Unit = if select(cls.sym) then
      val assoc = res.arguments match
        case N => Nil
        case S(args) => cls.paramsOpt match
          case N =>
            if args.nonEmpty || cls.isInstanceOf[ClassDef] then
              rctx.markError(res)
              resolError(res, msg"${cls.describe.capitalize} does not take pattern arguments." -> cls.headerLoc :: Nil)
            Nil
          case S(ps) =>
            // Elaboration reports and removes rest parameters of class-like definitions,
            // so the arity of a constructor pattern is the number of plain parameters.
            softAssert(ps.variadic.isEmpty, "Unexected rest parameter in class-like definition")
            if args.sizeCompare(ps.params) =/= 0 then
              rctx.markError(res)
              resolError(res,
                msg"${cls.describe.capitalize} expected ${ps.params.length} ${
                  "pattern argument".pluralized(ps.params.length)}, but got ${args.length}" -> cls.headerLoc :: Nil)
            ps.params.lazyZip(args).flatMap: (p, a) =>
              p.fldSym match
                case S(fldSym: BlockMemberSymbol) =>
                  // withFields reports member/alias conflicts before dropping all
                  // generated fields for recovery. Parameters retain their fldSym,
                  // so verify its identity in the recovered body: a body member may
                  // occupy the same name. Do not publish dangling pattern fields or
                  // report another error for this already-diagnosed class.
                  if cls.body.members.get(fldSym.nme).contains(fldSym) then (fldSym -> a) :: Nil
                  else
                    rctx.markError(res)
                    Nil
                case _ =>
                  rctx.markError(res)
                  resolError(res, msg"Pattern argument requires an accessible constructor field." -> p.toLoc :: Nil)
                  Nil
      if !res.isErroneous then
        // Field reads of the matched value can invoke by-name members here.
        val site = FlowSymbol.pat()(using rctx.owner)
        lexicalBinders(lhs).foreach(rctx.recordSiteBinders(site, _))
        def publishClass(marks: Ls[Marks], output: Opt[RebuiltOutput[Term.New]])(using ResolutionContext): Unit =
          publish(CtorPatternShape(cls, assoc, res, site, marks, output))
        cls match
          // An ambiguous lookup can publish several constructors. Pair each
          // declaration only with its own references; the lookup diagnoses
          // competing candidates independently of this shape subscription.
          // The pattern already selected its class target above; this subscription
          // recovers capture marks without adding the operand's term target.
          case _: ClassDef =>
            // The matcher rebuilds the instance with `new` applied to the head of the pattern and
            // to the outputs of the sub-patterns (see `ups.SplitCompiler.makeMatchClassSplit`).
            // The term is the same for each reference to the class, like a written instantiation.
            // Sub-patterns that are known to return their fields need none of this, which spares
            // the common patterns whose sub-patterns are variables and resolved classes.
            val output = if assoc.forall((_, argument) => preservesInput(argument)) then N else
              val slots = assoc.map(_ => TempSymbol(N, initErasedType = N, "argument")(using rctx.owner))
              val arguments = new Tup(slots.map(slot => PlainFld(SimpleRef(slot)(N))))(Tree.DummyTup).withLocOf(res)
              val instantiation = new Term.New(lhs, arguments :: Nil, N)(FlowSymbol.neww()(using rctx.owner), N).withLocOf(res)
              lexicalBinders(lhs).foreach: binders =>
                rctx.recordLexicalBinders(arguments, binders)
                rctx.recordLexicalBinders(instantiation, binders)
              val rebuilt = RebuiltOutput(instantiation, slots.toVector, new PatternDecision)
              decideOutput(rebuilt, assoc.map(_._2))
              S(rebuilt)
            listenClass(lhs, recordTargets = false)(ref =>
              if ref.definition eq cls then
                if lhs.classHead.isInstanceOf[SimpleRef] then
                  val known = res.classProjection.exists(sel => ClassValueShape.targetsOf(sel).contains(ref.target))
                  rctx.recordResolution(res, known):
                    val projection = res.classProjection.getOrElse:
                      val sel = new Term.NewSel(lhs, Tree.Ident("class"), N)(FlowSymbol.synthSel("class")(using rctx.owner))
                      sel.resolvedTargets = cls.sym :: Nil
                      res.classProjection = S(sel)
                      sel
                    projection.shapes.add(ClassValueShape(ref.target, N))
                // Like a written instantiation, the new instance supplies its arguments to the
                // parameters of `cls`. The outputs of the sub-patterns must not reach these
                // parameters for an instance that the matcher never makes.
                output.foreach(rebuilt => listenDecision(rebuilt.decision): keepsInput =>
                  // A pattern argument may supply a field whose type refers to a caller's
                  // binders, outside the lexical scope of the synthesized construction.
                  if !keepsInput then instantiateClass(rebuilt.term, ref, asParent = false, argumentBinders = N))
                publishClass(ref.marks, output)
            , _ => (), _ => ())
          case _: ModuleOrObjectDef => publishClass(Nil, N)
    def publish(psh: PatternShape)(using ResolutionContext): Bool =
      val added = res.currentShapes.add(psh)
      if added then res.notifyShapeListeners(psh)
      added
    // A reference from an inner scope enters each scope between its binding and itself,
    // starting with the outermost one. `listen` below discards these crossings.
    def captures(term: Term): Ls[Marks] = term match
      case Capture(base, thru) => captures(base) ::: EntryMark(ResolutionBoundary(thru), N, NoMarks) :: Nil
      case _ => Nil
    // Where the pattern sends its input into a pattern definition and receives its results,
    // as the site of a call does for the arguments and the result of the call.
    lazy val useSite =
      val site = FlowSymbol.pat()(using rctx.owner)
      lexicalBinders(lhs).foreach(rctx.recordSiteBinders(site, _))
      site
    def definedPattern(sym: PatternSymbol, reference: SymShape)(using ResolutionContext): Unit =
      select(sym)
      sym.defn match
        case S(defn) =>
          val instances = reference match
            case contextual: ContextualSymShape => contextual.instances
            case _ => TypeSubstitution.empty
          val exit = ExitMark(ResolutionBoundary(sym), S(useSite), NoMarks)
          val use = DefinedPatternShape(defn, res, exit :: reference.markss ::: captures(lhs), instances)
          // Captures identify enclosing patterns even when the reference
          // reaches its definition indirectly. Register the edge before
          // publishing the use, which can immediately resume a pending match.
          @tailrec def record(marks: Marks): Unit = marks match
            case EntryMark(caller, _, rest) =>
              if caller.symbol.isInstanceOf[PatternSymbol] then
                val calls = rctx.state.patternCalls.getOrElseUpdate((), new NewResolverState.PatternCalls)
                calls.record(caller, exit.boundary, useSite)
              record(rest)
            case _ => ()
          use.marks.foreach(record)
          // The arguments are matched once for each way of reaching the definition,
          // whatever the values that the pattern tests.
          if publish(use) then matchUseArguments(use)
        case N => softAssert(false, "Completed pattern member has no definition")
    // The matcher reports the arguments that the parameters of the definition do not accept.
    def matchUseArguments(use: DefinedPatternShape)(using ResolutionContext): Unit =
      use.defn.useArguments(res.arguments) match
        case PatternDef.UseArguments.Accepted(patterns, extractions) =>
          // `useArguments` accepts as many pattern arguments as there are pattern parameters.
          use.defn.patternParams.lazyZip(patterns).foreach: (parameter, argument) =>
            rctx.patternParameterOf(parameter.sym) match
              // The definition sends out the values that it matches against the parameter and
              // receives the outputs of the argument for them.
              case S(flow) => flow.subscribeToShapes: site =>
                listenValueHost(site.input): value =>
                  definedPatternResult(use, value): input =>
                    matchShapePat(input, argument, N)(patternValues(_, Term.Missing)(enterDefinition(use, _, site.output)))
              // The definition was elaborated under legacy resolution, which records no flow.
              // It applies the argument to values that only its own pattern selects.
              case N => matchShapePat(argumentInput(argument), argument, N)(_ => ())
          def matchExtraction(value: TermShape, subPattern: Pattern)(using ResolutionContext): Unit =
            definedPatternResult(use, value)(matchShapePat(_, subPattern, N)(_ => ()))
          for subPatterns <- extractions do rctx.patternResultsOf(use.defn.sym) match
            case S(results) if results.extraction.isEmpty =>
              // A single sub-pattern matches the whole output. Several extractions
              // unpack the declared output tuple in parameter order.
              val output = subPatterns match
                case single :: Nil => single
                case fields => Pattern.Tuple(fields, N)
              listenPatternResult(results, use.marks)(matchExtraction(_, output))
            case S(_) =>
              // PatternDef.useArguments accepts as many sub-patterns as there are extraction parameters.
              use.defn.extractionParams.lazyZip(subPatterns).foreach: (parameter, subPattern) =>
                // The elaborator reports an extraction parameter that the pattern does not bind.
                use.defn.pattern.variables.varMap.get(parameter.sym.name).foreach: binding =>
                  listenValueHost(binding.symbol)(matchExtraction(_, subPattern))
            case N => subPatterns.foreach(matchShapePat(unknownOutput(res), _, N)(_ => ()))
        case _ => ()
    def valuePattern(sh: ShapeObserver.Value)(using ResolutionContext): Unit = coreValue(sh) match
      // The pattern of an object reads the `class` property of its operand, which the object has
      // and the class of the object does not.
      case Marked(value: ClassValueShape, _) if value.ofObject => reject(sh)
      case Marked(ds: DefnShape, _) => ds.defn match
        case cls: ClassDef => classPattern(cls)
        case obj: ModuleOrObjectDef if obj.sym.asObj.isDefined => classPattern(obj)
        case td: TermDefinition => td.tsym match
          case ctor: ClassCtorSymbol => classPattern(ctor.associatedCls.defn.get)
          case _ => reject(sh)
        case _ => reject(sh)
      case _ => reject(sh)
    lhs.withoutCaptures match
      case Term.Error() => rctx.markError(res)
      case Term.Ref(sym: VarSymbol) if sym.decl.exists(_.isPatternConstructor) =>
        res.resolvedTargets ::= sym
        publish(ParameterPatternShape(res, sym, captures(lhs), useSite))
      case Term.SimpleRef(sym: VarSymbol) if sym.decl.exists(_.isPatternConstructor) =>
        res.resolvedTargets ::= sym
        publish(ParameterPatternShape(res, sym, captures(lhs), useSite))
      case _ => listen(lhs, discardMarks = true): sh =>
        sh match
          case sh: SymShape =>
            val bms = sh.sym
            bms.onComplete: () =>
              bms.asPat.orElse(bms.asCls).orElse(bms.asObj) match
                case S(sym: PatternSymbol) => definedPattern(sym, sh)
                case S(sym: (ClassSymbol | ModuleOrObjectSymbol)) =>
                  sym.defn match
                    case S(cls: (ClassDef | ModuleOrObjectDef)) => classPattern(cls)
                    case _ => softAssert(false, "Completed pattern member has no definition")
                case N =>
                  val site = FlowSymbol.pat()(using rctx.owner)
                  lexicalBinders(lhs).foreach(rctx.recordSiteBinders(site, _))
                  fromBMS(bms, site, sh.markss, ShapeObserver.values(valuePattern), lhs, _ => (), false)
          case sh: TermShape => ShapeObserver.dispatch(sh)(valuePattern, _ => ())
  
  /** Resolve the pattern of `definition`, which matches the input of each pattern that names the
    * definition, like the body of a function applied to this input. `binders` are the type
    * parameters in scope at the definition.
    *
    * A signature gives the body its input type and each successful use its output type.
    * Without a signature, the resolver infers results from individual matches.
    *
    * The definition is a resolution boundary (see `OuterCtx.resolutionBoundary`). A pattern that
    * names it sends its input into the definition and receives the values that the definition
    * returns for this input, without those that it returns for the inputs of other patterns (see
    * `PatternResults` and `DefinedPatternShape`). An unannotated definition also receives an input of unknown
    * shape where values reach it without a pattern naming it: from other compilation units if
    * the definition is exposed (see `exposePatternInput`), and through the methods of its object
    * if the operation has no known input (see `admitObjectInput`).
    */
  def checkPatternDefinition(definition: PatternDef, binders: Set[VarSymbol])(using ResolutionContext, SrcScope): Unit =
    val input = TempSymbol(N, initErasedType = N, "input")(using rctx.owner)
    val site = singletonSite(definition.sym)
    val unknown = UnknownValueShape(Term.MemberRef(definition.bsym)(N, site), fromPublicInterface = false)(ShapeProvenance(
      msg"Pattern '${definition.sym.nme}' accepts values of unknown shape." -> definition.headerLoc :: Nil))
    // The methods of the object are written in the scope of the definition, which their
    // arguments enter at the site of the object (see `fromBMSAt`).
    val objectInput = MarkedShape.enter(unknown, ResolutionBoundary(definition.sym), S(site))
    // The elaborator reports an extraction parameter that the pattern does not bind.
    def extraction(parameter: Param): Term =
      definition.pattern.variables.varMap.get(parameter.sym.name).fold(Term.Error().withLocOf(parameter)): binding =>
        SimpleRef(binding.symbol)(N)
    // The input host deduplicates before scheduling. Capture this delivery's graph
    // and activation even if another definition is already processing an input.
    def onInput(receive: Listener): Unit = listenValueHost(input): value =>
      rctx.state.runMatchOrSpread(() => receive(value))
    // The definition returns what `ups.SplitCompiler.compilePattern` makes its `unapply` method
    // return: the output of the pattern, the value of a single extraction parameter, or a tuple
    // of the values of several extraction parameters.
    val projection = definition.extractionParams match
      case Nil => N
      case sole :: Nil => S(extraction(sole))
      case parameters =>
        val tuple = new Tup(parameters.map(parameter => PlainFld(extraction(parameter))))(syntax.Tree.DummyTup)
          .withLocOf(definition.pattern)
        rctx.recordLexicalBinders(tuple, binders)
        S(tuple)
    val results = PatternResults(input, if definition.signature.isDefined then N else projection, objectInput)
    rctx.recordPatternResults(definition.sym, results)
    definition.signature match
      case S(sig) =>
        // A signature cuts the recursive dependency in both directions. Resolve the body
        // once on its declared input. Calls constrain that input and see only the declared
        // result, even if the implementation returns its input unchanged.
        listenTypeInstances(sig.output)(value => results.inferenceHost.publish(PatternReturn(N, activated(value))))
        constrainBy(sig.input, sig.input)(listenValueHost(input))
        listenTypeInstances(sig.input): value =>
          projection match
            case S(term) =>
              matchShapePat(value, definition.pattern, N)(_ => ())
              checkAscription(term, sig.output)
            case N =>
              constrainBy(sig.output, sig.output): receive =>
                matchShapePat(value, definition.pattern, N)(patternValues(_, sig.output)(receive))
      case N if projection.isEmpty =>
        // For a pure test the input carries its own entry marks. Its nominal
        // refinements also describe the interface of a successful match in
        // unreachable code (e.g. a Triangle tested against Circle | Square).
        val unchanged = preservesInput(definition.pattern)
        onInput: value =>
          val entry = if unchanged then N else value match
            case Marked(_, EntryMark(boundary, site, _)) if boundary.symbol is definition.sym => site
            case _ => lastWords("A pattern input must enter its definition")
          matchShapePat(value, definition.pattern, entry): output =>
            results.inferenceHost.publish(PatternReturn(entry, activated(output)))
      case N =>
        onInput(matchShapePat(_, definition.pattern, N)(_ => ()))

  /** Admit the inputs of the exposed pattern definition `definition`, which other compilation
    * units match against it, both by naming it in their patterns and through the methods of its
    * object. `entry` is the path out from the pattern body to the exposed value, which
    * incoming arguments traverse in reverse. `reference` identifies the declaration and
    * `path` explains how the pattern escapes.
    */
  private[semantics] def exposePatternInput(definition: PatternDef, reference: Term.MemberRef, entry: Ls[Marks],
      path: ShapeProvenance)(using ResolutionContext): Unit =
    // Like the arguments of an exposed function (see `InterfaceExposure.parameterInput`), these
    // values come from an exposed interface: a member selection on one of them is an error even
    // where the patterns of this unit supply values that resolve the selection.
    //
    // A definition that sends its input into another definition, or into itself, gets the value
    // back without the site at which the value entered: the inner definition is written outside
    // the scope of the outer one, which the value leaves and enters again. The unknown input
    // then reaches every pattern that names the definition, as the unknown argument of an
    // exposed function reaches every call once the function passes it to another function
    // (see Wrapped in slop/PatternResultBoundaries.mls).
    //
    // These units also supply the arguments of the pattern parameters.
    definition.patternParams.foreach: parameter =>
      rctx.patternParameterOf(parameter.sym).foreach: flow =>
        UnknownValueShape(SimpleRef(parameter.sym)(N), fromPublicInterface = true)(
            path.via(patternParameterOutput(parameter))).enter(entry) match
          case output: TermShape => publishActivated(flow.externalOutputs, output)
          case NoShape => ()
    if definition.signature.isEmpty then rctx.patternResultsOf(definition.sym).foreach: results =>
      val unknown = UnknownValueShape(reference, fromPublicInterface = true)(path.via(
        msg"Pattern '${definition.sym.nme}' accepts values of unknown shape." -> definition.headerLoc))
      unknown.enter(entry) match
        case input: TermShape => publishActivated(results.input, input)
        case NoShape => ()

  /** Match a value in the parameter's declaration scope against the argument supplied
    * at each use of the enclosing definition. The invocation receives its own outputs.
    */
  private def sendPatternInput(flow: PatternParameter, invocation: PatternInvocation, input: TermShape)
      (using ResolutionContext): Unit =
    flow.inferenceHost.publish(invocation)
    publishActivated(invocation.input, input)
    publishActivated(flow.inputs, input)

  private def listenPatternArgument(flow: PatternParameter, invocation: PatternInvocation)(receive: Listener)
      (using ResolutionContext): Unit =
    listenValueHost(invocation.output)(receive)
    listenValueHost(flow.externalOutputs)(receive)

  /** Give a reference to a pattern parameter the declared interface of Runtime.Pattern[A, B].
    * Calls constrain A with their arguments and read B from the corresponding match results.
    * The runtime declaration supplies the member targets, arities and lexical scope crossings.
    */
  private def patternParameterValue(ref: Term, parameter: VarSymbol, flow: PatternParameter)
      (using ResolutionContext): InstanceShape =
    TypeResolution.matcher(ref) { (domain, result) =>
      val invocation = new PatternInvocation(parameter)
      // These arguments belong to the matcher. The reference itself may also be the body
      // of an async function, whose resultType describes the whole object.
      def argument(tpe: TypeResolution, shape: TypeShape): TypeArgument =
        // Matching a pattern argument can exchange types from the scope of any caller.
        tpe.recordTemplateBinders(N)
        tpe.publish(shape)
        TypeArgument.invariant(declaredType(tpe, Map.empty))
      // Canonicalizing a captured Pattern[A, B] needs both type nodes before a
      // caller can supply A. The first value of B can depend on that very input.
      val values = new TermShapeHost
      val results = new TermShapeHost
      val input = argument(domain, TypeShape.Domain(values.inferenceHost))
      val output = argument(result, TypeShape.Results(results.inferenceHost))
      val matcher = instanceShape(appliedType(State.patternClsSymbol, new ::(input, output :: Nil)))
      def connect(): Unit =
        values.listen(sendPatternInput(flow, invocation, _))
        listenPatternArgument(flow, invocation)(results.publish)
      (matcher, connect)
    }

  /** Describes the outputs of the patterns that `parameter` stands for where resolution does not
    * know these patterns.
    */
  private def patternParameterOutput(parameter: Param): (Message, Opt[Loc]) =
    msg"Pattern parameter '${parameter.sym.nme}' accepts patterns whose outputs have an unknown shape." -> parameter.toLoc

  /** Recover the pattern receiver of an inherited Runtime.Pattern operation, including
    * when a caller has stored or returned the method. The remaining path leads from
    * the scope containing the pattern to the consumer of the operation.
    */
  private[semantics] def patternReceiver(callable: CallableTypeShape, marks: Ls[Marks])
      (using ResolutionContext): Opt[(PatternDef, Ls[Marks])] = callable.declaration match
    case S(origin) if State.runtimeSymbolsInitialized && origin.definition.owner.exists(_ is State.patternClsSymbol) =>
      // A method on an ordinary subclass follows the same first two exits.
      // Require the actual pattern singleton immediately outside the parent
      // instance. A pattern further out could simply enclose the subclass.
      receiverPath(marks)((_, site) => site) match
        case ExitMark(method, _, _) :: ExitMark(parent, _, _) :: ExitMark(receiver, _, _) :: outer
            if (method.symbol is origin.definition.tsym) && (parent.symbol is State.patternClsSymbol) =>
          receiver.symbol match
            case pattern: PatternSymbol => pattern.defn.map((_, outer))
            case _ => N
        case _ => N
    case _ => N

  /** The pattern definition whose matcher `callable` applies, if `callable` is
    * `Runtime.Pattern.apply` read from a pattern object that resolution knows, with the results
    * of the definition and the path from the scope containing it to the consumer of the method
    * (see `patternReceiver`).
    */
  private def patternApplication(callable: CallableTypeShape, context: Marks)
      (using ResolutionContext): Opt[(PatternDef, PatternResults, Ls[Marks])] =
    if State.runtimeSymbolsInitialized && callable.declaration.exists(_.definition.tsym is State.patternApplySymbol) then
      patternReceiver(callable, context :: Nil).flatMap: (pattern, outer) =>
        rctx.patternResultsOf(pattern.sym).map((pattern, _, outer))
    else N

  /** Admit unknown inputs when an operation loses the connection to a pattern's matcher.
    * Passing the object through ordinary value flow preserves the connection. A call to
    * `apply` supplies its own input, including through a generated matcher parameter or
    * an expected function type (see `patternApplication`).
    * InterfaceExposure handles objects and methods that escape the compilation unit.
    */
  private def admitObjectInput(value: TermShape)(using ResolutionContext): Unit =
    coreValue(value) match
      case Marked(definition: DefnShape, _) => definition.defn match
        case pattern: PatternDef if pattern.isPatternObject && pattern.signature.isEmpty =>
          // The input is the same in every activation that refers to the object.
          given ResolutionContext = rctx.withInstances(TypeSubstitution.empty)
          rctx.patternResultsOf(pattern.sym).foreach(results => publishActivated(results.input, results.objectInput))
        case _ => ()
      case _ => ()

  /** Admit unknown inputs into the pattern of the object `value` when an operation reads its
    * member `member` (see `admitObjectInput`). Resolution follows the calls of `apply` to the
    * matcher. Other operations, such as `lift`, can apply the matcher to untracked inputs.
    */
  private def admitMemberInput(value: TermShape, member: MemberKey)(using ResolutionContext): Unit =
    if !State.runtimeSymbolsInitialized || member != State.patternApplySymbol.nme then admitObjectInput(value)

  /** Send `value` from the pattern of `use` into the definition that this pattern names, where
    * `host` receives it. The value enters the definition as an argument enters a function: it
    * crosses, the other way, the scopes that a value crosses from the definition to the pattern.
    */
  private def enterDefinition(use: DefinedPatternShape, value: TermShape, host: TempSymbol)(using ResolutionContext): Unit =
    value.enter(use.marks) match
      case entered: TermShape => publishActivated(host, entered)(using rctx.withInstances(use.instances))
      case NoShape => ()

  /** Follow results that the match at the first exit in `path` can produce.
    * The result itself remains in the scope of the definition. The caller
    * must also transport its references across the entire path.
    */
  private[semantics] def listenPatternResult(results: PatternResults, path: Ls[Marks])(receive: Listener)
      (using ResolutionContext): Unit = results.extraction match
    case S(projection) => listenTerm(projection)(receive)
    case N =>
      // A pattern object can escape through another definition. Such a value
      // packs several crossings into one mark, with the pattern exit innermost.
      val exit = path match
        case ExitMark(_, site, NoMarks) :: _ => site
        case _ => receiverPath(path)((_, site) => site) match
          case ExitMark(_, site, _) :: _ => site
          case _ => lastWords("A pattern result must exit its definition")
      val deliver = activationListener(direct(value => patternValues(value, Term.Missing)(receive)))
      results.subscribeDirect: (result, current) =>
        if exit.forall(site => result.site.forall(_ is site)) then deliver(result.result, current)

  /** Deliver to `receive` the value `value`, which the definition that `use` names returns,
    * as the pattern of `use` sees it. The pattern receives none of the values that the definition
    * returns for the inputs of other patterns, whose sites differ from the one in `use.marks`.
    */
  private def definedPatternResult(use: DefinedPatternShape, value: TermShape)(receive: Listener)(using ResolutionContext): Unit =
    transportShape(value, use.marks) match
      case value: TermShape => receive(instantiateShape(value, use.instances))
      case NoShape => ()

  /** The shape of the output of `pattern` where resolution does not model this output. A concatenation
    * and a rebuilt constructor are such patterns: their output has another interface than their input.
    */
  private def unknownOutput(pattern: Pattern)(using ResolutionContext): UnknownValueShape = rctx.patternOutput(pattern):
    UnknownValueShape(Term.Error().withLocOf(pattern), fromPublicInterface = false)(ShapeProvenance(
      msg"The output shape of this pattern is not yet known." -> pattern.toLoc :: Nil))

  /** The shape of the values that a definition applies the pattern argument `argument` to. The
    * pattern of the definition selects these values, so a use of the definition knows nothing of them.
    */
  private def argumentInput(argument: Pattern)(using ResolutionContext): UnknownValueShape = rctx.patternArgumentInput(argument):
    UnknownValueShape(Term.Error().withLocOf(argument), fromPublicInterface = false)(ShapeProvenance(
      msg"This pattern argument accepts values of unknown shape." -> argument.toLoc :: Nil))

  /** Whether every resolved target of the head of `ctor` is a class, a module or an object.
    * Such a pattern tests the nominal type of its input, whereas a head that names a pattern
    * definition matches its input against that definition, which can return another value.
    * False while the head has no resolved target.
    */
  private def isNominal(ctor: Pattern.Constructor): Bool =
    ctor.resolvedTargets.nonEmpty && ctor.resolvedTargets.forall:
      case _: ClassSymbol | _: ModuleOrObjectSymbol => true
      case _ => false

  /** Whether `pat` is known to return its input unchanged on success, from the heads that are
    * resolved when this is called. An unresolved head counts as returning another value, as does
    * a head that names a pattern definition. `listenPreservation` gives the answer that follows
    * from the resolution of these heads; this cheaper test spares the patterns that need no search.
    */
  private[semantics] def preservesInput(pat: Pattern): Bool = pat match
    case Pattern.Wildcard() | Pattern.Literal(_) | Pattern.Range(_, _, _) | Pattern.Negation(_) => true
    case Pattern.Alias(inner, _) => preservesInput(inner)
    case Pattern.Guarded(inner, _) => preservesInput(inner)
    case Pattern.Annotated(inner, _) => preservesInput(inner)
    case Pattern.Composition(true, left, right) => preservesInput(left) && preservesInput(right)
    // The second pattern of a chain matches the output of the first one, which is the input here.
    case Pattern.Chain(first, second) => preservesInput(first) && preservesInput(second)
    case Pattern.Record(fields) => fields.forall((_, field) => preservesInput(field))
    // A spread tuple returns its input only if the middle pattern returns the slice unchanged.
    case Pattern.Tuple(leading, spread) =>
      leading.forall(preservesInput) && spread.forall: (_, middle, trailing) =>
        preservesInput(middle) && trailing.forall(preservesInput)
    case ctor: Pattern.Constructor =>
      isNominal(ctor) && ctor.arguments.forall(_.forall(preservesInput))
    case _ => false

  /** Tell `decided` whether a pattern whose output is made of the outputs of `patterns` returns
    * its input, as `ups.SplitCompiler.preservesOriginalScrutinee` decides it for the matcher: the
    * pattern does unless one of `patterns` can return another value than its own input. A pattern
    * can if it contains a transformation or a conjunction, or names a pattern definition that can.
    * A pattern parameter can if a pattern argument that the search finds for it can, or if the
    * search finds no argument for it, as in the pattern of its own definition.
    *
    * `decided` receives `false` when such a pattern is found, and `true` once the head of every
    * constructor pattern that the decision depends on is resolved and no such pattern was found.
    * It receives each value at most once. It receives both where the decision depends on a
    * pattern that resolution does not know: the pattern of a definition elaborated under legacy
    * resolution, or a pattern whose head or arguments have an error.
    */
  private def listenPreservation(patterns: Ls[Pattern])(decided: ShapeListener[Bool])(using ResolutionContext): Unit =
    // The decision is a search of the patterns that `patterns` reach through the definitions
    // that their heads name. The search waits for one head at a time and holds its state in
    // its arguments. A listener that kept this state in variables would share it with the
    // copies of the listener that the units importing a pattern run.
    //
    // `pending` lists the patterns left to visit, each with the pattern parameters that the
    // pattern can name: the parameters of the definition that contains it. An argument keeps
    // the parameters of the pattern that supplies it, so that a parameter of the definition
    // that contains `patterns` never stands for an argument of a recursive use of this definition.
    // `seen` holds the definitions whose pattern is visited or pending, and the parameters
    // that a visited pattern returns the output of. `supplied` holds the arguments found for
    // the other parameters: the search visits an argument only if its parameter is in `seen`.
    // `rebuilds` tells whether `decided` received `false`.
    //
    // The search visits each definition and each argument at most once. Each decision searches
    // the definitions again, as the matcher does. A result shared by the patterns that name a
    // definition would not serve recursive definitions. A definition returns its input if no
    // pattern on its cycles returns another value. A definition that waited for the results of
    // the other definitions on its cycles would never learn this.
    type Scoped = (Pattern, Set[VarSymbol])
    def visit(pending: Ls[Scoped], seen: Set[PatternSymbol | VarSymbol], supplied: Map[VarSymbol, Ls[Scoped]], rebuilds: Bool)
        (using ResolutionContext): Unit = pending match
      case Nil => decided(true)
      case (pattern, parameters) :: rest =>
        def continue(pending: Ls[Scoped])(using ResolutionContext): Unit = visit(pending, seen, supplied, rebuilds)
        def transforms(using ResolutionContext): Unit = if !rebuilds then decided(false)
        // The pattern can return its input or another value, and resolution cannot tell which.
        def unknown(using ResolutionContext): Unit =
          transforms
          visit(rest, seen, supplied, true)
        pattern match
          case Pattern.Wildcard() | Pattern.Literal(_) | Pattern.Range(_, _, _) | Pattern.Negation(_) => continue(rest)
          case Pattern.Alias(inner, _) => continue((inner, parameters) :: rest)
          case Pattern.Guarded(inner, _) => continue((inner, parameters) :: rest)
          case Pattern.Annotated(inner, _) => continue((inner, parameters) :: rest)
          case Pattern.Composition(true, left, right) => continue((left, parameters) :: (right, parameters) :: rest)
          case Pattern.Chain(first, second) => continue((first, parameters) :: (second, parameters) :: rest)
          case Pattern.Concatenation(left, right) => continue((left, parameters) :: (right, parameters) :: rest)
          // A structured pattern decides whether to rebuild at its definition.
          // Its fields cannot inherit a caller's assumptions about free parameters.
          case Pattern.Record(fields) => continue(fields.foldRight(rest)((field, others) => (field._2, Set.empty[VarSymbol]) :: others))
          case Pattern.Tuple(leading, spread) =>
            val elements = spread.fold(leading)((_, middle, trailing) => leading ::: middle :: trailing)
            continue(elements.foldRight(rest)((element, others) => (element, Set.empty[VarSymbol]) :: others))
          // A conjunction returns both of its outputs, even when each of them is the input.
          case Pattern.Transform(_, _, _) | Pattern.Composition(false, _, _) => transforms
          case ctor: Pattern.Constructor =>
            // The head has no target to wait for.
            if ctor.isErroneous then unknown
            else ctor.subscribeToShapes: resolution =>
              // The matcher compiles the head for a single target. Following each resolution of
              // a head would repeat the rest of the search for each of them, which multiplies
              // the search by the number of resolutions of every head that it waits for.
              if resolution eq ctor.currentShapes.head then resolution match
                case CtorPatternShape(fs = fields) =>
                  continue(fields.foldRight(rest)((field, others) => (field._2, Set.empty[VarSymbol]) :: others))
                case use: DefinedPatternShape =>
                  val definition = use.defn
                  // A definition with extraction parameters returns the values that it extracts.
                  if definition.extractionParams.nonEmpty then transforms
                  else if rctx.patternResultsOf(definition.sym).isEmpty then unknown
                  else definition.useArguments(ctor.arguments) match
                    case PatternDef.UseArguments.Accepted(arguments, _) =>
                      val body =
                        if seen(definition.sym) then rest
                        else (definition.pattern, definition.patternParams.iterator.map(_.sym).toSet) :: rest
                      // `useArguments` accepts as many pattern arguments as there are pattern parameters.
                      val (next, waiting) = definition.patternParams.lazyZip(arguments).foldRight((body, supplied)):
                        case ((parameter, argument), (next, waiting)) =>
                          if seen(parameter.sym) then ((argument, parameters) :: next, waiting)
                          else (next, waiting.updatedWith(parameter.sym)(others => S((argument, parameters) :: others.getOrElse(Nil))))
                      visit(next, seen + definition.sym, waiting, rebuilds)
                    // The matcher reports the arguments.
                    case _ => unknown
                case ParameterPatternShape(parameter = parameter) =>
                  // The matcher compiles a parameter that takes sub-patterns as a transformation.
                  // A parameter that `parameters` lacks belongs to the definition that contains
                  // `patterns`. The matcher compiles this definition once for all the arguments
                  // of the parameter, and the method `apply` of a pattern for all the pattern
                  // objects that it takes.
                  if ctor.arguments.nonEmpty || !parameters(parameter) then transforms
                  else if seen(parameter) then continue(rest)
                  // A pattern that names the definition of the parameter supplied its arguments
                  // before the search reached the pattern of the definition.
                  else visit(supplied.getOrElse(parameter, Nil) ::: rest, seen + parameter, supplied - parameter, rebuilds)
    visit(patterns.map((_, Set.empty)), Set.empty, Map.empty, false)

  /** Publish into the decision of `output` whether the class, tuple or record pattern that
    * returns `output` returns its input. `patterns` are the patterns whose outputs make the value
    * of `output` (see `listenPreservation`).
    */
  private[semantics] def decideOutput(output: RebuiltOutput[Term], patterns: Ls[Pattern])(using ResolutionContext): Unit =
    listenPreservation(patterns)(keepsInput => output.decision.inferenceHost.publish(keepsInput))

  /** Call `receive` with each value of `decision` (see `PatternDecision`) in the activation of the caller. */
  private def listenDecision(decision: PatternDecision)(receive: ShapeListener[Bool])(using ResolutionContext): Unit =
    // A host calls its listeners with the type instances of the activation that publishes a value.
    val instances = rctx.instances
    decision.subscribeDirect((keepsInput, current) => receive(keepsInput)(using current.withInstances(instances)))

  /** Deliver to `receive` the values of `shape`, which a pattern matches or returns. Reading the
    * value of a symbol reports its errors on `source`.
    */
  private def patternValues(shape: Shape, source: Term)(receive: Listener)(using ResolutionContext): Unit = shape match
    case value: TermShape => receive(value)
    case symbol: SymShape => fromSymbol(symbol, receive, source, _ => (), false)

  /** Propagate possible values to pattern bindings. Constructor tests filter by
    * nominal class; guards and literal tests may conservatively retain shapes.
    * Both scrutinee and constructor shapes can arrive after this registration.
    * The heads of constructor patterns observe the values reaching their scrutinee
    * (see scrutineeNamespaces).
    *
    * A destination identifies where this occurrence sends its results, either the
    * entry site of the enclosing definition or a slot of a rebuilt value. Supply
    * one only when all inputs at that destination share the same continuation.
    */
  private def matchShapePat(shape: Shape, pattern: Pattern, destination: Opt[FlowSymbol | TempSymbol])
      (matched: ShapeListener[Shape])(using ResolutionContext, SrcScope): Unit =
    scrutineeNamespaces(shape, pattern)
    matchObservedShapePat(shape, pattern, destination)(matched)

  /** Match a value whose namespaces `pattern` already observed (see scrutineeNamespaces). The views
    * of a declared type, and the patterns testing the same scrutinee as `pattern`, observe none. */
  private def matchObservedShapePat(shape: Shape, pattern: Pattern, destination: Opt[FlowSymbol | TempSymbol])
      (matched: ShapeListener[Shape])(using ResolutionContext, SrcScope): Unit =
    shape match
      case value @ Marked(_: InstanceShape, _) if pattern.isInstanceOf[Pattern.Tuple] =>
        listenInstanceViews(value)(matchObservedShapePat(_, pattern, destination)(matched))
        return
      case _ => ()
    // Every input must reach the matcher. Once a transformation succeeds or a
    // named pattern receives an input, its result host supplies *all* results for
    // this destination. Replaying them for every suffix multiplies the work at
    // each link of a chain such as `Reduce as Parse`.
    def needsSubscription(source: Pattern.Transform | DefinedPatternShape | RebuiltOutput[Term])(using ResolutionContext): Bool =
      destination match
        case N => true
        case S(target) => rctx.state.patternSubscriptions.add((source, target, rctx.instances))
    // A decision can deliver both outcomes. Retain every input for the
    // preserving case, but observe the shared rebuilt value only once.
    def matchRebuilt(input: Shape, output: Opt[RebuiltOutput[Term]])(using ResolutionContext): Unit = output match
      case N => matched(input)
      case S(rebuilt) => listenDecision(rebuilt.decision): keepsInput =>
        if keepsInput then matched(input)
        else if needsSubscription(rebuilt) then listenTerm(rebuilt.term)(matched)
    def unknownOutput: UnknownValueShape = this.unknownOutput(pattern)
    // Negation filters the input, never a transformed output. Only discard a
    // candidate when the whole shape must match the excluded pattern. In
    // particular, failing to prove membership in a class is not proof of its
    // complement: abstract and structural inputs may still contain instances.
    def exclude(input: Shape, pat: Pattern)(receive: ShapeListener[Shape])(using ResolutionContext): Unit =
      input match
        case value @ Marked(_: InstanceShape, _) =>
          listenInstanceViews(value)(exclude(_, pat)(receive))
        case symbol: SymShape => fromSymbol(symbol, exclude(_, pat)(receive),
          Term.Error().withLocOf(pat), _ => (), false)
        case value: TermShape => pat match
          case Pattern.Wildcard() => ()
          case Pattern.Literal(literal) => coreValue(value) match
            case Marked(intro: IntroShape, _) => intro.trm match
              case Lit(actual) if Literal.sameValue(actual, literal).contains(true) => ()
              case _ => receive(value)
            case _ => receive(value)
          case Pattern.Alias(inner, _) => exclude(value, inner)(receive)
          case Pattern.Annotated(inner, _) => exclude(value, inner)(receive)
          case Pattern.Composition(true, left, right) =>
            // Not (left or right): exclude both alternatives from the input.
            exclude(value, left)(exclude(_, right)(receive))
          case Pattern.Composition(false, left, right) =>
            // Not (left and right): either failed test admits the input.
            exclude(value, left)(receive)
            exclude(value, right)(receive)
          case Pattern.Negation(inner) if preservesInput(inner) =>
            matchObservedShapePat(value, inner, N)(receive)
          case ctor: Pattern.Constructor if isNominal(ctor) =>
            def unrestricted(pat: Pattern): Bool = pat match
              case Pattern.Wildcard() => true
              case Pattern.Alias(inner, _) => unrestricted(inner)
              case Pattern.Annotated(inner, _) => unrestricted(inner)
              case _ => false
            ctor.subscribeToShapes:
              case CtorPatternShape(cls = cls, fs = fields) =>
                // A nominal match alone cannot exclude C(p) when p tests a
                // field's value. Retain it unless every field accepts anything.
                if !value.isInstanceOfClass(cls) || !fields.forall((_, p) => unrestricted(p)) then receive(value)
              // The head of a class test can only get such a target later if the pattern is
              // ambiguous, which the matcher reports. No test then excludes the input.
              case _: (DefinedPatternShape | ParameterPatternShape) => receive(value)
          // Guards, extractors, and patterns with transformed intermediate
          // results may fail even on a matching nominal input. Retain their
          // input interfaces until those tests have a definite shape semantics.
          case _ => receive(value)
    pattern match
      case al @ Pattern.Alias(pat, _) =>
        matchObservedShapePat(shape, pat, destination): sh =>
          publishActivated(al.symbol, sh)
          matched(sh)
      case Pattern.Wildcard() | Pattern.Literal(_) => matched(shape)
      case range @ Pattern.Range(lower, _, _) =>
        def refine(value: TermShape)(using ResolutionContext): Unit = value match
          case Marked(_: UnknownValueShape | _: OpaqueTypeShape, marks) =>
            // Keep the activation marks on the refined value. A range can also
            // receive a value from a recursive call, so reuse its type at this site.
            val cls = Pattern.rangeDomain(lower, prelude.builtins).getOrElse(lastWords("Invalid range domain"))
            val domain = TypeResolution.tested(range, cls.defn.get, Lit(lower))
            listenTypeViews(domain): view =>
              transportShape(view, marks :: Nil) match
                case result: TermShape => matched(result)
                case NoShape => ()
          case _ => matched(value)
        shape match
          case sh: TermShape => listenInstanceViews(sh)(refine)
          case _: SymShape => matched(shape)
      case Pattern.Chain(left, right) =>
        matchObservedShapePat(shape, left, destination)(matchShapePat(_, right, destination)(matched))
      case conjunction @ Pattern.Composition(false, left, right) =>
        // Both sides test the same input. A chain alone feeds the first output into the second test.
        val pair = rctx.tuplePatternOutput(conjunction)
        def side(pattern: Pattern, index: Int): Unit =
          matchObservedShapePat(shape, pattern, pair.map(_.slots(index))): result =>
            pair.foreach(output => publishActivated(output.slots(index), result))
        side(left, 0)
        side(right, 1)
        pair match
          case S(output) => if needsSubscription(output) then listenTerm(output.term)(matched)
          case N => matched(unknownOutput)
      case union @ Pattern.Composition(true, left, right) =>
        union.joins.foreach: join =>
          listenValueHost(join.left.symbol)(publishActivated(join, _))
          listenValueHost(join.right.symbol)(publishActivated(join, _))
        matchObservedShapePat(shape, left, destination)(matched)
        matchObservedShapePat(shape, right, destination)(matched)
      case Pattern.Negation(pat) =>
        matchObservedShapePat(shape, pat, N)(_ => ())
        exclude(shape, pat)(matched)
      case Pattern.Concatenation(left, right) =>
        // Prefix matching and concatenating transformed results need their own
        // shape rules. Still check nested bindings; no output interface is assumed.
        val unknown = unknownOutput
        matchShapePat(unknown, left, N)(_ => ())
        matchShapePat(unknown, right, N)(_ => ())
        matched(unknown)
      case record @ Pattern.Record(fields) =>
        // A record pattern reads the fields of its input like selections do, and its nested
        // patterns test these values. An input without a known field interface supplies
        // unknown fields, which nested class tests can refine before guards use their aliases.
        // A field-presence test supplies no interface for its output by itself.
        val unknown = unknownOutput
        // The matcher returns the input of the pattern unless a sub-pattern returns another value
        // than its field. It then returns a record of the outputs of the sub-patterns, which
        // only has the fields of the pattern (see `ups.SplitCompiler.makeMatchSplit`).
        val output = rctx.recordPatternOutput(record)
        def matchField(value: Shape, pat: Pattern, index: Int)(using ResolutionContext): Unit =
          matchShapePat(value, pat, output.map(_.slots(index))): result =>
            output.foreach(rebuilt => publishActivated(rebuilt.slots(index), result))
        (rctx.patternReads(record), shape) match
          case (S((site, source)), value: TermShape) => listenInstanceViews(value): view =>
            fields.iterator.zipWithIndex.foreach:
              case ((field, pat), index) =>
                listenMemberValue(view.getMember(field.name).visibleFrom(_ => false, reportInaccessible = false),
                  site, source, TypeSubstitution.empty, () => matchField(unknown, pat, index))(matchField(_, pat, index))
          case (reads, _) =>
            softAssert(reads.nonEmpty || fields.isEmpty, "The elaborator records where a record pattern reads its fields")
            fields.iterator.zipWithIndex.foreach:
              case ((_, pat), index) => matchField(unknown, pat, index)
        matchRebuilt(shape, output)
      case trans @ Pattern.Transform(pat, _, transform) =>
        // A transformation can be constant. Its result alone says nothing about
        // whether the input passed the nominal test in this alternative.
        matchObservedShapePat(shape, pat, destination): _ =>
          if needsSubscription(trans) then
            listenTerm(transform)(matched)
      case Pattern.Guarded(pat, _) => matchObservedShapePat(shape, pat, destination)(matched)
      // Compilation-strategy annotations do not change the pattern's bindings.
      case Pattern.Annotated(pat, _) => matchObservedShapePat(shape, pat, destination)(matched)
      case ctor: Pattern.Constructor =>
        def matchDefinition(use: DefinedPatternShape)(using ResolutionContext): Unit = rctx.patternResultsOf(use.defn.sym) match
          case S(results) =>
            patternValues(shape, ctor.target)(enterDefinition(use, _, results.input))
            if needsSubscription(use) then
              listenPatternResult(results, use.marks)(definedPatternResult(use, _)(matched))
          // The definition was elaborated under legacy resolution, which records no result.
          case N => matched(unknownOutput)
        def listenConstructor(psh: PatternShape)(using ResolutionContext): Unit = psh match
          case CtorPatternShape(cls = cls, fs = fs, resSym = resSym, marks = constructorMarks, output = output) =>
            // Nominal views already live outside the instance. Cancel the
            // constructor's own exit, retaining its enclosing lexical path.
            // A self-contained value such as unit would discard those outer
            // exits and lose the context of a class returned from a function.
            val context = cls match
              case _: ClassDef => MarkedShape.enter(markCarrier, ResolutionBoundary(cls.sym), N).exit(constructorMarks) match
                case Marked(_, marks) => marks :: Nil
                case NoShape => lastWords("A wildcard constructor entry cannot reject its own exit")
              case _: ModuleOrObjectDef => Nil
            def atPattern(tpe: DeclaredType)(receive: Listener)(using ResolutionContext): Unit =
              listenTypeViews(tpe): candidate =>
                transportShape(candidate, context) match
                  case value: TermShape => receive(value)
                  case NoShape => ()
            def check(sh: TermShape, unknown: Opt[TermShape])(using ResolutionContext): Unit =
              if sh.isInstanceOfClass(cls) then
                for ((bms, pat), index) <- fs.iterator.zipWithIndex do
                  val slot = output.map(_.slots(index))
                  def argument(result: Shape)(using ResolutionContext): Unit =
                    slot.foreach(publishActivated(_, result))
                  def member(info: MemberLookup, instances: TypeSubstitution)(using ResolutionContext): Unit = info match
                    case MemberLookup.All(members) => members.foreach(member(_, instances))
                    case MemberLookup.Contextual(source, substitution) => member(source, instances.withOverrides(substitution))
                    case MemberLookup.Found(sym: BlockMemberSymbol, marks) =>
                      fromBMS(sym, resSym, marks,
                        field => matchShapePat(instantiateShape(field, instances), pat, slot)(argument), ctor.target, _ => (), false)
                    case declared: MemberLookup.Declared =>
                      // A binding can carry Box[T]'s field out to a caller that specializes T.
                      listenDeclaredValue(declared, resSym, ctor.target, instances): field =>
                        unknown match
                          case S(Marked(origin: UnknownValueShape, marks)) =>
                            // A class test on an unknown input supplies unknown type arguments.
                            // Attach the field to that witness when its type exposes one of them.
                            scrutineeNamespaces(field, pat)
                            listenInstanceViews(field): view =>
                              view.applicationHead._1 match
                                case _: UnknownValueShape =>
                                  UnknownValueShape(origin.source, origin.fromPublicInterface)(origin.provenance.via(
                                    msg"This constructor field may contain a value of unknown shape." -> declared.member.toLoc)).exit(marks) match
                                    case value: TermShape => matchObservedShapePat(value, pat, slot)(argument)
                                    case NoShape => ()
                                case _ => matchObservedShapePat(view, pat, slot)(argument)
                          case _ => matchShapePat(field, pat, slot)(argument)
                    case _ =>
                      // classPattern only publishes fields present in cls.body.
                      // The nominal test above admits only that class's instances,
                      // this-values, and subclasses. Their member lookup follows
                      // the same class bodies and inheritance chain; overrides are
                      // also BlockMemberSymbols. Record members cannot replace a
                      // class's own field. Thus this branch is an internal mismatch
                      // between nominal matching and member lookup, not recovery
                      // from a malformed class (filtered by classPattern above).
                      softAssert(false, "Matched constructor is missing its field")
                  // The pattern reads the field of `cls` even when it is private,
                  // ignoring the private members of the same name of `cls`'s subclasses.
                  def read(using ResolutionContext): Unit =
                    member(sh.getMember(bms.nme).visibleFrom(_ is cls, reportInaccessible = false), TypeSubstitution.empty)
                  pat match
                    // Wildcards bind no values and test no field shape. Reading their
                    // fields would instantiate generic views that no listener uses.
                    // A rebuilt instance takes the output of each sub-pattern, which is the field
                    // that a wildcard matches.
                    case Pattern.Wildcard() => output.foreach(rebuilt => listenDecision(rebuilt.decision): keepsInput =>
                      if !keepsInput then read)
                    case _ => read
                matchRebuilt(sh, output)
            // A structural annotation describes possible class instances too.
            // A successful class test supplies the tested class's declared
            // interface even when the input did not have a nominal interface.
            // Interpret the constructor reference with its lexical captures:
            // inside C, testing against C must not place the refined value
            // outside C's scope before a subsequent field read leaves it.
            def testedClass(using ResolutionContext): DeclaredType =
              TypeResolution.tested(ctor, cls, ctor.target)
            def subclass(base: ClassLikeDef)(using ResolutionContext): Unit =
              // A base-class annotation or self reference can denote a subclass
              // instance. The test exposes that subclass's declared fields even
              // when no constructor call supplies a concrete receiver shape.
              // Omitted subclass arguments remain abstract and share the cached
              // type, rather than borrowing types from unrelated allocations.
              atPattern(testedClass): candidate =>
                if candidate.isInstanceOfClass(base) then check(candidate, N)
            def narrow(sh: TermShape)(using ResolutionContext): Unit = coreValue(sh) match
              case Marked(_: RecordTypeShape, _) =>
                atPattern(testedClass)(check(_, N))
              case Marked(unknown: UnknownValueShape, _) =>
                // A class test can succeed for an external input. Its fields then
                // expose their declarations, not shapes observed in local calls.
                // Unknown type arguments retain the original diagnostic witness.
                // Refinement is a function of a static test and its input, not
                // an allocation on every delivery. A recursive callback can
                // feed the same unknown back to this test through Array[T].
                // Fresh argument hosts would make each otherwise identical
                // refined Array a new candidate and prevent a fixed point.
                val refined = TypeResolution.refinement(ctor, cls, context, sh, unknown):
                  transportShape(sh, inverseMarks(context))
                atPattern(refined)(check(_, S(sh)))
              case Marked(opaque: OpaqueTypeShape, marks) =>
                UnknownValueShape(opaque.source, fromPublicInterface = false)(opaque.provenance).exit(marks) match
                  case value: TermShape => narrow(value)
                  case NoShape => ()
              case Marked(nominal: NominalInstanceView, _) if !nominal.isInstanceOfClass(cls) =>
                subclass(nominal.defn)
              case Marked(base: BaseShape, _) if !base.isInstanceOfClass(cls) =>
                subclass(base.defn)
              case _ => check(sh, N)
            // Only a nominal test needs the member view. A named pattern can simply
            // pass a deferred type through to a caller that specializes it later.
            patternValues(shape, ctor.target)(value => listenInstanceViews(value)(narrow))
          case use: DefinedPatternShape => matchDefinition(use)
          case occurrence @ ParameterPatternShape(parameter = parameter, captures = captures) => rctx.patternParameterOf(parameter) match
            // The patterns that name the enclosing definition match the input against their
            // arguments (see `PatternParameter`).
            case S(flow) =>
              // The parameter's hosts live in its declaration scope. A nested match sends
              // its input back across the captures and receives its output along the same path.
              patternValues(shape, ctor.target): value =>
                value.enter(captures) match
                  case subject: TermShape => sendPatternInput(flow, occurrence.invocation, subject)
                  case NoShape => ()
              def receive(value: TermShape)(using ResolutionContext): Unit =
                transportShape(value, captures) match
                  case result: TermShape => matched(result)
                  case NoShape => ()
              listenPatternArgument(flow, occurrence.invocation)(receive)
            // A parameter of the generated apply method receives a pattern object
            // as an ordinary argument. When its definition is known, use the path
            // to that object, replacing the singleton site with this invocation.
            case N =>
              def matchArgument(argument: TermShape)(using ResolutionContext): Unit =
                val ShapeParts(receiver, instances, _) = shapeParts(argument)
                receiver match
                  case Marked(obj: DefnShape, marks) => obj.defn match
                    case pattern: PatternDef if pattern.isPatternObject =>
                      receiverPath(marks :: Nil)((_, site) => site) match
                        case ExitMark(boundary, _, _) :: outer if boundary.symbol is pattern.sym =>
                          val path = ExitMark(boundary, S(occurrence.site), NoMarks) :: outer ::: captures
                          matchDefinition(DefinedPatternShape(pattern, ctor, path, instances))
                        case _ => matched(unknownOutput)
                    case _ => matched(unknownOutput)
                  case Marked(view: NominalInstanceView, marks) if State.runtimeSymbolsInitialized &&
                      (view.defn.sym is State.patternClsSymbol) =>
                    // A forwarded parameter has the interface Runtime.Pattern[A, B].
                    // This match supplies A and reads B through the same bounds as apply.
                    val path = marks :: captures
                    val params = view.defn.tparams
                    softAssert(params.length == 2, "Runtime.Pattern must declare input and output types")
                    val domain = view.bindings(params.head.sym).input.instantiate(instances)
                    val result = view.bindings(params.last.sym).output.instantiate(instances)
                    patternValues(shape, ctor.target): value =>
                      value.enter(path) match
                        case input: TermShape => inferTypeArguments(domain, input, path, S(ctor.target))
                        case NoShape => ()
                    matched(instanceShape(transportType(result, path)))
                  case _ => matched(unknownOutput)
              listenValueHost(parameter)(argument => listenConstraintViews(argument)(matchArgument))
        ctor.subscribeDirect(direct(listenConstructor))
      case pat @ Pattern.Tuple(leading, spread) =>
        val output = rctx.tuplePatternOutput(pat)
        // `index` is the position of `element` among the leading patterns, the middle pattern
        // and the trailing patterns, which is also the position of its output slot.
        def matchElement(value: TermShape, element: Pattern, index: Int)(using ResolutionContext): Unit = output match
          case N => matchShapePat(value, element, N)(_ => ())
          case S(rebuilt) =>
            val slot = rebuilt.slots(index)
            matchShapePat(value, element, S(slot))(publishActivated(slot, _))
        // The matcher returns the input unless a sub-pattern changes an element.
        // The spread kind then determines whether to rebuild an array or a lazy concatenation.
        def result(input: TermShape)(using ResolutionContext): Unit = matchRebuilt(input, output)
        // The prelude and runtime elaborate before the slicing helper is available.
        val lazySpread = spread.exists(_._1 is SpreadKind.Lazy) && State.runtimeSymbolsInitialized
        def matchSlice(rest: Pattern)(using ResolutionContext): Unit =
          val element = TypeArgument.invariant(extremeType(true))
          val slice =
            if lazySpread then lazySliceType(element)
            else appliedType(prelude.builtins.Indexable, new ::(element, Nil))
          // A reference to the helper's result type crosses the pattern's lexical scopes.
          val captured = summon[SrcScope].captureFromRoot(slice)(captureType)
          matchElement(instanceShape(captured), rest, leading.length)
        def tupleBindings(tuple: TupleShape, marks: Marks, input: TermShape)(using ResolutionContext): Unit =
          val arity = pat.arity
          if tuple.layout.accepts(arity) then
            val patterns = pat.elements
            def deliver(index: Int, element: Pattern, value: TermShape)(using ResolutionContext): Unit =
              value.exit(marks) match
                case candidate: TermShape => matchElement(candidate, element, index)
                case NoShape => ()
            // Alternative layouts can place the same field at the same pattern
            // position. Its subscription feeds the pattern's bindings and output
            // slot independently of the other fields in that layout.
            def fieldAt(index: Int, field: TupleShape.Fixed): Unit = patterns(index) match
              // These tests bind nothing and pass their input straight through.
              // Only a rebuilt tuple needs the field for its output slot. Caching
              // every possible position of every variable-length segment can
              // otherwise retain quadratically many unused entries.
              case _: (Pattern.Wildcard | Pattern.Literal | Pattern.Range) if output.isEmpty => ()
              case element =>
                if rctx.state.tuplePatternFields.add((pat, index, field, marks, rctx.instances)) then
                  listenTupleField(field)(deliver(index, element, _))
            tuple.assign(arity)(fieldAt, rest =>
              val middle = patterns(arity.leading)
              if lazySpread then
                val slice = TupleShape.lazySlice(rest, TupleShape.Slice(rest, rctx))(this)
                deliver(arity.leading, middle, slice)
              else if tuple.collection.isDefined then matchSlice(middle)
              else deliver(arity.leading, middle, rest))
            result(input)
        // The tuple guard also accepts IterableBase instances. Their indexing and slice implementations
        // provide the indexed elements and the slice, whose representation can differ from the input.
        def collectionBindings(input: TermShape, element: TermShape)(using ResolutionContext): Unit =
          leading.iterator.zipWithIndex.foreach((p, index) => matchElement(element, p, index))
          spread.foreach: (_, rest, trailing) =>
            matchSlice(rest)
            trailing.iterator.zipWithIndex.foreach((p, index) => matchElement(element, p, leading.length + 1 + index))
          result(input)
        def narrow(value: TermShape)(using ResolutionContext): Unit = value match
          case Marked(tuple: TupleShape, marks) => tupleBindings(tuple, marks, value)
          case Marked(_: UnknownValueShape | _: DynShape, _) => collectionBindings(value, value)
          case Marked(nominal: NominalInstanceView, marks) =>
            // Bind the elements as instances of the declared element type:
            // binding a pattern variable does not request the type's interface,
            // which its uses observe on demand. Expanding the interface here
            // would bind a separate tuple for each candidate of a type parameter
            // such as FingerTreeList's `Deep[T]`, and each such tuple creates
            // further rest views and Array interfaces.
            arrayElementType(nominal) match
              case S(element) =>
                tupleBindings(TupleShape(element.output.resolution.source,
                  TupleShape.Unknown(element.output.resolution.source, TupleShape.TypedField(element, Nil)) :: Nil)(this), marks, value)
              case N if prelude.builtins.primitivelyRepresentedRoots.exists(_.asCls.exists(cls =>
                  nominal.isInstanceOfClass(cls.defn.get))) => ()
              case N => collectionBindings(value, unknownOutput)
          case Marked(_: IntroShape | _: RecordShape | _: CallableTypeShape, _) => ()
          case _ => collectionBindings(value, unknownOutput)
        shape match
          case value: TermShape => narrow(value)
          case sym: SymShape => fromSymbol(sym, narrow, Term.Missing, _ => (), false)
      case _ =>
        rctx.report(ErrorReport(msg"This pattern is not supported during shape resolution." -> pattern.toLoc :: Nil))
  
  /** The head of a constructor pattern can name a member of an implicit namespace of the values
    * that reach its scrutinee, as a value can of the types that flow requires of it (see
    * unresolvedRef). In `x is Some(v)`, `Some` selects `Option.Some` where `x: Option[Int]`, or
    * where `Option.Some(1)` reaches `x` (see valueNamespaces). As for values, the head can be a
    * chain of selections, whose root names the member: `Circles` in `x is Circles.Unit`.
    * Wrappers test the same scrutinee as the patterns they wrap; the outputs of chains and
    * transforms are other values.
    */
  private def scrutineeNamespaces(scrutinee: Shape, pattern: Pattern)(using ResolutionContext): Unit = pattern match
    case ctor: Pattern.Constructor => (chainRoot(ctor.target), scrutinee) match
      case (S(ref), value: TermShape) =>
        rctx.state.workspace.implicitNamespaces.get(ref).foreach(valueNamespaces(ref, _, value))
      case _ => ()
    case Pattern.Alias(inner, _) => scrutineeNamespaces(scrutinee, inner)
    case Pattern.Annotated(inner, _) => scrutineeNamespaces(scrutinee, inner)
    case Pattern.Guarded(inner, _) => scrutineeNamespaces(scrutinee, inner)
    case Pattern.Negation(inner) => scrutineeNamespaces(scrutinee, inner)
    case Pattern.Transform(inner, _, _) => scrutineeNamespaces(scrutinee, inner)
    case Pattern.Chain(first, _) => scrutineeNamespaces(scrutinee, first)
    case Pattern.Composition(_, left, right) =>
      scrutineeNamespaces(scrutinee, left)
      scrutineeNamespaces(scrutinee, right)
    case _ => ()

  /** The reference at the root of a chain of selections, such as `Foo` in `Foo.Bar.Baz`. */
  private def chainRoot(term: Term): Opt[UnresolvedRef] = term.withoutCaptures match
    case ref: UnresolvedRef => S(ref)
    case sel: NewSel => chainRoot(sel.prefix)
    case _ => N

  def matchScrutPat(scrutinee: Term, pattern: Pattern)(using ResolutionContext, SrcScope): Unit = if newResolution then
    listenTerm(scrutinee)(sh => matchShapePat(sh, pattern, N)(_ => ()))
  
  /** Both class interpretations use the original class as their scheme owner.
    * Instantiated views must never become new owners of the same source binders.
    */
  private def definitionParameters(definition: DefnShape): (AnyDefinitionSymbol, Ls[VarSymbol]) =
    definition.clsDef match
      case S(cls) => (cls.sym, cls.tparams.map(_.sym))
      case N => definition.defn match
        case td: TermDefinition => (td.tsym, definitionBinders(td))
        case _ => lastWords("A callable definition must have a class or term owner")

  private def instantiateDefinition(definition: DefnShape, site: FlowSymbol, siteBinders: Opt[Set[VarSymbol]], marks: Ls[Marks],
      captured: TypeSubstitution, supplied: Opt[Ls[TypeArgument]])
      (using ResolutionContext): TypeSubstitution =
    val (owner, parameters) = definitionParameters(definition)
    instantiateParameters(owner, parameters, site, siteBinders, marks, captured, supplied)

  private def instantiateParameters(owner: AnyDefinitionSymbol, parameters: Ls[VarSymbol], site: FlowSymbol,
      siteBinders: Opt[Set[VarSymbol]], marks: Ls[Marks], captured: TypeSubstitution,
      supplied: Opt[Ls[TypeArgument]])(using ResolutionContext): TypeSubstitution =
    val substitution = captured.withOverrides(rctx.instantiateTypeParameters(owner, site, parameters, siteBinders))
    supplied.foreach: arguments =>
      bindTypeArguments(parameters.map: parameter =>
        val instance = substitution(parameter)
        rctx.typeParameter(instance)
      , marks, arguments)
    if parameters.nonEmpty && rctx.state.inferredInstantiations.add((owner, site, substitution, marks)) then
      parameters.foreach: parameter =>
        val instance = substitution(parameter)
        listenTypeParameterValues(rctx.typeParameter(parameter)): bound =>
          bound.applicationHead._1 match
            case _: RigidTypeShape => ()
            case _ => inferTypeArguments(instanceType(instance), instantiateShape(bound, substitution), marks, N)
    substitution

  /** The declared interface of a primitive class. */
  private def listenPrimitiveInterface(tpe: DeclaredType)(listener: NominalInstanceView => Unit)
      (using ResolutionContext): Unit =
    listenTypeViews(tpe):
      case nominal: NominalInstanceView => listener(nominal)
      case _ => softAssert(false, "Primitive class must expose a nominal interface")

  /** WORKAROUND (see BuiltinOperatorResults): builtin operators have no declared interface, so without this,
    * their applications would have no shapes at all, and a slot they flow into would only be inferred from its
    * other inputs. When targeting JavaScript, approximate the results from the primitive classes of the operands.
    * Applications the rules cannot approximate produce unknown values, as do all applications when targeting
    * Wasm, whose backend implements the operators with dynamically typed runtime intrinsics.
    */
  def builtinApplication(op: BuiltinSymbol, args: Term, res: App)(using ResolutionContext): Unit =
    import BuiltinOperatorResults.{PrimitiveClass, Alternative}
    def publish(shape: TermShape)(using ResolutionContext): Unit = publishViewed(res, shape, rctx.instances)
    var publishedUnknown = false
    def unknown()(using ResolutionContext): Unit = if !publishedUnknown then
      publishedUnknown = true
      publish(UnknownValueShape.at(res))
    val forwarded = mutable.Set.empty[Int]
    val operands: Opt[Ls[Term]] = args match
      case Tup(fields) => fields.foldRight(S(Nil): Opt[Ls[Term]]):
        case (Fld(_, value, _), S(rest)) => S(value :: rest)
        case _ => N
      case _ => N
    def produce(terms: Ls[Term], approximation: Opt[Ls[Alternative]])(using ResolutionContext): Unit =
      approximation match
        case S(alternatives) => alternatives.foreach:
          case Alternative.Of(primitive) =>
            val builtins = prelude.builtins
            val cls = primitive match
              case PrimitiveClass.Int => builtins.Int
              case PrimitiveClass.Num => builtins.Num
              case PrimitiveClass.Str => builtins.Str
              case PrimitiveClass.Bool => builtins.Bool
              case PrimitiveClass.BigInt => builtins.BigInt
            listenPrimitiveInterface(TypeResolution.operatorResult(cls, res))(publish)
          case Alternative.Operand(index) => if forwarded.add(index) then listenTerm(terms(index))(publish)
        case N => unknown()
    def primitiveOf(view: TermShape)(using ResolutionContext): Opt[PrimitiveClass] =
      val builtins = prelude.builtins
      def is(cls: ClassSymbol) = view.isInstanceOfClass(cls.defn.get)
      if is(builtins.Int) then S(PrimitiveClass.Int)
      else if is(builtins.Num) then S(PrimitiveClass.Num)
      else if is(builtins.Str) then S(PrimitiveClass.Str)
      else if is(builtins.Bool) then S(PrimitiveClass.Bool)
      else if is(builtins.BigInt) then S(PrimitiveClass.BigInt)
      else N
    operands match
      case S(terms) if config.target.isInstanceOf[CompilationTarget.JS] && BuiltinOperatorResults.approximates(op.nme, terms.length) =>
        BuiltinOperatorResults(op.nme, terms.map(_ => N)) match
          // Approximations that hold for operands of any class do not wait for the operands' shapes.
          case S(alternatives) => produce(terms, S(alternatives))
          case N =>
            // Combine each class newly seen for one operand with the classes already seen for the others. Classes
            // seen in different activations are combined as well, which over-approximates the results. An operand
            // without any shapes yields no results, like any other use of a value without shapes.
            val seen = terms.map(_ => mutable.LinkedHashSet.empty[Opt[PrimitiveClass]])
            terms.zipWithIndex.foreach: (term, index) =>
              listenTerm(term): shape =>
                listenInstanceViews(shape): view =>
                  val primitive = primitiveOf(view)
                  if seen(index).add(primitive) then
                    val choices = seen.zipWithIndex.map: (classes, other) =>
                      if other == index then primitive :: Nil else classes.toList
                    choices.foldRight(Nil :: Nil: Ls[Ls[Opt[PrimitiveClass]]]): (options, suffixes) =>
                      options.flatMap(option => suffixes.map(option :: _))
                    .foreach(classes => produce(terms, BuiltinOperatorResults(op.nme, classes)))
      case _ => unknown()

  def appShape(source: TermShape, args: Term, res: App)(using ResolutionContext): Unit =
    applyShape(source, args, res, checked = true)

  private def applyShape(source: TermShape, args: Term, res: App, checked: Bool)(using ResolutionContext): Unit =
    // A call passes on the probe of its callee, without recording it as a callable target.
    ShapeObserver.dispatch(source)(applyValue(_, args, res, checked), probe => publishViewed(res, probe, rctx.instances))

  /** Check the written arrows of one intersection together. A union delivers separate
    * views, each of which must accept the call independently. A spread can deliver
    * several argument tuples, each with a different set of applicable arrows.
    * If no arrow accepts a tuple, report the arity error and use all declared results
    * for subsequent member lookups without passing the tuple to any arrow.
    */
  private def applyIntersection(view: IntersectionView, marks: Marks, args: Term, res: App, checked: Bool)
      (using ResolutionContext): Unit =
    val overloads = List.newBuilder[Overload]
    view.values.foreach: value =>
      transportShape(value, marks :: Nil) match
        case Marked(fn: CallableTypeShape, context) if checked => overloads += new Overload(fn, context)
        case value: TermShape => applyShape(value, args, res, checked)
        case NoShape => ()
    overloads.result() match
      case Nil => ()
      case only :: Nil => applyShape(only.target, args, res, checked)
      case alternatives =>
        val callerInstances = rctx.instances
        listenArgumentTuples(args, res): input =>
          val layout = input._1.layout
          var matched = false
          alternatives.foreach: overload =>
            if layout.accepts(overload.arity) then
              matched = true
              overload.applyTo(res, callerInstances, S(input))
          if !matched then
            if !res.isErroneous then
              val expected = alternatives.flatMap: overload =>
                overload.target.arityDiagnostic(msg"This overload expects ${overload.arity.describe}.")
              val problem = msg"No overload accepts ${argumentCount(layout)} ${"argument".pluralized(layout.known)}."
              resolError(res, (problem -> N) :: expected)
            // The call runs the callee despite this error, and its result can be that of any arrow.
            // A call that received no result would leave the selections on its value without a
            // target, which lowering reports as a second error. The call of a single arrow likewise
            // receives its result after an arity error (see checkArgumentArity and applyDeclaredCall).
            alternatives.foreach(_.applyTo(res, callerInstances, N))

  /** One arrow of a callable intersection, with the scope crossings of the callee. */
  private final class Overload(fn: CallableTypeShape, context: Marks):
    val target = Marked(fn, context)
    val arity = Arity(fn.paramLists.head)

    /** Connect this arrow to the call `res` in the caller's activation: its result reaches the call, and
      * the argument tuple `input`, when there is one, reaches its parameters. The first use at a call and
      * activation installs the result flow; later uses only deliver their `input`.
      */
    def applyTo(res: App, callerInstances: TypeSubstitution, input: Opt[(TupleShape, Marks)])(using ResolutionContext): Unit =
      // The tuple can carry additional bindings. Instantiate the arrow in the
      // caller's activation, then deliver the fields in the tuple's activation.
      val caller = rctx.withInstances(callerInstances)
      val key = (ShapeIdentity.key(target), res.resSym, callerInstances)
      val inputs = rctx.state.overloadInputs
      def deliver(receive: ShapeListener[(TupleShape, Marks)]): Unit = input.foreach(tuple => receive(tuple))
      inputs.get(key)(using caller) match
        case S(receive) => deliver(receive)
        case N =>
          applyDeclaredCall(fn, context, res, checked = true)((_, receive) =>
            // Enter the listener before feeding it a potentially recursive argument.
            inputs.update(key, receive)(using caller)
            deliver(receive)
          )(using caller)

  /** Connect a declared function to a call. The argument source delivers only
    * tuples that match this arrow. Implicit protocol observations have no inputs.
    */
  private def applyDeclaredCall(original: CallableTypeShape, context: Marks, res: App, checked: Bool)
      (supply: (Arity, ShapeListener[(TupleShape, Marks)]) => Unit)(using ResolutionContext): Unit =
    // A CallableTypeShape carries its captured bindings in its declared types.
    // Only ContextualSource shapes have a separate lexical substitution.
    val callerInstances = rctx.instances
    def zipInputs(path: Ls[Marks])(publish: (Int, TermShape | NoShape) => ResolutionContext ?=> Unit): Unit =
      val arity = Arity(original.paramLists.head)
      supply(arity, { case (tuple, marks) => zipTupleShapes(path, arity, tuple, marks)(publish) })
    if checked then res.callableTargets.currentShapes.add(Marked(original, context))
    // Runtime.Pattern.apply delegates to this object's matcher. Use the call as
    // the boundary site even for a stored method shared by several callers.
    if checked then patternApplication(original, context) match
      case S((pattern, results, outer)) =>
        val path = ExitMark(ResolutionBoundary(pattern.sym), S(res.resSym), NoMarks) :: outer
        zipInputs(path): (_, input) =>
          input match
            case value: TermShape => publishActivated(results.input, value)(using rctx.withInstances(TypeSubstitution.empty))
            case NoShape => ()
        listenPatternResult(results, path): output =>
          transportShape(output, path) match
            case value: TermShape => publishViewed(res, value, callerInstances)(using rctx.withInstances(callerInstances))
            case NoShape => ()
        return
      case N => ()
    val viewed = instantiateShape(original, callerInstances) match
      case callable: CallableTypeShape => callable
      case _ => lastWords("A callable view must remain callable")
    val callable = instantiateCallable(viewed, res.resSym, lexicalBinders(res), context :: Nil)
    val ps = callable.paramLists.head
    if checked then
      zipInputs(context :: Nil): (index, value) =>
        ps.allParams(index).tpe match
          case S(tpe) => value match
            case value: TermShape => inferTypeArguments(tpe, value, context :: Nil, S(res))
            case NoShape => ()
          case N =>
            // Only a source method can leave a parameter unannotated. Its body and
            // overrides still receive this argument when the receiver has a written type.
            val method = callable.declaration.getOrElse(lastWords("An unannotated parameter needs its source method"))
            constrainParameterIn(method.remaining.head.allParams(index), value, context :: Nil,
              callerInstances.withOverrides(method.instances), S(res), S(callable))
    def publish(shape: TermShape)(using ResolutionContext): Unit = transportShape(shape, context :: Nil) match
      case value: TermShape =>
        publishViewed(res, value, TypeSubstitution.empty)(using rctx.withInstances(callerInstances))
      case NoShape => ()
    listenCallableResult(callable)(publish)

  private def applyValue(source: ShapeObserver.Value, args: Term, res: App, checked: Bool)(using ResolutionContext): Unit =
    val callerInstances = rctx.instances
    val ShapeParts(lhs, lexical, supplied) = shapeParts(source)
    val captured = callerInstances.withOverrides(lexical)
    val instances = lhs match
      case Marked(definition: DefnShape, _) if supplied.isEmpty =>
        instantiateDefinition(definition, res.resSym, lexicalBinders(res), lhs.applicationHead._2, captured, N)
      case Marked(construction: NewShape, _) if construction.argss.isEmpty && !construction.isSaturated && construction.supplied.isEmpty =>
        instantiateDefinition(construction.receiver, res.resSym, lexicalBinders(res), lhs.applicationHead._2, captured, N)
      case _ => captured
    def publish(value: TermShape)(using ResolutionContext): Unit =
      publishViewed(res, value, instances)(using rctx.withInstances(callerInstances))
    lhs match
      case Marked(view: IntersectionView, marks) =>
        applyIntersection(view, marks, args, res, checked)
        return
      case Marked(_: InstanceShape, _) =>
        listenInstanceFlow(instantiateShape(lhs, instances), if checked then TypeView.Members else TypeView.Provided)(applyShape(_, args, res, checked))
        return
      case _ => ()
    // Explicit calls require a known interface or an explicitly dynamic value.
    // Implicit protocol observations instead retain unknown results below and
    // leave protocol compatibility to type checking.
    lhs match
      case Marked(_: DynShape, _) =>
        if checked then res.callableTargets.currentShapes.add(source)
        publish(lhs)
        return
      case _ => ()
    lhs match
      case Marked(nominal: NominalInstanceView, _) if nominal.isInstanceOfClass(prelude.builtins.Function.defn.get) =>
        if checked then res.callableTargets.currentShapes.add(source)
        // The builtin Function class guarantees callability, including through
        // aliases and subclasses, but supplies neither an arity nor a result
        // interface. Check the argument tuple and leave arity checks to runtime;
        // the result must remain unknown rather than acquiring dynamic access.
        if checked then checkArgumentArity(args, Arity(0, 0, true, 0), res, lhs)(_ => ())
        // The call identifies the result in the flow graph, while the annotation
        // explains its missing interface. Preserve that distinction so subsequent
        // selections and applications both diagnose the restricting type once.
        val provenance = ShapeProvenance(msg"The 'Function' type does not specify a return type." -> N :: Nil)
        publish(UnknownValueShape(res, fromPublicInterface = false)(nominal.annotation.fold(provenance)(provenance.withTypeOrigin)))
        return
      case Marked(original: CallableTypeShape, context) =>
        applyDeclaredCall(original, context, res, checked): (arity, receive) =>
          checkArgumentArity(args, arity, res, lhs)(receive)
        return
      case _ => ()
    val sh = appShapes.getOrElseUpdate((ShapeIdentity.key(lhs), res.resSym), {
      rctx.trace.log(dbg"appShape: lhs = ${lhs.shwDbg}, args = ${args.showDbg}, res = ${res.showDbg}")
      new AppShape(lhs, args, res)
    })
    val (head, marks) = lhs.applicationHead
    val callPath = head match
      case intro: IntroShape if intro.trm.isInstanceOf[Lam] =>
        // A lambda in a stored aggregate has no named call boundary of its own. Its arguments
        // and results cross the enclosing value's scope at this invocation of the lambda.
        receiverPath(marks)((scope, site) => site.orElse(Option.when(isStoredValue(scope.symbol))(res.resSym)))
      case _ => marks
    lhs.unappliedParams match
    case Nil => ()
    case (ps, _) :: _ =>
      if checked then zipArgsIn(callPath, ps, args, res, lhs, instances)
      else
        // Protocol observations supply no arguments, so a rest parameter is empty.
        ps.variadic.foreach(v => constrainParameterIn(v.param,
          TupleShape(args, Nil)(this), callPath, instances, N, S(lhs)))
    rctx.trace.log(dbg"appShape isSaturated? ${sh.isSaturated}; head? ${sh.applicationHead._1.shwDbg}, ${sh.applicationHead._2.map(_.showDbg)}")
    def register(using ResolutionContext) = publish(sh)
    rctx.trace.log(dbg"lhs ${lhs.isSaturated} ${lhs.unappliedParams.map(_.mapFirst(_.showDbg).mapSecond(_.map(_.showDbg)))}")
    if lhs.isSaturated then
      // Marks transport a value across scopes; they do not apply arguments.
      // Inspect the value beneath them, retaining actual calls/instantiations
      // so an already constructed instance never gets the suggestion to use new.
      val message = lhs match
        case Marked(ds: DefnShape, _) if ds.defn.isInstanceOf[ClassDef] =>
          msg"Class '${ds.defn.bsym.nme}' must be instantiated with 'new'."
        case Marked(_: (AppShape | NewShape), _) =>
          msg"${lhs.describe.capitalize} cannot receive more argument lists."
        case _ =>
          msg"${lhs.describe.capitalize} cannot be called like a function."
      // The value of a pattern is an object, which its method `apply` uses as a function.
      val hint = lhs match
        case Marked(ds: DefnShape, _) => ds.defn match
          case pattern: PatternDef =>
            (msg"A pattern is applied to a value through its method 'apply', as in `${pattern.sym.nme}.apply(...)`." -> N) :: Nil
          case _ => Nil
        case _ => Nil
      if checked then
        // Conditional and recursive flow can lose the correlation that selects
        // a callable branch. In lenient mode a known callable target suffices,
        // just as a known member target does; never discard the other flows.
        val exposed = lhs.applicationHead._1 match
          case unknown: UnknownValueShape => unknown.fromPublicInterface
          case _ => false
        rctx.resolutionProblem(res, config.language.eagerResolution || exposed)(lhs.diagnostic(message) ::: hint)
      publish(UnknownValueShape.at(res))
      return
    if checked then res.callableTargets.currentShapes.add(source)
    if sh.isSaturated then
      def returned(result: TermShape)(using ResolutionContext): Unit = transportShape(result, callPath) match
        case value: TermShape => publish(value)
        case NoShape => ()
      head match
      case ds: DefnShape =>
        ds.defn match
        case cd: ClassDef =>
          // TODO: resolve ctor?
          // TODO: handle the constructor's scope exits
          register
        case td: TermDefinition =>
          td.tsym match
          case ccs: ClassCtorSymbol => // TOOD: to avoid the special case, give this the actual body?
            softAssert(td.body.isEmpty)
            // TODO: handle the constructor's scope exits
            register
          case _ =>
            rctx.trace.log(dbg"appShape: td.body = ${td.body}")
            listenDefinitionResult(td, instances)(returned)
        case _ =>
          softAssert(res.isErroneous)
      case intro: IntroShape =>
        intro.trm match
        case lam: Lam => listenLambdaResult(lam)(returned)
        case _ =>
          softAssert(res.isErroneous)
      case _ =>
        softAssert(res.isErroneous)
    else register
  
  /** Retain the type arguments of the activation that produced a shape. */
  private def activated(source: Shape)(using ResolutionContext): ShapeEvent =
    if rctx.instances.isEmpty then source else ActivatedShapeEvent(source, rctx.instances)

  /** Publish a shape together with the type arguments of the activation that produced it. */
  private def publishActivated(host: ShapeHost, source: Shape)(using ResolutionContext): Unit =
    host.inferenceHost.publish(activated(source))

  /** `instances` interprets references in the value; rctx.instances identifies
    * the receiving body activation. Preserve both: a recursive argument may still
    * refer to the caller's binder instance when delivered into a callee activation.
    */
  private def publishViewed(host: ShapeHost, source: Shape,
      instances: TypeSubstitution)(using ResolutionContext): Unit =
    val shape = source match
      case value: TermShape => instantiateShape(value, instances)
      case symbol: SymShape if instances.nonEmpty =>
        val (original, substitution) = symbol match
          case contextual: ContextualSymShape => (contextual.source, instances.withOverrides(contextual.instances))
          case core: CoreSymShape => (core, instances)
        rctx.state.contextualSymbols.getOrElseUpdate((original, substitution), ContextualSymShape(original, substitution))
      case _ => source
    publishActivated(host, shape)

  private def publishMember(host: NewResolvable & ShapeHost, member: BlockMemberSymbol | RecordMember,
      flow: FlowSymbol, marks: Ls[Marks], instances: TypeSubstitution)(using ResolutionContext): Unit =
    def publish(shape: Shape)(using ResolutionContext): Unit = publishViewed(host, shape, instances)
    def definition(sym: BlockMemberSymbol)(using ResolutionContext): Unit =
      publish(symShapes.getOrElseUpdate((sym, flow, marks), CoreSymShape(sym, flow, marks)))
    member match
      case member: BlockMemberSymbol => definition(member)
      case member: RecordMember =>
        if member.copiedFrom.nonEmpty then
          // The copy is the selection target. Publishing the initializer's symbol here would select the
          // source field as well (see `recordValueTarget`).
          val copy = member.field.tsym
          rctx.recordResolution(host, host.resolvedTargets.contains(copy))(host.resolvedTargets ::= copy)
        def initial(sym: BlockMemberSymbol, path: Ls[Marks]): Unit =
          if sym is member.field.sym then definition(sym)
          else fromBMS(sym, flow, path, publish, host, _ => (), false)(using rctx.withInstances(instances))
        member.readSources(marks)(initial, (field, path) => listenAssignedValues(field, flow, path)(publish))

  private def publishDeclared(host: NewResolvable & ShapeHost, member: BlockMemberSymbol, flow: FlowSymbol,
      bindings: Map[VarSymbol, TypeArgument], marks: Ls[Marks], annotation: Opt[Term],
      instances: TypeSubstitution)(using ResolutionContext): Unit =
    // Keep one diagnostic witness per semantic candidate, as for unknown values.
    // A different annotation location must not create additional inference flow.
    val shape = declaredSymShapes.getOrElseUpdate((member, flow, marks, bindings),
      DeclaredSymShape(member, flow, marks, bindings, annotation))
    publishViewed(host, shape, instances)

  private def publishTyped(host: NewResolvable & ShapeHost, field: RecordFieldSymbol, tpe: DeclaredType,
      marks: Ls[Marks], instances: TypeSubstitution)(using ResolutionContext): Unit =
    rctx.recordResolution(host, host.resolvedTargets.contains(field))(host.resolvedTargets ::= field)
    // Project before transporting: transportType interns its wrapper by the whole
    // type, so an unobservable binding would otherwise yield a distinct candidate.
    publishActivated(host, instanceShape(transportType(instantiateType(tpe, instances), marks)))

  private def publishDynamic(host: NewResolvable & ShapeHost, marks: Ls[Marks])(using ResolutionContext): Unit =
    DynShape().exit(marks) match
      case shape: TermShape =>
        publishActivated(host, shape)
      case NoShape => ()

  private def unknownMember(host: NewResolvable, name: Str, reason: MemberLookup.Uncertainty,
      fromPublicInterface: Bool, provenance: ShapeProvenance)(using ResolutionContext): Unit =
    val message = reason match
      case MemberLookup.Uncertainty.ValueShape =>
        msg"Cannot resolve member '$name' of a value with unknown shape."
      case MemberLookup.Uncertainty.RecordOverwrite =>
        msg"Cannot resolve member '$name' across a computed key or unknown record spread."
    host match
      case sel: NewSel =>
        rctx.resolutionProblem(sel, config.language.eagerResolution || fromPublicInterface):
          provenance.diagnostic(message, N)
      case _ if !host.isErroneous =>
        rctx.markError(host)
        resolError(host, provenance.diagnostic(message, N))
      case _ => ()

  /** A name without an explicit binding is looked up in the wildcard imports visible where it is
    * written, in `scope`. Like for imports in Scala, wildcard imports do not provide the members
    * that are inaccessible from `scope`: another imported definition may provide an accessible member.
    * The reference is diagnosed once the rest of its block is resolved (see settleUnboundReferences).
    *
    * A capitalized value (NameLookup.NamespacesThenWildcards) can also name a member of an implicit
    * namespace of a type that flow requires of its value. For example, where a parameter has
    * type `Option[Int]`, an argument `Some(1)` selects `Option.Some` if `Some` has no explicit
    * binding. The implicit namespaces of a type are the companion modules or objects of the
    * classes and type aliases it names, the modules or objects declaring them, and those of the
    * parents of its classes and of the bodies of its aliases, in this order of priority (see
    * typeNamespaces). The reference can also be the root of a chain of selections and
    * applications, such as `Red.lighter` or `Hex("f00").lighter`, whose result determines the
    * namespace. Implicit namespaces take precedence over wildcard imports, so the imports of these
    * references are only consulted once the rest of their block is resolved, and only if no
    * namespace was found. The reference initially publishes its NamespaceProbe, whose arrival
    * at declared types reveals namespaces and immediately publishes their candidates (see
    * requireTypeNamespaces and consultNamespace). A constructor pattern's head names a member
    * of an implicit namespace of the values that
    * reach its scrutinee (see scrutineeNamespaces). A leading-dot selection `.name`
    * (NameLookup.LeadingDot) has no wildcard imports: it only names members of implicit namespaces,
    * whatever its capitalization.
    */
  def unresolvedRef(ref: UnresolvedRef, scope: SrcScope)(using ResolutionContext): Unit =
    if ref.implicitNamespacing then
      rctx.state.workspace.implicitNamespaces(ref) = ImplicitNamespaces(scope)
      publishActivated(ref, ref.namespaceProbe)
    else ref.prefixes.foreach(resolveThrough(ref, _, scope))

  /** Look up the name of `ref`, written in `scope`, as a member of `prefix`: a wildcard import
    * or an implicit namespace. A namespace is a module, whose members are shared by all paths
    * to it; a member that `ref` already selects through another prefix is not another candidate.
    */
  private def resolveThrough(ref: UnresolvedRef, prefix: Term, scope: SrcScope)(using ResolutionContext): Unit =
    def isNamespace(receiver: Term): Bool = ref.namespacePrefixes.exists(_ is receiver)
    // Completed references only route the flows of their selected candidates.
    def record(member: BlockMemberSymbol)(publish: => Unit)(using ResolutionContext): Unit =
      val candidate = prefix -> member
      def shared = ref.resolvedMembers.exists: (receiver, selected) =>
        (selected is member) && (isNamespace(receiver) || isNamespace(prefix))
      if ref.resolvedMembers.contains(candidate) then publish
      else if rctx.canResolve(ref) && !shared then
        rctx.recordResolution(ref, false)(ref.resolvedMembers ::= candidate)
        publish
    listenReceiver(prefix): shape =>
      def member(info: MemberLookup, instances: TypeSubstitution)(using ResolutionContext): Unit = info match
        case MemberLookup.All(members) => members.foreach(member(_, instances))
        case MemberLookup.Contextual(source, substitution) => member(source, instances.withOverrides(substitution))
        case MemberLookup.Found(member, marks) =>
          record(member.memberSymbol)(publishMember(ref, member, ref.resSym, marks, instances))
        case MemberLookup.Declared(member, bindings, marks, annotation) =>
          record(member)(publishDeclared(ref, member, ref.resSym, bindings, marks, annotation, instances))
        case MemberLookup.Typed(field = field, tpe = tpe, marks = marks) =>
          record(field.member)(publishTyped(ref, field, tpe.output, marks, instances))
        case MemberLookup.Indexed(_, _) if rctx.canResolve(ref) =>
          resolError(ref, msg"Tuple elements must be selected by index." -> ref.toLoc :: Nil)
        case MemberLookup.Dynamic(marks) if rctx.canResolve(ref) || ref.dynamicPrefixes.contains(prefix) =>
          rctx.recordResolution(ref, ref.dynamicPrefixes.contains(prefix))(ref.dynamicPrefixes ::= prefix)
          publishDynamic(ref, marks)
        case MemberLookup.Missing =>
          // Eager lookup checks every alternative of a wildcard source that supplies
          // a target. Namespace lookup still follows its provider-priority rules.
          if !isNamespace(prefix) && config.language.eagerResolution && rctx.canResolve(ref) then
            rctx.missingWildcardMember(ref, prefix):
              shape.diagnostic(msg"${shape.describe.capitalize} does not contain member '${ref.id.name}'")
        case MemberLookup.Unknown(reason, fromPublicInterface, provenance) =>
          unknownMember(ref, ref.id.name, reason, fromPublicInterface, provenance)

        case _ => () // Completed references only route their selected members.
      member(shape.getMember(ref.id.name).visibleFrom(scope.canAccessPrivatesOf, reportInaccessible = false),
        TypeSubstitution.empty)

  /** Flow requires the value of the reference of `probe` to have type `tpe` (see inferTypeArguments). */
  private def requireTypeNamespaces(probe: ShapeObserver.Probe, tpe: DeclaredType)(using ResolutionContext): Unit =
    // Imported graphs can carry the probes of other units' references to this
    // unit's types. Those units settled their references by themselves.
    val ref = ShapeObserver.reference(probe)
    typeNamespaces(ref, tpe, writtenWitness(tpe), refine = true, provided = false)

  /** `value` reaches the scrutinee of the constructor pattern whose head is `ref`. Like a value
    * required to have a type, a value of a declared type has the namespaces of that type, while
    * an instance of a class or object has those of its class (see classNamespaces). Namespaces
    * are found from definitions, so the scope through which the value is observed is irrelevant.
    */
  private def valueNamespaces(ref: UnresolvedRef, namespaces: ImplicitNamespaces, value: TermShape)
      (using ResolutionContext): Unit =
    ShapeObserver.dispatch(value)(value => coreValue(value) match
      case Marked(instance: InstanceShape, _) =>
        typeNamespaces(ref, instance.tpe, writtenWitness(instance.tpe), refine = true, provided = true)
      case core => instanceClass(core).foreach: cls =>
        classNamespaces(ref, namespaces, cls, NamespaceWitness.Instance(cls, core.toLoc), provided = true)
    , _ => ())

  private def writtenWitness(tpe: DeclaredType): NamespaceWitness =
    tpe.namespaces.map(_.witness).getOrElse(NamespaceWitness.Written(tpe.resolution.source))

  /** The class or object of which `value` is a nominal instance, if any. */
  private def instanceClass(value: TermShape)(using ResolutionContext): Opt[ClassLikeDef] = value match
    case Marked(nominal: NominalInstanceView, _) => S(nominal.defn)
    case Marked(base: BaseShape, _) => S(base.defn)
    case Marked(intro: IntroShape, _) => intro.primitive.map(_.defn)
    case Marked(value: ClassValueShape, _) if value.ofObject => N
    case Marked(definition: DefnShape, _) => definition.defn match
      case singleton: ModuleOrObjectDef => S(singleton)
      case _ => N
    case Marked(_: (AppShape | NewShape), _) if value.isSaturated => value.applicationHead._1 match
      case definition: DefnShape => definition.clsDef
      case _ => N
    case _ => N

  /** Follow the type itself, trying any expanded aliases before its head.
    * Structural arguments retain their own annotations and contribute only when
    * projected. A normalized Boolean formula exposes only its surviving atoms.
    * Provided parameters observe values; required parameters already constrain
    * namespace probes through inferTypeArguments.
    */
  private def typeNamespaces(ref: UnresolvedRef, tpe: DeclaredType,
      witness: NamespaceWitness, refine: Bool, provided: Bool)(using ResolutionContext): Unit =
    def follow(current: DeclaredType, witness: NamespaceWitness, refine: Bool)(using ResolutionContext): Unit =
      if rctx.state.workspace.implicitNamespaces.get(ref).exists(_.observedTypes.add((current, provided))) then
        withTypeDependencies(current.resolution): _ =>
          if regularType(current.resolution) then walk(current, noTypeArguments, witness, refine, Set.empty)
    def walk(current: DeclaredType, args: TypeApplication, witness: NamespaceWitness, refine: Bool,
        seen: Set[TypeResolution])(using ResolutionContext): Unit = if !seen(current.resolution) then
      val next = seen + current.resolution
      // The source and its parameter hosts can deliver in an importer. Only the
      // defining unit has a namespace search for this reference. Look it up at
      // delivery so none of these reusable listeners keeps that search alive.
      def providedValue(value: TermShape)(using ResolutionContext): Unit =
        rctx.state.workspace.implicitNamespaces.get(ref).foreach(valueNamespaces(ref, _, instantiateShape(value, current.instances)))
      def inspect(reason: NamespaceWitness, refine: Bool)(using ResolutionContext): Unit = current.listen: shape =>
        rctx.state.workspace.implicitNamespaces.get(ref).foreach(receive(_, reason, refine, shape))
      def receive(namespaces: ImplicitNamespaces, reason: NamespaceWitness, refine: Bool, shape: TypeShape)
          (using ResolutionContext): Unit =
        reduceType(current, args, shape) match
          case S(step) => step.alias match
            case S(alias) =>
              val written = if refine then NamespaceWitness.Written(current.resolution.source) else reason
              firstProvider(ref, namespaces, written, alias): () =>
                walk(step.tpe, step.args, written, false, next)
            case N => walk(step.tpe, step.args, reason, refine, next)
          case N => shape match
            case TypeShape.Nominal(cls) => classNamespaces(ref, namespaces, cls, reason, provided)
            case TypeShape.Alias(symbol, N) => firstProvider(ref, namespaces, reason, symbol.defn.get)(() => ())
            case TypeShape.Union(left, right) =>
              follow(combinedType(current.resolution, declaredType(left, current), declaredType(right, current), true, Set.empty), reason, refine)
            case TypeShape.Intersection(left, right) =>
              follow(combinedType(current.resolution, declaredType(left, current), declaredType(right, current), false, Set.empty), reason, refine)
            case TypeShape.Combined(formula) => formula.orderedAtoms.foreach: atom =>
              val bound = atom.instantiate(current.instances)
              follow(bound, if refine then writtenWitness(bound) else reason, refine)
            case TypeShape.Polymorphic(params, _, body) =>
              walk(declaredType(body, current.withoutBinders(params.map(_.parameter.symbol))), args, reason, refine, next)
            case TypeShape.CapturedArgument(arg) =>
              val bound = if provided then arg.output else arg.input
              follow(bound.instantiate(current.instances), reason, refine)
            case parameter: TypeShape.Parameter => if provided then
              listenTypeParameterValues(current.instances.get(parameter.symbol).fold(parameter)(rctx.typeParameter))(providedValue)
            case source: TypeShape.ValueSource => if provided then source.host.subscribe(providedValue)
            case TypeShape.Inferred(value) => if provided then
              valueNamespaces(ref, namespaces, instantiateShape(value, current.instances))
            case _ => ()
      current.namespaces match
        case N => inspect(witness, refine)
        case S(annotation) =>
          val reason = if refine then annotation.witness else witness
          def choose(aliases: Ls[TypeAliasSymbol])(using ResolutionContext): Unit = aliases match
            case alias :: rest => rctx.state.workspace.implicitNamespaces.get(ref).foreach: namespaces =>
              firstProvider(ref, namespaces, reason, alias.defn.get)(() => choose(rest))
            case Nil => inspect(reason, false)
          choose(annotation.aliases)
    follow(tpe, witness, refine)

  /** The namespaces of the instances of `cls`: its companion, then the module or object
    * declaring it, then those of its parent (see typeNamespaces). */
  private def classNamespaces(ref: UnresolvedRef, namespaces: ImplicitNamespaces, cls: ClassLikeDef,
      witness: NamespaceWitness, provided: Bool)(using ResolutionContext): Unit =
    if namespaces.observedClasses.add(cls) then firstProvider(ref, namespaces, witness, cls): () =>
      // Only the parent's declared type is relevant here, as in listenTypeViews.
      cls.ext.foreach: parent =>
        typeNamespaces(ref, declaredType(typeResolution(parent.cls), Map.empty), witness, refine = false, provided)

  /** The namespaces that a class or type alias names by itself, in order of priority: its
    * companion module or object, then the module or object declaring it, if they exist. */
  private def ownNamespaces(definition: TypeLikeDef): Ls[(ModuleOrObjectSymbol, Bool)] =
    val (companion, owner) = definition match
      case cls: ClassDef => (cls.bsym.asModOrObj, cls.owner)
      case alias: TypeDef => (alias.bsym.asModOrObj, alias.owner)
      // An object or module is no companion of itself.
      case singleton: ModuleOrObjectDef => (N, singleton.owner)
      case _ => (N, N)
    val declaring = owner.collect:
      case module: ModuleOrObjectSymbol if !companion.contains(module) => module
    companion.map(_ -> true).toList ::: declaring.map(_ -> false).toList

  /** Consult the namespaces that `definition`, named by `witness`, names by itself in order of
    * priority, until one provides a candidate of `ref`, which is then its only contribution.
    * If none does, continue with the declarations that it names (`otherwise`). */
  private def firstProvider(ref: UnresolvedRef, namespaces: ImplicitNamespaces, witness: NamespaceWitness,
      definition: TypeLikeDef)(otherwise: () => Unit)(using ResolutionContext): Unit =
    def consult(remaining: Ls[(ModuleOrObjectSymbol, Bool)]): Unit = remaining match
      case Nil => otherwise()
      case (module, companion) :: rest =>
        consultNamespace(ref, namespaces, module, new Namespace(witness, definition, companion)): provides =>
          if !provides then consult(rest)
    consult(ownNamespaces(definition))

  /** Decide whether `module` provides a candidate of `ref` once its definition is available,
    * then report it to `decided`. A module declared later in the block has no definition yet.
    * Until the reference is settled, the member of `module` with its name becomes a candidate,
    * reached through a path recovered in the reference's scope. Later, it can only be diagnosed
    * (see lateNamespace). This does not depend on the activation in which flow reached the
    * namespace, nor on why it is consulted (`namespace` describes the first reason).
    */
  private def consultNamespace(ref: UnresolvedRef, namespaces: ImplicitNamespaces, module: ModuleOrObjectSymbol,
      namespace: => Namespace)(decided: Bool => Unit)(using ResolutionContext): Unit =
    val base = rctx.state.context
    val consulted = namespaces.consulted.getOrElseUpdate(module, namespace)
    def defined(definition: ModuleOrObjectDef): Unit =
      given ResolutionContext = base
      if consulted.status is Namespace.Status.Pending then
        val lookup = MemberLookup.inClass(definition, N, ref.id.name)
          .visibleFrom(namespaces.scope.canAccessPrivatesOf, reportInaccessible = false)
        val resolved = ref.resolvedMembers.nonEmpty || ref.dynamicPrefixes.nonEmpty
        lookup match
          case MemberLookup.Found(member, _) if namespaces.settled || namespaces.fellBack && resolved =>
            // Planning a path to diagnose it leaves the settled reference unchanged.
            if AccessPath.reachable(namespaces.scope, module)(using rctx.owner) then
              consulted.status = Namespace.Status.Late(member.memberSymbol)
              lateNamespace(ref, namespaces, module, consulted, member.memberSymbol)
            else consulted.status = Namespace.Status.Inaccessible
          case MemberLookup.Found(_, _) =>
            AccessPath.valuePath(namespaces.scope, module, lexicalBinders(ref).getOrElse(Set.empty))(using rctx.owner, this, rctx) match
              case R(path) =>
                // Record the decision before resolving through the path, whose
                // candidates can reveal further namespaces of the same reference.
                consulted.status = Namespace.Status.Selected(path)
                rctx.recordResolution(ref, false)(ref.namespacePrefixes ::= path)
                resolveThrough(ref, path, namespaces.scope)
              case L(_) => consulted.status = Namespace.Status.Inaccessible
          case _ => consulted.status = Namespace.Status.Missing
      decided(consulted.status.provides)
    module.whenDefined(defined)

  /** A namespace found after `ref` fell back to its wildcard imports, or after it was settled,
    * cannot change its candidates: other code already depends on them. If the namespace provides
    * another member with the reference's name, report that this member would have been
    * selected, had flow revealed the namespace in time.
    */
  private def lateNamespace(ref: UnresolvedRef, namespaces: ImplicitNamespaces, module: ModuleOrObjectSymbol,
      namespace: Namespace, member: BlockMemberSymbol)(using ResolutionContext): Unit =
    val name = ref.id.name
    if !ref.isErroneous && !ref.resolvedMembers.exists(_._2 is member) then
      rctx.markError(ref)
      val selected = namespaces.selectedOrigins
      val candidates = ref.resolvedMembers.reverse.map: (prefix, _) =>
        selected.get(prefix) match
          case S((selected, origin)) =>
            msg"It was resolved to '${selected.nme}.${name}', selected by this ${witnessKind(origin.witness)}." ->
              origin.witness.toLoc
          case N => msg"It was resolved to the '${name}' of this wildcard import." -> prefix.toLoc
      val reason =
        if namespaces.fellBack then
          msg"Wildcard imports only supply a capitalized name if no implicit namespace is known for it once the rest of its block is resolved."
        else msg"Implicit namespaces are only taken into account until the block of the reference is resolved."
      rctx.report(ErrorReport(
        msg"${subject(ref)} was resolved before flow revealed its implicit namespace ${module.describeKind} '${module.nme}'." -> ref.toLoc ::
          msg"${relation(namespaces, namespace.witness)}; ${describeNamespace(module, namespace)} would have selected '${module.nme}.${name}'." ->
            namespace.witness.toLoc ::
          candidates ::: (reason -> N) :: (msg"Write '${module.nme}.${name}' to select it explicitly." -> N) :: Nil,
        source = Diagnostic.Source.Compilation))

  /** How what names a namespace relates to the reference. */
  private def relation(namespaces: ImplicitNamespaces, witness: NamespaceWitness): Message = witness match
    case NamespaceWitness.Written(_) =>
      if namespaces.scrutinized then msg"Its scrutinee has this type" else msg"Its value is required to have this type"
    case NamespaceWitness.Instance(cls, _) => msg"Its scrutinee can be this instance of ${cls.describeRef}"

  private def witnessKind(witness: NamespaceWitness): Message = witness match
    case NamespaceWitness.Written(_) => msg"type"
    case NamespaceWitness.Instance(_, _) => msg"value"

  private def describeNamespace(module: ModuleOrObjectSymbol, namespace: Namespace): Message =
    if namespace.companion then msg"the companion ${module.describeKind} '${module.nme}' of ${namespace.definition.describeRef}"
    else msg"the ${module.describeKind} '${module.nme}' declaring ${namespace.definition.describeRef}"

  private def subject(ref: UnresolvedRef): Message =
    if ref.lookup is NameLookup.LeadingDot then msg"Leading-dot selection '${ref.writtenName}'"
    else msg"Reference '${ref.writtenName}'"

  /** Let `ref` fall back to its wildcard imports if no implicit namespace supplied a candidate. */
  private def fallBack(ref: UnresolvedRef, namespaces: ImplicitNamespaces)(using ResolutionContext): Unit =
    if !namespaces.fellBack && ref.resolvedMembers.isEmpty && ref.prefixes.nonEmpty then
      namespaces.fellBack = true
      ref.prefixes.foreach(resolveThrough(ref, _, namespaces.scope))

  /** Settle the references without explicit bindings of the block just elaborated, then
    * diagnose them. A capitalized reference without an implicit namespace now falls back to
    * its wildcard imports. This happens in source order, as the candidates of one reference
    * can reveal the namespaces of the following ones: in `Wrap(Some(1))`, where a wildcard import
    * supplies `Wrap`, the type of its parameter can be the namespace of `Some`. A namespace
    * revealed after a reference fell back cannot override its wildcard imports (see lateNamespace).
    * Interface exposure checks and block completion must observe the settled candidates.
    */
  def settleUnboundReferences()(using ResolutionContext): Unit =
    val pending = rctx.unboundReferences
    pending.foreach: ref =>
      rctx.state.workspace.implicitNamespaces.get(ref).foreach(fallBack(ref, _))
    pending.foreach: ref =>
      val name = ref.id.name
      val namespaces = rctx.state.workspace.implicitNamespaces.get(ref)
      namespaces.foreach(_.settled = true)
      if !ref.isErroneous then
        if ref.resolvedMembers.isEmpty && ref.dynamicPrefixes.isEmpty then
          rctx.markError(ref)
          val notes = namespaces.toList.flatMap: namespaces =>
            namespaces.consulted.toList.flatMap: (module, namespace) =>
              val problem = namespace.status match
                case Namespace.Status.Missing => S(msg"has no accessible member '${name}'")
                case Namespace.Status.Inaccessible => S(msg"is not accessible from this reference")
                case _ => N
              problem.map: problem =>
                msg"${relation(namespaces, namespace.witness)}, but ${describeNamespace(module, namespace)} ${problem}." ->
                  namespace.witness.toLoc
          // A leading-dot selection only consults implicit namespaces, which flow can fail to reveal.
          val report = if ref.lookup is NameLookup.LeadingDot then
            msg"Cannot resolve leading-dot selection '${ref.writtenName}'" -> ref.toLoc :: (if notes.nonEmpty then notes
              else if namespaces.exists(_.scrutinized) then msg"No value or type of its scrutinee has an implicit namespace." -> N :: Nil
              else msg"No type with an implicit namespace is required of its value." -> N :: Nil)
            else msg"Name not found: ${name}" -> ref.toLoc :: notes
          rctx.report(ErrorReport(report, source = Diagnostic.Source.Compilation))
        else namespaces.foreach: namespaces =>
          val selected = namespaces.consulted.toList.flatMap: (module, namespace) =>
            namespace.status.selectedPath.toList.flatMap: path =>
              ref.resolvedMembers.collect { case (prefix, member) if prefix is path => (module, namespace, member) }
          if selected.map(_._3).distinct.sizeIs > 1 then
            rctx.markError(ref)
            rctx.report(ErrorReport(
              msg"${subject(ref)} is ambiguous, as ${if namespaces.scrutinized then msg"values with distinct implicit namespaces can reach its scrutinee"
                else msg"flow requires its value to have types with distinct implicit namespaces"}." -> ref.toLoc ::
                selected.map: (module, namespace, _) =>
                  msg"This ${witnessKind(namespace.witness)} selects '${module.nme}.${name}'." -> namespace.witness.toLoc,
              source = Diagnostic.Source.Compilation))

  /** Inspect an overload set only once its definitions have all been published.
    * As a class operand, a set without a class denotes the class of its object. */
  private def completedClass(shape: SymShape)(selected: ShapeListener[BaseTypeSymbol],
      absent: () => ResolutionContext ?=> Unit)(using ResolutionContext): Unit =
    shape.sym.onComplete: () =>
      shape.sym.asCls.orElse[BaseTypeSymbol](shape.sym.asObj) match
        case S(cls) => selected(cls)
        case N => absent()

  /** Class interpretations wait for completed overload sets, independently of term
    * companions. Aliases can supply constructor shapes; applied instances cannot.
    * Capture marks are retained for subsequent instance-member lookup. */
  private case class ClassReference(target: ClassValueTarget, marks: Ls[Marks],
      instances: TypeSubstitution, supplied: Opt[Ls[TypeArgument]]):
    def definition: ClassDef | ModuleOrObjectDef = ClassValueShape.definitionOf(target)

  // Declaration references choose their class overload. Stored values instead
  // retain their runtime representation, whether a class or its constructor.
  // A namespace probe (see NamespaceProbe) is no class: it goes to `probe`, not `reject`.
  // A reference to the declaration of an object denotes the class of the object. A stored object
  // is an ordinary instance, which goes to `reject`, unlike the stored class value of an object.
  private def listenClass(trm: Term, recordTargets: Bool)(selected: ShapeListener[ClassReference], reject: ValueListener,
      probe: ProbeListener)(using ResolutionContext): Unit =
    def select(ref: ClassReference)(using ResolutionContext): Unit =
      if recordTargets then recordValueTarget(trm.classHead, ref.definition.sym)
      selected(ref)
    def value(sh: ShapeObserver.Value)(using ResolutionContext): Unit =
      val ShapeParts(source, instances, supplied) = shapeParts(sh)
      val marks = source.applicationHead._2
      source match
        case Marked(ds: DefnShape, _) => ds.clsDef match
          case S(cls: ClassDef) =>
            val target: ClassValueTarget = ds.defn match
              case td: TermDefinition => td.tsym match
                case ctor: ClassCtorSymbol => ctor
                case _ => lastWords("Class shape without a class or constructor definition")
              case _: ClassDef => cls.sym
              case _ => lastWords("Class shape without a class or constructor definition")
            selected(ClassReference(target, marks, instances, supplied))
          case _ => ds match
            case value: ClassValueShape if value.ofObject => selected(ClassReference(value.target, marks, instances, supplied))
            case _ => reject(sh)
        case _ => reject(sh)
    trm match
      // Local variables store the term interpretation of their initializer, even
      // when their flow still contains its unconverted overload-set shape.
      case _: SimpleRef => listenTerm(trm)(ShapeObserver(value, probe))
      case application @ TyApp(base, args) => listenClass(base, recordTargets)(ref =>
        val count = if ref.supplied.nonEmpty then 0 else ref.definition.tparams.length
        if count != args.length && !application.isErroneous then
          resolError(trm, msg"Class '${ref.definition.sym.nme}' expected ${count} type ${
            "argument".pluralized(count)}, but got ${args.length}" -> ref.definition.headerLoc :: Nil)
        val supplied = args.map(suppliedArgument)
        if ref.supplied.nonEmpty then selected(ref)
        else
          val instances = instantiateParameters(ref.definition.sym, ref.definition.tparams.map(_.sym),
            rctx.typeApplicationSite(application), lexicalBinders(application), ref.marks,
            rctx.instances.withOverrides(ref.instances), S(supplied))
          selected(ref.copy(instances = instances, supplied = S(supplied)))
      , reject, probe)
      case Capture(base, thru) =>
        listenClass(base, recordTargets)(ref => selected(ref.copy(marks =
          ref.marks ::: EntryMark(ResolutionBoundary(thru), N, NoMarks) :: Nil)), reject, probe)
      case _ => listen(trm, discardMarks = false):
        case sh: SymShape =>
          completedClass(sh)(cls => select(ClassReference(cls,
            ExitMark(ResolutionBoundary(cls), S(sh.resSym), NoMarks) :: sh.markss,
            sh match
              case contextual: ContextualSymShape => contextual.instances
              case _ => TypeSubstitution.empty
            , N)),
            () => fromSymbol(sh, ShapeObserver(value, probe), trm, sym => if recordTargets then recordValueTarget(trm, sym), false))
        case sh: TermShape => ShapeObserver.dispatch(sh)(value, probe)

  /** Locate a projected declaration in the actual receiver's class ancestry.
    * Each parent shape carries the crossing from its class into the child, so
    * keep those crossings before adding the receiver's outer captures.
    */
  private def projectedMember(receiver: TermShape, cls: ClassLikeDef, name: Str)(using ResolutionContext): Opt[MemberLookup] =
    val ShapeParts(source, instances, _) = shapeParts(receiver)
    val (head, marks) = source.applicationHead
    val member = head match
      case definition: DefnShape =>
        if definition.clsDef.contains(cls) then S(definition.getInstanceMember(name))
        else definition.ext.flatMap(projectedMember(_, cls, name))
      case base: BaseShape =>
        if base.defn is cls then S(base.getMember(name))
        else base.ext.flatMap(projectedMember(_, cls, name))
      case _ => N
    member.map(_.withMarks(marks).instantiate(instances))

  /** Class selections own their resolved class targets, including for aliases.
    * Projection qualifiers use this same representation without evaluating it.
    * The caller decides whether non-class values permit ordinary field selection.
    */
  private def classSelection(sel: NewSel)(selected: ShapeListener[ClassReference], reject: ValueListener)(using ResolutionContext): Unit =
    listenClass(sel.prefix, recordTargets = true)(ref =>
      val cls = ref.definition.sym
      rctx.recordResolution(sel, sel.resolvedTargets.contains(cls))(sel.resolvedTargets ::= cls)
      selected(ref)
    , reject, _ => ())

  /** Super references expose every inherited candidate to inference, but never dispatch
    * through the overriding member. The parent shape retains generic arguments and scope marks.
    */
  def resolveSuper(sup: Super)(using ResolutionContext): Unit =
    def receive(info: MemberLookup, instances: TypeSubstitution)(using ResolutionContext): Unit = info match
      case MemberLookup.All(members) => members.foreach(receive(_, instances))
      case MemberLookup.Contextual(source, substitution) => receive(source, instances.withOverrides(substitution))
      case MemberLookup.Found(member, marks) => publishMember(sup, member, sup.resSym, marks, instances)
      case MemberLookup.Declared(member, bindings, marks, annotation) =>
        publishDeclared(sup, member, sup.resSym, bindings, marks, annotation, instances)
      case _ =>
        rctx.markError(sup)
        resolError(sup, msg"No inherited member '${sup.id.name}' is available through 'super'" -> sup.toLoc :: Nil)
    def completed(defn: ClassLikeDef)(using ResolutionContext): Unit =
      listenInheritedMember(defn, sup.id.name): info =>
        def captures(term: Term): Ls[Marks] = term match
          case Capture(base, thru) => EntryMark(ResolutionBoundary(thru), N, NoMarks) :: captures(base)
          case _ => Nil
        // Like in JavaScript, private members are not available through `super`, even where they are accessible:
        // `super` looks up the members inherited by the parent class (see also Lowering.superReference).
        receive(info.withMarks(captures(sup.receiver)).visibleFrom(_ => false, reportInaccessible = false),
          TypeSubstitution.empty)
    sup.owner.asDefnSym.whenDefined(completed)

  /** `scope` is where `sel` is written, which determines the private members it can select. */
  def newSel(sel: NewSel, scope: SrcScope)(using ResolutionContext): Unit =
    rctx.trace.log(dbg"newSel? sel = ${sel.showDbg}")
    def visible(info: MemberLookup): MemberLookup = info.visibleFrom(scope.canAccessPrivatesOf, reportInaccessible = true)
    def member(info: MemberLookup, description: Message, diagnostic: Message => Ls[(Message, Opt[Loc])],
        instances: TypeSubstitution)(using ResolutionContext): Unit = info match
      case MemberLookup.All(members) => members.foreach(member(_, description, diagnostic, instances))
      case MemberLookup.Contextual(source, substitution) => member(source, description, diagnostic, instances.withOverrides(substitution))
      case MemberLookup.Found(bms, marks) if rctx.canResolve(sel) || sel.resolvedMembers.contains(bms.memberSymbol) =>
        rctx.trace.log(dbg"newSel member: bms = ${bms.memberSymbol.showDbg}, mss = ${marks.map(_.showDbg)}")
        rctx.recordResolution(sel, sel.resolvedMembers.contains(bms.memberSymbol))(sel.resolvedMembers ::= bms.memberSymbol)
        publishMember(sel, bms, sel.resSym, marks, instances)
      case MemberLookup.Declared(member, bindings, marks, annotation) if rctx.canResolve(sel) || sel.resolvedMembers.contains(member) =>
        rctx.recordResolution(sel, sel.resolvedMembers.contains(member))(sel.resolvedMembers ::= member)
        publishDeclared(sel, member, sel.resSym, bindings, marks, annotation, instances)
      case MemberLookup.Typed(field = field, tpe = tpe, marks = marks)
      if rctx.canResolve(sel) || sel.resolvedMembers.contains(field.member) =>
        rctx.recordResolution(sel, sel.resolvedMembers.contains(field.member))(sel.resolvedMembers ::= field.member)
        publishTyped(sel, field, tpe.output, marks, instances)
      case MemberLookup.Indexed(fields, marks) if rctx.canResolve(sel) || sel.tupleIndex == MemberKey.index(sel.id.name) =>
        val index = MemberKey.index(sel.id.name)
        softAssert(index.exists(_ >= 0), "Tuple lookup must identify a nonnegative index")
        rctx.recordResolution(sel, sel.tupleIndex == index)(sel.tupleIndex = index)
        fields.foreach: field =>
          listenTupleField(field): shape =>
            transportShape(shape, marks) match
              case value: TermShape =>
                publishViewed(sel, value, instances)
              case NoShape => ()
      case MemberLookup.Dynamic(marks) if rctx.canResolve(sel) || sel.hasDynamicTarget =>
        rctx.recordResolution(sel, sel.hasDynamicTarget)(sel.hasDynamicTarget = true)
        publishDynamic(sel, marks)
      case MemberLookup.Missing if rctx.canResolve(sel) =>
        rctx.resolutionProblem(sel, config.language.eagerResolution):
          diagnostic(msg"$description does not contain member '${sel.id.name}'")
      case MemberLookup.Unknown(reason, fromPublicInterface, provenance) =>
        unknownMember(sel, sel.id.name, reason, fromPublicInterface, provenance)
      // Later activations still transport field values through the compiled
      // selection, but cannot choose a different member for that old syntax.
      case _ => ()
    def select(shape: TermShape)(using ResolutionContext): Unit =
      rctx.trace.log(dbg"newSel: sel = ${sel.showDbg}, shape = ${shape.shwDbg}")
      admitMemberInput(shape, sel.id.name)
      member(visible(shape.getMember(sel.id.name)), msg"${shape.describe.capitalize}", shape.diagnostic, TypeSubstitution.empty)
    sel.cls match
      case N if sel.id.name == "class" =>
        classSelection(sel)(ref =>
          listenExt(ref.definition, ext =>
            val shape = ClassValueShape(ref.target, ext)
            assert(rctx.canResolve(sel) || ClassValueShape.targetsOf(sel).contains(ref.target),
              "Inference changed a completed class-value interpretation")
            val specialized = ref.supplied.fold[TermShape](shape)(args => SpecializedShape(shape, args, ref.instances))
            transportShape(specialized, ref.marks) match
              case value: TermShape => publishViewed(sel, value, ref.instances)
              case NoShape => ())
        // A receiver that does not denote a class can have an ordinary field named `class`.
        // Interpret its declared type before looking up the field, as for other selections.
        , shape => listenInstanceViews(shape)(select))
      case N =>
        // A selection passes on the probe of its receiver, as an application does (see
        // applyShape): in `paint(Red.lighter)`, the namespace of the root `Red` of the chain
        // is the one that `paint` requires of the result of the chain.
        listenReceiverOrProbe(sel.prefix)(select, probe => publishActivated(sel, probe))
      case S(cls) =>
        classSelection(cls)(ref =>
          val cd = ref.definition
          listenExt(cd, ext =>
            val info = visible(DefnShape(cd, ext).getInstanceMember(sel.id.name))
            info match
              case MemberLookup.Found(bms: BlockMemberSymbol, declarationMarks) =>
                // Resolve the projection target even in an unused function. Wait
                // for the receiver before deciding whether its result may expose
                // implementation flow or only the declared member signature.
                rctx.recordResolution(sel, sel.resolvedMembers.contains(bms))(sel.resolvedMembers ::= bms)
                bms.onComplete: () =>
                  bms.asModOrObj.orElse(bms.asTrm).orElse(bms.asCls).foreach: sym =>
                    rctx.recordResolution(sel, sel.resolvedTargets.contains(sym))(sel.resolvedTargets ::= sym)
                // Projections pass on probes like other selections (see the case above).
                listenTermViewsOrProbe(sel.prefix)(receiver =>
                  member(projectedLookup(sel, ref, bms, declarationMarks, receiver, visible),
                    msg"${cd.kind.desc.capitalize} '${cd.sym.nme}'", message => (message -> cd.headerLoc) :: Nil, TypeSubstitution.empty)
                , probe => publishActivated(sel, probe))
              case _ => member(info, msg"${cd.kind.desc.capitalize} '${cd.sym.nme}'", message => (message -> cd.headerLoc) :: Nil, TypeSubstitution.empty))
        , sh =>
          rctx.markError(sel)
          resolError(sel, sh.diagnostic(msg"${sh.describe.capitalize} cannot be used as a projection class."))
        )
  
  /** The member that a projection `sel` (`o.C#m`) selects in `receiver`, one of the receivers of `o`, where `C`
    * resolves to `cls` and `m` to its member `bms`, with the marks `declarationMarks`. `visible` applies the
    * private-member visibility of the scope where `sel` is written.
    */
  private def projectedLookup(sel: NewSel, cls: ClassReference, bms: BlockMemberSymbol, declarationMarks: Ls[Marks],
      receiver: TermShape, visible: MemberLookup => MemberLookup)(using ResolutionContext): MemberLookup =
    val cd = cls.definition
    def signature(annotation: Opt[Term]): MemberLookup =
      // The qualifier locates the declaration in the projection's lexical scope, including
      // captures in a saved projection. The receiver supplies no class type arguments here.
      val opaque = TypeResolution.projection(sel)
      MemberLookup.Declared(bms, cd.tparams.map(_.sym -> TypeArgument.invariant(opaque)).toMap,
        declarationMarks ::: cls.marks, annotation)
    receiver match
      case Marked(nominal: NominalInstanceView, context) =>
        nominal.ancestor(cd).fold(signature(nominal.annotation)): view =>
          visible(view.getMember(sel.id.name)).withAnnotation(nominal.annotation).withMarks(context :: Nil)
      case Marked(view: IntersectionView, context) if view.isInstanceOfClass(cd) && bms.asTrm.exists(!_.isPrivate) =>
        // The qualifier fixes the declaration. A structural conjunct can
        // narrow that same public property, even when the declaration has
        // no written result. A private name denotes a different location.
        val rows = view.values.collect:
          case row @ Marked(r: RecordTypeShape, _) if r.fields.contains(sel.id.name) => row.getMember(sel.id.name)
        MemberLookup.all(rows) match
          case MemberLookup.Missing => view.values.find(_.isInstanceOfClass(cd)).fold(signature(N)): nominal =>
            projectedLookup(sel, cls, bms, declarationMarks, nominal, visible).withMarks(context :: Nil)
          case refined => refined.withMarks(context :: Nil)
      case _ =>
        // A constructed receiver locates the implementation in its own class ancestry.
        projectedMember(receiver, cd, sel.id.name).map(visible).getOrElse(signature(N))
  
  /** Both constructor references and explicit `new` use the same definition and
    * parameter lists, including auxiliary constructor(...) lists. A partial `new`
    * therefore retains the same callable head and contexts as a partial C(...).
    */
  private def constructorShape(cls: ClassLikeDef, ext: Opt[TermShape])(using ResolutionContext): DefnShape =
    // The shared cache distinguishes the constructor's TermDefinition from its
    // ClassDef, even though both definitions cross the same resolution boundary.
    val symbol: DefinitionSymbol[?] = cls.ctorSym.getOrElse(cls.sym)
    val definition = symbol.defn.get
    val shape = defnShapes.getOrElseUpdate(symbol, {
      val base = if cls.ctorSym.isDefined then S(BaseShape(cls, ext)) else ext
      DefnShape(definition, base)
    })
    softAssert(shape.defn is definition)
    if cls.ctorSym.isDefined then shape.ext match
      case S(base: BaseShape) => softAssert((base.defn is cls) && base.ext.map(ShapeIdentity.key) == ext.map(ShapeIdentity.key))
      case _ => softAssert(false, "Constructor shape is missing its class base")
    else softAssert(shape.ext.map(ShapeIdentity.key) == ext.map(ShapeIdentity.key))
    shape
  
  def resolveNew(nw: Term.New, asParent: Bool)(using ResolutionContext): Unit = nw.cls.classHead match
    case Term.Error() => rctx.markError(nw)
    // Class references resolve symbolically; variables must carry a class value.
    // Other expression forms require dynamic construction, even if they publish
    // no shapes (for example an unsupported reference in an extends clause).
    case _: NewResolvable | _: SimpleRef => resolveNewClass(nw, asParent)
    case _ =>
      rctx.markError(nw)
      resolError(nw, msg"Invalid class expression: ${nw.cls.describe}" -> nw.cls.toLoc :: Nil)
  
  private def resolveNewClass(nw: Term.New, asParent: Bool)(using ResolutionContext): Unit =
    // listenClass preserves captures and supplies the same class-body exit as a
    // constructor value. In particular, a captured constructor already carries
    // that exit; adding a second one here would duplicate its instance boundary.
    listenClass(nw.cls, recordTargets = true)(instantiateClass(nw, _, asParent, lexicalBinders(nw))
    , shape =>
        if !nw.isErroneous then
          rctx.markError(nw)
          resolError(nw, shape.diagnostic(msg"${shape.describe.capitalize} cannot be instantiated with keyword 'new'."))
    // As for applications (see applyShape), `new Some(1)` passes on the probe of `Some`.
    , probe => publishActivated(nw, probe))

  /** Give `nw` the instances that it creates of the class that `ref` denotes, and supply the
    * arguments of `nw` to the parameters of this class. `ref` is a way of resolving the class
    * operand of `nw`, or the head of the class pattern whose matcher evaluates `nw`
    * (see `constructorPattern`). `asParent` tells whether `nw` initializes a parent of another class.
    * `argumentBinders` bounds the type variables that inferred arguments can depend on.
    * Use `N` when the arguments can come from an arbitrary caller.
    */
  private def instantiateClass(nw: Term.New, ref: ClassReference, asParent: Bool, argumentBinders: Binders)(using ResolutionContext): Unit =
    // A subclass can extend any object: Inheritance.validateParent checks the compilation unit
    // of the subclass. Direct construction requires the object to be open. The erroneous
    // expression keeps the shape of an instance, so its uses report no further error.
    ref.definition match
      case obj: ModuleOrObjectDef if !asParent && !Inheritance.isExtensible(obj) && !nw.isErroneous =>
        rctx.markError(nw)
        resolError(nw, msg"Object '${obj.sym.nme}' is not declared 'open', so it cannot be instantiated." -> obj.headerLoc :: Nil)
      case _ => ()
    val cd = nw.rft.flatMap(_._1.defn).getOrElse(ref.definition)
    // Constructor arity is compiled from these shapes even when the runtime
    // operand is a variable with no resolved class symbol of its own.
    assert(rctx.canResolve(nw) || ClassValueShape.targetsOf(nw).contains(ref.target),
      "Inference changed a completed constructor target")
    val marks = nw.rft.fold(ref.marks): (symbol, _) =>
      ExitMark(ResolutionBoundary(symbol), S(nw.resSym), NoMarks) :: Nil
    val callerInstances = rctx.instances
    listenExt(cd, extsh =>
      val dsh = constructorShape(cd, extsh)
      val captured = callerInstances.withOverrides(ref.instances)
      // Explicit type arguments already consumed this scheme. Otherwise an
      // unapplied constructor waits for its first term application.
      val instances = if ref.supplied.nonEmpty || (nw.args.isEmpty && dsh.unappliedParams.nonEmpty) then captured
        else instantiateDefinition(dsh, nw.resSym, argumentBinders, marks, captured, N)
      val sh = newShapes.getOrElseUpdate((ref.target, marks, nw.resSym, ref.supplied),
        NewShape(dsh, ref.target, marks, nw.args, nw, ref.supplied))
      if rctx.state.constructorApplications.add((sh, instances)) then
        // A class without parameter lists still accepts one empty argument tuple.
        // Zipping alone would silently ignore that tuple, and any lists supplied
        // after a constructor is saturated. Anonymous refinements forward these
        // arguments through their synthetic parent New, which checks them there.
        if nw.rft.isEmpty then
          val paramCount = dsh.unappliedParams.length
          val maxLists = paramCount.max(1)
          if nw.args.length > maxLists && !nw.isErroneous then
            // Like a surplus argument (see `checkArgumentArity`), a surplus list makes the expression erroneous.
            rctx.markError(nw)
            resolError(nw, dsh.arityDiagnostic(
              msg"${cd.kind.desc.capitalize} '${cd.sym.nme}' expected at most ${maxLists} ${"argument list".pluralized(maxLists)}, but got ${nw.args.length}"))
          if paramCount == 0 then
            nw.args.headOption.foreach: args =>
              checkArgumentArity(args, Arity(0, 0, false, 0), nw, dsh)(_ => ())
        dsh.unappliedParams.lazyZip(nw.args).foreach:
          case ((ps, _), args) => zipArgsIn(marks, ps, args, nw, dsh, instances)
      publishViewed(nw, sh, instances)(using rctx.withInstances(callerInstances))
    )
  
  /** Assignments return to the binding's lexical scope before contributing
    * candidates. Reads must see every assigned shape, including assignments
    * inside nested functions, without recording the RHS's symbol as their target.
    */
  private[semantics] def assignVariable(lhs: Term, rhs: Term)(using ResolutionContext): Unit =
    def assign(target: Term, shape: TermShape)(using ResolutionContext): Unit = target match
      case Capture(base, thru) =>
        MarkedShape.exit(shape, ResolutionBoundary(thru), N) match
          case value: TermShape => assign(base, value)
          case NoShape => ()
      case MemberRef(sym: TermSymbol) if sym.isLetOrParamBinding =>
        publishActivated(rctx.memberVariable(sym), shape)
      case SimpleRef(sym: LocalSymbol) => publishActivated(sym, shape)
      case Ref(sym: LocalSymbol) => publishActivated(sym, shape)
      case _ => ()
    listenTerm(rhs)(assign(lhs, _))

  /** Resolve an assignment to a field and record the values it can receive. Resolve the assigned member the way
    * `newSel` and `unresolvedRef` resolve selections. For each possible receiver, check the assigned value against
    * the field's written type or supply it to the field for inference (see `resolveFieldWrite`). The source
    * `scope` of `lhs` determines the private members it can select.
    * The assignment does not reach a record field that is not mutable (see RecordFieldSymbol). A read of such
    * a field of a record literal returns no assigned value, so resolution would miss the value, while a record
    * that declares other fields `mut` is not frozen and performs the assignment at run time. Likewise, the values
    * that a record type describes receive no input for a field that the type does not make mutable (see
    * `constrainRecord`). Such a field is among the resolved targets of `lhs`, from which lowering decides
    * whether to reject the assignment (see Lowering.assignNamedField). It can be marked `@unsafe`, an
    * annotation that wraps the elaborated assignment and is not known here.
    * Dynamic receivers and computed keys have no static target field: lowering compiles such assignments without
    * converting their values to the representation of a field, which only the JavaScript backend supports, as all
    * its values share one representation. A record type's field belongs to the type rather than to the values it
    * describes, whose fields receive any value of the field's input type if it is mutable (see `constrainRecord`).
    */
  private[semantics] def assignField(lhs: Term, rhs: Term, scope: SrcScope)(using ResolutionContext): Unit =
    // `transport` takes an assigned value from the assignment into the scope where the selection is evaluated:
    // the selection can be captured by a nested definition, from which the assigned value exits, as for variables.
    def target(lhs: Term, transport: TermShape => ResolutionContext ?=> TermShape | NoShape)(using ResolutionContext): Unit =
      def assign(field: TermSymbol, marks: Ls[Marks])(using ResolutionContext): Unit =
        // Each receiver path to a field follows the assigned values once per activation of the assignment.
        if rctx.state.fieldAssignments.add((new Identity(lhs), new Identity(rhs), field, marks)) then
          listenTerm(rhs): value =>
            transport(value) match
              case value: TermShape => writeField(field, value, marks)
              case NoShape => ()
      def lookup(info: MemberLookup)(using ResolutionContext): Unit =
        resolveFieldWrite(info)(assign): input =>
          if rctx.state.fieldAssignmentTypes.add((new Identity(lhs), new Identity(rhs), input)) then
            listenTerm(rhs): value =>
              transport(value) match
                case value: TermShape => inferTypeArguments(input, value, Nil, S(rhs))
                case NoShape => ()
      def visible(info: MemberLookup, reportInaccessible: Bool): MemberLookup =
        info.visibleFrom(scope.canAccessPrivatesOf, reportInaccessible)
      lhs match
        case Capture(base, thru) => target(base, value => transport(value) match
          case value: TermShape => MarkedShape.exit(value, ResolutionBoundary(thru), N)
          case NoShape => NoShape)
        // Mirror the lookups of `newSel`, which select the same members.
        case sel: NewSel =>
          def selected(info: MemberLookup)(using ResolutionContext): Unit = lookup(visible(info, reportInaccessible = true))
          def select(shape: TermShape)(using ResolutionContext): Unit = selected(shape.getMember(sel.id.name))
          sel.cls match
            case N if sel.id.name == "class" =>
              listenClass(sel.prefix, recordTargets = false)(_ => (), shape => listenInstanceViews(shape)(select), _ => ())
            case N => listenReceiver(sel.prefix)(select)
            case S(cls) =>
              classSelection(cls)(ref =>
                val cd = ref.definition
                listenExt(cd, ext => visible(DefnShape(cd, ext).getInstanceMember(sel.id.name), reportInaccessible = true) match
                  case MemberLookup.Found(bms: BlockMemberSymbol, declarationMarks) =>
                    listenTermViews(sel.prefix): receiver =>
                      lookup(projectedLookup(sel, ref, bms, declarationMarks, receiver, visible(_, reportInaccessible = true)))
                  case info => selected(info))
              , _ => ())
        // Mirror the lookups of `unresolvedRef`.
        case ref: UnresolvedRef => ref.prefixes.foreach: prefix =>
          listenReceiver(prefix)(shape => lookup(visible(shape.getMember(ref.id.name), reportInaccessible = false)))
        // Definitions outside class-like bodies are referenced directly (see `Ctx.withMembers`).
        case MemberRef(member: BlockMemberSymbol) => lookup(MemberLookup.Found(member, Nil))
        case _ => ()
    target(lhs, value => value)

  /** Publish an input to an assignable field in the scope of its definition. The field's input can
    * come from an assignment, an inherited type, or a constructor parameter's annotation.
    * Reading the field exits its definition and follows the lookup path to the reader, so an
    * input from a lookup with path `marks` enters along the reverse path. Every read of the
    * field can observe a write, regardless of which selection made it.
    *
    * All writes to a copied record field must go through this method, including values admitted by
    * a type annotation or an exported interface. Each write enters the copy's scope with the writer's type
    * arguments. Publishing it to the original field would make readers see writes to a different record.
    */
  private[semantics] def writeField(field: TermSymbol, value: TermShape, marks: Ls[Marks])(using ResolutionContext): Unit =
    softAssert(field.defn.exists(isAssignableField), "Only assignable fields hold assigned values")
    value.enter(marks) match
      case value: TermShape =>
        publishActivated(rctx.memberVariable(field), MarkedShape.enter(value, ResolutionBoundary(field), N))
      case NoShape => ()
  
  /** Read the values assigned to `field` (see `writeField`) through a member lookup with the path `marks` at `site`:
    * like the field's initializer (see `fromBMSAt`), they leave the field's definition and then follow that path.
    */
  private[semantics] def listenAssignedValues(field: TermSymbol, site: FlowSymbol, marks: Ls[Marks])(listener: Listener)
      (using ResolutionContext): Unit =
    listenMemberVariable(field): value =>
      MarkedShape.exit(value, ResolutionBoundary(field), S(site)) match
        case value: TermShape => transportShape(value, marks) match
          case value: TermShape => listener(value)
          case NoShape => ()
        case NoShape => ()
  
  /** Resolve a write to each field reached by `info`. For a field with an inferred type, `assign`
    * receives the field and its lookup path. For a written nominal or structural type, `check`
    * receives the field's input type at this receiver. If `Middle[T]` inherits the type of
    * `Slot[T].item: T`, a write through `Middle[Int]` checks against `Int`.
    * A write does not reach a record field that is not mutable (see RecordFieldSymbol), so it is no input of
    * that field. Lowering rejects an assignment for it (see Lowering.assignNamedField).
    */
  private[semantics] def resolveFieldWrite(info: MemberLookup)
      (assign: (TermSymbol, Ls[Marks]) => ResolutionContext ?=> Unit)(check: ShapeListener[DeclaredType])
      (using ResolutionContext): Unit =
    val caller = rctx
    def memberField(member: BlockMemberSymbol, bindings: Opt[Map[VarSymbol, TypeArgument]], marks: Ls[Marks],
        instances: TypeSubstitution)(using ResolutionContext): Unit =
      member.onComplete: () =>
        valueTarget(member, false).flatMap(_.defn) match
          case S(td: TermDefinition) if td.k is syntax.MutVal =>
            listenDeclaredOrInheritedType(td, MemberSlot.FieldWrite(bindings), marks, instances, signatureSite, checkingBody = false):
              case (_, S(input)) => check(input)(using caller)
              case (_, N) => assign(td.tsym, marks)(using caller)
          case S(td: TermDefinition) if isAssignableField(td) => assign(td.tsym, marks)
          case _ => ()
    def follow(info: MemberLookup, instances: TypeSubstitution)(using ResolutionContext): Unit = info match
      case MemberLookup.All(members) => members.foreach(follow(_, instances))
      case MemberLookup.Contextual(source, substitution) => follow(source, instances.withOverrides(substitution))
      case MemberLookup.Typed(field, tpe, marks) =>
        if field.mutable then check(transportType(instantiateType(tpe.input, instances), marks))
      case MemberLookup.Declared(member = member, bindings = bindings, marks = marks) =>
        memberField(member, S(bindings), marks, instances)
      case MemberLookup.Found(member: RecordMember, marks) =>
        if member.mutable then assign(member.field.tsym, marks)
      case MemberLookup.Found(member: BlockMemberSymbol, marks) =>
        memberField(member, N, marks, instances)
      case _ => ()
    follow(info, rctx.instances)

  def defineVar(sym: LocalSymbol | TermSymbol, rhs: Term)(loc: Opt[Loc])(using ResolutionContext): DefineVar =
    if newResolution then sym match
      case sym: TermSymbol =>
        listenTerm(rhs): sh =>
          publishActivated(rctx.memberVariable(sym), sh)
      case sym: LocalSymbol =>
        listen(rhs, discardMarks = false): sh =>
          publishActivated(sym, sh)
    DefineVar(sym, rhs)(loc)
  
  /** Close recursive getter dependencies before following the body. A cycle with
    * no normal result publishes nothing; a productive branch can still publish
    * later and propagate around the cycle until duplicate candidates stop it.
    * Results stay at the body's lexical endpoint: each reference applies its own
    * exit/capture marks after subscribing. Activation events retain substitutions
    * when a deferred body candidate arrives through an enclosing generic call.
    */
  private def listenByNameBody(td: TermDefinition, body: Term)(listener: Listener)(using ResolutionContext): Unit =
    assert(td.params.isEmpty)
    val key = (td.tsym, rctx.instances)
    rctx.state.byNameResults.get(key) match
      case S(host) => listenValueHost(host)(listener)
      case N =>
        val host = new Host[ShapeEvent]:
          def showDbg(using DebugPrinter): Str = s"result of ${td.tsym.nme}"
        rctx.state.byNameResults(key) = host
        listenValueHost(host)(listener)
        td.asyncAnnotation match
          case S(_) => listenDefinitionResult(td, rctx.instances)(publishActivated(host, _))
          case N => listenResult(body)(publishActivated(host, _))

  def pipeTerm(from: Term, to: ShapeHost)(using ResolutionContext): Unit =
    rctx.trace.log(dbg"pipeTerm: from = ${from.showDbg}, to = ${to.showDbg}; ${to.currentShapes}")
    listenTerm(from): sh =>
      publishActivated(to, sh)
  
  /** User handlers expose the parent effect interface: their implementations
    * return handled-block results, not effect-invocation results. Compiler-generated
    * abortive handlers have ordinary methods whose results leave the block.
    * Publish the receiver after building its definition, so forward selections made while
    * elaborating the handled body resolve through ordinary member lookup. */
  def resolveHandlerReceiver(handle: Handle)(using ResolutionContext): Unit =
    val definition = handle.derivedClsSym.defn.get
    listenExt(definition, parent =>
      val receiver = if handle.isAbortive then
        selfShapes.getOrElseUpdate(handle.derivedClsSym, BaseShape(definition, parent))
      else parent.getOrElse(lastWords("A user handler must have a parent effect interface"))
      MarkedShape.exit(receiver, ResolutionBoundary(handle.derivedClsSym), N) match
        case value: TermShape => publishActivated(handle.lhs, value)
        case NoShape => lastWords("A new handler instance must be reachable outside its class"))

  // Classes without an explicit parent expose Object's declarations. Share this
  // root interface between inferred instances, nominal annotations, and this-values;
  // Object itself must terminate the chain. This does not add a runtime constructor call.
  private lazy val objectShape = NominalInstanceView(prelude.builtins.Object.defn.get, Map.empty, N)(N, ShapeProvenance.empty)(this)
  private def implicitParent(defn: ClassLikeDef): Opt[TermShape] =
    if defn.sym is prelude.builtins.Object then N else S(objectShape)

  private[semantics] def seedParameter(symbol: VarSymbol, signature: Term)(using ResolutionContext): Unit =
    listenTypeInstances(signature): shape =>
      if symbol.currentShapes.add(shape) then symbol.notifyShapeListeners(shape)

  private[semantics] def publishClassParent(symbol: ClassLikeSymbol & InnerSymbol, definition: ClassLikeDef)
      (using ResolutionContext): Unit = definition.ext match
    // TODO Should the base shape also carry the parent application's generics?
    case S(parent) => listenTerm(parent)(shape => symbol.notifyShapeListeners(BaseShape(definition, S(shape))))
    case N => symbol.notifyShapeListeners(BaseShape(definition, N))

  private[semantics] def seedField(field: TermSymbol, signature: Term)(using ResolutionContext): Unit =
    listenTypeInstances(signature)(writeField(field, _, Nil))

  private[semantics] def resolveApplication(application: App)(using ResolutionContext): Unit = application.lhs match
    // Builtin operators have no shapes of their own; see builtinApplication.
    case Term.SimpleRef(op: BuiltinSymbol) => builtinApplication(op, application.rhs, application)
    case Term.Ref(op: BuiltinSymbol) => builtinApplication(op, application.rhs, application)
    case _ => listenTerm(application.lhs)(shape => appShape(shape, application.rhs, application))

  /** Register declaration edges even for unused classes. Parent lookup waits for forward
    * definitions and follows inherited members using the same shapes as ordinary selection.
    */
  def registerInheritance(defn: ClassLikeDef)(using ResolutionContext): Unit =
    // Distinct source aliases cannot define the same JavaScript property twice.
    // Otherwise lookup could infer the first body while runtime keeps the last.
    defn.body.methods.filterNot(_.tsym.isPrivate).flatMap(td =>
      MemberKey.symbol(td).map(_ -> td)
    ).groupMap(_._1)(_._2).foreach:
      case (key, definitions) if definitions.map(_.tsym).distinct.sizeCompare(1) > 0 =>
        defn.isErroneous = true
        definitions.foreach(_.isErroneous = true)
        rctx.report:
          ErrorReport(msg"Duplicate definition of member '${key.name}'." -> N
          :: definitions.map: td =>
            msg"Member '${td.tsym.nme}' is defined here." -> td.toLoc)
      case _ => ()
    defn.body.members.valuesIterator.distinct.foreach: member =>
      member.asTrm.filterNot(sym => sym.isInstanceOf[ClassCtorSymbol] || sym.isPrivate).foreach: own =>
        // Bind this host to the defining unit before an importer can observe its edges.
        own.overrideLinks.inferenceHost
        MemberKey.symbol(member).foreach: key =>
          listenInheritedMember(defn, key): lookup =>
            def collision(base: BlockMemberSymbol): Unit = if base.nme != member.nme then
              defn.isErroneous = true
              own.defn.foreach(_.isErroneous = true)
              rctx.report(ErrorReport(
                msg"Member '${member.nme}' uses the same @jsSymbol key as inherited member '${base.nme}'; overrides must keep the inherited name." -> own.toLoc ::
                msg"The inherited member is declared here." -> base.toLoc :: Nil))
            lookup.visibleFrom(_ => false, reportInaccessible = false).foreachClassMember(rctx.instances)((base, _, _, _) => collision(base))
        listenInheritedMember(defn, member.nme): lookup =>
          def link(base: BlockMemberSymbol, marks: Ls[Marks], instances: TypeSubstitution): Unit = base.onComplete: () =>
            base.asTrm.filterNot(_.isPrivate).foreach: target =>
              if target isnt own then
                if MemberKey.symbol(member) != MemberKey.symbol(base) then
                  // Source aliases must not silently redirect an override to a
                  // different runtime property. In particular, omitting jsSymbol
                  // on an override would leave the inherited protocol installed.
                  own.defn.foreach(_.isErroneous = true)
                  rctx.report(ErrorReport(
                    msg"Overriding member '${member.nme}' must use the same @jsSymbol annotation as its parent." -> own.toLoc ::
                    msg"The inherited member is declared here." -> target.toLoc :: Nil))
                if own.overrideLinks.currentShapes.add(target) then
                  own.overrideLinks.notifyShapeListeners(target)
                  for
                    inherited <- target.defn if newResolution && Inheritance.isOpen(inherited)
                    overriding <- own.defn if !Inheritance.changesMemberKind(overriding, inherited)
                    parameters <- codegen.OverrideLayout.correspondingParameters(overriding.publicParams, inherited.publicParams).toOption
                  do
                    inheritMemberSignature(inherited, overriding, parameters, marks, instances)
                    if writtenSignature(inherited).isEmpty then
                      if !rctx.state.isOwnedSym(target) then
                        exposeMemberResult(overriding, InterfaceExposure.declarationExits(overriding, N),
                          overrideExposure(overriding, inheritedExposure(inherited)))
                      else
                        val results = memberResults(inherited)
                        memberResults(overriding).subscribeToShapes(result => results.inferenceHost.publish(result))
          // Private members are not overridden, so they do not hide the inherited members they shadow.
          lookup.visibleFrom(_ => false, reportInaccessible = false).foreachClassMember(rctx.instances)((base, path, instances, _) =>
            link(base, path, instances))

  private def listenInheritedMember(defn: ClassLikeDef, name: MemberKey)
      (listener: ShapeListener[MemberLookup])(using ResolutionContext): Unit =
    // Legacy preludes may have no Object declaration or even an enclosing prelude context.
    // Their root classes have no implicit nominal parent in the legacy resolver.
    if !newResolution && defn.ext.isEmpty then listener(MemberLookup.Missing)
    else listenExt(defn, parent => listener(parent.fold[MemberLookup](MemberLookup.Missing)(_.getMember(name))))

  def listenExt(defn: ClassLikeDef, listener: ShapeListener[Opt[TermShape]])(using ResolutionContext): Unit =
    defn.ext match
    case S(trm) =>
      // Definition and receiver shapes cache the parent's source template.
      // Observing it under a caller's substitution would bake that activation
      // into the shared shape; the resulting value view carries the substitution.
      val callerInstances = rctx.instances
      // Imported callbacks must keep the consuming graph while restoring the caller.
      listenTerm(trm)(sh => listener(S(sh))(using rctx.withInstances(callerInstances)))(
        using rctx.withInstances(TypeSubstitution.empty))
    case N =>
      listener(implicitParent(defn))
  
  /** Constructed receivers and nominal annotations share the same symbolic
    * parameter endpoints. Explicit arguments still receive input obligations;
    * observing only their output candidates would discard callback constraints.
    */
  private def instanceBindings(td: TermDefinition)(using ResolutionContext): Map[VarSymbol, TypeArgument] =
    td.tsym.owner.toList.flatMap(_.asDefnSym.defn.toList).flatMap(_.tparams).map: param =>
      val symbol = rctx.instances.getOrElse(param.sym, param.sym)
      param.sym -> TypeArgument.invariant(parameterType(rctx.typeParameter(symbol)))
    .toMap

  private def fromSymbol(shape: SymShape, listener: Listener, source: Term,
      selected: ShapeListener[DefinitionSymbol[?]], receiver: Bool)(using ResolutionContext): Unit =
    fromSymbolAt(shape, listener, source, selected, receiver, N)

  private def fromSymbolAt(shape: SymShape, listener: Listener, source: Term,
      selected: ShapeListener[DefinitionSymbol[?]], receiver: Bool,
      specialization: Opt[(FlowSymbol, Ls[TypeArgument])])(using ResolutionContext): Unit = shape match
    case contextual: ContextualSymShape =>
      fromSymbolAt(contextual.source, value => listener(instantiateShape(value, contextual.instances)),
        source, selected, receiver, specialization)(using rctx.withInstances(contextual.instances))
    case declared: DeclaredSymShape =>
      listenDeclaredMember(shape.sym, declared.bindings, shape.resSym, source, declared.annotation, selected, receiver, shape.markss, specialization): value =>
        transportShape(value, shape.markss) match
          case value: TermShape => listener(value)
          case NoShape => ()
    case _ => fromBMSAt(shape.sym, shape.resSym, shape.markss, listener, source, selected, receiver, specialization)

  def fromBMS(bms: BlockMemberSymbol, resSym: FlowSymbol, markss: Ls[Marks], listener: Listener,
      trm: Term, selected: ShapeListener[DefinitionSymbol[?]], receiver: Bool)(using ResolutionContext): Unit =
    fromBMSAt(bms, resSym, markss, listener, trm, selected, receiver, N)

  // External declarations with no written parameter lists derive their calling
  // convention from the signature. An ordinary parameterless function executes
  // at its reference, before any returned callable receives term arguments.
  private def isByName(td: TermDefinition): Bool =
    (td.k is syntax.Fun) && td.physicalParams.isEmpty && Annot.declareModifierOf(td.annotations).isEmpty

  /** A separate signature quantifies the definition. A quantified result
    * annotation instead belongs to the returned value and remains unconsumed.
    */
  private def definitionBinders(td: TermDefinition): Ls[VarSymbol] =
    td.signatureHeader.typeParamSymbols ::: definitionQuantifiers(td).map(_.sym)

  private def definitionQuantifiers(td: TermDefinition): Ls[QuantVar] =
    def signatureQuantifiers(sign: Term): Ls[QuantVar] = sign match
      case Forall(parameters, _, body) => parameters ::: signatureQuantifiers(body)
      case _ => Nil
    td.fullSignature.toList.flatMap(signatureQuantifiers)

  /** Instantiate a by-name definition at `site`: the reference, selection,
    * constructor pattern, or structural projection invoking it, unless an
    * explicit specialization supplies its own site. A symbol shape reaches its
    * listeners with the site of the selection that produced it, possibly far
    * from the term being observed (for `let m = MutMap.empty`, a later use of
    * `m`), so the instances' scope is the site's, which every such site records
    * (see NewResolverState.siteBinders).
    */
  private def instantiateByName(td: TermDefinition, site: FlowSymbol, marks: Ls[Marks],
      specialization: Opt[(FlowSymbol, Ls[TypeArgument])], bindings: Map[VarSymbol, TypeArgument])
      (using ResolutionContext): TypeSubstitution =
    val instantiationSite = specialization.fold(site)(_._1)
    val binders = definitionBinders(td)
    val siteBinders = rctx.siteBindersOf(instantiationSite)
    // An unknown scope retains every binding when the instances are read.
    softAssert(siteBinders.nonEmpty || binders.isEmpty,
      s"The site instantiating '${td.tsym.nme}' must record its enclosing type binders")
    val instances = instantiateParameters(td.tsym, binders, instantiationSite,
      siteBinders, marks, rctx.instances, specialization.map(_._2))
    val parameters = definitionQuantifiers(td).map: parameter =>
      DeclaredTypeParameter(rctx.typeParameter(parameter.sym),
        parameter.lb.map(bound => declaredType(typeResolution(bound), bindings)),
        parameter.ub.map(bound => declaredType(typeResolution(bound), bindings)))
    constrainQuantifiedBounds(parameters, instances)
    instances

  private def fromBMSAt(bms: BlockMemberSymbol, resSym: FlowSymbol, markss: Ls[Marks], listener: Listener,
      trm: Term, selected: ShapeListener[DefinitionSymbol[?]], receiver: Bool,
      specialization: Opt[(FlowSymbol, Ls[TypeArgument])])(using ResolutionContext): Unit =
    rctx.trace.log(dbg"listenBMS: bms = ${bms.describe}")
    bms.onComplete: () =>
      rctx.trace.log(dbg"listenedBMS: bms = ${bms.describe}")
      valueTarget(bms, receiver) match
      case S(sym: (ModuleOrObjectSymbol | TermSymbol | ClassSymbol | PatternSymbol)) =>
        // Selection is independent of the selected value's shape. In particular,
        // an assignment needs its target even if the value has no inferred shape.
        // Pattern resolution supplies its own interpretation of the selected head.
        selected(sym)
        val wrappedListener: Listener = sh =>
          rctx.trace.log(dbg"fromBMS: bms = ${bms.showDbg}, sh = ${sh.shwDbg}, flow = ${resSym.showDbg}, markss = ${markss.map(_.showDbg)}")
          val sh0 = sh
          // Modules introduce no value boundary.
          val exited = sym match
            // An object is an instance of its class, stored under its name. Its members
            // leave the class body like those of the instances that `new` creates.
            case obj: ModuleOrObjectSymbol if !sharesEnclosingScope(obj) =>
              MarkedShape.exit(sh, ResolutionBoundary(obj), S(singletonSite(obj)))
            // The object of a pattern leaves the scope of the definition likewise: its method
            // `apply` is written in this scope (see `Elaborator.patternApplyMethod`).
            case pattern: PatternSymbol => MarkedShape.exit(sh, ResolutionBoundary(pattern), S(singletonSite(pattern)))
            case _: ModuleOrObjectSymbol => sh
            case sym: TermSymbol if sym.isLetOrParamBinding => sh
            // A stored object keeps its identity across reads. A stored function uses its
            // selection site to match incoming arguments with the values its body returns.
            case _ if isStoredValue(sym) && coreValue(sh).isSaturated =>
              MarkedShape.exit(sh, ResolutionBoundary(sym), N)
            case _ => MarkedShape.exit(sh, ResolutionBoundary(sym), S(resSym))
          (exited match
            case value: TermShape => transportShape(value, markss)
            case NoShape => NoShape) match
            case NoShape =>
              rctx.trace.log(dbg"FILTER OUT ${sh.shwDbg} for ${sym.showDbg} % ${resSym.showDbg}")
            case sh: TermShape =>
              if sh0.isInstanceOf[MarkedShape[?]]
              then rctx.trace.log(dbg"MATCH ${sh.shwDbg} for ${sym.showDbg} % ${resSym.showDbg}")
              else rctx.trace.log(dbg"PUSH ${sh.shwDbg}")
              listener(sh)
        sym.defn match
        case S(td: TermDefinition) if td.physicalParams.isEmpty || (td.k is syntax.RecordField) =>
          rctx.trace.log(dbg"listenTerm: td.body = ${td.body.fold("N")(_.showDbg)}")
          val callerInstances = rctx.instances
          val instances = if isByName(td) then instantiateByName(td, resSym,
            ExitMark(ResolutionBoundary(td.tsym), S(resSym), NoMarks) :: markss, specialization, Map.empty)
            else callerInstances.without(td.signatureHeader.typeParamSymbols)
          def receive(shape: TermShape)(using ResolutionContext): Unit =
            wrappedListener(instantiateShape(shape, instances))(using rctx.withInstances(callerInstances))
          if td.asyncAnnotation.nonEmpty then listenDefinitionResult(td, instances)(receive)
          else memberSignature(td) match
            case S(sign) =>
              val result = declaredType(typeResolution(sign), Map.empty).instantiate(instances)
              val tpe = if isByName(td) then result else quantifiedType(result, td.signatureHeader.typeParamSymbols)
              listenTypeInstances(tpe): shape =>
                td.tsym.decl match
                  case S(_: Param) => receive(MarkedShape.enter(shape, ResolutionBoundary(td.tsym), N))
                  case _ => receive(shape)
            case N => td.body.foreach: body =>
              listenByNameBody(td, body)(shape =>
                // Legacy synthesized fields use a plain reference to their
                // constructor parameter. Supply the field capture explicitly;
                // new-resolution fields already carry it in their body syntax.
                val captured = (td.tsym.decl, body) match
                  case (S(_: Param), Ref(_: VarSymbol)) =>
                    MarkedShape.enter(shape, ResolutionBoundary(td.tsym), N)
                  case _ => shape
                receive(captured)
              )(using rctx.withInstances(instances))
              // A mutable field holds its initializer and then the values assigned to it (see `writeField`), which
              // keep the activations of their assignments, like the values assigned to a variable. Without them,
              // a read could resolve a member statically in the initializer's class only, while another class's
              // instance was assigned. The fields of external declarations, which have no body, are left unobserved.
              if td.k is syntax.MutVal then listenAssignedValues(td.tsym, resSym, markss)(listener)
        case S(d: TermDefinition) if !d.tsym.isInstanceOf[ClassCtorSymbol] &&
            (d.sign.nonEmpty || (d.body.isEmpty && d.tsym.owner.exists(_.asDefnSym.defn.exists(_.tparams.nonEmpty)))) =>
          listenDeclaredMember(bms, instanceBindings(d), resSym, trm, N, selected, receiver, markss, specialization): value =>
            transportShape(value, markss) match
              case value: TermShape => listener(value)
              case NoShape => ()
        case S(d: TermDefinition) =>
          d.tsym match
          case ccs: ClassCtorSymbol =>
            val cls = ccs.associatedCls.defn.get
            listenExt(cls, extsh => wrappedListener(constructorShape(cls, extsh)))
          case _ =>
            wrappedListener(defnShapes.getOrElseUpdate(sym, DefnShape(d, N)))
        case S(d: ClassLikeDef) =>
          listenExt(d, extsh =>
            // defnShapes.get(sym).foreach: existing =>
            //   ??? // TODO error?
            wrappedListener(defnShapes.getOrElseUpdate(sym, DefnShape(d, extsh)))
          )
        case N if sym.asTrm.exists(_.isLetOrParamBinding) =>
          listenMemberVariable(sym.asTrm.get)(wrappedListener)
        case N =>
          softAssert(false, s"Symbol definition of ${sym} is not set upon completion of ${bms}")
      case _ =>
        def reportError(using ResolutionContext) = resolError(trm,
          msg"Expected a term; got ${bms.describe} '${bms.nme}'" -> N :: Nil)
        trm.withoutCaptures match
          case ref: NewResolvable =>
            if !ref.isErroneous then
              rctx.markError(ref)
              reportError
          case _ => reportError
  
  /** Request the term interpretation of a reference without requiring a consumer
    * of its value shape. Direct definition references already identify the target;
    * overload sets need listeners, including when their definitions arrive later.
    */
  def requireTerm(trm: Term)(using ResolutionContext): Unit = trm.withoutCaptures match
    case direct @ MemberRef(sym: TermSymbol) =>
      // Selecting a known field does not require resolving the field's value.
      softAssert(direct.resolvedTargets.forall(_ is sym))
      direct.resolvedTargets = sym :: Nil
    case _: NewResolvable => listenTerm(trm)(_ => ())
    case _ => ()

  /** Annotation identity is needed before elaborating the annotated body. Read
    * the main symbol now, without waiting for a value or inspecting unfinished
    * definitions. Keep validating selections/imports: a later distinct candidate
    * must be an error, since it cannot change an already interpreted annotation.
    */
  private def staticAnnotationSymbol(trm: Term): Opt[Symbol] = trm.withoutCaptures match
    case ref: NewRefImpl => S(ref.sym)
    case Ref(sym) => S(sym)
    case sel: NewSel => staticAnnotationSymbol(sel.prefix).flatMap(_.asMod).flatMap(_.tree.definedSymbols.get(sel.id.name))
    case sel: Sel => staticAnnotationSymbol(sel.prefix).flatMap(_.asMod).flatMap(_.tree.definedSymbols.get(sel.nme.name))
    case _ => N

  /** Only member identity is needed to interpret an annotation. In particular a
    * declared module has no runtime initializer to infer, and its syntax already
    * identifies its members before their definitions are elaborated. Ordinary
    * resolution still checks access and records targets for those selections.
    */
  def annotationSymbol(trm: Term)(using ResolutionContext): Opt[Symbol] = trm match
    case Capture(base, _) => annotationSymbol(base)
    case TyApp(base, _) => annotationSymbol(base)
    case App(base, _) => annotationSymbol(base)
    case ref: NewRefImpl => S(ref.sym)
    case _ if staticAnnotationSymbol(trm).nonEmpty =>
      requireTerm(trm)
      staticAnnotationSymbol(trm)
    case _: NewSel | _: UnresolvedRef =>
      val symbols = mutable.LinkedHashSet.empty[BlockMemberSymbol]
      var collecting = true
      var failed = false
      def fail()(using ResolutionContext): Unit = if !failed then
        failed = true
        resolError(trm, msg"An annotation's main symbol must be uniquely known when the annotation is elaborated." -> N :: Nil)
      // This listener validates an elaboration decision; it transports no values.
      // Keep checking late candidates in the defining block, but never mutate its
      // local bookkeeping when a completed block's listeners run in a consumer.
      listen(trm, discardMarks = false): shape =>
        if rctx.canResolve(trm) then shape match
          case sh: SymShape =>
            if symbols.add(sh.sym) && !collecting then fail()
          case _ => fail()
      collecting = false
      symbols.toList match
        case symbol :: Nil if !failed => S(symbol)
        case _ => fail(); N
    // Imported legacy annotations may still use Ref for builtin markers.
    case Ref(sym: BuiltinSymbol) => S(sym)
    case _ =>
      resolError(trm, msg"An annotation must have a known main symbol." -> N :: Nil)
      N

  /** Resolve the identity of a computed key, without checking its value's type.
    * `fresh` is a user contract: distinct marked vals denote distinct keys.
    * Modules and immutable vals make the path stable; calls and mutable bindings
    * cannot be used to identify a property at compile time. A forward val's marker
    * is checked when its definition completes, not by forcing its initializer.
    */
  def symbolKey(term: Term, required: Bool)(using ResolutionContext): Opt[SymbolKey] =
    def member(t: Term): Opt[Symbol] = staticAnnotationSymbol(t).orElse:
      if required then annotationSymbol(t)
      else
        val members = mutable.LinkedHashSet.empty[BlockMemberSymbol]
        listen(t, discardMarks = false):
          case sh: SymShape => members += sh.sym
          case _ => ()
        members.toList match
          case sym :: Nil => S(sym)
          case _ => N
    def stable(sym: Symbol): Bool = sym.asMod.nonEmpty || (sym match
      case bms: BlockMemberSymbol => bms.trmTree.exists(_.k is ImmutVal) || bms.asTrm.exists(_.k is ImmutVal)
      case tsym: TermSymbol => tsym.k is ImmutVal
      case _ => false)
    def canonicalPath(path: Ls[Symbol], seen: Set[Symbol]): Ls[Symbol] =
      path.foldLeft(Ls.empty[Symbol]): (prefix, sym) =>
        sym.asMod match
          case S(module) => prefix :+ module
          case N =>
            val base = sym.asTrm.flatMap(_.defn).map(_.sym).getOrElse(sym)
            val alias = if seen(base) then N else base.asTrm.flatMap(_.defn).flatMap(_.body).flatMap(stablePath)
            alias match
              // An immutable alias replaces the whole receiver path, not just
              // its last name: M.alias may refer to a val outside M. Only follow
              // stable references; calls and other initializers remain opaque.
              case S(target) => canonicalPath(target, seen + base)
              case N => prefix :+ base
    def stablePath(t: Term): Opt[Ls[Symbol]] = t.withoutCaptures match
      case ref: NewRefImpl => member(t).filter(stable).map(_ :: Nil)
      case Ref(sym) if stable(sym) => S(sym :: Nil)
      case sel: NewSel =>
        for
          prefix <- stablePath(sel.prefix)
          sym <- member(sel).filter(stable)
        yield prefix :+ sym
      case sel: Sel =>
        for
          prefix <- stablePath(sel.prefix)
          sym <- member(sel).filter(stable)
        yield prefix :+ sym
      case _ => N
    def fresh(sym: Symbol): Bool = sym.asTrm.flatMap(_.defn).exists(_.annotations.exists(_.isInstanceOf[Annot.Fresh]))
    stablePath(term) match
      case S(path) if path.last.asMod.isEmpty && (required || fresh(path.last)) =>
        if required then
          def check(): Unit = if !fresh(path.last) then
            resolError(term, msg"@jsSymbol requires a val marked @annotations.fresh." -> term.toLoc ::
              msg"The referenced member is declared here." -> path.last.toLoc :: Nil)
          path.last match
            case member: BlockMemberSymbol => member.onComplete(() => check())
            case _ => check()
        requireTerm(term)
        S(SymbolKey(canonicalPath(path.init, Set.empty) :+ path.last.asTrm.flatMap(_.defn).map(_.sym).getOrElse(path.last))(term))
      case _ =>
        if required then resolError(term,
          msg"@jsSymbol requires a stable path of modules and immutable vals ending in a val marked @annotations.fresh." -> term.toLoc :: Nil)
        N

  /** Values prefer the function/constructor overload; selection receivers prefer
    * the module overload. Keep that choice through captures so nested functions
    * and imported names use the same interpretation as direct references.
    */
  private[semantics] def valueTarget(member: BlockMemberSymbol, receiver: Bool): Opt[DefinitionSymbol[?]] =
    if receiver then member.asModOrObj.orElse(member.asTrm).orElse(member.asCls).orElse(member.asPat)
    else member.asTrm.orElse(member.asModOrObj).orElse(member.asCls).orElse(member.asPat)

  /** Syntactic control transfers within one evaluation scope. Calls may return,
    * but an explicit return/break/throw cannot also supply a normal value. Keep
    * exit operands at their lexical endpoint; the function or label observing
    * them applies the same shape transport as for its normal body result.
    */
  private case class ResultFlow(normal: Bool, exits: Map[Opt[LabelSymbol], Vector[Term]]):
    // None identifies the current function's return; Some(label) identifies a break.
    def or(that: ResultFlow): ResultFlow = ResultFlow(normal || that.normal,
      exits ++ that.exits.map((target, values) => target -> (exits.getOrElse(target, Vector.empty) ++ values)))
    def andThen(that: => ResultFlow): ResultFlow =
      if normal then copy(normal = false).or(that) else this
    def leave(target: Opt[LabelSymbol], value: Term): ResultFlow =
      andThen(ResultFlow(false, Map(target -> Vector.single(value))))

  private def resultFlow(term: Term): ResultFlow =
    val normal = ResultFlow(true, Map.empty)
    def sequence(terms: Iterable[Term]): ResultFlow =
      terms.foldLeft(normal)((flow, term) => flow.andThen(resultFlow(term)))
    def statement(stat: Statement): ResultFlow = stat match
      // A definition's body belongs to its own invocation, not to the enclosing
      // function. In particular, a nested getter's return must not escape here.
      case _: Definition => normal
      case term: Term => resultFlow(term)
      case _ => sequence(stat.subTerms)
    def irrefutable(pattern: Pattern): Bool = pattern match
      case Pattern.Wildcard() => true
      case Pattern.Alias(inner, _) => irrefutable(inner)
      case Pattern.Annotated(inner, _) => irrefutable(inner)
      case Pattern.Composition(true, left, right) => irrefutable(left) || irrefutable(right)
      case Pattern.Composition(false, left, right) => irrefutable(left) && irrefutable(right)
      case _ => false
    def split(branches: SimpleSplit, onEnd: ResultFlow, repeats: Bool): ResultFlow = branches match
      case SimpleSplit.Else(value) =>
        val flow = resultFlow(value)
        if repeats then flow.copy(normal = false) else flow
      case SimpleSplit.End => onEnd
      case SimpleSplit.Cons(SimpleSplit.Head.Let(_, value), tail) => resultFlow(value).andThen(split(tail, onEnd, repeats))
      case SimpleSplit.Cons(SimpleSplit.Head.Match(scrutinee, pattern, consequent), tail) =>
        // A failed pattern can skip its guards. Retain that path as well as
        // any control transfer from a guard which is evaluated.
        val guards = pattern.subTerms.foldLeft(normal)((flow, term) => flow.or(resultFlow(term)))
        val alternative = split(tail, onEnd, repeats)
        val matched = split(consequent, alternative, repeats)
        resultFlow(scrutinee).andThen(guards.andThen(
          if irrefutable(pattern) then matched else matched.or(alternative)))
    def quoted(term: Term, depth: Int): ResultFlow = term match
      // Only splices crossing back to the current stage execute now. Nested
      // quotations delay their own splices, including any returns they contain.
      case Unquoted(body) if depth == 1 => resultFlow(body)
      case Unquoted(body) => quoted(body, depth - 1)
      case Quoted(body) => quoted(body, depth + 1)
      case _ => term.subTerms.foldLeft(normal)((flow, term) => flow.andThen(quoted(term, depth)))
    term match
      case Ret(value) => resultFlow(value).leave(N, value)
      case Break(label, _, value) => value.fold(normal)(resultFlow).leave(S(label), value.getOrElse(unit))
      case Throw(value) => resultFlow(value).copy(normal = false)
      case _: Continue => ResultFlow(false, Map.empty)
      case Blk(stats, value) => stats.foldLeft(normal)((flow, stat) => flow.andThen(statement(stat))).andThen(resultFlow(value))
      case Label(label, _, body, _) =>
        val flow = resultFlow(body)
        ResultFlow(flow.normal || flow.exits.contains(S(label)), flow.exits - S(label))
      case Try(body, cleanup) =>
        val first = resultFlow(body)
        val last = resultFlow(cleanup)
        // An abrupt cleanup replaces the pending return/break as well as the
        // normal body value. A normally completing cleanup contributes no value.
        if last.normal then first.or(last.copy(normal = false)) else last
      case IfLike(_, form, branches) =>
        // Falling off an imperative split returns unit; falling off a returning
        // split throws a match error. A loop's completed branch starts another
        // iteration; only falling off the split can produce a normal unit result.
        split(branches, if form.isImperative then normal else ResultFlow(false, Map.empty), form == IfLikeForm.While)
      case Quoted(body) => quoted(body, 1)
      case _: Lam | _: Unquoted | _: FunTy | _: Forall | _: Constrained | _: WildcardTy
          | _: CompType | _: Neg | _: DynTy => normal
      case Annotated(Annot.Async(), _) => normal
      case Annotated(_, target) => resultFlow(target)
      case Handle(_, rhs, args, _, _, _) => sequence(rhs :: args)
      case New(cls, args, _) => sequence(cls :: args)
      case Rcd(_, stats) => stats.foldLeft(normal)((flow, stat) => flow.andThen(statement(stat)))
      case Asc(value, _) => resultFlow(value)
      case TyApp(value, _) => resultFlow(value)
      case _ => sequence(term.subTerms)

  private[semantics] def completesNormally(term: Term): Bool = resultFlow(term).normal

  /** Function results include explicit returns, whereas listenTerm observes only
    * normal completion. Share this rule between calls, result checking, getters,
    * and interface exposure so a returned closure is checked even when no caller
    * observes it locally.
    */
  private[semantics] def listenResult(body: Term)(listener: Listener)(using ResolutionContext): Unit =
    val flow = resultFlow(body)
    if flow.normal then listenTerm(body)(listener)
    flow.exits.getOrElse(N, Vector.empty).foreach(value => listenTerm(value)(listener))

  def listenTerm(trm: Term)(listener: Listener)(using ResolutionContext): Unit =
    listenTermDirect(trm)(direct(listener))

  private def listenTermDirect(trm: Term)(listener: Direct[TermShape])(using ResolutionContext): Unit =
    rctx.trace.log(dbg"listenTerm: trm = ${trm.showDbg}")
    listenValue(trm, false)(listener)

  /** Member lookups only receive actual values. A namespace probe (see NamespaceProbe) has no
    * members: wildcard imports ignore it, and selections pass it on (see newSel). */
  def listenReceiver(trm: Term)(listener: ValueListener)(using ResolutionContext): Unit =
    listenReceiverOrProbe(trm)(listener, _ => ())

  private def listenReceiverOrProbe(trm: Term)(listener: ValueListener, probe: ProbeListener)(using ResolutionContext): Unit =
    listenValue(trm, true)(direct(listenInstanceViewsOrProbe(_)(listener, probe)))

  private def listenValue(trm: Term, receiver: Bool)(listener: Direct[TermShape])(using ResolutionContext): Unit = trm match
    case Capture(base, thru) =>
      listenValue(base, receiver): (shape, current) =>
        listener(MarkedShape.enter(shape, ResolutionBoundary(thru), N)(using current.trace), current)
    case _ => listenEvents(trm, discardMarks = false)(direct:
      case sh: TermShape => listener(sh, rctx)
      case ss: SymShape =>
        fromSymbol(ss, value => listener(value, rctx), trm, recordValueTarget(trm, _), receiver)
    )

  private def recordValueTarget(term: Term, symbol: DefinitionSymbol[?])(using ResolutionContext): Unit =
    term.withoutCaptures match
      case ref: NewResolvable =>
        rctx.recordResolution(ref, ref.resolvedTargets.contains(symbol))(ref.resolvedTargets ::= symbol)
      case _ => ()
  
  /** Combine a lazy literal's known positions with the collection returned by the runtime concatenation.
    * While bootstrapping the runtime, only the positions are available. */
  def resolveLazyTuple(tuple: Tup | CtxTup, layout: Tup, constructor: Opt[Term])(using ResolutionContext): Unit =
    def attach(receiver: TermShape)(using ResolutionContext): Unit =
      listenTerm(layout):
        case Marked(fields: TupleShape, marks) =>
          publishActivated(tuple, TupleShape.lazyLiteral(tuple, fields, marks, receiver)(this))
        case _ => softAssert(false, "An eager tuple layout must produce tuple shapes")
    constructor match
      case S(call) => listenTermViews(call)(attach)
      case N => attach(UnknownValueShape.at(tuple))

  /** A fixed-length spread summary has a live type for each position.
    * Complete the layout before observing any field so a recursive delivery
    * can only add to those types, never manufacture a new layout.
    */
  private def joinedSpread(source: Term, size: Int, scope: Binders)(using ResolutionContext)
      : (TupleShape, Ls[TypeResolution]) =
    val slots = List.fill(size)(TypeResolution.spreadSlot(source, scope))
    val fields = slots.map(tpe => TupleShape.TypedField(TypeArgument.invariant(tpe), Nil))
    (TupleShape(source, fields)(this), slots.map(_.resolution))

  /** Transport a field through its spread before contributing its possible
    * values to a position or to the variable-length segment's element type.
    */
  private def joinSpreadField(target: TypeResolution, field: TupleShape.Fixed, marks: Marks)
      (using ResolutionContext): Unit =
    if rctx.state.joinedSpreadFields.add((target, field, marks, rctx.instances)) then
      listenTupleField(field.withMarks(marks :: Nil)): value =>
        target.publish(TypeShape.Inferred(value))

  /** Subscribe to spread operands once for each tuple or record AST node. Record
    * the node before calling start: a recursive spread can call listen on the same
    * node before start returns. Testing shapes.isEmpty would not prevent duplicate
    * subscriptions while the node is waiting for a forward definition. Deliver
    * cached shapes to each listener, which is already registered for future shapes.
    */
  private def listenAggregate(aggregate: Tup | CtxTup | Rcd, listener: Direct[ShapeEvent])
      (start: (Listener) => Unit)(using ResolutionContext): Unit =
    val first = aggregateProducers.get(aggregate).isEmpty
    if first then aggregateProducers(aggregate) = 1
    // An imported definition can already have shapes computed by its own elaborator.
    // Send those shapes to this listener even if first is true; recomputing the same
    // shapes below will not notify it, because shapes.add rejects duplicates.
    aggregate.replayShapes(listener)
    if first then
      start: shape =>
        aggregate.inferenceHost.publish(shape)

  /** Two activations can contribute to the same result if they agree on every shared binder. */
  private def compatibleActivations(requested: TypeSubstitution, instances: TypeSubstitution): Bool =
    requested.isEmpty || requested.forall((parameter, instance) => instances.get(parameter).forall(_ eq instance))

  private def activationListener(receive: Direct[Shape])(using ResolutionContext): Direct[ShapeEvent] =
    // A request and event are compatible when their activation maps agree on
    // shared keys; an empty source request accepts all activations. Unwrap the
    // event and supply that activation to the receiving operation, without
    // replacing the enclosed value's independent caller-side substitution.
    val requestedInstances = rctx.instances
    (event, current) => event match
      case ActivatedShapeEvent(value, instances) =>
        if compatibleActivations(requestedInstances, instances) then
          receive(value, current.withInstances(requestedInstances.withOverrides(instances)))
      case value: TermShape => receive(instantiateShape(value, current.instances)(using current), current)
      case symbol: SymShape => receive(symbol, current)

  private def listenValueHost(host: ShapeHost)(receive: Listener)(using ResolutionContext): Unit =
    val deliver = activationListener(direct:
      case value: TermShape => receive(value)
      case _: SymShape => softAssert(false, "Value hosts contain only term shapes")
    )
    host.subscribeDirect(deliver)

  private[semantics] def listenMemberVariable(sym: TermSymbol)(receive: Listener)(using ResolutionContext): Unit =
    listenValueHost(rctx.memberVariable(sym))(receive)

  private def listen(trm: Term, discardMarks: Bool)(receive: ShapeListener[Shape])(using ResolutionContext): Unit =
    listenEvents(trm, discardMarks)(direct(receive))

  private def listenEvents(trm: Term, discardMarks: Bool)(receive: Direct[Shape])(using ResolutionContext): Unit =
    rctx.trace.log(dbg"listen: trm = ${trm.showDbg}")
    // A literal has one immutable shape. Overlapping tuple slices can read it
    // many times, but only its first read needs to observe the builtin class.
    trm match
      case literal: Lit => introShapes.get(literal) match
        case S(shape) => return receive(instantiateShape(shape, rctx.instances), rctx)
        case N => ()
      case _ => ()
    // Forward the same callback to every host supplying this expression.
    // Adapt it back to a contextual function only for other resolver operations.
    val deliver = activationListener(receive)
    def listener(shape: ShapeEvent)(using ResolutionContext): Unit = deliver(shape, rctx)
    trm.addDirect(deliver)
    trm match
    case _: SynthSel =>
      lastWords("Synthetic selections must not enter new resolution")
    case Asc(_, sign) => listenTypeInstances(sign)(listener)
    case sel @ DynSel(prefix, _, true, true) => listenArrayIndex(sel, prefix)(listener)
    // Dynamic accesses and instantiations pass on the probes of their operands, as the
    // static ones do (see NamespaceProbe).
    case DynSel(prefix, _, _, _) =>
      listener(DynShape())
      listenTermViewsOrProbe(prefix)(_ => (), listener)
    case DynNew(cls, _) =>
      listener(DynShape())
      listenTermViewsOrProbe(cls)(_ => (), listener)
    case application @ TyApp(underlying, args) =>
      def checkArity(callee: TermShape, count: Int)(using ResolutionContext): Unit =
        if count != args.length && !application.isErroneous then
          resolError(trm, callee.diagnostic(msg"${callee.describe.capitalize} expected ${count} type ${
            "argument".pluralized(count)}, but got ${args.length}"))
      // Like an application (see applyShape), a type application passes on probes.
      def instantiate(value: TermShape)(receive: Listener)(using ResolutionContext): Unit = listenInstanceViewsOrProbe(value)(viewed =>
        val ShapeParts(actual, captured, supplied) = shapeParts(viewed)
        if supplied.nonEmpty then
          checkArity(actual, 0)
          receive(value)
        else actual.applicationHead match
          case (callable: CallableTypeShape, marks) =>
            checkArity(callable, callable.tparams.length)
            val supplied = args.map(suppliedArgument)
            instantiateCallable(callable.copy(supplied = S(supplied)),
              rctx.typeApplicationSite(application), lexicalBinders(application), marks).exit(marks) match
              case value: TermShape => receive(value)
              case NoShape => ()
          case (callee: DefnShape, marks) =>
            val (_, parameters) = definitionParameters(callee)
            // The first consumed parameter list has already bound this scheme.
            // Looking through an application's head must not turn its result
            // (especially a constructed object) back into a generic function.
            val unapplied = actual match
              case Marked(_: DefnShape, _) => true
              case Marked(construction: NewShape, _) => construction.argss.isEmpty && !construction.isSaturated
              case _ => false
            checkArity(callee, if unapplied then parameters.length else 0)
            if !unapplied then receive(value)
            else
              val supplied = args.map(suppliedArgument)
              val instances = instantiateDefinition(callee, rctx.typeApplicationSite(application),
                lexicalBinders(application), marks, rctx.instances.withOverrides(captured), S(supplied))
              SpecializedShape(callee, supplied, instances).exit(marks) match
                case specialized: TermShape => receive(specialized)
                case NoShape => ()
          case _ => receive(value)
      , receive)
      // A value specialization binds its arguments in the type application's
      // scope, after the reference has crossed all intervening captures. By-name
      // definitions execute at the reference itself: supply their arguments there,
      // rebasing from the application scope with the ordinary mark operations.
      // Their result may have an independent scheme and must not be specialized
      // again with the arguments belonging to the by-name definition.
      def observe(base: Term, captures: Ls[Marks])
          (receive: (TermShape, Bool) => ResolutionContext ?=> Unit)(using ResolutionContext): Unit = base match
        case Capture(inner, thru) =>
          val crossing = EntryMark(ResolutionBoundary(thru), N, NoMarks)
          observe(inner, crossing :: captures): (shape, invoked) =>
            receive(if discardMarks then shape else MarkedShape.enter(shape, ResolutionBoundary(thru), N), invoked)
        case _ => listen(base, discardMarks):
          case sym: SymShape => sym.sym.onComplete: () =>
            valueTarget(sym.sym, false).flatMap(_.defn) match
              case S(td: TermDefinition) if isByName(td) =>
                val definition = defnShapes.getOrElseUpdate(td.tsym, DefnShape(td, N))
                checkArity(definition, definitionBinders(td).length)
                val arguments = args.map: arg =>
                  suppliedArgument(arg).map(transportType(_, inverseMarks(captures)))
                fromSymbolAt(sym, value => receive(value, true), base, recordValueTarget(base, _), false,
                  S((rctx.typeApplicationSite(application), arguments)))
              case _ => fromSymbol(sym, value => receive(value, false), base, recordValueTarget(base, _), false)
          case value: TermShape => receive(value, false)
      observe(underlying, Nil): (value, invoked) =>
        if invoked then listener(value) else instantiate(value)(listener)
    case tuple: (Tup | CtxTup) if tuple.hasLazySpread => tuple.replayShapes(deliver)
    case mut @ Mut(underlying: Tup) if !underlying.hasLazySpread => listener(mutableArray(mut, underlying))
    case Mut(underlying) => listenTerm(underlying)(listener)
    case tuple: (Tup | CtxTup) => listenAggregate(tuple, deliver): publish =>
        val elements = tuple.fields
        val fields = elements.collect { case Fld(_, key, S(value)) => (key, value) }
        val named = if fields.isEmpty then Nil else
          // Reuse the defining graph's property symbols when an imported tuple
          // is observed directly, as well as when its copied listeners fire.
          val graph = tuple.originalData.owner
          assert(graph != null, "A tuple producer must have an inference owner")
          val defining = rctx.inGraph(graph.nn.context)
          val record = defining.state.namedTupleRecords.getOrElseUpdate(tuple, {
            val record: Rcd = Rcd(false, fields.map((key, value) =>
              // Like the record they are packed into at run time, named tuple fields are immutable.
              val field = RcdField.source(key, value, mut = false, mutableRecord = false)(using rctx.owner)
              lexicalBinders(tuple).foreach(binders => rctx.state.recordMemberScope(field.tsym, binders))
              rctx.state.workspace.discoveredFields.add(field.tsym)
              field))
            record.withLocOf(tuple)
            // The record's fields are the tuple's own field expressions, so its
            // lexical scope is the tuple's.
            lexicalBinders(tuple).foreach(defining.recordLexicalBinders(record, _))
            record
          })(using defining)
          // The synthesized record has no owning graph of its own; share the
          // defining graph's canonical shape for it, like its property symbols.
          TupleShape.ValueField(RecordShape(record, record.stats.collect {
            case field: RcdField => RecordShape.Field(field)
          })(using defining), Nil) :: Nil
        // A prefix constrains which later operands can occur with it. Keep its
        // activation separate from the tuple producer's. In [...prefix, ...items]
        // with items: Array[T], reading items under the prefix's substitution
        // would put that caller's T into the element flow shared by all callers.
        // Publishing the completed layout under it would likewise specialize
        // the tuple for every listener, including those of other callers.
        val producer = rctx.instances
        // Count forks across the whole literal. Limiting each of s operands
        // independently would still allow 64^s layouts. A single path can
        // cross arbitrarily many spreads without using up the budget.
        val pathBits = 6
        val maxPaths = 1 << pathBits
        // Reserve one summary for arbitrary lengths. A sole spread forwards
        // its operand without adding fields or multiplying alternatives, so
        // it can use the whole remaining budget for distinct fixed lengths.
        // A growing recursive tuple can fill every length it distinguishes.
        // Limit other spreads to at most two bits each and six bits in total.
        def summaryArities: Int = elements match
          case (_: Spd) :: Nil => maxPaths - 1
          case _ =>
            val spreads = elements.count(_.isInstanceOf[Spd])
            (1 << (pathBits / spreads).min(2)) - 1
        def expand(elems: Ls[Elem], reversed: Ls[TupleShape.Element], prefix: TypeSubstitution, arities: Opt[Int])
            (using ResolutionContext): Unit = elems match
          case Nil =>
            // A sole eager spread of an array preserves its layout and collection interface.
            // Besides avoiding wrappers, this lets recursive rest forwarding
            // reach the same fixed point as forwarding an ordinary parameter.
            val shape = (reversed, named) match
              case (TupleShape.Spread(shape, NoMarks) :: Nil, Nil) if shape.collection.isEmpty => shape
              case (TupleShape.Spread(shape, marks: SomeMarks) :: Nil, Nil) if shape.collection.isEmpty => MarkedShape(shape, marks)
              case _ => TupleShape(tuple, reversed.reverse ::: named)(this)
            publish(shape)
          // Lowering evaluates fields in source order, but packs all named
          // fields into one trailing record. Shape positions must match that layout.
          case Fld(_, _, S(_)) :: rest => expand(rest, reversed, prefix, arities)
          case (field: Fld) :: rest => expand(rest, TupleShape.Field(field, Nil) :: reversed, prefix, arities)
          case Spd(_, term, _) :: rest =>
            val spreadKey = new Object
            val joined = arities.isDefined
            val fixedLengths = arities.getOrElse(0)
            def observe(sh: ShapeObserver.Value)(using ResolutionContext): Unit =
              val owner = rctx.withInstances(producer)
              // Callbacks copied into an importing activation can be the
              // first users of its local path count.
              def paths: Int = rctx.state.aggregateProducers.getOrElseUpdate(tuple, 1)(using owner)
              if !joined && paths > maxPaths then return
              val inputs = owner.spreadInputsOf(spreadKey)
              // Exact prefixes constrain subsequent activations. A summary
              // subscribes once across all compatible activations, keeping
              // the substitution on each field observation.
              def fresh(value: TermShape): Bool =
                inputs.seen.add(ShapeIdentity.key(if joined then value else activated(value)))
              def extend(operand: TupleShape.Spread, fork: Bool): Unit =
                def next(instances: TypeSubstitution): Unit =
                  rctx.state.runMatchOrSpread(() => expand(rest, operand :: reversed, instances, arities)(using owner))
                if joined then next(producer)
                else
                  // Observing a field can re-enter this listener. Reserve
                  // another path before scheduling the continuation.
                  val count = paths
                  if count <= maxPaths then
                    if fork then rctx.state.aggregateProducers.update(tuple, count + 1)(using owner)
                    if !fork || count < maxPaths then next(prefix.withOverrides(rctx.instances))
                    // Old paths keep their published outputs. Replaying all
                    // operands into the summary covers both earlier and future
                    // inputs, even if the final spread has yet to produce one.
                    else rctx.state.runMatchOrSpread(() => expand(elements, Nil, producer, S(summaryArities))(using owner))
              sh match
                case Marked(shape: TupleShape, marks)
                    if fixedLengths > 0 && !shape.layout.variable && shape.layout.known < fixedLengths =>
                  // Building every length up front would allocate quadratically
                  // many slots even when all alternatives have the same length.
                  val size = shape.layout.known
                  val (operand, slots) = inputs.fixed(size):
                    joinedSpread(term, size, lexicalBinders(tuple)(using owner))(using owner)
                  val fields = shape.layout.fields
                  slots.foreach(slot => joinSpreadField(slot, fields.next(), marks))
                  if fresh(operand) then extend(TupleShape.Spread(operand, NoMarks), fork = false)
                case Marked(shape: TupleShape, marks) if !joined && !recursivePatternSpread(shape, marks) =>
                  // Widen an incoming candidate that already contains its own
                  // producer in this context. For `fun growing(n) = ‹...› [n, ...growing(n - 1)] ‹...›`,
                  // this replaces the recursive operand with an arbitrary sequence,
                  // retaining the surrounding `n` field and the spread's marks.
                  // Further feedback in the same context produces the same widened
                  // candidate, so the host's deduplication stops that expansion.
                  // Earlier candidates remain valid alternatives. A pending spread
                  // never reaches this branch: it waits for a shape notification.
                  // A widened candidate records both keys but extends this
                  // prefix only once. Test for a fork before recording either.
                  val fork = inputs.seen.nonEmpty
                  if fresh(sh) then
                    if shape.provenance.containsSpread(shape.source, marks) then
                      val spread = TupleShape.unknown(shape.source)(this)
                      // Widening can give several inputs the same prefix. Deduplicate
                      // before installing listeners for the remaining operands.
                      if fresh(Marked(spread, marks)) then
                        extend(TupleShape.Spread(spread, marks), fork)
                    else extend(TupleShape.Spread(shape, marks), fork)
                case Marked(_: DynShape, marks) if !joined =>
                  if fresh(sh) then
                    val spread = TupleShape(term, TupleShape.Unknown(term, TupleShape.ValueField(DynShape(), Nil)) :: Nil)(this)
                    extend(TupleShape.Spread(spread, marks), fork = inputs.seen.size > 1)
                case shape =>
                  // Iterables, pattern feedback and over-budget spreads
                  // contribute an unknown number of elements.
                  // Distinct element types (e.g. one annotation observed through
                  // different activations) must not each become an operand: a
                  // literal enumerates every combination of its operands, and
                  // with several spreads this product makes resolution of
                  // recursive code such as FingerTreeList's `concatMiddle`
                  // intractable. Widening a tuple can lose positions within
                  // this operand. Fixed fields outside it remain distinct.
                  val flow = iterationFlow(term, tuple)
                  // Element observations belong to the operand. Only the resulting
                  // layout depends on the prefix chosen by earlier spreads.
                  // Each activation observes it under its own substitution,
                  // as for NewResolverState.tuplePatternFields.
                  val observed = rctx.spreadInputsOf((flow, rctx.instances)).seen
                  if observed.add(ShapeIdentity.key(shape)) then shape match
                    case Marked(candidate: TupleShape, marks) =>
                      // A recursive pattern can alternate tuple producers at each
                      // step. Waiting for the same literal to recur enumerates the
                      // orders of all those alternatives. Join their elements here,
                      // preserving the fixed positions outside this operand.
                      def until(span: TupleLayout.Span): Int =
                        val starts = rctx.state.recursiveSpreadStarts
                        val key = (flow, span.endpoint, marks, rctx.instances)
                        span.claim(starts.get(key))(starts(key) = _)
                      candidate.layout.visitFields(until): field =>
                        joinSpreadField(flow.elements, field, marks)
                    case Marked(_: DynShape, _) => flow.elements.publish(TypeShape.Inferred(shape))
                    case _ => listenIterableElements(shape, flow)
                  if fresh(flow.operand) then
                    extend(TupleShape.Spread(flow.operand, NoMarks), fork = inputs.seen.size > 1)
            listenTermDirect(term)(direct: value =>
              if compatibleActivations(prefix, rctx.instances) then value match
                // A known layout supplies every position directly. Expanding
                // its collection here would resolve the entire lazy slice
                // interface for each candidate of a forwarded rest argument.
                case Marked(_: TupleShape, _) => ShapeObserver.dispatch(value)(observe, _ => ())
                case _ => listenInstanceViews(value)(observe)
            )
        expand(elements, Nil, producer, N)
    case record: Rcd => listenAggregate(record, deliver): publish =>
        def expand(stats: Ls[Statement], reversed: Ls[RecordShape.Element])(using ResolutionContext): Unit = stats match
          case Nil =>
            val shape = RecordShape(record, reversed.reverse)
            publish(shape)
          case (field: RcdField) :: rest => expand(rest, RecordShape.Field(field) :: reversed)
          case (site @ RcdSpread(term)) :: rest =>
            val spreadKey = new Object
            listenTermViews(term): shape =>
              if rctx.spreadInputsOf(spreadKey).seen.add(ShapeIdentity.key(shape)) then shape match
                case Marked(shape: RecordShape, marks) =>
                  // Bound recursive record producers just as for tuple spreads.
                  // Keep surrounding explicit fields even when the spread widens.
                  val spread = if shape.containsSpread(shape.source, marks)
                    then RecordShape(shape.source, RecordShape.Unknown(UnknownValueShape.spread(term, shape)) :: Nil)
                    else shape
                  expand(rest, RecordShape.Spread(spread, marks)(site) :: reversed)
                case Marked(_: DynShape, marks) => expand(rest, RecordShape.Dynamic(marks :: Nil) :: reversed)
                case _ => expand(rest, RecordShape.Unknown(UnknownValueShape.spread(term, shape)) :: reversed)
          case _ :: rest => expand(rest, reversed)
        expand(record.stats, Nil)
    // Ignore undefined during resolution. Runtime literals and pattern tests
    // are compiled from the term itself and do not need a shape.
    case OmittedResult() | Lit(Tree.UnitLit(false)) => ()
    case intro: IntroTerm =>
      // Literals and lambdas have the declared interface of their builtin class,
      // including inherited members. Retain their own shape for calls, pattern
      // tests, and provenance.
      val primitive = intro match
        case Lit(_: Tree.StrLit) => S(prelude.builtins.Str)
        case Lit(_: Tree.IntLit) => S(prelude.builtins.Int)
        case Lit(_: Tree.DecLit) => S(prelude.builtins.Num)
        case Lit(_: Tree.BoolLit) => S(prelude.builtins.Bool)
        case Lit(Tree.MachineNumLit(num)) => S(prelude.builtins.machineNumClass(num.tpe))
        case _: Lam => S(prelude.builtins.Function)
        case _ => N
      def publish(parent: Opt[NominalInstanceView])(using ResolutionContext): Unit =
        listener(introShapes.getOrElseUpdate(intro, {
          rctx.trace.log(dbg"introShape: intro = $intro")
          IntroShape(intro, parent)
        }))
      primitive match
        case N => publish(N)
        case S(cls) =>
          val tpe = TypeResolution.primitive(cls, intro)
          listenPrimitiveInterface(tpe)(nominal => publish(S(nominal)))
    case Ref(_: TopLevelSymbol) => listener(DynShape())
    case SelfRef(_: TopLevelSymbol) => listener(DynShape())
    case ref @ Ref(loc: LocalSymbol) =>
      loc.subscribeDirect(deliver)
    case ref @ SimpleRef(sym) =>
      sym match
      case parameter: VarSymbol if parameter.decl.exists(_.isPatternConstructor) =>
        rctx.patternParameterOf(parameter) match
          case S(flow) => listener(patternParameterValue(ref, parameter, flow))
          // A generated apply method receives its matchers as ordinary arguments.
          case N => parameter.subscribeDirect(deliver)
      case loc: LocalSymbol =>
        loc.subscribeDirect(deliver)
      // Primitive operations are handled directly by lowering; they do not
      // introduce member-resolution candidates.
      case _: BuiltinSymbol => ()
    case SelfRef(sym: InnerSymbol) =>
      // A receiver can be referenced before its body is complete or after its
      // definition has already been published. The definition listener handles both.
      def completed(defn: ClassLikeDef)(using ResolutionContext): Unit =
        listenExt(defn, ext =>
          // Each inner symbol has one self shape; repeated notifications must agree.
          val shape = selfShapes.getOrElseUpdate(sym, BaseShape(defn, ext))
          softAssert(shape.defn is defn)
          softAssert(shape.ext.map(ShapeIdentity.key) == ext.map(ShapeIdentity.key))
          listener(shape))
      sym.asDefnSym.whenDefined(completed)
    case ref @ MemberRef(sym: TermSymbol) if sym.isLetOrParamBinding =>
      // Forward the binding's shapes without adding scope entry/exit marks
      // for this plain let or param binding.
      recordValueTarget(ref, sym)
      rctx.memberVariable(sym).subscribeDirect(deliver)
    case MemberRef(_: TermSymbol) =>
      // Ctx.RefElem only refers to lexical term bindings directly. Other definitions,
      // including class parameter fields, are referenced through their BlockMemberSymbol.
      lastWords("Only lexical term bindings can be referenced directly")
    case ref @ MemberRef(sym: BlockMemberSymbol) =>
      val fs = ref.resSym
      val sh = symShapes.getOrElseUpdate((sym, fs, Nil), CoreSymShape(sym, fs, Nil))
      listener(sh)
    case ref @ MemberRef(_: ErrorSymbol) => rctx.markError(ref)
    case ref @ MemberRef(sym: TypeAliasSymbol) =>
      rctx.markError(ref)
      resolError(ref, msg"Type alias '${sym.nme}' cannot be used as a runtime value." -> sym.toLoc :: Nil)
    case MemberRef(_: InnerSymbol) =>
      // Ctx.RefElem uses SelfRef for class/module receivers, not MemberRef.
      lastWords("Direct inner-symbol references must use SelfRef")
    case Capture(base, thru) =>
      if discardMarks then
        listen(base, discardMarks = true)(listener)
      else listenTerm(base): sh =>
        listener(MarkedShape.enter(sh, ResolutionBoundary(thru), N))
    case ref @ Ref(sym: InnerSymbol) => // TODO: remove remaining occurrences of such refs
      sym.addDirect(deliver)
    case ref @ Ref(bsym: BlockMemberSymbol) =>
      lastWords("Legacy block member references must not enter new resolution")
    case res: (App | New | Ref | Sel | SelProj | Resolved | LeadingDotSel) =>
      res.replayShapes(deliver)
    case sh: (NewSel | UnresolvedRef | Super | IfLike) =>
      sh.replayShapes(deliver)
    case block @ Blk(_, result) =>
      if resultFlow(block).normal then listen(result, discardMarks)(listener)
    case cleanup @ Try(body, _) =>
      // Finally is evaluated for effects; normal completion returns the body's
      // value. Its cleanup value must not contribute candidates to this result.
      if resultFlow(cleanup).normal then listen(body, discardMarks)(listener)
    case Label(label, _, body, hasContinueDispatch) =>
      val flow = resultFlow(body)
      if flow.normal then listen(body, discardMarks):
        // Lowering uses runtime.Continue to re-enter the label. Only normal
        // results and non-local break values flow out of the label.
        case value: TermShape if hasContinueDispatch && value.isInstanceOfClass(State.continueSymbol.defn.get) => ()
        case value => listener(value)
      flow.exits.getOrElse(S(label), Vector.empty).foreach(value => listen(value, discardMarks)(listener))
    case annotated @ Annotated(annotation @ Annot.Async(), body) =>
      listener(promiseShape(annotation, resultType(body, lexicalBinders(annotated), rctx.instances)(listenResult(body))))
    case Annotated(_, target) => listen(target, discardMarks)(listener)
    case _: Assgn | _: Drop => listener(unitResultShape)
    case _: Ret | _: Break | _: Throw | _: Continue => () // These expressions do not complete normally.
    case _: Quoted | _: Unquoted =>
      // Quotation constructs a runtime syntax value; splicing supplies syntax
      // for a different stage. Neither has the value interface of its operand.
      listener(UnknownValueShape.at(trm))
    case handle: Handle if handle.isAbortive =>
      resolveHandlerReceiver(handle)
      listenResult(handle.body)(listener)
      handle.defs.foreach: method =>
        // Parameters arrive through the method and handler-instance boundaries.
        // The result leaves both boundaries, joining every invocation at the
        // handler site rather than returning to the abandoned continuation.
        listenDefinitionResult(method.td, rctx.instances): result =>
          result.exit(ExitMark(ResolutionBoundary(method.td.tsym), N, NoMarks))
            .exit(ExitMark(ResolutionBoundary(handle.derivedClsSym), N, NoMarks)) match
              case value: TermShape => listener(value)
              case NoShape => ()
    case _: Handle =>
      // An effect handler can abort or replace the continuation's result. The
      // normal body's interface alone therefore cannot describe this value.
      listener(UnknownValueShape(trm, fromPublicInterface = false)(ShapeProvenance(
        msg"An effect handler can replace the handled body's result." -> trm.toLoc :: Nil)))
    case _: DynTy | _: FunTy | _: Forall | _: Constrained | _: WildcardTy | _: CompType | _: Neg =>
      resolError(trm, msg"A type cannot be used as a runtime value." -> N :: Nil)
    case Error() => () // Elaboration has already reported the error; it supplies no candidate.
    case Missing => () // A body skipped by lightweight elaboration (`Mode.Light`) supplies no candidate.
    case _: SynthIf | _: SynthWhile =>
      lastWords("Lowering-generated control flow must not enter resolution")
    case _: Region | _: RegRef | _: Deref | _: SetRef =>
      // A legacy import can expose a function whose result must be inferred from its body.
      resolError(trm, msg"Cannot infer the result of a legacy InvalML region or reference operation." -> N :: Nil)
  
end NewResolver
