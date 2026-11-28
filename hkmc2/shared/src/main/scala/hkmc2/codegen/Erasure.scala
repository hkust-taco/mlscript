package hkmc2
package codegen

import scala.collection.mutable

import hkmc2.utils.*, shorthands.*
import semantics.*
import semantics.Elaborator.{Ctx, State}
import semantics.Term.*
import hkmc2.Message.MessageContext

/** Computes the runtime representations and nominal class hierarchy that lowering needs from
  * resolved source declarations. Each instance processes one program or prelude, initializes its
  * symbols' erased signatures, and checks override compatibility during construction. Lowering
  * requires the instance constructed for its program, so it can read those completed signatures.
  *
  * Inferred representations bind their slots as declared ones do: lowering rejects unrelated
  * values and slots whose observed values have no common representation.
  */
final class Erasure(root: Statement, report: Raise)(using Config, Ctx, State):
  private given Erasure = this
  private given reporter: Diagnostic.Reporter = new Diagnostic.Reporter(report)

  private val declarations = new SourceDeclarations(root)
  // A spread copies the stored value without conversion. The declaration and its writable copies
  // therefore need one representation, although resolution tracks assignments to each field separately.
  private lazy val copiesByDeclaration = declarations.copiedFields.toList.groupBy(_.root)
  private lazy val sourceDefinitions = declarations.statements.collect { case td: TermDefinition => td }.toList.distinctBy(_.tsym)
  private lazy val overrideChecks = new OverrideChecks(sourceDefinitions)

  /** Whether erasure encountered errors, including ones diagnosed in inherited signatures.
    * Signatures are initialized even on failure for later diagnostics, but the program must not
    * be lowered with those recovery representations.
    */
  def hasErrors: Bool = reporter.hasErrors

  /** Every statement of the program, including the ones that `Statement.subStatements` does not reach
    * (see SourceDeclarations).
    */
  def sourceStatements: Iterator[Statement] = declarations.statements.iterator

  // Transformations are compared by the identity of their term, which pattern compilation holds on to.
  private val transformResults = mutable.Map.empty[Identity[Term], Opt[ErasedValueType]]

  /** The representation of the values that `transform`, the term of a `Transform` pattern of this program,
    * produces, or `N` when it is unknown. Pattern compilation gives it to the function that it generates for
    * the transformation. A term that this instance did not erase, such as a clone, has no known result.
    */
  def transformResultType(transform: Term): Opt[ErasedValueType] =
    transformResults.getOrElse(Identity(transform), N)

  /** Checks that lowering uses the same source root whose signatures this instance initialized. */
  def requireCompleted(statement: Statement): Unit =
    assert(root is statement, "Lowering requires completed erasure of this program")

  /** The representation an observation contributes to its slot, or `N` when it places no constraint.
    * A fixed override contributes the result representation its callers receive.
    */
  private def valueType(input: TermShape | TermDefinition): Opt[ErasedValueType] = input match
    case td: TermDefinition =>
      if td.tsym.isErasureReady then S(td.tsym.sourceDeclaredResultType.getOrElse(ErasedType.Unknown))
      else wrappedResult(td, declaredResultType(td)).callType
    case MarkedShape(value, _) => valueType(value)
    case ContextualShape(value, _) => valueType(value)
    case SpecializedShape(value, _, _) => valueType(value)
    case nominal: NominalInstanceView => S(nominalType(nominal.defn))
    case base: BaseShape => S(nominalType(base.defn))
    case construction: NewShape =>
      val result = ErasedType.ValueLike(S(false), construction.cls)
      if construction.isSaturated then S(result)
      else S(closureOf(construction, ErasedResult.Direct(S(result))))
    case application: AppShape => application.applicationHead._1 match
      case definition: DefnShape if !application.isSaturated =>
        definition.defn match
          case td: TermDefinition => S(functionValue(td, application.unappliedParams.length))
          case cls: ClassLikeDef => S(closureOf(application, ErasedResult.Direct(constructorCallResult(cls))))
          case _ => S(ErasedType.Function(S(false)))
      case definition: DefnShape => S(definition.clsDef.flatMap(constructorCallResult).getOrElse(ErasedType.Unknown))
      case _ => S(ErasedType.Unknown)
    case definition: DefnShape => S(definition.defn match
      case module: ModuleOrObjectDef => nominalType(module)
      case td: TermDefinition => functionValue(td, td.physicalParams.length)
      // A class value denotes the constructor object, not an instance of that class.
      case _ => ErasedType.Unknown)
    case intro: IntroShape => intro.trm match
      case lam: Lam =>
        eraseLambda(lam)
        S(closureOf(intro, ErasedResult.Direct(Option.when(lam.resultSlot.isErasureReady)(lam.resultSlot.erasedType).flatten)))
      case UnitVal() => S(ErasedType.Unit)
      // Undefined places no constraint on the slot's representation. An undefined-only
      // slot still receives the ordinary default representation and keeps it across consumers.
      case Lit(syntax.Tree.UnitLit(false)) => N
      case Lit(lit) => S(ErasedType.ofLiteral(lit))
    case callable: CallableTypeShape =>
      def slot(tpe: DeclaredType) = eraseDeclared(tpe, Set.empty)
      val params = callable.paramLists.map: ps =>
        val fixed = if ps.trailing.isEmpty then ps.params else ps.params.take(ps.leadingRequired)
        ErasedParamList(fixed.map(_.tpe.map(slot)), ps.variadic.map(_ => S(ErasedType.Array)))
      val result = ErasedResult.fromAnnotations(callable.result.map(slot), callable.wrappedResult.map(_.annotation).toList)
      S(ErasedClosureType(ErasedFuncSignature.Signature(params, result)))
    case tuple: TupleShape => S(if tuple.collection.isEmpty then ErasedType.Array else ErasedType.Unknown)
    case view: IntersectionView =>
      S(ErasedType.Intersection(view.values.map(value => valueType(value).getOrElse(ErasedType.Nothing))))
    case _: (RecordShape | RecordTypeShape | DynShape | UnknownValueShape | OpaqueTypeShape | RigidTypeShape | ErrShape) =>
      S(ErasedType.Unknown)
    case _: InstanceShape =>
      softAssert(false, "Erasure inputs must interpret contextual instance types before completion")
      S(ErasedType.Unknown)
    case _: NamespaceProbe =>
      lastWords("Erasure inputs must filter namespace probes before completion")

  /** The remaining entry points of an observed function or constructor. A recursive observation can reach
    * a parameter while its representation is being computed; its slot is then unknown at that edge.
    */
  private def closureOf(shape: TermShape, result: ErasedResult[ErasedValueType]): ErasedValueType =
    val lists = shape.unappliedParams.map(_._1)
    lists.foreach(_.allParams.foreach(eraseParameter))
    if lists.isEmpty || !lists.forall(_.allParams.forall(_.sym.isErasureReady)) then ErasedType.Function(S(false))
    else ErasedClosureType(ErasedFuncSignature.Signature(lists.map(LoweredParamList.erasedLayout), result))

  private def functionValue(td: TermDefinition, remaining: Int): ErasedValueType =
    if definitionsBySymbol.contains(td.tsym) then eraseDefinition(td)
    val signature = Option.when(td.tsym.isErasureReady)(td.tsym.sourceErasure).flatten.collect:
      case sig: ErasedFuncSignature => sig
    signature.flatMap(sig => sig.afterLists((sig.paramListCount - remaining).max(0)))
      .fold(ErasedType.Function(S(false)))(ErasedClosureType(_))

  private def nominalType(definition: ClassLikeDef): ErasedValueType = definition.sym match
    case symbol: (ClassSymbol | ModuleOrObjectSymbol) => ErasedType.ValueLike(S(false), symbol)
    case _ => ErasedType.Unknown

  // MLscript's constructor companion creates an instance. A foreign class can return a different
  // value when called as a function, as JavaScript's Date does. Only `new` guarantees an instance.
  private def constructorCallResult(cls: ClassLikeDef): Opt[ErasedValueType] =
    Option.when(cls.hasDeclareModifier.isEmpty)(nominalType(cls))

  /** The observations that constrain a slot. Erasure checks parameters before results, so an
    * override whose parameters have no representation cannot cause a second error at its base.
    */
  private def observations(symbol: ResolvedValues.InputSlot): Iterator[TermShape | TermDefinition] =
    if !config.language.useNewResolution then Iterator.empty
    else
      val inputs = summon[State].newResolverState.resolvedValues
      // A diamond contributes each declaration once; an erroneous cycle must also terminate.
      def family[A](root: A)(children: A => Iterator[A]): Iterator[A] =
        val seen = mutable.Set(root)
        def descendants(parent: A): Iterator[A] = children(parent).filter(seen.add).flatMap: child =>
          Iterator.single(child) ++ descendants(child)
        descendants(root)
      val related: Iterator[TermShape | TermDefinition] = symbol match
        case field: RecordFieldSymbol =>
          copiesByDeclaration.getOrElse(field, Nil).iterator.flatMap(inputs.observations)
        case base: VarSymbol if overrideChecks.overridingParameters.contains(base) =>
          family(base)(p => overrideChecks.overridingParameters.getOrElse(p, Nil).iterator.filter(inputs.isPrepared))
            .flatMap(inputs.observations)
        case base: TermSymbol if overrideChecks.overridingMembers.contains(base) =>
          // A constructor parameter fixes field storage. Async and generator callers receive the
          // wrapper, while observations of their bodies describe the payload.
          def inferred(td: TermDefinition): Bool = td.sign.isEmpty && !td.tsym.decl.exists(_.isInstanceOf[Param])
            && td.resultWrapperAnnotation.isEmpty && inputs.isPrepared(td.tsym)
          base.defn.iterator.flatMap(td => family(td)(parent =>
            if inferred(parent) then overrideChecks.overridingMembers.getOrElse(parent.tsym, Nil).iterator else Iterator.empty
          )).filter(td => !td.isErroneous && parameterError(td.physicalParams).isEmpty).flatMap: td =>
            if inferred(td) then inputs.observations(td.tsym) else Iterator.single(td)
        case _ => Iterator.empty
      inputs.observations(symbol) ++ related

  private def inferredType(symbol: ResolvedValues.InputSlot): Opt[ErasedValueType] =
    joined(observations(symbol).flatMap(valueType).toList)

  /** The representation of a parameter of a pattern definition, or of a variable that its pattern binds, for
    * which resolution observed no value: a reference of unknown class. Such a symbol holds a pattern object or
    * a part of the value to match, which the matches of every compilation unit supply.
    */
  private def patternInputType(symbol: ResolvedValues.InputSymbol): Opt[ErasedValueType] =
    Option.when(config.language.useNewResolution && declarations.patternInputs(symbol))(ErasedType.Unknown)

  /** The signature of the methods that lowering generates for the pattern definition `pattern` (see
    * `PatternSymbol.Method`): the pattern objects that its pattern parameters stand for, followed by the value
    * to match, which can be any reference, and a match result. The parameters of `pattern` must be erased.
    *
    * The class of match results belongs to the runtime. A pattern that the Prelude or the runtime itself
    * defines is erased before the symbols of the runtime exist, so the result of its methods is unknown.
    */
  private def patternMethodSignature(pattern: PatternDef): ErasedFuncSignature =
    val inputs = pattern.patternParams.map(_.sym.erasedType) :+ S(ErasedType.Unknown)
    ErasedFuncSignature.Signature(ErasedParamList(inputs, N) :: Nil,
      ErasedResult.Direct(Option.when(summon[State].runtimeSymbolsInitialized)(ErasedType.MatchResult)))

  /** The representation of a slot that holds values of each of `types`, or `N` when there are none. */
  private def joined(types: Ls[ErasedValueType]): Opt[ErasedValueType] = types match
    case Nil => N
    // Unknown is a real candidate, not the identity of this join: in particular,
    // combining it with an unboxed primitive must preserve incompatibility.
    case _ => S(ErasedType.Union.mk(types))

  /** Read a delayed type in the context that completed erasure. Cloning can then
    * rename its symbol without retaining the entire cloning substitution in a thunk.
    */
  def typeSymbol(tpe: ErasedType.ValueLike): TypeSymbol = tpe.sym

  private type Bindings = Map[VarSymbol, () => ErasedValueType]

  private def eraseDeclared(tpe: DeclaredType, seen: Set[TypeResolution]): ErasedValueType =
    erase(tpe.resolution, seen, erasedBindings(tpe.bindings, seen), Nil)

  private def erasedBindings(bindings: Map[VarSymbol, TypeArgument], seen: Set[TypeResolution]): Bindings =
    bindings.iterator.map: (symbol, argument) =>
      symbol -> (() => eraseDeclared(argument.output, seen))
    .toMap

  /** Erase an interpretation registered during elaboration, without installing new listeners. Type
    * arguments can determine the slots of an arrow reached through a parameterized alias.
    */
  private def erase(resolution: TypeResolution, seen: Set[TypeResolution], bindings: Bindings,
      args: Ls[ErasedValueType]): ErasedValueType =
    import TypeShape.*
    if seen(resolution) || resolution.hasErrors then ErasedType.Unknown
    else
      val next = seen + resolution
      def child(tpe: TypeResolution) = erase(tpe, next, bindings, Nil)
      resolution.shapes.toList match
        case Nominal(defn) :: Nil => nominalType(defn)
        case Alias(symbol, rhs) :: Nil =>
          val params = symbol.defn.toList.flatMap(_.tparams)
          val bound = if params.sizeCompare(args) == 0 then bindings ++ params.lazyZip(args).map((p, t) => p.sym -> (() => t)) else bindings
          rhs.fold(ErasedType.Unknown)(erase(_, next, bound, Nil))
        case Union(left, right) :: Nil => ErasedType.union(child(left), child(right))
        case Intersection(left, right) :: Nil => ErasedType.Intersection(child(left) :: child(right) :: Nil)
        case Reference(base, _, captured, _) :: Nil => erase(base, next, erasedBindings(captured, next) ++ bindings, args)
        case Applied(base, arguments) :: Nil =>
          val types = arguments.map:
            case TypeArgumentResolution.Type(tpe) => child(tpe)
            case TypeArgumentResolution.Wildcard(_, _, output) => output.fold(ErasedType.Unknown)(child)
          erase(base, next, bindings, types)
        case Parameter(symbol = sym) :: Nil => bindings.get(sym).fold(ErasedType.Unknown)(_())
        case Contextual(ref) :: Nil => eraseDeclared(ref.tpe, next)
        case CapturedArgument(arg) :: Nil => eraseDeclared(arg.output, next)
        case Inferred(value) :: Nil => valueType(value).getOrElse(ErasedType.Unknown)
        case Combined(formula) :: Nil =>
          val clauses = formula.clauses.iterator.map: clause =>
            val members = formula.orderedAtoms.iterator.filter(clause).map(eraseDeclared(_, next)).toList
            if members.isEmpty then ErasedType.Unknown else ErasedType.Intersection(members)
          .toList
          if clauses.isEmpty then ErasedType.Nothing else ErasedType.Union.mk(clauses)
        case Function(params, ret) :: Nil =>
          val layout = ErasedParamList.ofArrow(params)(t => t.typeInterpretation.map(child))
          ErasedClosureType(ErasedFuncSignature.Signature(layout :: Nil, ErasedResult.Direct(S(child(ret)))))
        case Polymorphic(_, _, body) :: Nil => child(body)
        case Unit :: Nil => ErasedType.Unit
        case Bottom :: Nil => ErasedType.Nothing
        case _ => ErasedType.Unknown

  /** Computes the runtime value representation denoted by a source type signature. With the new
    * resolver, elaboration must have registered the term's type interpretation and resolution must
    * have completed; an unknown representation yields `S(Unknown)`. The legacy resolver reads the
    * resolved syntax and can return `N` when it cannot derive a representation.
    */
  private def eraseSignature(sign: Term): Opt[ErasedValueType] =
    if config.language.useNewResolution then
      assert(sign.typeInterpretation.isDefined, "Signature was not registered during elaboration")
      S(erase(sign.typeInterpretation.get, Set.empty, Map.empty, Nil))
    else ErasedType.eraseSign(sign)

  /** The signature of applying one argument list to a value of the declared function type that `callee`
    * records. Each position takes the representation of the values of its declared type, as resolution
    * interprets that type, and is unknown when resolution finds none.
    *
    * Following the calling convention of definitions (see `LoweredParamList.callingConvention`), the rest
    * array receives the arguments of the parameters after a spread, as well as those of the optional
    * parameters before a spread that other parameters follow.
    */
  private def declaredSignature(callee: ResolvedValues.DeclaredCallee): ErasedFuncSignature =
    def slotType(slot: ResolvedValues.InterfaceSlot): ErasedValueType = inferredType(slot).getOrElse(ErasedType.Unknown)
    val interface = callee.interface
    val fixed = if interface.trailing.isEmpty then callee.leading else callee.leading.take(interface.leadingRequired)
    ErasedFuncSignature.Signature(
      ErasedParamList(fixed.map(_.map(slotType)), interface.variadic.map(_ => S(ErasedType.Array))) :: Nil,
      ErasedResult.Direct(S(slotType(callee.result))))

  /** The signature that a function definition or a lambda presents to an application of its value, which
    * supplies the parameter list after the `applied` first ones: the signature of the whole function without
    * those lists. An instantiation that lacks argument lists has the parameter lists of the constructor function
    * and returns an instance of its class. Returns `N` for a function whose signature erasure has not assigned,
    * as in a program that this process did not erase.
    */
  private def definedSignature(callee: ResolvedValues.DefinedCallee): Opt[ErasedFuncSignature] =
    val whole: Opt[ErasedFuncSignature] = callee.function match
      case td: TermDefinition =>
        if td.tsym.isErasureReady then td.tsym.sourceErasure.collect { case sig: ErasedFuncSignature => sig } else N
      case lam: Lam =>
        Option.when(lam.resultSlot.isErasureReady && lam.params.allParams.forall(_.sym.isErasureReady)):
          ErasedFuncSignature.Signature(LoweredParamList.erasedLayout(lam.params) :: Nil,
            ErasedResult.Direct(lam.resultSlot.erasedType))
    whole.flatMap(_.afterLists(callee.applied)).map: signature =>
      callee.instantiated.fold(signature): cls =>
        ErasedFuncSignature.Signature(signature.paramLists, ErasedResult.Direct(S(nominalType(cls))))

  /** The alternatives of `callees`, with the signature of each declared function type and of each function
    * definition among them. */
  private def erasedCallees(callees: ResolvedValues.Callees): ErasedCallee =
    val declared = callees.declaredCallees.map(callee => ErasedCallee.Known(declaredSignature(callee)))
    val defined = callees.definedCallees.map(definedSignature(_).fold(ErasedCallee.Unknown)(ErasedCallee.Known(_)))
    val unknown = Iterator.single(ErasedCallee.Unknown).filter(_ => callees.hasUnknownCallee)
    val intersections = callees.intersectionCallees.map(components => ErasedCallee.All(components.map(erasedCallees)))
    ErasedCallee.OneOf((declared ++ defined ++ unknown ++ intersections).toList)

  /** The calling conventions of the values that `app` can call, from the callees that resolution of its block
    * recorded. Only the new resolver records them.
    */
  private def erasedCallee(app: App): ErasedCallee =
    if !config.language.useNewResolution then ErasedCallee.Unknown
    else summon[State].newResolverState.resolvedValues.callees(app).fold(ErasedCallee.Unknown)(erasedCallees)

  /** An external input that contributed to this slot's inferred representation, if any.
    * Its provenance identifies the exposed interface even when the value flowed into a private helper.
    */
  private def externalInputOrigin(symbol: ResolvedValues.InputSlot): Opt[UnknownValueShape] =
    val inputs = summon[State].newResolverState.resolvedValues
    if !config.language.useNewResolution || !inputs.isPrepared(symbol) then N
    else observations(symbol).collect { case value: TermShape => value.applicationHead._1 }.collectFirst:
      case unknown: UnknownValueShape if unknown.fromPublicInterface => unknown

  /** Rejects a slot type without a runtime representation, such as `Int32 | Str`:
    * an unboxed primitive shares no representation with any other type, so no value of such
    * a slot can be stored or passed. Reporting it once at the declaration replaces the errors
    * that each coercion into or out of the slot would report. Class headers are published
    * before declarations are erased, so canonicalizing here sees complete parent chains.
    * Rejected types return a canonical `Incompatible` marker, including inherited, already-reported conflicts.
    * `inferredSource` identifies observations used to infer the type; declared types have no such source.
    *
    * The Prelude and Runtime are erased before the runtime's symbols exist, and
    * canonicalizing a type such as `Unit` requires them. Those library declarations are not
    * checked; every other compilation unit is erased after the runtime is loaded.
    */
  private def representable(tpe: ErasedValueType, loc: Opt[Loc],
      inferredSource: Opt[ResolvedValues.InputSlot]): ErasedValueType =
    if !summon[State].runtimeSymbolsInitialized then tpe
    else tpe.canonicalize match
      case incompatible @ ErasedType.Incompatible(lhs, rhs) if !incompatible.reported =>
        val origin =
          if lhs == ErasedType.Unknown || rhs == ErasedType.Unknown then inferredSource.flatMap(externalInputOrigin)
          else N
        val notes = origin.toList.flatMap(_.diagnostic(
          msg"The exposed interface admits values of unknown representation unless a type annotation restricts them."))
        raise(ErrorReport(
          msg"Types '${lhs.describe}' and '${rhs.describe}' have no common representation" -> loc :: notes,
          source = Diagnostic.Source.Compilation))
        ErasedType.Incompatible(lhs, rhs)(reported = true)
      case incompatible: ErasedType.Incompatible =>
        reporter.markFailed()
        incompatible
      case _ => tpe

  /** The already-diagnosed representation error carried by a slot, if any. */
  private def representationError(tpe: Opt[ErasedValueType]): Opt[ErasedType.Incompatible] = tpe.collect:
    case incompatible: ErasedType.Incompatible if incompatible.reported => incompatible

  /** A diagnosed parameter error that prevents checking this definition's result, if any.
    * Reuse the error in its result signature so overrides cannot mistake a skipped result for `Unknown`.
    */
  private def parameterError(params: IterableOnce[ParamList]): Opt[ErasedType.Incompatible] =
    params.iterator.flatMap(_.allParams).filter(_.sym.isErasureReady).flatMap(p => representationError(p.sym.erasedType)).nextOption()
  
  private def declaredType(sign: Opt[Term], modulefulness: Modulefulness): Opt[ErasedValueType] =
    modulefulness.msym match
      case S(msym) => S(ErasedType.ValueLike(rsc = S(false), msym))
      case N => sign.flatMap(eraseSignature)

  /** The parameter's public representation. A separate signature supplies its domain, otherwise
    * the parameter can declare its representation with an inline type or a module requirement.
    */
  private def declaredParameterType(parameter: Param): Opt[ErasedValueType] =
    val resolver = parameter.sym.getState.newResolverState
    if config.language.useNewResolution && resolver.signatureParameters.get(parameter.sym)(using resolver.context).nonEmpty then
      // In `fun f: Int -> Int; fun f(x) = ...`, resolution records the signature's Int on x.
      // The declared domain excludes caller and override observations. Even an empty domain supplies
      // an explicit Unknown, so those observations cannot change the public representation.
      val domain = resolver.resolvedValues.observations(parameter.sym)
      S(joined(domain.flatMap(valueType).toList).getOrElse(ErasedType.Unknown))
    else declaredType(parameter.sign, parameter.modulefulness)

  /** The result representation that `td` declares, with a result annotation or with a full signature
    * such as `fun f: (Int) -> Int`, whose leading arrows describe the physical parameter lists.
    */
  private def declaredResultType(td: TermDefinition): Opt[ErasedValueType] =
    declaredType(td.resultSignature, td.modulefulness)

  /** The result of `td`, whose body produces values represented as `bodyType`. The body of an async or
    * generator function produces a payload, while its callers receive the wrapper object.
    * Resolution gives calls of such functions the same wrapper shapes.
    */
  private def wrappedResult(td: TermDefinition, bodyType: Opt[ErasedValueType]): ErasedResult[ErasedValueType] =
    if !config.language.useNewResolution then ErasedResult.Direct(bodyType)
    else td.resultWrapperAnnotation match
      case S(_: Annot.Async) => ErasedResult.Async(bodyType)
      case S(_: Annot.Generator) => ErasedResult.Generator(bodyType)
      case N => ErasedResult.Direct(bodyType)

  /** Computes the representation to publish on a member symbol: a value type, a getter result,
    * or a function's parameter lists and result. Parameter symbols must already have their erased
    * types. A definition uses its implementation's parameter bindings or, for a bodiless member, the
    * lists spelled by its signature (see TermDefinition). For example, `declare fun f: (Int) -> Str` has one list, whereas
    * `declare fun f: ((Int) -> Str)` has none and denotes a function value. A record type field with
    * parameter lists is a method. Unannotated overrides can obtain their result from an inherited member
    * that passed source layout validation in `overrides` and has completed erasure. Other unannotated
    * members use the result values resolution has collected from their implementations.
    * Diagnosed parameter errors suppress result checking. The result signature retains the error
    * marker, as it does for an unrepresentable result, so overrides inherit it without another diagnostic.
    */
  private def erasedDefinitionSignature(td: TermDefinition, overrides: OverrideChecks): Opt[ErasedValueType | ErasedCallableSignature] =
    val declared = Annot.declareModifierOf(td.annotations).isDefined
    val resultType = parameterError(td.physicalParams) match
      case S(error) =>
        reporter.markFailed()
        S(error)
      case N =>
        val declaredResult = declaredResultType(td)
        val specified = declaredResult.orElse:
          // A wrapped definition inherits no payload type from its base's callable result.
          if config.language.useNewResolution && td.resultWrapperAnnotation.nonEmpty then N
          else overrides.validatedBases(td.tsym).filter(_.isErasureReady).flatMap(_.sourceDeclaredResultType).nextOption()
        specified.orElse(inferredType(td.tsym)).map:
          representable(_, td.resultSignature.orElse(td.sign).flatMap(_.toLoc).orElse(td.tsym.toLoc),
            if declaredResult.isEmpty then S(td.tsym) else N)
    val result = wrappedResult(td, resultType)
    td.k match
      case syntax.Fun =>
        val paramLists = td.physicalParams.map(LoweredParamList.erasedLayout)
        // Block-level nullary functions take an implicit empty list and references auto-invoke them.
        // Member getters and global declarations denote their result directly.
        val physicalParamLists =
          if paramLists.isEmpty && td.owner.isEmpty && !declared then ErasedParamList(Nil, N) :: Nil else paramLists
        if physicalParamLists.isEmpty then S(ErasedGetterSignature.Signature(result))
        else S(ErasedFuncSignature.Signature(physicalParamLists, result))
      case _: syntax.Val => resultType
      case syntax.RecordField =>
        if !config.language.useNewResolution then N
        else if td.signatureParams.isEmpty then resultType
        else S(ErasedFuncSignature.Signature(td.signatureParams.map(LoweredParamList.erasedLayout), result))
      case _ => N

  // Higher-order observations can lead back to a slot through the function that it holds.
  // Only that recursive edge lacks a finite closure signature. Finish all other dependencies on demand.
  private val activeSlots = mutable.Set.empty[ResolvedValues.InputSlot]
  private def initializing(slot: ResolvedValues.InputSlot)(assign: => Unit): Unit =
    if activeSlots.add(slot) then
      try assign finally activeSlots -= slot

  private def eraseLambda(lam: Lam): Unit =
    if !lam.resultSlot.isErasureReady then initializing(lam.resultSlot):
      lam.params.allParams.foreach(eraseParameter)
      val slot = lam.resultSlot
      if lam.params.allParams.forall(_.sym.isErasureReady) then slot.erasedType = parameterError(Iterator.single(lam.params)).orElse:
        lam.declaredResult match
          case S(sign) => eraseSignature(sign).map(representable(_, sign.toLoc, N))
          case N => inferredType(slot).map(representable(_, lam.body.toLoc, S(slot)))

  private lazy val restParameters = declarations.statements.iterator.flatMap:
    case td: TermDefinition => td.physicalParams.iterator
    case cls: ClassLikeDef => cls.paramsOpt.iterator ++ cls.auxParams.iterator
    case Lam(ps, _) => Iterator.single(ps)
    case _ => Iterator.empty
  .flatMap(_.variadic.iterator.map(_.param.sym)).toSet


  private lazy val inheritedParams = overrideChecks.inheritedParameters

  /** Initializes a parameter's representation from its annotation or the joined representations
    * of its inherited counterparts. A rest parameter with neither gets `Array`; an ordinary
    * parameter with neither takes the observed inputs to its shared slot. Recursion initializes local inherited
    * parameters first. Cycle detection leaves pending inherited parameters which
    * contribute `Unknown`. Making a required inherited parameter optional also admits its null default.
    */
  private def eraseParameter(p: Param): Unit =
    if !p.sym.isErasureReady then initializing(p.sym):
      val declared = declaredParameterType(p)
      val erased = declared.orElse:
        inheritedParams.get(p.sym) match
          case S(inherited) =>
            // Imported parameters are already erased; erroneous inheritance cycles can leave a
            // local parameter pending. Do not read it or initialize a symbol twice on such a cycle.
            inherited.foreach: param =>
              if declarations.parameters.contains(param.sym) then eraseParameter(param)
            val types = inherited.map: param =>
              if param.sym.isErasureReady then param.sym.erasedType.getOrElse(ErasedType.Unknown) else ErasedType.Unknown
            // Making a required slot optional additionally admits null on direct subclass calls.
            // Its inherited argument channel is unchanged for calls through the base interface.
            val defaults = if p.flags.opt && inherited.exists(!_.flags.opt) then ErasedType.Unknown :: Nil else Nil
            S(ErasedType.Union.mk(types ::: defaults))
          // Rest binding constructs an Array, including when lowering slices off trailing
          // arguments. Use that representation unless a declared or inherited type supplies one.
          case N => Option.when(restParameters(p.sym))(ErasedType.Array).orElse(inferredType(p.sym))
            .orElse(patternInputType(p.sym))
      // Inherited parameter types can also join into a type without a representation.
      p.sym.erasedType = erased.map(representable(_, p.sign.flatMap(_.toLoc).orElse(p.toLoc),
        if declared.isEmpty && !inheritedParams.contains(p.sym) then S(p.sym) else N))

  private lazy val definitionsBySymbol = sourceDefinitions.map(td => td.tsym -> td).toMap
  /** Publishes a declaration's erased signature after initializing its local inherited members,
    * so an unannotated override can inherit their result representation. Imported members already
    * have erased signatures. Cycle detection breaks erroneous inheritance cycles. Signature computation
    * only consults inherited results whose members have completed erasure.
    */
  private def eraseDefinition(td: TermDefinition): Unit =
    if td.tsym.needsErasure then initializing(td.tsym):
      td.physicalParams.foreach(_.allParams.foreach(eraseParameter))
      td.tsym.overriddenMembers.flatMap(definitionsBySymbol.get).foreach(eraseDefinition)
      // Definitions rejected before erasure still need initialized signatures for diagnostic recovery.
      if td.physicalParams.forall(_.allParams.forall(_.sym.isErasureReady)) then td.tsym.initializeErasure:
        if td.isErroneous then N else erasedDefinitionSignature(td, overrideChecks)

  locally:
    val statements = declarations.statements
    val parameters = declarations.parameters.values.toList
    val parentConstructions = mutable.Set.empty[Identity[Statement]]
    def parentHead(term: Term): Unit = if parentConstructions.add(Identity(term)) then term match
      // Legacy resolution can expand a parent reference to an implicit constructor call.
      // Follow only the class head; constructions in argument expressions are real allocations.
      case ref: Resolvable if ref.expanded isnt ref => parentHead(ref.expanded)
      case New(cls, _, _) => parentHead(cls)
      case App(lhs, _) => parentHead(lhs)
      case TyApp(lhs, _) => parentHead(lhs)
      case _ => ()
    statements.foreach:
      case cls: ClassLikeDef => cls.ext.foreach(parentHead)
      case _ => ()

    def parentClasses(parent: New): Ls[ClassLikeDef] =
      (parent.cls.resolvedSym.flatMap(_.asClsOrMod).flatMap(_.defn).toList :::
        ClassValueShape.targetsOf(parent).map(ClassValueShape.definitionOf)).distinct
    def parentClass(parent: New): Opt[ClassLikeDef] = parentClasses(parent) match
      case cls :: Nil => S(cls)
      case _ => N

    // No erased representation is read until every interpretation has been validated and every
    // nominal parent header has been published, including forward and external declarations.
    val validatedTypes = mutable.Set.empty[TypeResolution]
    statements.foreach:
      case term: Term => term.typeInterpretation.foreach(_.validate(validatedTypes))
      case _ => ()
    statements.foreach:
      case cls: ClassLikeDef =>
        cls.ext.foreach: extension =>
          parentClasses(extension).foreach(Inheritance.validateParent(cls, _, extension))
        cls.sym match
          case sym: ClassLikeSymbol if sym.irClassHeader.isEmpty =>
            val parent = cls.ext match
              case N => ClassHeader.Parent.Root
              case S(parent) => parentClass(parent).flatMap(_.sym.asClsOrMod)
                .fold(ClassHeader.Parent.Unknown)(ClassHeader.Parent.Known(_))
            val termCompanion = if cls.hasDeclareModifier.isDefined then N else cls.bsym.asTrm
            sym.irClassHeader = S(ClassHeader(parent, N, termCompanion))
          case _ => ()
      case _ => ()

    // Public members replace inherited runtime keys; private members retain their declaration identity.
    // A subclass cannot implement a private declaration by introducing the same name.
    type ImplementationKey = Either[TermSymbol, MemberKey]
    // Cache effective members so subclasses share the work of checking common ancestors.
    // Definitions are keyed by identity: as case classes, they would otherwise
    // be hashed and compared through their entire bodies on every lookup.
    val effectiveMembers = mutable.Map.empty[Identity[ClassLikeDef], Map[ImplementationKey, TermSymbol]]
    def checkConstruction(term: Term, cls: ClassDef): Unit =
      if Inheritance.hasModifier(cls, syntax.Keyword.`abstract`) then
        raise(ErrorReport(
          msg"Cannot instantiate abstract class '${cls.sym.nme}'" -> term.toLoc ::
            (msg"Abstract class defined here" -> cls.toLoc) :: Nil, source = Diagnostic.Source.Compilation))
    def members(cls: ClassLikeDef, visiting: Set[Identity[ClassLikeDef]]): Map[ImplementationKey, TermSymbol] =
      effectiveMembers.getOrElseUpdate(Identity(cls),
        if visiting(Identity(cls)) then
          raise(ErrorReport(msg"Inheritance cycle involving '${cls.sym.nme}'" -> cls.toLoc :: Nil,
            source = Diagnostic.Source.Compilation))
          Map.empty
        else
          val inherited = cls.ext.flatMap(parentClass)
            .fold(Map.empty[ImplementationKey, TermSymbol])(members(_, visiting + Identity(cls)))
          inherited ++ cls.body.members.toList.flatMap: (name, member) =>
            member.asTrm.map: symbol =>
              val key: ImplementationKey = if symbol.isPrivate then Left(symbol) else Right(MemberKey.symbol(member).getOrElse(name))
              key -> symbol
      )
    statements.foreach:
      case td: TermDefinition => Inheritance.validateMember(td)
      case cls: ClassLikeDef if !Inheritance.isExternal(cls) &&
          !Inheritance.hasModifier(cls, syntax.Keyword.`abstract`) =>
        val missing = members(cls, Set.empty).values.toList
          .distinct.filter(_.defn.exists(Inheritance.isAbstract))
          .sortBy(_.nme)
        if missing.nonEmpty then raise(ErrorReport(
          msg"${cls.sym.describeKind.capitalize} '${cls.sym.nme}' has unimplemented members" -> cls.toLoc ::
            missing.map(sym => msg"Member '${sym.nme}' requires an implementation" -> sym.toLoc),
          source = Diagnostic.Source.Compilation))
      case nw: New if nw.rft.isEmpty && !parentConstructions(Identity(nw)) =>
        parentClass(nw).collect { case cls: ClassDef => cls }.foreach(checkConstruction(nw, _))
      case app: App if !parentConstructions(Identity(app)) =>
        // Constructor functions can flow through variables and parameters; their call shapes
        // retain the declaration even when the callee has no single resolved symbol.
        def constructed(event: ShapeEvent): Ls[ClassDef] = event match
          case ActivatedShapeEvent(value, _) => constructed(value)
          case MarkedShape(value, _) => constructed(value)
          case ContextualShape(value, _) => constructed(value)
          case shape: AppShape if shape.src is app => shape.applicationHead._1 match
            case definition: DefnShape => definition.defn match
              case td: TermDefinition => td.tsym match
                case ctor: ClassCtorSymbol => ctor.associatedCls.defn.toList
                case _ => Nil
              case cls: ClassDef => cls :: Nil
              case _ => Nil
            case _ => Nil
          case _ => Nil
        val direct = app.lhs.resolvedSym.toList.flatMap:
          case ctor: ClassCtorSymbol => ctor.associatedCls.defn.toList
          case _ => Nil
        (direct ::: app.shapes.toList.flatMap(constructed)).distinct.foreach(checkConstruction(app, _))
      case _ => ()

    // Establish source argument correspondence before inheriting representations. Equal leading
    // counts alone do not suffice: optional and trailing parameters can redistribute the inputs.
    // Use the traversed definitions: handler declarations omit the resumption parameter list here.
    overrideChecks.checkExposedSignatures()
    parameters.foreach: p =>
      eraseParameter(p)
      // Public fields have a BlockMemberSymbol; private/auxiliary constructor fields have a TermSymbol.
      // Their source signatures belong to the parameter, not to the synthesized field definition.
      val field = p.fldSym.flatMap:
        case sym: TermSymbol => S(sym)
        case sym: BlockMemberSymbol => sym.tsym
        case _ => N
      field.foreach: sym =>
        if sym.needsErasure then sym.initializeErasure:
          // Only an unannotated mutable field needs a separate type for the values assigned to it.
          // A declared type, including its reported error, is shared with the constructor parameter.
          if p.flags.mut && p.sign.isEmpty && !p.modulefulness.isModuleful && representationError(p.sym.erasedType).isEmpty
          then inferredType(sym).map(representable(_, p.toLoc, S(sym)))
          else p.sym.erasedType
    // Constructor companions have no source body. Their physical argument lists are the class's lists.
    statements.foreach:
      // Code generation and the InvalML typer can each erase the same elaborated tree.
      case lam: Lam if !lam.resultSlot.isErasureReady =>
        eraseLambda(lam)
      case asc: Asc if !asc.isErasureReady =>
        asc.erasedType = eraseSignature(asc.ty).map(representable(_, asc.ty.toLoc, N))
      case pattern: PatternDef =>
        // Both methods take the same inputs, so their symbols share one signature.
        val signature = patternMethodSignature(pattern)
        (pattern.sym.unapply :: pattern.sym.unapplyStringPrefix :: Nil).foreach: method =>
          if method.term.needsErasure then method.term.initializeErasure(S(signature))
      case cls: ClassLikeDef => cls.ctorSym.foreach: symbol =>
        if symbol.needsErasure then symbol.initializeErasure:
          if config.language.useNewResolution then S(ErasedFuncSignature.Signature(
            (cls.paramsOpt.toList ::: cls.auxParams).map(LoweredParamList.erasedLayout),
            ErasedResult.Direct(constructorCallResult(cls))))
          else N
      case _ => ()
    // Erase inherited results before their overrides, guarding against erroneous inheritance cycles.
    sourceDefinitions.foreach(eraseDefinition)
    def variableType(sym: ResolvedValues.InputSymbol): Opt[ErasedValueType] =
      inferredType(sym).map(representable(_, sym.toLoc, S(sym))).orElse(patternInputType(sym))
    declarations.variables.foreach:
      case sym: VarSymbol if !sym.isErasureReady => sym.erasedType = variableType(sym)
      case sym: TermSymbol if sym.needsErasure => sym.initializeErasure(variableType(sym))
      // A temporary's erased type is populated at most once (see TempSymbol); without inferred inputs, it stays
      // unknown, as it was before erasure.
      case sym: TempSymbol if sym.erasedType.isEmpty => variableType(sym).foreach(tpe => sym.erasedType = S(tpe))
      case _ => ()
    declarations.transforms.foreach: transformation =>
      val slot = transformation.resultSlot
      if !slot.isErasureReady then
        slot.erasedType = inferredType(slot).map(representable(_, transformation.transform.toLoc, S(slot)))
      transformResults(Identity(transformation.transform)) = slot.erasedType
    // The callees of an application include the definitions and lambdas of this program, whose signatures
    // the steps above assign.
    statements.foreach:
      case app: App if !app.calleeSlot.isErasureReady => app.calleeSlot.callee = erasedCallee(app)
      case _ => ()
    // Compare signatures only after every definition has completed erasure.
    overrideChecks.checkSignatures()
