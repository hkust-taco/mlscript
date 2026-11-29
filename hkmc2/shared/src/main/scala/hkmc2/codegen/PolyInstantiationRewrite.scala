package hkmc2
package codegen

import scala.collection.mutable.{LinkedHashMap, Map as MutMap}

import hkmc2.utils.*, shorthands.*
import utils.*

import hkmc2.codegen.flowAnalysis.*
import semantics.*
import syntax.Tree
import hkmc2.syntax.Fun



abstract class FlowAnalysisSolverResult:
  def hasWorkToDo: Bool
  def polyInstIds: Iterator[InstantiationId]
end FlowAnalysisSolverResult


type RewrittenFunDefn = (signature: FunDefn.Signature, body: Block, annotations: Ls[Annot])


abstract class PolyInstantiationRewrite(val constraintSolver: FlowConstraintSolver):

  
  // ====== the abstract members ======
  // the solvers driving this rewrite
  def solvers: Iterable[FlowAnalysisSolverResult]
  
  // the subclass's rewriter
  protected type Rewriter <: InstantiationRewriter
  
  // the rewriter for the program as seen from `instId`: in place if `refreshSymbolMappingForCopy` is `N`,
  // otherwise into a copy whose symbols are refreshed by the map
  def mkRewriter(instId: InstantiationId, refreshSymbolMappingForCopy: Opt[collection.Map[Symbol, Symbol]]): Rewriter
  
  // the rewriter for the main block, which may change fun defns in place
  def mkRootRewriter(rewrittenInPlace: Map[TermSymbol, RewrittenFunDefn]): Rewriter
  
  // definitions this rewrite introduces besides the specialized copies
  def otherNewFunDefns: Iterable[FunDefn]
  
  protected def retypedValues: collection.Map[(InstantiationId, ValueSymbol), ErasedValueType]
  protected def retypedReturns: collection.Map[(InstantiationId, TermSymbol), ErasedValueType]

  /** Physical parameters and result before propagating rewritten function types through value flow. */
  protected def functionLayout(inst: InstantiationId, fun: FunDefn): FunDefn.Signature = fun.signature
  protected def lambdaLayout(inst: InstantiationId, lam: Lambda): FunDefn.Signature =
    FunDefn.Signature(lam.params :: Nil, lam.signature)
  // ====== the abstract members ======
  
  
  val collector = constraintSolver.collector
  
  given tl: TraceLogger = constraintSolver.tl
  given fState: FlowAnalysis.State = constraintSolver.fState
  given eState: Elaborator.State = constraintSolver.eState
  given eCtx: Elaborator.Ctx = constraintSolver.collector.eCtx
  given pre: FlowPreAnalyzer = constraintSolver.preAnalyzer
  
  protected type Slot = (InstantiationId, Symbol)

  protected def changesClosureTypes: Bool = retypedValues.nonEmpty || retypedReturns.nonEmpty

  private lazy val closureSlots =
    if changesClosureTypes then propagateClosureTypes() else Map.empty[Slot, ErasedValueType]

  /** Propagate the current representation changes through higher-order bindings and function results.
    * A function flowing into a slot brings its own parameter and result types. Those slots can in turn
    * receive functions whose layout changes. Resolve these dependencies before binding fresh symbols.
    * Fusion can run this for the reference layout of its captures before publishing branch signatures.
    */
  protected def propagateClosureTypes(): collection.Map[Slot, ErasedValueType] =
    val sources = LinkedHashMap.empty[Slot, Ls[ProdStrat]]
    val declared = MutMap.empty[Slot, Opt[ErasedValueType]]
    def register(id: Slot, producers: Ls[ProdStrat], tpe: Opt[ErasedValueType]): Unit =
      if producers.exists(_.isInstanceOf[ProdFun]) then
        sources(id) = producers
        declared(id) = tpe
    for (sym, inst, v) <- collector.symbolFlows do sym match
      case f: TermSymbol if pre.res.funSymToFunDefn.contains(f) =>
        val fun = pre.res.funSymToFunDefn(f)
        val layout = functionLayout(inst, fun)
        if layout.params.sizeCompare(fun.params) == 0 then
          v.returnedProducers(fun).foreach(register(inst -> f, _, fun.signature.result.bodyType))
      case s: LocalVarSymbol => register(inst -> s, v.lowerBounds.toList, s.erasedType)
      case s: TermSymbol => register(inst -> s, v.lowerBounds.toList, s.erasedType)
      case _ => ()
    // Anonymous functions have no definition binding whose flow records their body result.
    val seen = scala.collection.mutable.Set.empty[ProdFun]
    def registerLambda(p: ProdFun): Unit = if seen.add(p) then p.exprId match
      case id: ResultId if p.instantiationId.isDefined =>
        val inst = p.concreteId.instId
        val lam = id.result match
          case lam: Lambda => lam
          case _ => lastWords("Expected a lambda producer")
        if lambdaLayout(inst, lam).result == lam.signature.result then
          val returns = p.res.producers
          register(inst -> id, returns, lam.bodyType)
          returns.foreach:
            case pf: ProdFun => registerLambda(pf)
            case _ => ()
      case _ => ()
    for cons <- constraintSolver.consFunsWithSrcs; case p: ProdFun <- cons.srcs do registerLambda(p)

    val updated = LinkedHashMap.empty[Slot, ErasedValueType]
    updated ++= retypedValues
    updated ++= retypedReturns
    def slot(inst: InstantiationId, sym: Symbol): Slot =
      val key = inst -> sym
      if sources.contains(key) || updated.contains(key) then key else Nil -> sym
    // A producer represents one physical list. Earlier lists have already been applied.
    def layoutOf(p: ProdFun)(read: Slot => Opt[ErasedValueType]): Opt[ErasedValueType] = p.instantiationId.flatMap: inst =>
      val (layout, applied, owner) = p.exprId match
        case (f: TermSymbol, idx: Int) => (functionLayout(inst, pre.res.funSymToFunDefn(f)), idx, f)
        case id: ResultId => id.result match
          case lam: Lambda => (lambdaLayout(inst, lam), 0, id)
          case _ => lastWords("Expected a lambda producer")
      val lists = layout.params.drop(applied).map: ps =>
        def tpe(p: Param) = read(slot(inst, p.sym)).orElse(p.sym.erasedType)
        ErasedParamList(ps.params.map(tpe), ps.restParam.map(tpe))
      val result = read(slot(inst, owner)).fold(layout.result)(t => layout.result.withBodyType(S(t)))
      Option.when(lists.nonEmpty)(ErasedClosureType(ErasedFuncSignature.Signature(lists, result)))
    def dependencies(id: Slot): Iterable[Slot] =
      val deps = scala.collection.mutable.LinkedHashSet.empty[Slot]
      sources(id).foreach:
        case p: ProdFun => layoutOf(p): key =>
          if sources.contains(key) then deps += key
          N
        case _ => ()
      deps
    def slotType(id: Slot)(functionType: ProdFun => Opt[ErasedValueType]): ErasedValueType =
      val types = sources(id).map:
        case p: ProdFun => functionType(p)
        case c: Ctor => updated.get(id).orElse(S(c.allocatedType))
        case _ => updated.get(id).orElse(declared(id))
      ErasedType.Union.mk(types.map(_.getOrElse(ErasedType.Unknown))).canonicalize
    for component <- SccAnalysis.sccsFrom(dependencies, sources.keysIterator) do
      def changed(id: Slot): Bool = sources(id).exists:
        case p: ProdFun =>
          val before = p.erasedType.map(_.canonicalize)
          layoutOf(p)(updated.get).exists(t => !before.contains(t.canonicalize))
        case _ => false
      if component.exists(changed) then
        val members = component.toSet
        // A recursive occurrence is a function reference. The callee at each application can recover
        // its precise entry point from the same solved flow, without constructing an infinite type.
        def read(key: Slot) = if members(key) then S(slotType(key)(_ => S(ErasedType.Function(S(false)))))
          else updated.get(key)
        val resolved = component.map(id => id -> slotType(id)(p => layoutOf(p)(read).orElse(p.erasedType)))
        updated ++= resolved
    updated

  protected lazy val retypedVariables: LinkedHashMap[(InstantiationId, ValueSymbol), ErasedValueType] =
    LinkedHashMap.from(closureSlots.iterator.collect:
      case ((inst, s: (VarSymbol | TempSymbol)), tpe) => (inst -> s) -> tpe
      case ((inst, s: TermSymbol), tpe) if !pre.res.funSymToFunDefn.contains(s) => (inst -> s) -> tpe)

  private def signatureWithClosureSlots(inst: InstantiationId, owner: Symbol, layout: FunDefn.Signature): FunDefn.Signature =
    val params = retypedParams(inst, layout.params)
    val result = closureSlots.get(inst -> owner).fold(layout.result)(tpe => layout.result.withBodyType(S(tpe)))
    if (params is layout.params) && result == layout.result then layout else FunDefn.Signature.fromParams(params, result)

  // Every instance of a function has a definition variable, including uncalled functions and getters.
  // Indexing their signatures by calls would miss changes to the values those functions return.
  protected lazy val rewrittenSignatures: LinkedHashMap[(InstantiationId, TermSymbol), FunDefn.Signature] =
    val res = LinkedHashMap.empty[(InstantiationId, TermSymbol), FunDefn.Signature]
    for
      case (fun: TermSymbol, inst, _) <- collector.symbolFlows
      original <- pre.res.funSymToFunDefn.get(fun)
      updated = signatureWithClosureSlots(inst, fun, functionLayout(inst, original))
      if updated isnt original.signature
    do res(inst -> fun) = updated
    res

  protected def lambdaSignatureAt(inst: InstantiationId, lam: Lambda): FunDefn.Signature =
    signatureWithClosureSlots(inst, lam.uid, lambdaLayout(inst, lam))

  /** What the function value `source` is called with once this rewrite has run. `signature` starts with the
    * parameter list that `source` stands for: a function producer stands for one parameter list of a definition,
    * whose earlier lists are already applied, or for the parameter list of a lambda. It is `N` when no function
    * signature describes the value. `rewritten` tells whether this rewrite changes that signature.
    */
  protected def calledSignature(source: ProdFun): (signature: Opt[ErasedFuncSignature], rewritten: Bool) =
    val instance = source.concreteId.instId
    source.exprId match
      case (fun: TermSymbol, list: Int) =>
        val current = signatureAt(instance, fun)
        val signature = current.erasure match
          case sig: ErasedFuncSignature => sig.afterLists(list)
          case _: ErasedGetterSignature => N
        (signature, current isnt pre.res.funSymToFunDefn(fun).signature)
      case lambda: ResultId => lambda.getResult match
        case lam: Lambda =>
          val signature = lambdaSignatureAt(instance, lam).erasure
          signature match
            case sig: ErasedFuncSignature => (S(sig), sig.canonicalize != lam.signature.canonicalize)
            case _: ErasedGetterSignature => lastWords("A lambda requires a parameter list")
        case other => lastWords(s"expected lambda result, got $other")
  
  /** The possible callees of a call whose callee is one of `sources`, with the signatures that those functions
    * have once this rewrite has run, and whether the rewrite changes one of them. A source
    * that is not a known function is an unknown callee.
    */
  protected def calleeAfterRewrite(sources: Iterable[ProdFun | MarkerProdStrat]): (callee: ErasedValueType, rewritten: Bool) =
    // The sources come from sets. Their order selects which of several equivalent signatures a call takes, so
    // it has to be the same in every run.
    val functions = sources.iterator.collect { case source: ProdFun => source }.toList.sortBy: source =>
      source.exprId match
        case (fun: TermSymbol, list: Int) => (fun.uid, list)
        case lambda: ResultId => (lambda.uid, 0)
    val called = functions.map(calledSignature)
    val known = called.map(_.signature.fold(ErasedType.Unknown: ErasedValueType)(ErasedClosureType(_)))
    val callees = if functions.sizeCompare(sources) == 0 then known else ErasedType.Unknown :: known
    (if callees.isEmpty then ErasedType.Unknown else ErasedType.Union.mk(callees), called.exists(_.rewritten))
  
  /** The signature that a call of `listCount` argument lists has once this rewrite has run, when its callee is
    * one of `sources`, and `N` when the rewrite changes none of them, so that the call keeps its signature.
    *
    * The signature of a call of a function value describes the functions that the call can reach, as lowering
    * knew them. This rewrite changes the parameters and results of some functions together with the arguments
    * that their callers pass, including through function values, and the flow analysis tells which functions
    * each of those calls reaches. Their rewritten signatures describe the call like the callees that resolution
    * found do in lowering: the call takes the signature that they share, and the dynamic signature when they
    * share none or when one of the sources is not a known function.
    */
  protected def rewrittenCallSignature(sources: Iterable[ProdFun | MarkerProdStrat], listCount: Int): Opt[ErasedFuncSignature] =
    val (callee, rewritten) = calleeAfterRewrite(sources)
    Option.when(rewritten)(callee.callSignature(listCount).getOrElse(ErasedFuncSignature.dynamic(listCount)))
  
  /** The function values that reach each application of a function value, which the call and the argument list
    * that it supplies identify. */
  private lazy val valueCallSources: collection.Map[ConcreteId[CallId], Ls[ProdFun | MarkerProdStrat]] =
    val res = LinkedHashMap.empty[ConcreteId[CallId], Ls[ProdFun | MarkerProdStrat]]
    for consFun <- constraintSolver.consFunsWithSrcs do
      res(consFun.concreteId) = res.getOrElse(consFun.concreteId, Nil) ::: consFun.srcs.toList
    res
  
  // Rewriters look these up for every call they keep, so index the root functions once.
  private lazy val inPlaceInstIds: Map[TermSymbol, InstantiationId] =
    collector.synthesizedInstIdToFunSym.iterator.map((instId, fun) => fun -> instId).toMap
  
  // the instantiation id where the original definition of a root function is rewritten in place
  protected final def inPlaceInstId(fun: TermSymbol): InstantiationId =
    inPlaceInstIds.getOrElse(fun, Nil)
  
  // The symbols that replace the retyped ones, grouped by the instance that binds them: every rewriter
  // and every planned signature reads the replacements of one instance.
  private lazy val sharedRetypedSymbols: collection.Map[InstantiationId, Map[ValueSymbol, ValueSymbol]] =
    val res = MutMap.empty[InstantiationId, Map[ValueSymbol, ValueSymbol]]
    for ((instId, sym), tpe) <- retypedVariables do
      res(instId) = res.getOrElse(instId, Map.empty) + (sym -> retypedSymbol(sym, tpe))
    res
  
  private def retypedSymbol(previous: Symbol, tpe: ErasedValueType): ValueSymbol = previous match
    case v: VarSymbol if v.erasedType.contains(tpe) => v
    case v: VarSymbol => SymbolRefresher.copyVarSymbol(v, S(tpe))
    case t: TempSymbol if t.erasedType.contains(tpe) => t
    case t: TempSymbol => SymbolRefresher.copyTempSymbol(t, S(tpe))
    case t: TermSymbol if t.irErasure.contains(tpe) => t
    case t: TermSymbol => SymbolRefresher.copyTermSymbol(t, t.owner, S(tpe))
    case _ => lastWords(s"cannot give $previous the erased type $tpe")
  
  // the replacements visible in one instance: those of the bindings it shares with every instance, and its own
  private def retypedSymbolsAt(instId: InstantiationId): Map[ValueSymbol, ValueSymbol] =
    val shared = sharedRetypedSymbols.getOrElse(Nil, Map.empty)
    if instId.isEmpty then shared else shared ++ sharedRetypedSymbols.getOrElse(instId, Map.empty)
  
  // Plan new parameter bindings together with their signature. Body rewriting uses the same
  // replacements; ordinary BlockTransformer parameter substitution only permits renaming.
  protected def retypedParams(instId: InstantiationId, params: Ls[LoweredParamList]): Ls[LoweredParamList] =
    val subst = SymbolRefresher.initSymbolSubst(Map.from[Symbol, Symbol](retypedSymbolsAt(instId)))
    def retype(p: Param): Param =
      val sym = subst.mapVarSym(p.sym)
      if sym is p.sym then p else p.copy(sym = sym)(p.toLoc).withSignTypeOf(p)
    params.mapConserve: pl =>
      val params2 = pl.params.mapConserve(retype)
      val rest2 = pl.restParam.mapConserve(retype)
      if (params2 is pl.params) && (rest2 is pl.restParam) then pl
      else LoweredParamList(pl.flags, params2, rest2)(pl.toLoc)
  
  protected def signatureAt(instId: InstantiationId, fun: TermSymbol): FunDefn.Signature =
    rewrittenSignatures.get(instId -> fun).orElse(rewrittenSignatures.get(Nil -> fun))
      .getOrElse(pre.res.funSymToFunDefn(fun).signature)
  
  final def apply(): Program =
    if !solvers.exists(_.hasWorkToDo) then pre.pgrm
    else pre.pgrm.mapMain(mkNewProgramBody)
  
  lazy val newPolyFnSyms : LinkedHashMap[InstantiationId, Map[TermSymbol, (BlockMemberSymbol, TermSymbol)]] =
    val res = LinkedHashMap.empty[InstantiationId, Map[TermSymbol, (BlockMemberSymbol, TermSymbol)]]
    def funSymsToBeCopiedAt(path: InstantiationId): Iterator[TermSymbol] =
      collector.synthesizedInstIdToFunSym.get(path) match
      case S(entry) => collector.funToScc(entry).iterator.filterNot(_ is entry)
      case N => collector.funToScc(path.last.getReferredFun.get).iterator
    for
      // a call into an instance whose types change needs a copy even where none of its code changes,
      // as the original definition keeps the original types
      instId <- solvers.iterator.flatMap(_.polyInstIds) ++ retypedVariables.keysIterator.map(_._1) ++ rewrittenSignatures.keysIterator.map(_._1)
      path <- instId.inits
      if path.nonEmpty && !res.contains(path)
      copied = funSymsToBeCopiedAt(path)
      if copied.nonEmpty
    do
      res(path) = copied
        .map: f =>
          val name = path.mkFunName + s"$$${f.nme}"
          f -> (
            new BlockMemberSymbol(name, Nil, true),
            new TermSymbol(Fun, N, Tree.Ident(name), S(signatureAt(path, f).erasure)))
        .toMap
    res
  end newPolyFnSyms
  
  private def mkNewProgramBody(main: Block): Block =
    
    val newPolyFuns =
      for
        (instId, funSymMap) <- newPolyFnSyms
        (referringFun, (bms, tSym)) <- funSymMap.toList.sortBy(_._1.uid)
      yield
        val original = pre.res.funSymToFunDefn(referringFun)
        val (signature, body, annotations) = mkCopyRewriter(instId, signatureAt(instId, referringFun).params, original.body, Map.empty).rewriteFunDefn(original)
        FunDefn(N, bms, tSym, signature, body)(original.configOverride, Annot.Private :: annotations)
    
    val newFuns = newPolyFuns ++ otherNewFunDefns
    
    val rewrittenInPlace = Map.from[TermSymbol, RewrittenFunDefn]:
      for (selfInstId, funSym) <- collector.synthesizedInstIdToFunSym yield
        funSym -> mkRewriter(selfInstId, N).rewriteFunDefn(pre.res.funSymToFunDefn(funSym))
    
    val newMainBody = Scoped(
      Set.from(newFuns.map(_.sym)),
      mkRootRewriter(rewrittenInPlace).applyBlock(main))
    
    newFuns.foldRight(newMainBody): (fdef, rest) =>
      Define(fdef, rest)
  
  end mkNewProgramBody
  
  // the rewriter of a copy of `params` and `body`, which maps symbol defined in `initMapping`
  // and refreshes symbols bound in `body` so that a copy never rebinds an original symbol
  protected final def mkCopyRewriter(instId: InstantiationId, params: Ls[LoweredParamList], body: Block, initMapping: Map[LocalVarSymbol, LocalVarSymbol]): Rewriter =
    val mapping = MutMap.from[Symbol, Symbol](initMapping)
    val walker = new SymbolRefresherWalker(mapping):
      override protected def functionSignature(fun: FunDefn): FunDefn.Signature = signatureAt(instId, fun.dSym)
    params.foreach(walker.refreshParamList)
    walker.applyBlock(body)
    for (sym, retyped) <- retypedSymbolsAt(instId).toList.sortBy(_._1.uid) do
      val tpe = retypedVariables.get(instId -> sym).orElse(retypedVariables.get(Nil -> sym)).get
      sym match
        case sym: LocalVarSymbol if initMapping.contains(sym) =>
          assert(initMapping(sym).erasedType.exists(_.canonicalize == tpe.canonicalize), s"$sym is mapped to ${initMapping(sym)}, which lacks its type $tpe")
        case _ => mapping.get(retyped).orElse(mapping.get(sym).map(retypedSymbol(_, tpe))).foreach: copied =>
          // A planned signature already binds the retyped parameter. References in the original
          // body still name its predecessor, so both must resolve to the same fresh binding.
          mapping(sym) = copied
    mkRewriter(instId, S(mapping))


  // rewrites the program as seen from one instantiation path `instId`: in place if `refreshSymbolMappingForCopy` is `N`,
  // otherwise into a copy whose symbols are refreshed by the map
  // helps subclass compute the symbol for the instantiated fun defns
  // A definition rewritten in place keeps its symbol, including when its signature changes (see `TermSymbol.irErasure`).
  protected abstract class InstantiationRewriter(val instId: InstantiationId, val refreshSymbolMappingForCopy: Opt[collection.Map[Symbol, Symbol]])
    extends SymbolMapTransformer(
      Map.from[Symbol, Symbol](retypedSymbolsAt(instId)) ++ refreshSymbolMappingForCopy.getOrElse(Map.empty)):
    
    def rewriteFunDefn(fun: FunDefn): RewrittenFunDefn

    // The signature planned for the definition that a reference to `f` reaches when this rewrite keeps
    // the reference, ie when the instance it denotes has no copy and remains the original definition.
    protected def signatureInPlace(f: TermSymbol): FunDefn.Signature =
      signatureAt(if pre.res.rootFunDefns.contains(f) then inPlaceInstId(f) else instId, f)

    override def applyLam(lam: Lambda): Lambda =
      val signature = lambdaSignatureAt(instId, lam)
      val params = applyParamList(signature.params.head)
      val body = applyFunBodyLikeBlock(lam.body)
      if (params is lam.params) && (body is lam.body) && signature.result.bodyType == lam.bodyType then lam
      else Lambda(params, body)(signature.result.bodyType, lam.annot, lam.toLoc)
    
    extension (resId: ResultId) def concreteId = ConcreteId(resId, instId)
    
    /** `rewritten`, the result of rewriting the call `original`, with a signature that holds after this rewrite
      * (see `rewrittenCallSignature`). A call of a definition takes the signature that the definition publishes,
      * once the rewritten definition has been attached. Only the callee of the first argument list has function values
      * as its sources: the later lists of a call apply the functions that it returns.
      */
    protected def afterRewrite(original: Call, rewritten: Result): Result = rewritten match
      case call: Call if call.argss.nonEmpty && Call.publishedSignature(call.fun).isEmpty =>
        valueCallSources.get(ConcreteId((original.uid, 0), instId))
          .flatMap(rewrittenCallSignature(_, call.argss.length))
          .fold(call): signature =>
            val callee = call.fun.asCallee(signature, call.argss.length)
            if callee is call.fun then call else call.copy(fun = callee)(call.metadata, call.toLoc)
      case _ => rewritten
    
    override def applyResult(r: Result)(k: Result => Block): Block = r match
      case call: Call => super.applyResult(call)(rewritten => k(afterRewrite(call, rewritten)))
      case _ => super.applyResult(r)(k)
    
    private def newRefId(refId: ResultId, refSym: TermSymbol): InstantiationId =
      instId match
      case Nil => refId :: Nil
      case pathTo :+ called =>
        val lastRefedSymbol = called.getReferredFun.get
        val funToSccRepMap = collector.funToSccRep
        (funToSccRepMap(lastRefedSymbol), funToSccRepMap(refSym)) match
          case (S(a), S(b)) if a is b => instId
          case _ => instId :+ refId
      case _ => lastWords(s"newRefId: impossible InstantiationId shape $instId")
    
    object PolyFnRef:
      def unapply(p: Path): Opt[Value.MemberRef] = p match
        case ref@FunRef(f, _) =>
          val path = newRefId(ref.uid, f)
          for
            newSymsMap <- newPolyFnSyms.get(path)
            (bms, tSym) <- newSymsMap.get(f).orElse:
              if collector.synthesizedInstIdToFunSym.get(path).contains(f) then N
              else lastWords(s"no copy of ${f.nme} at an instantiation path of its group")
          yield
            bms.asMemberRef(tSym)
        case _ => N
  
  end InstantiationRewriter

end PolyInstantiationRewrite
