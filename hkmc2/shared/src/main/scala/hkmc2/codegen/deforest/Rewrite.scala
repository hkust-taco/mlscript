package hkmc2
package codegen
package deforest

import utils.*
import hkmc2.utils.*, shorthands.*
import semantics.*
import syntax.Tree
import scala.collection.mutable.{Set as MutSet, Map as MutMap, LinkedHashMap, LinkedHashSet, Buffer}
import hkmc2.syntax.Fun
import hkmc2.codegen.flowAnalysis.*



class DeforestRewriter(val solver: DeforestFusionSolver, additionalTopLevelSymbols: Set[LocalVarSymbol])(using Raise, Elaborator.Ctx, Config)
  extends PolyInstantiationRewrite(solver.constraintSolver):
  
  type MatchOrLabelId = ResultSite | LabelSymbol
  /** Identifies the specialized branch function for a match and a constructor. */
  type BranchId = CtorDtorInstance -> CtorCls
  type LabelId = LabelSymbol -> InstantiationPath.Absolute
  type RestFunId = CtorDtorInstance | LabelId
  
  extension (restFunId: RestFunId) def withoutInstPath: MatchOrLabelId =
    restFunId match
    case SiteInstance(site, instPath) => site
    case l: LabelId => l._1
  extension (restFunId: RestFunId) def getInstPath = restFunId match
    case SiteInstance(site, instPath) => instPath
    case l: LabelId => l._2
  extension (matchOrLabelId: MatchOrLabelId) def withInstPath(instPath: InstantiationPath.Absolute): RestFunId =
    matchOrLabelId match
    case l: LabelSymbol => l -> instPath
    case scrutSite: ResultSite => SiteInstance(scrutSite, instPath)
  extension (vs: Ls[VarSymbol]) def asParamList: LoweredParamList =
    LoweredParamList(ParamListFlags.empty, vs.map(Param.simple), N)(N)
  extension (c: CtorCls) def ctorClsName: String = c match
    case cls: ClassLikeSymbol => cls.nme
    case n: Int => s"tup$n"
  extension (f: SelField) def fieldName: String = f match
    case tSym: TermSymbol => tSym.nme
    case n: Int => n.toString

  private def getParentLabelOrMatchesAndRestBefore(
    matchOrLabelId: MatchOrLabelId
  ): (Iterator[Label | Match], Block) =
    val ctx = matchOrLabelId match
      case label: LabelSymbol => pre.res.labelSymToCtxOfLabel(label)
      case dtorSite: ResultSite => pre.res.matchScrutToCtxOfMatch(dtorSite)
    val simpleRest = matchOrLabelId match
      case label: LabelSymbol => pre.res.labelSymToLabelBlk(label).rest
      case dtorSite: ResultSite => pre.res.matchScrutToMatchBlock(dtorSite).rest
    def it = ctx.iterator
      .takeWhile:
        case _: (pre.InCtx.Fn | pre.InCtx.ModCtor | pre.InCtx.Cls | pre.InCtx.ClsPreCtor | pre.InCtx.ClsCtor | pre.InCtx.TopLvl) => false
        case _ => true
      .collect:
        case pre.InCtx.LblBody(l) => l
        case pre.InCtx.MtchBody(m, _) => m
        case pre.InCtx.BegnBody(b) => b
    val blockUntilParent = it
      .takeWhile(_.isInstanceOf[Begin])
      .collect:
        case b: Begin => b.rest
      .foldLeft(simpleRest)(Begin.apply)
    val parents = it
      .collect:
        case l: Label => l
        case m: Match => m
      .asInstanceOf[Iterator[Label | Match]]
    parents -> blockUntilParent

  private val PrivateModifier = Annot.Modifier(syntax.Keyword.`private`)(N)
  private val AffineAnnotForBranchFns = Annot.Affine(1)(N)
  
  val branchSelSyms = MutMap.empty[CtorDtorInstance, VarSymbol]
  // branch fun params for fields (which share the same symbol in `branchSelSyms`)
  val branchFunParamFieldSyms = MutMap.empty[BranchId, Ls[VarSymbol]]
  val ctorWhichBranch = MutMap.empty[CtorDtorInstance, BranchId]
  
  // Symbols of branch functions
  // the content of those functions should be
  // `<computation of the branch>; return match_rest(...)`
  val branchFunSyms = LinkedHashMap.empty[BranchId, (BlockMemberSymbol, TermSymbol)]
  
  // Symbols of rest functions for relevant matches or labels.
  // 1) Matches that will be fused or
  // 2) Matches or Labels that properly nest other fusing matches
  // should get their "rest"s extracted as functions,
  // and the content of those functions should be
  // `<computation of rests up to a parent>; return parent_rest(...)`
  val restFunSyms = LinkedHashMap.empty[RestFunId, (BlockMemberSymbol, TermSymbol)]
  
  // original bodies of a branch
  val branchOriginalBodies = MutMap.empty[ResultSite -> CtorCls, Block]
  // original rest function bodies and their parent matches (if any)
  val restOriginalBodiesAndParentRest = MutMap.empty[MatchOrLabelId, Block -> Opt[MatchOrLabelId]]
  
  // compute new symbols for branch body functions and rest functions
  locally {
    for case (ctor, finalDest) <- solver.finalCtorDests do
      finalDest match
      case FinalDestSel(dtors, field) => ()
      case FinalDestMatch(dest, sels) =>
        val ctorInfo = solver.fusingCtorInfo(ctor)
        // create branch sel syms
        val fieldSym = MutMap.empty[SelField, VarSymbol]
        for sel <- sels.toList.sortBy(_._1.uid) do
          branchSelSyms.getOrElseUpdate(
            sel,
            locally:
              val selInfo = solver.fusingDtorInfo(sel).asInstanceOf[FieldSel]
              val clsNme = selInfo.selectsFrom.ctorClsName
              fieldSym.getOrElseUpdate(
                selInfo.field,
                new VarSymbol(
                  Tree.Ident(s"${clsNme}_${selInfo.field.fieldName}"),
                  erasedType = selInfo.field.erasedFieldType, mut = false))
          )
        
        // ctor dest branch function computations
        val whichBranch = ctorInfo.ctor
        val whichBranchPreBody =
          solver.selectedBranch(ctorInfo.ctor, dest).getOrElse:
            lastWords("Fusion requires a statically determined match branch")
        val destBranchId: BranchId = dest -> whichBranch
        // identify the dest branchid for a ctor
        ctorWhichBranch(ctor) = destBranchId
        // compute the function symbols for branch funs
        // Two constructors can select the same default arm but pass different fields to it.
        // Each constructor therefore needs its own branch function.
        branchFunSyms.getOrElseUpdate(
          destBranchId,
          locally:
            val branchName = s"_${whichBranch.ctorClsName}"
            val scrutName = dest._1.getReferredSym.nme
            val branchFnNme = s"${dest.instantiationPath.mkFunName}$$$scrutName$branchName"
            new BlockMemberSymbol(branchFnNme, Nil, true)
            -> new TermSymbol(Fun, N, Tree.Ident(branchFnNme))
        )
        // compute the function parameters corresponding to ctor fields of branch funs
        branchFunParamFieldSyms.getOrElseUpdate(
          destBranchId,
          locally:
            val completeArgs: Ls[SelField] = ctorInfo.args.unzip._1
            val selsInfos: Map[SelField, CtorDtorInstance] = sels
              .iterator
              .map: sel =>
                solver.fusingDtorInfo(sel).asInstanceOf[FieldSel].field -> sel
              .toMap
            completeArgs.map: selField =>
              selsInfos.get(selField) match
              case Some(selInstance) => branchSelSyms(selInstance)
              case None => VarSymbol(Tree.Ident(s"_${selField.fieldName}"), erasedType = selField.erasedFieldType, mut = false)
        )
        
        val (parents, _) = getParentLabelOrMatchesAndRestBefore(dest.site)
        for needRest <- Iterator.single(pre.res.matchScrutToMatchBlock(dest._1)) ++ parents do
          val (matchOrLabelId, nme): MatchOrLabelId -> Str = needRest match
            case Match(scrut, arms, dflt, rest) => scrut.site -> scrut.site.getReferredSym.nme
            case Label(label, loop, body, rest) => label -> label.nme
          val restFunId = matchOrLabelId.withInstPath(dest.instantiationPath)
          restFunSyms.getOrElseUpdate(
            restFunId,
            locally:
              val restFunName = dest.instantiationPath.mkFunName + s"$$${nme}_rest"
              new BlockMemberSymbol(restFunName, Nil, true)
              -> new TermSymbol(Fun, N, Tree.Ident(restFunName))
          )
          val (ps, restBeforeParent) = getParentLabelOrMatchesAndRestBefore(matchOrLabelId)
          restOriginalBodiesAndParentRest.getOrElseUpdate(
            matchOrLabelId,
            restBeforeParent
            -> ps.nextOption().map:
              case Match(scrut, arms, dflt, rest) => scrut.site
              case Label(label, loop, body, rest) => label
          )
        
        // compute the complete deforestable branch body of a fusing match
        branchOriginalBodies.getOrElseUpdate(
          dest._1 -> whichBranch,
          whichBranchPreBody
        )
  }
  
  // compute free vars after we know new symbols
  val dtorBranchFnFvs = MutMap.empty[CtorDtorInstance, Ls[LocalVarSymbol]]
  val restFnFvs = MutMap.empty[RestFunId, Ls[LocalVarSymbol]]
  locally {
    val allBranchesOfDtor = branchFunSyms.keys.groupBy(_._1)
    extension (b: Block)
      // ctx should be the branch fun parameters corresponding to ctor fields 
      def deforestFreeVars(
        ctx: collection.Set[LocalVarSymbol],
        instPath: InstantiationPath.Absolute
      ): LinkedHashSet[LocalVarSymbol] =
        val traverser = new FreeVarTraverser(ctx, instPath)
        traverser.applyBlock(b)
        traverser.freeVars
        
    class FreeVarTraverser(ctx: collection.Set[LocalVarSymbol], instPath: InstantiationPath.Absolute) extends BlockTraverser:
      extension (site: ResultSite) def instance = SiteInstance(site, instPath)
      val inCtx = MutSet.from[LocalVarSymbol]:
        ctx
        ++ (eState.runtimeSymbol :: Nil : Ls[LocalVarSymbol])
        ++ pre.pgrm.main.match
          case Scoped(syms, _) => syms.iterator.collect{case s: LocalVarSymbol => s}
          case _ => Nil
        // for diff tests
        ++ additionalTopLevelSymbols
      val freeVars = LinkedHashSet.empty[LocalVarSymbol]
      
      private def handleTrackableSel(s: Result) =
        val toBeSubstSymbol = branchSelSyms(s.site.instance)
        if !inCtx(toBeSubstSymbol) then freeVars.add(toBeSubstSymbol)
      
      override def applyValue(v: Value): Unit =
        v match
        case Value.SimpleRef(l) =>
          l match
          case l: LocalVarSymbol => if !inCtx(l) then freeVars.add(l)
          case _: BuiltinSymbol => super.applyValue(v)
        case _ => super.applyValue(v)
      
      override def applyResult(r: Result): Unit =
        r match
        case s@TrackableSelect(_, _, _) if branchSelSyms.isDefinedAt(s.site.instance) =>
          handleTrackableSel(s)
        case Lambda(params, body) =>
          for p <- params.allParams do inCtx.add(p.sym)
          applyBlock(body)
          for p <- params.allParams do inCtx.remove(p.sym)
        case _ => super.applyResult(r)
      
      override def applyPath(p: Path): Unit =
        p match
        case s@TrackableSelect(_, _, _) if branchSelSyms.isDefinedAt(s.site.instance) =>
          handleTrackableSel(s)
        case _ => super.applyPath(p)
      
      override def applyBlock(b: Block): Unit =
        b match
        case m: Match if solver.finalDtorSrcs.isDefinedAt(m.scrut.site.instance) =>
          for
            fv <- fvsForDtor(m.scrut.site.instance)
            if !inCtx(fv)
          do freeVars.add(fv)
          super.applyPath(m.scrut)
        case Assign(lhs: LocalVarSymbol, rhs, rest) =>
          if !inCtx(lhs) then freeVars.add(lhs)
          applyResult(rhs)
          applyBlock(rest)
        case Scoped(syms, body) =>
          for case s: LocalVarSymbol <- syms do inCtx.add(s)
          applyBlock(body)
          for case s: LocalVarSymbol <- syms do inCtx.remove(s)
        case _ => super.applyBlock(b)
      
      override def applyDefn(defn: Defn): Unit =
        softAssert(false, s"deforestation copying the definition ${defn.sym.nme}")
    end FreeVarTraverser
    
    def fvsForDtor(dtorInstance: CtorDtorInstance): Ls[LocalVarSymbol] =
      dtorBranchFnFvs.get(dtorInstance) match
      case Some(fvs) => fvs
      case None =>
        val fvsOfBranches = LinkedHashSet.empty[LocalVarSymbol]
        for branchId <- allBranchesOfDtor(dtorInstance) do
          fvsOfBranches.addAll:
            branchOriginalBodies(branchId._1._1 -> branchId._2)
              .deforestFreeVars(
                branchFunParamFieldSyms(branchId).toSet,
                branchId._1._2)
        val fvsOfRest = fvsForRest(dtorInstance)
        val fvs = fvsOfBranches.addAll(fvsOfRest).toList
        dtorBranchFnFvs(dtorInstance) = fvs
        fvs
    
    def fvsForRest(restFunId: RestFunId): Ls[LocalVarSymbol] =
      restFnFvs.get(restFunId) match
      case Some(fvs) => fvs
      case None =>
        val instPath = restFunId.getInstPath
        val (restBody, parentRest) = restOriginalBodiesAndParentRest(restFunId.withoutInstPath)
        val fvOfRestBody = restBody.deforestFreeVars(Set.empty, restFunId.getInstPath)
        val fvOfRestParent = parentRest.fold(List.empty)(pr => fvsForRest(pr.withInstPath(instPath)))
        val fvs = (fvOfRestBody.iterator ++ fvOfRestParent.iterator.filterNot(fvOfRestBody)).toList
        restFnFvs(restFunId) = fvs
        fvs
    
    allBranchesOfDtor.keysIterator.foreach(fvsForDtor)
  }

  private def captureParams(fvs: Ls[LocalVarSymbol]): LoweredParamList =
    // Parameters replace the extracted body's free variables. Preserve each variable's erased type
    // and mutability so the body's reads and assignments remain valid.
    fvs.map(s => new VarSymbol(Tree.Ident(s"fv_${s.nme}"), erasedType = s.erasedType, mut = s.mut)).asParamList
  
  // Each extracted branch function takes constructor fields in its first parameter list and captured
  // variables in its second. Initialize its signature before rewriting calls so that applying the
  // field arguments alone has type Function.
  private val branchSignatures = branchFunSyms.map: (branchId, syms) =>
    val signature = FunDefn.Signature.fromParams(
      branchFunParamFieldSyms(branchId).asParamList :: captureParams(dtorBranchFnFvs(branchId._1)) :: Nil,
      ErasedResult.Direct(N))
    syms._2.initializeErasure(S(signature.erasure))
    branchId -> signature
  private val restSignatures = restFunSyms.map: (restId, syms) =>
    val signature = FunDefn.Signature.fromParams(captureParams(restFnFvs(restId)) :: Nil, ErasedResult.Direct(N))
    syms._2.initializeErasure(S(signature.erasure))
    restId -> signature
  
  // Rewrites the program under a specific instantiation path
  // from the polymorphic analysis
  protected class Rewriter(instPath: InstantiationPath.Absolute, refreshSymbolMappingForCopy: Opt[collection.Map[Symbol, Symbol]]) extends InstantiationRewriter(instPath, refreshSymbolMappingForCopy):
    
    private var returnType: Opt[ErasedValueType] = N
    private def returningInto[A](tpe: Opt[ErasedValueType])(rewrite: => A): A =
      val enclosing = returnType
      returnType = tpe
      try rewrite finally returnType = enclosing
    
    override def rewriteFunDefn(fun: FunDefn): RewrittenFunDefn =
      val body = returningInto(fun.signature.result.bodyType)(applyBlock(fun.body))
      val params = fun.params.mapConserve(applyParamList)
      val signature = if params is fun.params then fun.signature else fun.signature.copy(params = params)
      (signature, body, fun.annotations)
    
    override def applyFunDefn(fun: FunDefn): FunDefn =
      returningInto(fun.signature.result.bodyType)(super.applyFunDefn(fun))
    
    // Fusion replaces a returned value with a call whose result type is unknown. Preserve
    // the original function's return type by coercing the call's result.
    private def returnCall(call: Result): Block = Return(returnType.fold(call)(call.coerceTo(_, N)))
    
    // calls `fun` with possibly remapped `args`
    def mkCall(fun: Path, args: Ls[LocalVarSymbol])(k: Result => Block): Block =
      applyArgs(args.map(s => Arg(N, s.asPath))): args2 =>
        k(Call(fun, args2 ne_:: Nil)(CallMetadata.defaultMlsFun, N))
    
    override def applyResult(r: Result)(k: Result => Block): Block =
      r match
      case s@TrackableSelect(from, _, _) =>
        if branchSelSyms.isDefinedAt(s.site.instance) then
          k(branchSelSyms(s.site.instance).subst.asSimpleRef)
        else if solver.finalDtorSrcs.contains(s.site.instance) then
          applyPath(from)(k)
        else
          super.applyResult(r)(k)
      case ctor@CtorProducer(cls, args, _) =>
        def mkCtorFieldSyms(ctorInstance: CtorDtorInstance): Ls[TempSymbol] =
          val ctorInfo = solver.fusingCtorInfo(ctorInstance)
          val clsNme = ctorInfo.ctor.ctorClsName
          ctorInfo.args.unzip._1.map: f =>
            new TempSymbol(N, initErasedType = f.erasedFieldType, s"${clsNme}_${f.fieldName}")
        end mkCtorFieldSyms
        
        solver.finalCtorDests.get(ctor.site.instance) match
        case None => super.applyResult(ctor)(k)
        case Some(FinalDestSel(_, field)) =>
          val ctorInfo = solver.fusingCtorInfo(ctor.site.instance)
          val idx = ctorInfo.args.unzip._1.indexOf(field)
          val fieldSyms = mkCtorFieldSyms(ctor.site.instance)
          args.zip(fieldSyms).foldRight(k(fieldSyms(idx).asSimpleRef)):
            case (Arg(N, a) -> s, rest) =>
              applyPath(a): fusedField =>
                Scoped(Set.single(s), Assign(s, fusedField, rest))
            case _ => TODO("spread args are not supported")
        case Some(_: FinalDestMatch) =>
          val fieldSyms = mkCtorFieldSyms(ctor.site.instance)
          val (branchFunBms, branchFunTSym) = branchFunSyms(ctorWhichBranch(ctor.site.instance))
          args.zip(fieldSyms).foldRight(mkCall(branchFunBms.asMemberRef(branchFunTSym), fieldSyms)(k)):
            case (Arg(N, a) -> fieldSym, rest) =>
              applyPath(a): fusedField =>
                Scoped(Set.single(fieldSym), Assign(fieldSym, fusedField, rest))
            case _ => TODO("spread args are not supported")
      case _ => super.applyResult(r)(k)
    
    override def applyPath(p: Path)(k: Path => Block): Block =
      p match
      case PolyFnRef(specializedRef) => k(specializedRef)
      case ctor@CtorProducer(_, args, _) if solver.finalCtorDests.isDefinedAt(ctor.site.instance) =>
        assert(args.isEmpty)
        val (branchFunBms, branchFunTSym) = branchFunSyms(ctorWhichBranch(ctor.site.instance))
        mkCall(branchFunBms.asMemberRef(branchFunTSym), Nil): callBranchFun =>
          val lambdaSym = new TempSymbol(N, initErasedType = callBranchFun.erasedType, "deforest$lam")
          Scoped(
            Set.single(lambdaSym),
            Assign(
              lambdaSym,
              callBranchFun,
              k(lambdaSym.asSimpleRef)
          ))
      case s@TrackableSelect(from, _, _) =>
        if branchSelSyms.isDefinedAt(s.site.instance) then
          k(branchSelSyms(s.site.instance).subst.asSimpleRef)
        else if solver.finalDtorSrcs.contains(s.site.instance) then
          applyPath(from)(k)
        else
          super.applyPath(s)(k)
      case _ => super.applyPath(p)(k)
    
    // a free block member symbol of an extracted part becomes an `fv_` parameter, which needs a different node
    override def applyValue(v: Value)(k: Value => Block): Block = v match
      case Value.This(l) if refreshSymbolMappingForCopy.isDefined =>
        pre.res.modSymToBms.get(l) match
        case S(bms) => k(bms.asMemberRef(l.asMod.get))
        case N => super.applyValue(v)(k)
      case _ => super.applyValue(v)(k)
      
    override def applyBlock(b: Block): Block =
      b match
      case m@Match(scrut, _, _, _) if solver.finalDtorSrcs.isDefinedAt(scrut.site.instance) =>
        applyPath(scrut): newScrut =>
          mkCall(newScrut, dtorBranchFnFvs(scrut.site.instance))(returnCall)
      case Break(label) =>
        val labelRestFunId = label.withInstPath(instPath)
        restFunSyms.get(labelRestFunId) match
        case None => super.applyBlock(b)
        case Some((bms, tSym)) =>
          mkCall(bms.asMemberRef(tSym), restFnFvs(labelRestFunId))(returnCall)
      // copying a definition would need fresh symbols for it; lifting removes the nested ones beforehand
      case Define(defn, _) if refreshSymbolMappingForCopy.isDefined =>
        softAssert(false, s"deforestation copying the definition ${defn.sym.nme}")
        b
      case Label(sym, true, _, _) if refreshSymbolMappingForCopy.isDefined =>
        softAssert(false, s"unsupported loop $sym during rewriting")
        b
      case Continue(sym) if refreshSymbolMappingForCopy.isDefined =>
        softAssert(false, s"unsupported `continue` to $sym during rewriting")
        b
      case _ => super.applyBlock(b)
  end Rewriter
  

  
  // ====== start: implements the abstract members of `PolyInstantiationRewrite` ======
  def solvers: Iterable[FlowAnalysisSolverResult] = solver :: Nil
  
  val rewrittenSignatures: Map[(InstantiationPath.Absolute, TermSymbol), FunDefn.Signature] = Map.empty
  
  def mkRewriter(instPath: InstantiationPath.Absolute, refreshSymbolMappingForCopy: Opt[collection.Map[Symbol, Symbol]]) = new Rewriter(instPath, refreshSymbolMappingForCopy)
  
  def otherNewFunDefns: Iterable[FunDefn] =
    
    // the rewriter of an extracted part (branch body functions and match rest functions),
    // whose free variables `fvs` become the `fv_` parameters it returns
    def mkExtractedBodyRewriter(instPath: InstantiationPath.Absolute, body: Block, fvs: Ls[LocalVarSymbol],
        signature: FunDefn.Signature): Rewriter =
      val fvParams = signature.params.last.paramSyms
      mkCopyRewriter(instPath, Nil, body, Map.from(fvs.iterator.zip(fvParams)))
  
    // Functions for fused match branches; each runs one arm and then its rest
    val newBranchFuns =
      for (branchId@(dtorInstance, whichBranch), (bms, tSym)) <- branchFunSyms yield
        val instPath = dtorInstance.getInstPath
        val ogBody = branchOriginalBodies(dtorInstance.site -> whichBranch)
        val (restFunBms, restFunTSym) = restFunSyms(dtorInstance)
        val signature = branchSignatures(branchId)
        val rewriter = mkExtractedBodyRewriter(instPath, ogBody, dtorBranchFnFvs(branchId._1), signature)
        val actualBody = Begin(
          rewriter.applyBlock(ogBody),
          rewriter.mkCall(restFunBms.asMemberRef(restFunTSym), restFnFvs(dtorInstance))(Return(_)))
        FunDefn(N, bms, tSym, signature, actualBody)(N, AffineAnnotForBranchFns :: PrivateModifier :: Nil)
    end newBranchFuns
    
    // Continuation functions for the code after fused matches or labels
    val newRestFuns =
      for (restFunId, (bms, tsym)) <- restFunSyms yield
        val instPath = restFunId.getInstPath
        val (ogBody, parent) = restOriginalBodiesAndParentRest(restFunId.withoutInstPath)
        val signature = restSignatures(restFunId)
        val rewriter = mkExtractedBodyRewriter(instPath, ogBody, restFnFvs(restFunId), signature)
        val transformedOgBody = rewriter.applyBlock(ogBody)
        val actualBody = parent match
          case Some(parentRestId) =>
            val parentRestFunId = parentRestId.withInstPath(instPath)
            val (parentFunBms, parentFunTSym) = restFunSyms(parentRestFunId)
            val parentFunFvs = restFnFvs(parentRestFunId)
            Begin(
              transformedOgBody,
              rewriter.mkCall(parentFunBms.asMemberRef(parentFunTSym), parentFunFvs)(Return(_)))
          case None =>
            Begin(transformedOgBody, Return(Value.Lit(Tree.UnitLit(true))(N)))
        FunDefn(N, bms, tsym, signature, actualBody)(N, PrivateModifier :: Nil)
    end newRestFuns
    
    newBranchFuns ++ newRestFuns
    
  end otherNewFunDefns
  
  def mkRootRewriter(rewrittenInPlace: Map[TermSymbol, RewrittenFunDefn]) =
    new Rewriter(InstantiationPath.Absolute(Nil), N):
      override def applyFunDefn(fun: FunDefn): FunDefn =
        rewrittenInPlace.get(fun.dSym) match
          case Some((signature, rewrittenBody, _)) =>
            // deforest never changes fun params in place
            assert(signature is fun.signature)
            fun.withBody(rewrittenBody)
          case None => super.applyFunDefn(fun)
  // ====== end: implements the abstract members of `PolyInstantiationRewrite` ======
end DeforestRewriter
