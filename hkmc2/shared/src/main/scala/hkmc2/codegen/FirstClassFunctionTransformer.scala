package hkmc2
package codegen

import hkmc2.utils.*, shorthands.*
import utils.*
import semantics.*
import syntax.Tree
import semantics.Elaborator.State
import hkmc2.Message.MessageContext

import collection.mutable.HashMap


class FirstClassFunctionTransformer
      (using State, Raise, DebugPrinter)
    extends BlockTransformer(new SymbolSubst):
  // Anonymous lambdas' parameter lists cannot be retrieved from the term symbol
  private val funDefns = HashMap.empty[BlockMemberSymbol, FunDefn] 
  private def collectFunctions(block: Block): Unit =
    new BlockTraverser:
      applyBlock(block)
      override def applyFunDefn(fun: FunDefn) =
        funDefns += (fun.sym -> fun)
        super.applyFunDefn(fun)
    ()

  private def generateFCFunctionClass(p: Path, params: LoweredParamList, method: Bool) =
    val clsSym = ClassSymbol(
      syntax.Tree.DummyTypeDef(syntax.Cls),
      syntax.Tree.Ident("Function$")
    )
    val defSym = new BlockMemberSymbol("Function$", Nil, false)
    // Each wrapper binds its own parameters, even when several wrappers forward to the same method.
    def fresh(p: Param): Param =
      p.copy(sym = SymbolRefresher.copyVarSymbol(p.sym, p.sym.erasedType))(p.toLoc).withSignTypeOf(p)
    val wrapperParams = params.copy(params = params.params.map(fresh), restParam = params.restParam.map(fresh))(params.toLoc)
    val forwarding = OptionalParams.forwarding(wrapperParams, fixedArity = false)
    val receiver = Param.simple(VarSymbol(Tree.Ident("thisArg"), erasedType = N, mut = false))
    val signature = forwarding.params.copy(params = receiver :: forwarding.params.params)(params.toLoc)
    // A detached method uses the receiver supplied by its caller. A lexical function
    // has no dynamic receiver and keeps its direct call edge for lifting.
    val (callee, args) =
      if method then (p.selSN("call"), receiver.sym.asSimpleRef.asArg :: forwarding.args)
      else (p, forwarding.args)
    val callDef = FunDefn.withFreshSymbol(Some(clsSym), new BlockMemberSymbol("call", Nil, true), signature :: Nil, N,
      Return(Call(callee, args ne_:: Nil)(CallMetadata.defaultMlsFun, N)))(N, annotations = Nil)
    ClsLikeDefn(None, clsSym, defSym, None, syntax.Cls, None, Nil,
      Some(State.runtimeSymbol.asSimpleRef.sel(State.callableSymbol)),
      callDef :: Nil, Nil, Nil, Assign.discard(
        Call(State.builtinOpsMap("super").asSimpleRef, Nil ne_:: Nil)(CallMetadata.defaultFun, N),
        End()), End(), None, None, None, methodKeys = Map.empty)(N, annotations = Nil)

  private def getParamList(l: BlockMemberSymbol): Option[LoweredParamList] = funDefns.get(l) match
    case Some(fd) => fd.params.headOption
    case _ => l.tsym.flatMap(getParamList)

  private def getParamList(ts: TermSymbol): Option[LoweredParamList] =
    ts.irFunDefn.flatMap(_.params.headOption).orElse:
      // FIXME: remove this fallback once imported functions have their `irFunDefn` properly linked.
      ts.defn.collectFirst:
        case td @ TermDefinition(k = syntax.Fun) if td.physicalParams.nonEmpty =>
          LoweredParamList.callingConvention(td.physicalParams.head)
  
  private def isGetter(l: BlockMemberSymbol): Bool = funDefns.get(l) match
    case Some(fd) => fd.params.isEmpty
    case _ => l.tsym.exists(isGetter)
  
  private def isGetter(ts: TermSymbol): Bool =
    ts.irFunDefn.exists(_.params.isEmpty) ||
      // FIXME: remove this fallback once imported functions have their `irFunDefn` properly linked.
      ts.defn.exists:
        case td @ TermDefinition(k = syntax.Fun) => td.physicalParams.isEmpty
        case _ => false
  
  private def etaExpandPath(p: Path, params: LoweredParamList, method: Bool)(k: Path => Block): Block =
    val clsDef = generateFCFunctionClass(p, params, method)
    val tmp = new TempSymbol(None, initErasedType = S(ErasedType.ValueLike(rsc = S(false), clsDef.isym.asClsOrMod.get)))
    val cls = clsDef.sym.asMemberRef(clsDef.isym)
    Scoped(Set(clsDef.sym, tmp), Define(clsDef, Assign(tmp, Instantiate(false, cls, Nil :: Nil)(InstantiateMetadata.empty, p.toLoc), k(tmp.asSimpleRef.withLoc(p.toLoc)))))
  
  override def applyPath(p: Path)(k: Path => Block): Block = p match
    // A parameterized class exposes a callable constructor carrying the class in
    // its `.class` property. A wrapper would lose that property on stored values.
    case _ if p.targetSymbol.exists(_.isInstanceOf[ClassCtorSymbol]) => k(p)
    case ref @ Value.MemberRef(l, disamb) => disamb match
      case s: TermSymbol if s.k is syntax.Fun =>
        if isGetter(l) then k(p)
        else etaExpandPath(ref, getParamList(l).getOrElse(lastWords(s"Cannot get ${l.nme}'s parameter list.")), method = false)(k)
      case _ => k(p)
    case sel: Select => sel.symbol match
      case Some(s: TermSymbol) if s.k is syntax.Fun => etaExpandMethod(sel, s)(k)
      case _ => k(p)
    // * A member selected through its runtime key, such as an `@jsSymbol` method, is a method
    // * reference just like a resolved `Select`.
    case DynSelect(_, _, DynSelectKind.Member(s)) if s.k is syntax.Fun => etaExpandMethod(p, s)(k)
    case _ => k(p)
  
  private def etaExpandMethod(p: Path, s: TermSymbol)(k: Path => Block): Block =
    if isGetter(s) then k(p)
    else
      // A virtual call can reach an override that uses an argument dropped by the selected implementation.
      // Forward the arguments promised by the method's signature through the wrapper.
      val declared = s.defn.flatMap(_.signatureHeader.signatureParams.headOption)
      val params = declared.map(LoweredParamList.callingConvention).orElse(getParamList(s)).getOrElse:
        raise:
          ErrorReport(msg"Cannot get ${s.nme}'s parameter list."
            -> p.toLoc :: Nil,
            source = Diagnostic.Source.Compilation)
        LoweredParamList.plain(Nil)(N)
      // Read the method at extraction time. The qualifier may be a getter, and a
      // later call can supply a receiver different from the one used for lookup.
      val saved = TempSymbol(N, initErasedType = p.erasedType, "method")
      Scoped(Set(saved), Assign(saved, p, etaExpandPath(saved.asSimpleRef, params, method = true)(k)))
  
  /** Evaluate the qualifier once when a member call needs it for both lookup and `this`. */
  private def withReceiver(qual: Path)(k: Path => Block): Block = qual match
    case _: Value.This | _: Value.Lit => k(qual)
    case Value.SimpleRef(s: VarSymbol) if !s.mut => k(qual)
    case _ =>
      val saved = TempSymbol(N, initErasedType = qual.erasedType, "receiver")
      Scoped(Set(saved), Assign(saved, qual, k(saved.asSimpleRef)))

  override def applyResult(r: Result)(k: Result => Block): Block = r match
    case c @ Call(fun, argss) =>
      def emit(callee: Path, receiver: Opt[Path]): Block = applyArgss(argss): args =>
        val forwarded = receiver match
          case S(path) => (path.asArg :: args.head) ne_:: args.tail
          case N => args
        k(if (callee is fun) && (forwarded is argss) then c else Call(callee, forwarded)(c.metadata, c.toLoc))
      def indirect(callee: Path, receiver: Path): Block = emit(callee.selSN("call"), S(receiver))
      val unbound = Value.Lit(Tree.UnitLit(true))(c.toLoc)
      fun match
        case Value.SimpleRef(_: VarSymbol | _: TempSymbol) => indirect(fun, unbound)
        case sel: Select if !sel.symbol.exists(_.asTrm.exists(_.k is syntax.Fun)) =>
          withReceiver(sel.qual): q =>
            indirect(sel.copy(qual = q)(sel.symbol, sel.toLoc)(sel.sanitize), q)
        case sel @ DynSelect(_, _, DynSelectKind.Member(s)) if s.k is syntax.Fun => emit(sel, N)
        case sel @ DynSelect(_, _, DynSelectKind.ArrayIdx) => indirect(sel, unbound)
        case sel: DynSelect =>
          withReceiver(sel.qual): q =>
            indirect(sel.copy(qual = q)(sel.toLoc), q)
        case _ => emit(fun, N)
    case _: Lambda => lastWords("Lambda functions should be rewritten into function definitions first.")
    case _ => super.applyResult(r)(k)
  
  class DesugarMultipleParamList extends BlockTransformer(new SymbolSubst):
    override def applyFunDefn(fd: FunDefn): FunDefn = fd.params match
      case Nil => fd
      case _ :: Nil => fd
      case head :: tail =>
        def rec(params: List[LoweredParamList]): Block = params match
          case head :: rest =>
            val newBody = rec(rest)
            val funSym = new BlockMemberSymbol("lambda$", Nil, false)
            val funDef = FunDefn.withFreshSymbol(None, funSym, head :: Nil, N, newBody)(N, annotations = Nil)
            Scoped(Set(funSym), Define(funDef, Return(funDef.sym.asMemberRef(funDef.dSym))))
          case Nil => fd.body
        // The curried definition keeps its symbol under its new signature (see `TermSymbol.irErasure`).
        val signature = FunDefn.Signature.fromParams(head :: Nil, ErasedResult.fromAnnotations(N, fd.annotations))
        FunDefn(fd.owner, fd.sym, fd.dSym, signature, rec(tail))(fd.configOverride, fd.annotations)
  
  def transform(b: Block): Block =
    val desugared = new DesugarMultipleParamList().applyBlock(b)
    collectFunctions(desugared)
    applyBlock(desugared)
