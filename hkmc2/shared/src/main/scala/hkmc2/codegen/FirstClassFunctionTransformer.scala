package hkmc2
package codegen

import hkmc2.utils.*, shorthands.*
import utils.*
import semantics.*
import syntax.Tree
import semantics.Elaborator.{ctx, State}
import hkmc2.Message.MessageContext

import collection.mutable.HashMap


class FirstClassFunctionTransformer
      (using Elaborator.State, Elaborator.Ctx, Raise, DebugPrinter)
    extends BlockTransformer(new SymbolSubst):
  // Anonymous lambdas' parameter lists cannot be retrieved from the term symbol
  private val funDefns = HashMap.empty[BlockMemberSymbol, FunDefn] 
  /** Find a structural method declaration among the possible sources of a selection.
    * A class method and a record field containing a function both implement it. Those implementations
    * require different calls and different wrappers when the selection is taken as a value. */
  private def structuralMethod(symbol: DefinitionSymbol[?]): Opt[RecordFieldSymbol] = symbol match
    case field: RecordFieldSymbol if field.defn.exists(_.signatureParams.nonEmpty) => S(field)
    case field: RecordFieldSymbol => field.origins.iterator.flatMap(structuralMethod).nextOption()
    case alternatives: RecordFieldAlternativesSymbol => alternatives.fields.iterator.flatMap(structuralMethod).nextOption()
    case _ => N

  /** Collect function definitions and check that member selections distinguish methods from function objects. */
  private def prepare(block: Block): Bool =
    var valid = true
    new BlockTraverser:
      applyBlock(block)
      override def applyFunDefn(fun: FunDefn) =
        funDefns += (fun.sym -> fun)
        super.applyFunDefn(fun)
      override def applyPath(p: Path): Unit =
        p.targetSymbol.flatMap(structuralMethod).foreach: field =>
          valid = false
          raise(ErrorReport(
            msg"Function-to-class conversion cannot determine the calling convention of structural member '${field.nme}'." -> p.toLoc ::
            msg"This signature can be implemented by a method or by a field holding a function." -> field.toLoc :: Nil,
            source = Diagnostic.Source.Compilation))
        super.applyPath(p)
    valid

  private def generateFCFunctionClass(p: Path, params: LoweredParamList) =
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
    val callDef = FunDefn.withFreshSymbol(Some(clsSym), new BlockMemberSymbol("call", Nil, true), forwarding.params :: Nil, N,
      Return(Call(p, forwarding.args ne_:: Nil)(CallMetadata.defaultMlsFun, N)))(N, annotations = Nil)
    ClsLikeDefn(None, clsSym, defSym, None, syntax.Cls, None, Nil,
      Some(State.globalThisSymbol.asThis.sel(ctx.builtins.Function)),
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
  
  private def etaExpandPath(p: Path, params: LoweredParamList)(k: Path => Block): Block =
    val clsDef = generateFCFunctionClass(p, params)
    val tmp = new TempSymbol(None, initErasedType = S(ErasedType.ValueLike(rsc = S(false), clsDef.isym.asClsOrMod.get)))
    val cls = clsDef.sym.asMemberRef(clsDef.isym)
    Scoped(Set(clsDef.sym, tmp), Define(clsDef, Assign(tmp, Instantiate(false, cls, Nil :: Nil)(InstantiateMetadata.empty, p.toLoc), k(tmp.asSimpleRef.withLoc(p.toLoc)))))

  /** Whether repeated reads of this instance method must retain the same callable and its companion. */
  private def isReceiverCompanion(sym: TermSymbol): Bool = sym match
    case _: ClassCtorSymbol => false
    case _ => sym.owner.exists: owner =>
      owner.asMod.isEmpty && owner.asDefnSym.irClsLikeDefn.fold(
        // An imported class may have only its erased header in this compilation unit.
        sym.bms.flatMap(_.asClsLike).flatMap(_.irTermCompanion).contains(sym)
      )(_.instanceCompanions(sym))
  
  override def applyPath(p: Path)(k: Path => Block): Block = p match
    case TermSymbolPath(sym) if isReceiverCompanion(sym) =>
      // Eta-expansion allocates a new wrapper on each read and discards the receiver's `.class`.
      raise(ErrorReport(
        msg"Function-to-class conversion cannot take companion method '${sym.nme}' as a value." -> p.toLoc ::
          msg"The callable and its '.class' property belong to the instance." -> sym.toLoc :: Nil,
        source = Diagnostic.Source.Compilation))
      Lowering.compError
    case ref @ Value.MemberRef(l, disamb) => disamb match
      case s: TermSymbol if s.k is syntax.Fun =>
        if isGetter(l) then k(p)
        else etaExpandPath(ref, getParamList(l).getOrElse(lastWords(s"Cannot get ${l.nme}'s parameter list.")))(k)
      case _ => k(p)
    case sel: Select => sel.symbol match
      case Some(s: TermSymbol) if (s.k is syntax.Fun) => etaExpandMethod(sel, s)(k)
      case Some(_) => k(p)
      case _ =>
        raise(ErrorReport(msg"Cannot determine if ${sel.name.name} is a function." -> sel.toLoc :: Nil,
          source = Diagnostic.Source.Compilation))
        k(p)
    // * A member selected through its runtime key, such as an `@jsSymbol` method, is a method
    // * reference just like a resolved `Select`.
    case DynSelect(_, _, DynSelectKind.Member(s: TermSymbol)) if s.k is syntax.Fun => etaExpandMethod(p, s)(k)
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
      etaExpandPath(p, params)(k)
  
  /** A resolved function member is called directly; any other term member holds a function object. */
  private def resolvedCallee(fun: Path, s: TermSymbol): Path =
    if s.k is syntax.Fun then fun else fun.selSN("call")

  override def applyResult(r: Result)(k: Result => Block): Block = r match
    case c @ Call(fun, argss) => applyListOf(argss, (args, k2) => applyArgs(args)(k2)): argss2 =>
      def call(f: Path) =
        if (f is fun) && (argss is argss2)
        then c
        else Call(f, argss2.ne_!)(c.metadata, c.toLoc)
      fun match
        case ref @ Value.SimpleRef(sym) => sym match
          case _: VarSymbol |  _: TempSymbol => k(call(ref.selSN("call")))
          case _ => k(call(fun))
        case ref @ Value.MemberRef(_, _) => k(call(fun))
        case sel: Select => sel.symbol match
          case Some(s: TermSymbol) => k(call(resolvedCallee(fun, s)))
          case _ =>
            raise(ErrorReport(msg"Cannot determine if ${sel.name.name} is a function object." -> fun.toLoc :: Nil,
                source = Diagnostic.Source.Compilation))
            k(call(fun))
        case DynSelect(_, _, DynSelectKind.Member(s: TermSymbol)) => k(call(resolvedCallee(fun, s)))
        case s: DynSelect =>
          raise(ErrorReport(msg"Cannot determine if the dynamic selection is a function object." -> s.toLoc :: Nil,
              source = Diagnostic.Source.Compilation))
          k(call(fun))
        case _ => k(call(fun))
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
    if prepare(desugared) then applyBlock(desugared) else Lowering.compError
