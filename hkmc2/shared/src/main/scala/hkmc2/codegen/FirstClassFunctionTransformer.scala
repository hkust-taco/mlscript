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
    // The wrapper and the wrapped function each bind their own parameters. Refresh the symbols
    // before building forwarding arguments so each read refers to the wrapper's binding.
    val bindings = collection.mutable.Map.empty[Symbol, Symbol]
    new SymbolRefresherWalker(bindings).refreshParamList(params)
    val wrapperParams = new SymbolMapTransformer(bindings).applyParamList(params)
    val forwarding = OptionalParams.forwarding(wrapperParams, fixedArity = false)
    val forwarded = Call(p, forwarding.args :: Nil)(CallMetadata.defaultMlsFun, N)
    val callDef = FunDefn.withFreshSymbol(Some(clsSym), new BlockMemberSymbol("call", Nil, true), forwarding.params :: Nil,
      forwarded.erasedType, Return(forwarded))(N, annotations = Nil)
    val cls = ClsLikeDefn(None, clsSym, defSym, None, syntax.Cls, None, Nil,
      Some(State.globalThisSymbol.asThis.sel(ctx.builtins.Function)),
      callDef :: Nil, Nil, Nil, Assign.discard(
        // The parent is the JavaScript `Function` class, whose constructor is called without arguments.
        Call(BuiltinSymbol.SuperConstructor(ErasedFuncSignature.Signature(
          ErasedParamList(Nil, N) :: Nil, ErasedResult.Direct(S(ErasedType.Unit)))).asSimpleRef,
          Nil :: Nil)(CallMetadata.defaultFun, N),
        End()), End(), None, None, None, methodKeys = Map.empty)(N, annotations = Nil)
    val signature = ErasedFuncSignature.Signature(ErasedParamList.of(params) :: Nil, callDef.signature.result)
    (cls, ErasedClosureType(signature))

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
    val (clsDef, closure) = generateFCFunctionClass(p, params)
    val tmp = new TempSymbol(None, initErasedType = S(closure))
    val cls = clsDef.sym.asMemberRef(clsDef.isym)
    val instance = Instantiate(false, cls, Nil :: Nil)(InstantiateMetadata.empty, p.toLoc)
    // The allocated class implements this closure's entry point through its generated `call` method.
    val value = Cast(instance, closure, check = false)(p.toLoc)
    Scoped(Set(clsDef.sym, tmp), Define(clsDef, Assign(tmp, value, k(tmp.asSimpleRef.withLoc(p.toLoc)))))
  
  override def applyPath(p: Path)(k: Path => Block): Block = p match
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
    case DynSelect(_, _, DynSelectKind.Member(s)) if s.k is syntax.Fun => etaExpandMethod(p, s)(k)
    case cast: CastPath => super.applyPath(cast)(k)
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
  
  /** Whether a call of the resolved member `s` calls a function object that the member holds, as opposed
    * to a function member, which is called directly. */
  private def holdsFunctionObject(s: TermSymbol): Bool = !(s.k is syntax.Fun)

  override def applyResult(r: Result)(k: Result => Block): Block = r match
    // * A member read applies nothing, so its selection is not a function object.
    case Call(_, Nil) => super.applyResult(r)(k)
    case c @ Call(fun, argss) => applyListOf(argss, (args, k2) => applyArgs(args)(k2)): argss2 =>
      def call(f: Path): Block = FirstClassFunctionTransformer.bindCall(c, f, argss2)(k)
      def callObject(obj: Path): Block = FirstClassFunctionTransformer.bindObjectCall(c, obj, argss2)(k)
      fun match
        case ref @ Value.SimpleRef(sym) => sym match
          case _: VarSymbol |  _: TempSymbol => callObject(ref)
          case _ => call(fun)
        case ref @ Value.MemberRef(_, _) => call(fun)
        case sel: Select => sel.symbol match
          case Some(s: TermSymbol) => if holdsFunctionObject(s) then callObject(fun) else call(fun)
          case _ =>
            raise(ErrorReport(msg"Cannot determine if ${sel.name.name} is a function object." -> fun.toLoc :: Nil,
                source = Diagnostic.Source.Compilation))
            call(fun)
        case DynSelect(_, _, DynSelectKind.Member(s)) => if holdsFunctionObject(s) then callObject(fun) else call(fun)
        case s: DynSelect =>
          raise(ErrorReport(msg"Cannot determine if the dynamic selection is a function object." -> s.toLoc :: Nil,
              source = Diagnostic.Source.Compilation))
          call(fun)
        case _: CastPath => applyPath(fun)(callObject)
        case _ => call(fun)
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
            val funDef = FunDefn.withFreshSymbol(None, funSym, head :: Nil, Block.returnType(newBody), newBody)(N, annotations = Nil)
            Scoped(Set(funSym), Define(funDef, Return(funDef.sym.asMemberRef(funDef.dSym))))
          case Nil => fd.body
        // The curried definition keeps its symbol under its new signature (see `TermSymbol.irErasure`).
        val body = rec(tail)
        val signature = FunDefn.Signature.fromParams(head :: Nil, ErasedResult.Direct(Block.returnType(body)))
        FunDefn(fd.owner, fd.sym, fd.dSym, signature, body)(fd.configOverride, fd.annotations)
  
  def transform(b: Block): Block =
    val desugared = new DesugarMultipleParamList().applyBlock(b)
    if prepare(desugared) then applyBlock(desugared) else Lowering.compError

object FirstClassFunctionTransformer:
  /** Binds every call in `block` to the signature that its callee publishes (see [[bindCall]]).
    *
    * Lowering groups the argument lists of a call by the parameter lists written for its callee, which staged
    * code also reflects. The pipeline runs this pass after staging, so that optimizers and backends see calls
    * that follow the conventions of the completed IR definitions, including imported ones.
    */
  def bindCalls(block: Block)(using State, Elaborator.Ctx): Block =
    new BlockTransformer(SymbolSubst.Id):
      override def applyResult(r: Result)(k: Result => Block): Block = r match
        case c: Call => bindCall(c, c.fun, c.argss)(k)
        case _ => super.applyResult(r)(k)
    .applyBlock(block)
  
  /** Passes to `k` the call `c`, with `fun` as its callee and `argss` as its argument lists, under the signature
    * of `fun`.
    *
    * The function-object transform is the only pass that removes parameter lists from a definition that keeps its
    * symbol: the definition retains its first list and returns a function object for the lists that follow. A
    * callee that publishes fewer parameter lists than `argss` has was therefore transformed, in this compilation
    * unit or in the one that defines it. The call then applies the first list, and each later list applies the
    * `call` method of the object that the previous call returned (see [[applyCurried]]).
    */
  def bindCall(c: Call, fun: Path, argss: Ls[Ls[Arg]])(k: Result => Block)(using State, Elaborator.Ctx): Block =
    Call.signatureOf(fun, argss.length) match
      case entry: ErasedFuncSignature if argss.sizeCompare(entry.paramListCount) > 0 =>
        applyCurried(c, fun, argss, entry)(k)
      case _ =>
        k(if (fun is c.fun) && (argss is c.argss) then c else c.rebuilt(fun, argss))
  
  /** Passes to `k` the call `c` of a function value, as a call of the function object `obj` that stands for
    * that value, applying `argss`.
    *
    * The `call` method of a function object takes one parameter list and returns the function object for the
    * lists that follow (see `DesugarMultipleParamList`). The signature of `c` can have several lists, when `c`
    * applies a curried definition through a function value. The call of the method then takes the signature of
    * the application of its first list, and each later list of `argss` applies the `call` method of the object
    * that the previous call returned.
    */
  def bindObjectCall(c: Call, obj: Path, argss: Ls[Ls[Arg]])(k: Result => Block)(using State, Elaborator.Ctx): Block =
    c.signature match
      case source: ErasedFuncSignature => applyCurried(c, obj.selSN("call"), argss, source.firstApplication)(k)
      case _: ErasedGetterSignature => lastWords("A call that applies argument lists has a function signature")
  
  /** Applies `argss` to `fun`, a definition converted to function objects, whose signature `entry` has a single
    * parameter list. Each application returns the closure whose signature types the following `call` method.
    */
  private def applyCurried(c: Call, fun: Path, argss: Ls[Ls[Arg]], entry: ErasedFuncSignature)
        (k: Result => Block)(using State, Elaborator.Ctx): Block =
    assert(entry.paramListCount == 1, "A definition converted to function objects takes one parameter list")
    def applyLists(callee: Path, signature: ErasedFuncSignature, lists: Ls[Ls[Arg]]): Block =
      val method = if Call.publishedSignature(callee).isDefined then callee else callee.withClosureType(signature)
      lists match
        case args :: Nil => k(Call(method, args :: Nil)(c.metadata, c.toLoc))
        case args :: rest =>
          val prefix = Call(method, args :: Nil)(c.metadata.copy(annotations = Nil), c.toLoc)
          val tmp = TempSymbol(N, initErasedType = prefix.erasedType, "callPrefix")
          val next = prefix.erasedType_!.canonicalize match
            case closure: ErasedClosureType => closure.signature.firstApplication
            case _ => ErasedFuncSignature.dynamic(1)
          Scoped(Set.single(tmp), Assign(tmp, prefix, applyLists(tmp.asSimpleRef.selSN("call"), next, rest)))
        case Nil => lastWords("A curried application needs an argument list")
    applyLists(fun, entry, argss)
