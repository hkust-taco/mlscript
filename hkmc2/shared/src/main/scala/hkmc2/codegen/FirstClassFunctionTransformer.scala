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
  class CollectFunDefns extends BlockTraverser:
    override def applyFunDefn(fun: FunDefn) =
      funDefns += (fun.sym -> fun)
      super.applyFunDefn(fun)

  private def generateFCFunctionClass(p: Path, params: LoweredParamList) =
    val clsSym = ClassSymbol(
      syntax.Tree.DummyTypeDef(syntax.Cls),
      syntax.Tree.Ident("Function$")
    )
    val defSym = new BlockMemberSymbol("Function$", Nil, false)
    val forwarding = OptionalParams.forwarding(params, fixedArity = false)
    val callDef = FunDefn.withFreshSymbol(Some(clsSym), new BlockMemberSymbol("call", Nil, true), forwarding.params :: Nil,
      Return(Call(p, forwarding.args ne_:: Nil)(CallMetadata.defaultMlsFun, rsc = false, N)))(N, annotations = Nil)
    ClsLikeDefn(None, clsSym, defSym, None, syntax.Cls, None, Nil,
      Some(State.globalThisSymbol.asThis.sel(ctx.builtins.Function)),
      callDef :: Nil, Nil, Nil, Assign.discard(
        Call(State.builtinOpsMap("super").asSimpleRef, Nil ne_:: Nil)(CallMetadata.defaultFun, rsc = false, N),
        End()), End(), None, None, None, methodKeys = Map.empty)(N, annotations = Nil)

  private def getParamList(l: BlockMemberSymbol): Option[LoweredParamList] = funDefns.get(l) match
    case Some(fd) => fd.params.headOption
    case _ => l.tsym.flatMap(getParamList)

  private def getParamList(ts: TermSymbol): Option[LoweredParamList] =
    ts.irFunDefn.flatMap(_.params.headOption).orElse:
      // FIXME: remove this fallback once imported functions have their `irFunDefn` properly linked.
      ts.defn.collectFirst:
        case TermDefinition(k = syntax.Fun, params = params @ (_ :: _)) =>
          LoweredParamList.callingConvention(params.head)
  
  private def isGetter(l: BlockMemberSymbol): Bool = funDefns.get(l) match
    case Some(fd) => fd.params.isEmpty
    case _ => l.tsym.exists(isGetter)
  
  private def isGetter(ts: TermSymbol): Bool =
    ts.irFunDefn.exists(_.params.isEmpty) ||
      // FIXME: remove this fallback once imported functions have their `irFunDefn` properly linked.
      ts.defn.exists:
        case TermDefinition(k = syntax.Fun, params = Nil) => true
        case _ => false
  
  /** Wraps the function `p` refers to into a function object, which is a resource iff `rsc`. */
  private def etaExpandPath(p: Path, params: LoweredParamList, rsc: Bool)(k: Path => Block): Block =
    val clsDef = generateFCFunctionClass(p, params)
    // * The wrapper captures what `p` does, so it is a resource iff `p` is. Only a lifted resource lambda is known to
    // * be one; the resource-ness of any other function value is undetermined.
    val tmpRsc = if rsc then S(true) else N
    val tmp = TempSymbol(None, initErasedType = S(ErasedType.ValueLike(rsc = tmpRsc, clsDef.isym.asClsOrMod.get)))
    val cls = clsDef.sym.asMemberRef(clsDef.isym)
    // TODO: Instantiate the wrapper as a resource iff `p` is one, once the resource-ness of other function values is
    //       resolved.
    Scoped(Set(clsDef.sym, tmp), Define(clsDef, Assign(tmp, Instantiate(cls, Nil :: Nil)(InstantiateMetadata.empty, mut = false, rsc, p.toLoc), k(tmp.asSimpleRef.withLoc(p.toLoc)))))
  
  override def applyPath(p: Path)(k: Path => Block): Block = p match
    case ref @ Value.MemberRef(l, disamb) => disamb match
      case s: TermSymbol if s.k is syntax.Fun =>
        if isGetter(l) then k(p)
        else etaExpandPath(ref, getParamList(l).getOrElse(lastWords(s"Cannot get ${l.nme}'s parameter list.")),
          funDefns.get(l).exists(_.rsc))(k)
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
    case _ => k(p)
  
  private def etaExpandMethod(p: Path, s: TermSymbol)(k: Path => Block): Block =
    if isGetter(s) then k(p)
    else
      val params = getParamList(s).getOrElse:
        raise:
          ErrorReport(msg"Cannot get ${s.nme}'s parameter list."
            -> p.toLoc :: Nil,
            source = Diagnostic.Source.Compilation)
        LoweredParamList.plain(Nil)(N)
      etaExpandPath(p, params, s.irFunDefn.exists(_.rsc))(k)
  
  /** A resolved function member is called directly; any other term member holds a function object. */
  private def resolvedCallee(fun: Path, s: TermSymbol): Path =
    if s.k is syntax.Fun then fun else fun.selSN("call")

  override def applyResult(r: Result)(k: Result => Block): Block = r match
    case c @ Call(fun, argss) => applyListOf(argss, (args, k2) => applyArgs(args)(k2)): argss2 =>
      def call(f: Path) =
        if (f is fun) && (argss is argss2)
        then c
        else Call(f, argss2.ne_!)(c.metadata, c.rsc, c.toLoc)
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
        case DynSelect(_, _, DynSelectKind.Member(s)) => k(call(resolvedCallee(fun, s)))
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
            val funDef = FunDefn.withFreshSymbol(None, funSym, head :: Nil, newBody)(N, annotations = Nil)
            Scoped(Set(funSym), Define(funDef, Return(funDef.sym.asMemberRef(funDef.dSym))))
          case Nil => fd.body
        // The curried definition keeps its symbol under its new signature (see `TermSymbol.irErasure`).
        val signature = FunDefn.Signature.fromParams(head :: Nil, ErasedResult.fromAnnotations(N, fd.annotations))
        FunDefn(fd.owner, fd.sym, fd.dSym, signature, rec(tail))(fd.configOverride, fd.annotations)
  
  def transform(b: Block): Block =
    val desugared = new DesugarMultipleParamList().applyBlock(b)
    new CollectFunDefns().applyBlock(desugared)
    applyBlock(desugared)
