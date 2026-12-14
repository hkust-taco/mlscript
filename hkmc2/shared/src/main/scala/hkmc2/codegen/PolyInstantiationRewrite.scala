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
  def polyInstPaths: Iterator[InstantiationPath.Absolute]
end FlowAnalysisSolverResult


type RewrittenFunDefn = (signature: FunDefn.Signature, body: Block, annotations: Ls[Annot])


abstract class PolyInstantiationRewrite(val constraintSolver: FlowConstraintSolver):

  
  // ====== the abstract members ======
  // the solvers driving this rewrite
  def solvers: Iterable[FlowAnalysisSolverResult]
  
  // the subclass's rewriter
  protected type Rewriter <: InstantiationRewriter
  
  // the rewriter for the program as seen from `instPath`: in place if `refreshSymbolMappingForCopy` is `N`,
  // otherwise into a copy whose symbols are refreshed by the map
  def mkRewriter(instPath: InstantiationPath.Absolute, refreshSymbolMappingForCopy: Opt[collection.Map[Symbol, Symbol]]): Rewriter
  
  // the rewriter for the main block, which may change fun defns in place
  def mkRootRewriter(rewrittenInPlace: Map[TermSymbol, RewrittenFunDefn]): Rewriter
  
  // definitions this rewrite introduces besides the specialized copies
  def otherNewFunDefns: Iterable[FunDefn]
  
  // Complete signatures after parameter removal or eta expansion. Copied and in-place definitions
  // must use the same convention without mutating the source symbol's write-once signature.
  def rewrittenSignatures: Map[(InstantiationPath.Absolute, TermSymbol), FunDefn.Signature]
  // ====== the abstract members ======
  
  
  val collector = constraintSolver.collector
  
  given tl: TraceLogger = constraintSolver.tl
  given fState: FlowAnalysis.State = constraintSolver.fState
  given eState: Elaborator.State = constraintSolver.eState
  given pre: FlowPreAnalyzer = constraintSolver.preAnalyzer
  
  
  protected def signatureAt(instPath: InstantiationPath.Absolute, fun: TermSymbol): FunDefn.Signature =
    rewrittenSignatures.get(instPath -> fun).orElse(rewrittenSignatures.get(InstantiationPath.Absolute(Nil) -> fun))
      .getOrElse(pre.res.funSymToFunDefn(fun).signature)
  
  final def apply(): Program =
    if !solvers.exists(_.hasWorkToDo) then pre.pgrm
    else
      val newBody = mkNewProgramBody
      if newBody is pre.pgrm.main then pre.pgrm
      else Program(pre.pgrm.imports, newBody)
  
  lazy val newPolyFnSyms : LinkedHashMap[InstantiationPath.Absolute, Map[TermSymbol, (BlockMemberSymbol, TermSymbol)]] =
    val res = LinkedHashMap.empty[InstantiationPath.Absolute, Map[TermSymbol, (BlockMemberSymbol, TermSymbol)]]
    def funSymsToBeCopiedAt(path: InstantiationPath.Absolute): Iterator[TermSymbol] =
      collector.synthesizedInstPathToFunSym.get(path) match
      case S(entry) => collector.funToScc(entry).iterator.filterNot(_ is entry)
      case N => collector.funToScc(path.sites.last.getReferredFun.get).iterator
    for
      instPath <- solvers.iterator.flatMap(_.polyInstPaths)
      path <- instPath.inits
      if !res.contains(path)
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
  
  private def mkNewProgramBody: Block =
    
    val newPolyFuns =
      for
        (instPath, funSymMap) <- newPolyFnSyms
        (referringFun, (bms, tSym)) <- funSymMap.toList.sortBy(_._1.uid)
      yield
        val original = pre.res.funSymToFunDefn(referringFun)
        val (signature, body, annotations) = mkCopyRewriter(instPath, signatureAt(instPath, referringFun).params, original.body, Map.empty).rewriteFunDefn(original)
        FunDefn(N, bms, tSym, signature, body)(original.configOverride, Annot.Private :: annotations)
    
    val newFuns = newPolyFuns ++ otherNewFunDefns
    
    val rewrittenInPlace = Map.from[TermSymbol, RewrittenFunDefn]:
      for (selfInstPath, funSym) <- collector.synthesizedInstPathToFunSym yield
        funSym -> mkRewriter(selfInstPath, N).rewriteFunDefn(pre.res.funSymToFunDefn(funSym))
    
    val newMainBody = Scoped(
      Set.from(newFuns.map(_.sym)),
      mkRootRewriter(rewrittenInPlace).applyBlock(pre.pgrm.main))
    
    newFuns.foldRight(newMainBody): (fdef, rest) =>
      Define(fdef, rest)
  
  end mkNewProgramBody
  
  // the rewriter of a copy of `params` and `body`, which maps symbol defined in `initMapping`
  // and refreshes symbols bound in `body` so that a copy never rebinds an original symbol
  protected final def mkCopyRewriter(instPath: InstantiationPath.Absolute, params: Ls[LoweredParamList], body: Block, initMapping: Map[LocalVarSymbol, LocalVarSymbol]): Rewriter =
    val mapping = MutMap.from[Symbol, Symbol](initMapping)
    val walker = new SymbolRefresherWalker(mapping):
      override protected def functionSignature(fun: FunDefn): FunDefn.Signature = signatureAt(instPath, fun.dSym)
    params.foreach(walker.refreshParamList)
    walker.applyBlock(body)
    mkRewriter(instPath, S(mapping))


  // rewrites the program as seen from one instantiation path `instPath`: in place if `refreshSymbolMappingForCopy` is `N`,
  // otherwise into a copy whose symbols are refreshed by the map
  // helps subclass compute the symbol for the instantiated fun defns
  // A definition rewritten in place keeps its symbol, including when its signature changes (see `TermSymbol.irErasure`).
  protected abstract class InstantiationRewriter(val instPath: InstantiationPath.Absolute, val refreshSymbolMappingForCopy: Opt[collection.Map[Symbol, Symbol]])
    extends SymbolMapTransformer(refreshSymbolMappingForCopy.getOrElse(Map.empty)):
    
    def rewriteFunDefn(fun: FunDefn): RewrittenFunDefn
    
    extension (site: ResultSite) def instance = SiteInstance(site, instPath)
    
    private val sccCopies = newPolyFnSyms.getOrElse(instPath, Map.empty)
    
    object PolyFnRef:
      def unapply(p: Path): Opt[Value.MemberRef] = p match
        case ref@FunRef(f, _) =>
          // Only references across SCCs start a new instantiation. A recursive
          // reference to a function rewritten in place finds no copy in either map.
          val copy = sccCopies.get(f).orElse:
            newPolyFnSyms.get(InstantiationPath.Absolute(instPath.sites :+ ref.site)).map(_(f))
          copy.map((bms, tSym) => bms.asMemberRef(tSym))
        case _ => N
  
  end InstantiationRewriter

end PolyInstantiationRewrite
