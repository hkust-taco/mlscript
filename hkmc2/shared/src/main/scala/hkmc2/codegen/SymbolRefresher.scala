package hkmc2
package codegen

import scala.collection.mutable.{Map => MutMap, Set => MutSet, Buffer}

import hkmc2.utils.*, shorthands.*
import hkmc2.utils.*

import semantics.*
import semantics.Elaborator.State

class SymbolRefresherWalker(mapping: MutMap[Symbol, Symbol])(using State) extends BlockTraverser:

  private def assertUpdate[T <: Symbol](k: T, v: T) =
    assert(!mapping.isDefinedAt(k), s"already defined: $k")
    mapping(k) = v
  
  private def refreshTempSymbol(s: TempSymbol) =
    assertUpdate(s, SymbolRefresher.copyTempSymbol(s, s.erasedType))

  private def refreshVarSymbol(s: VarSymbol) =
    assertUpdate(s, SymbolRefresher.copyVarSymbol(s, s.erasedType))
  
  private def refreshBlockMemberSymbol(s: BlockMemberSymbol) =
    val ns = new BlockMemberSymbol(s.nme, s.trees, s.nameIsMeaningful)
    ns.sourceAliases = s.sourceAliases
    assertUpdate(s, ns)

  private def refreshLabelSymbol(s: LabelSymbol) =
    assertUpdate(s, new LabelSymbol(s.trm, s.nme))

  private def refreshTermSymbol(s: TermSymbol, erasure: Opt[ErasedValueType | ErasedCallableSignature]): Unit =
    // Refresh a singleton with its class, even if its storage appears first.
    if s.isInstanceOf[ObjectSymbol] then return
    // Inner symbol (if present) must be traversed at this point.
    val ns = SymbolRefresher.copyTermSymbol(s,
      s.owner.map(o => mapping.getOrElse(o, o).asInstanceOf[InnerSymbol]), erasure)
    assertUpdate(s, ns)

  private def refreshClassSymbol(s: ClassSymbol) =
    val ns = new ClassSymbol(s.tree, s.id)
    assertUpdate(s, ns)
    // JSBuilder still reads the source parameter lists for curried constructor wrappers and rendering.
    s.defn match
    case s @ S(_) => ns.defn = s
    case N =>

  private def refreshModuleSymbol(s: ModuleSymbol) =
    assertUpdate(s, new ModuleSymbol(s.tree, s.id))

  private def refreshPatternSymbol(s: PatternSymbol) =
    assertUpdate(s, new PatternSymbol(s.id, s.params, s.body))

  private def refreshClassCtorSymbol(s: ClassCtorSymbol) =
    val ns = new ClassCtorSymbol(s.k,
      s.owner.map(o => mapping.getOrElse(o, o).asInstanceOf[InnerSymbol]),
      mapping.getOrElse(s.associatedCls, s.associatedCls).asInstanceOf[ClassSymbol])
    ns.initializeErasure(s.irErasure)
    assertUpdate(s, ns)

  def refreshParamList(pl: LoweredParamList) =
    for
      p <- pl.restParam ++: pl.params
    do
      refreshVarSymbol(p.sym)

  override def applyBlock(b: Block) = b match
    case Scoped(syms, body) =>
      for s <- syms.toList.sortBy(_.uid) do
        s match
          case s: TempSymbol => refreshTempSymbol(s)
          case s: VarSymbol => refreshVarSymbol(s)
          case s: BlockMemberSymbol => refreshBlockMemberSymbol(s)
      applyBlock(body)
    case Label(label, loop, body, rest) =>
      refreshLabelSymbol(label)
      applyBlock(body)
      applyBlock(rest)
    case _ => super.applyBlock(b)
  
  protected def functionSignature(fun: FunDefn): FunDefn.Signature = fun.signature
  
  override def applyFunDefn(fun: FunDefn): Unit =
    val FunDefn(owner, sym, dSym, params, body) = fun
    assert(mapping.isDefinedAt(sym), s"BlockMemberSymbol ${sym} for FunDefn is a free variable for this block")
    val signature = functionSignature(fun)
    refreshTermSymbol(dSym, S(signature.erasure))
    signature.params.foreach(refreshParamList)
    applyBlock(body)
  
  override def applyValDefn(defn: ValDefn): Unit =
    val ValDefn(tsym, sym, result) = defn
    assert(mapping.isDefinedAt(sym), s"BlockMemberSymbol ${sym} for ValDefn is a free variable for this block")
    refreshTermSymbol(tsym, tsym.irErasure)
    applyResult(result)
  
  override def applyClsLikeDefn(defn: ClsLikeDefn): Unit =
    val ClsLikeDefn(
      owner, isym, sym, ctorSym, k, paramsOpt, auxParams, parentPath,
      methods, privateFields, publicFields, preCtor, ctor, companion,
      bufferable, termCompanion, _) = defn
    assert(mapping.isDefinedAt(sym), s"BlockMemberSymbol ${sym} for ClsLikeDefn is a free variable for this block")
    isym match
      case s: ClassSymbol => refreshClassSymbol(s)
      case s: ModuleSymbol => refreshModuleSymbol(s)
      case s: PatternSymbol => refreshPatternSymbol(s)
    ctorSym.foreach(refreshClassCtorSymbol)
    termCompanion.foreach:
      case obj: ObjectSymbol =>
        given SymbolSubst = SymbolRefresher.initSymbolSubst(mapping)
        val copied = ObjectSymbol(obj.owner.map(_.subst), obj.associatedCls.subst)
        copied.defn = S(obj.defn.get)
        assertUpdate(obj, copied)
      case _ => ()
    paramsOpt.foreach(refreshParamList)
    auxParams.foreach(refreshParamList)
    methods.foreach: mtd =>
      // For methods, the BlockMemberSymbol is owned by the class itself
      refreshBlockMemberSymbol(mtd.sym)
      applyFunDefn(mtd)
    privateFields.foreach(s => refreshTermSymbol(s, s.irErasure))
    publicFields.foreach: p =>
      refreshBlockMemberSymbol(p._1)
      // For public fields, we have ValDefn for defining the variable
      // refreshTermSymbol(p._2)
    applyBlock(preCtor)
    applyBlock(ctor)
    companion.foreach(applyClsLikeBody)

  def applyClsLikeBody(b: ClsLikeBody): Unit =
    val ClsLikeBody(
      isym, methods, privateFields, publicFields, ctor, annotations, _
    ) = b
    refreshModuleSymbol(isym)
    methods.foreach: mtd =>
      // For methods, the BlockMemberSymbol is owned by the class itself
      refreshBlockMemberSymbol(mtd.sym)
      applyFunDefn(mtd)
    privateFields.foreach(s => refreshTermSymbol(s, s.irErasure))
    publicFields.foreach: p =>
      refreshBlockMemberSymbol(p._1)
      // For public fields, we have ValDefn for defining the variable
      // refreshTermSymbol(p._2)
    applyBlock(ctor)

object SymbolRefresher:
  
  // fresh copies that keep a symbol's source names but hold the given erased type
  def copyVarSymbol(s: VarSymbol, erasedType: Opt[ErasedValueType])(using State): VarSymbol =
    val ns = new VarSymbol(s.id, erasedType, mut = s.mut)
    ns.sourceAliases = s.sourceAliases
    ns.decl = s.decl
    ns
  
  def copyTempSymbol(s: TempSymbol, erasedType: Opt[ErasedValueType])(using State): TempSymbol =
    new TempSymbol(s.trm, erasedType, s.nme)
  
  def copyTermSymbol(s: TermSymbol, owner: Opt[InnerSymbol], erasure: Opt[ErasedValueType | ErasedCallableSignature])(using State): TermSymbol =
    val ns = new TermSymbol(s.k, owner, s.id, erasure)
    ns.sourceAliases = s.sourceAliases
    ns.decl = s.decl
    ns
  
  def initSymbolSubst(m: collection.Map[Symbol, Symbol]) =
    new SymbolSubst:
      override def mapBlockMemberSym(s: BlockMemberSymbol): BlockMemberSymbol = m.getOrElse(s, s).asInstanceOf[BlockMemberSymbol]
      override def mapTempSym(s: TempSymbol): TempSymbol = m.getOrElse(s, s).asInstanceOf[TempSymbol]
      override def mapVarSym(s: VarSymbol): VarSymbol = m.getOrElse(s, s).asInstanceOf[VarSymbol]
      override def mapTermSym(s: TermSymbol): TermSymbol = m.getOrElse(s, s).asInstanceOf[TermSymbol]
      override def mapClassCtorSym(s: ClassCtorSymbol): ClassCtorSymbol = m.getOrElse(s, s).asInstanceOf[ClassCtorSymbol]
      override def mapClsSym(s: ClassSymbol): ClassSymbol = m.getOrElse(s, s).asInstanceOf[ClassSymbol]
      override def mapModuleSym(s: ModuleSymbol): ModuleSymbol = m.getOrElse(s, s).asInstanceOf[ModuleSymbol]
      override def mapPatSym(s: PatternSymbol): PatternSymbol = m.getOrElse(s, s).asInstanceOf[PatternSymbol]
      override def mapTopLevelSym(s: TopLevelSymbol): TopLevelSymbol = m.getOrElse(s, s).asInstanceOf[TopLevelSymbol]
      override def mapLabelSym(s: LabelSymbol): LabelSymbol = m.getOrElse(s, s).asInstanceOf[LabelSymbol]

// remaps each symbol in `m` to its new symbol, including at the positions where the new one may be of another kind
class SymbolMapTransformer(m: collection.Map[Symbol, Symbol]) extends BlockTransformer(SymbolRefresher.initSymbolSubst(m)):
  // Although the types created during walking can always be symbol substituted, the user may pass in extra symbol that map across different types
  override def applySimpleSymbol(s: SimpleSymbol): SimpleSymbol = m.getOrElse(s, s).asInstanceOf[SimpleSymbol]

  override def applyImportSymbol(s: ImportSymbol): ImportSymbol = m.getOrElse(s, s).asInstanceOf[ImportSymbol]
  
  override def applyAssignLhs(s: Assignable): Assignable = s match
    case NoSymbol => NoSymbol
    case s: LocalVarSymbol => m.getOrElse(s, s).asInstanceOf[LocalVarSymbol]

// An internal class so that the actual map can be used
private class SymbolRefresherInternal(m: MutMap[Symbol, Symbol])(using State) extends SymbolMapTransformer(m):
  // We have a pretty weird setup here, where we store a mutable state inside the SymbolRefresher
  // We must initialize the SymbolRefresher by walking before applyBlock
  def apply(b: Block) =
    SymbolRefresherWalker(m).applyBlock(b)
    applyBlock(b)
  
class SymbolRefresher(m: Map[Symbol, Symbol])(using State) extends SymbolRefresherInternal(MutMap.from(m))
