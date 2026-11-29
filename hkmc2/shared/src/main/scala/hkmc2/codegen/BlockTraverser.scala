package hkmc2
package codegen

import hkmc2.utils.*, shorthands.*
import hkmc2.utils.*

import semantics.*


// These all work like BlockTransformer and its derivatives, but do not rewrite the block. See BlockTransformer.scala.
// Please use this instead of BlockTransformer for static analysis.

class BlockTraverser:
  
  extension (sym: Symbol)
    inline def traverse: Unit = applySymbol(sym)
  
  
  def applyProgram(prog: Program): Unit =
    prog.imports.foreach(applyImport)
    applyBlock(prog.main)
  
  def applyImport(imp: ImportSymbol -> Str): Unit =
    applySymbol(imp._1)
  
  
  def applyMaybeSymbol(sym: MaybeSymbol): Unit = sym match
    case NoSymbol => ()
    case sym: Symbol => applySymbol(sym)
  
  def applySymbol(sym: Symbol): Unit = ()
  
  def applySubBlock(b: Block): Unit = applyBlock(b)
  
  def applyBlock(b: Block): Unit = b match
    case _: End | _: Unreachable => ()
    case Break(lbl) => applySymbol(lbl)
    case Continue(lbl) => applySymbol(lbl)
    case Return(res) => applyResult(res)
    case Throw(exc, _) => applyResult(exc)
    case Match(scrut, arms, dflt, rst) =>
      val scrut2 = applyPath(scrut)
      arms.foreach: arm =>
        applyCase(arm._1); applySubBlock(arm._2)
      dflt.foreach(applySubBlock)
      applySubBlock(rst)
    case Label(lbl, loop, bod, rst) => applySymbol(lbl); applySubBlock(bod); applySubBlock(rst)
    case Begin(sub, rst) => applySubBlock(sub); applySubBlock(rst)
    case TryBlock(sub, fin, rst) => applySubBlock(sub); applySubBlock(fin); applySubBlock(rst)
    case Assign(l, r, rst) => applyMaybeSymbol(l); applyResult(r); applySubBlock(rst)
    case b @ AssignField(l, n, r, rst) =>
      applyPath(l); applyResult(r); applySubBlock(rst); b.symbol.foreach(_.traverse)
    case Define(defn, rst) => applyDefn(defn); applySubBlock(rst)
    case AssignDynField(lhs, fld, kind, rhs, rest) =>
      applyPath(lhs)
      applyResult(rhs)
      applyPath(fld)
      applyDynSelectKind(kind)
      applySubBlock(rest)
    case Scoped(_, body) => applySubBlock(body)
  
  def applyResult(r: Result): Unit = r match
    case r @ Call(fun, argss) => applyPath(fun); argss.foreach(_.foreach(applyArg))
    case Instantiate(mut, cls, argss) => applyPath(cls); argss.foreach(_.foreach(applyArg))
    case Cast(value, target, _) => applyResult(value)
    case l @ Lambda(params, body) => applyLam(l)
    case Tuple(mut, elems) => elems.foreach(applyArg)
    case Record(mut, fields) => fields.foreach:
      case RcdArg(idx, value) => idx.foreach(applyPath); applyPath(value)
    case p: Path => applyPath(p)
  
  def applyPath(p: Path): Unit = p match
    case p @ SuperSelect(qual, base, key) =>
      applyPath(qual); applyPath(base); applyPath(key); p.symbol.traverse
    case DynSelect(qual, fld, kind) =>
      applyPath(qual); applyPath(fld); applyDynSelectKind(kind)
    case FunctionObjectEntry(receiver) => applyPath(receiver)
    case p @ Select(qual, name) =>
      applyPath(qual); p.symbol.foreach(_.traverse)
    case CastPath(value, _, _) => applyPath(value)
    case v: Value => applyValue(v)
  
  def applyValue(v: Value): Unit = v match
    case Value.SimpleRef(l) => l.traverse
    case Value.MemberRef(bms, disamb) =>
      bms.traverse
      disamb.traverse
    case Value.This(sym) => sym.traverse
    case Value.Lit(lit) => ()
  
  def applyDynSelectKind(kind: DynSelectKind): Unit = kind match
    case DynSelectKind.Member(sym) => sym.traverse
    case DynSelectKind.ArrayIdx | DynSelectKind.Unknown => ()
  
  def applyFunDefn(fun: FunDefn): Unit =
    fun.owner.foreach(_.traverse)
    fun.sym.traverse
    fun.dSym.traverse
    fun.params.foreach(applyParamList)
    applySubBlock(fun.body)
  
  def applyValDefn(defn: ValDefn): Unit =
    val ValDefn(tsym, sym, rhs) = defn
    tsym.owner.foreach(_.traverse); sym.traverse; applyPath(rhs)
  
  def applyClsLikeDefn(defn: ClsLikeDefn): Unit =
    val ClsLikeDefn(own, isym, sym, ctorSym, k, paramsOpt, auxParams, parentPath, methods,
      privateFields, publicFields, preCtor, ctor, mod, bufferable, termCompanion, _) = defn
    own.foreach(_.traverse)
    isym.traverse
    sym.traverse
    ctorSym.foreach(_.traverse)
    termCompanion.foreach(_.traverse)
    paramsOpt.foreach(applyParamList)
    auxParams.foreach(applyParamList)
    parentPath.foreach(applyPath)
    defn.methodKeys.valuesIterator.foreach(applyPath)
    methods.foreach(applyFunDefn)
    privateFields.foreach(_.traverse)
    publicFields.foreach: f =>
      f._1.traverse; f._2.traverse
    applySubBlock(preCtor)
    applySubBlock(ctor)
    mod.foreach(applyCompanionModule)
  
  def applyDefn(defn: Defn): Unit = defn match
    case defn: FunDefn => applyFunDefn(defn)
    case defn: ValDefn => applyValDefn(defn)
    case defn: ClsLikeDefn => applyClsLikeDefn(defn)
  
  def applyCompanionModule(b: ClsLikeBody): Unit =
    b.isym.traverse
    b.methodKeys.valuesIterator.foreach(applyPath)
    b.methods.foreach(applyFunDefn)
    b.privateFields.foreach(_.traverse)
    b.publicFields.foreach: f =>
      f._1.traverse; f._2.traverse
    applySubBlock(b.ctor)

  def applyArg(arg: Arg): Unit =
    applyPath(arg.value)
  
  def applyParamList(pl: LoweredParamList): Unit =
    pl.allParams.foreach(_.sym.traverse)
  
  def applyCase(cse: Case): Unit = cse match
    case Case.Lit(lit) => ()
    case Case.Cls(cls, path) =>
      cls.traverse
      applyPath(path)
    case Case.Tup(len, inf) => ()
    case Case.Field(_, _) => ()
  
  def applyHandler(hdr: Handler): Unit =
    hdr.sym.traverse
    hdr.resumeSym.traverse
    hdr.params.foreach(applyParamList)
    applySubBlock(hdr.body)
  
  def applyLam(lam: Lambda): Unit =
    applyParamList(lam.params)
    applySubBlock(lam.body)
  
class BlockTraverserShallow extends BlockTraverser:
  override def applyLam(lam: Lambda) = ()
  override def applyFunDefn(fun: FunDefn): Unit = ()
  override def applyDefn(defn: Defn): Unit = defn match
    case _: FunDefn | _: ClsLikeDefn => ()
    case _: ValDefn => super.applyDefn(defn)
  
  override def applyHandler(hdr: Handler): Unit = ()

class BlockDataTraverser extends BlockTraverserShallow:
  override def applySubBlock(b: Block): Unit = ()

