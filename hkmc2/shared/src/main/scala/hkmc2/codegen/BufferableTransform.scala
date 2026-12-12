package hkmc2
package codegen

import scala.annotation.tailrec

import hkmc2.utils.*, shorthands.*
import hkmc2.utils.*
import hkmc2.utils.SymbolSubst

import syntax.{Literal, Tree}
import semantics.*
import semantics.Elaborator.{Ctx, ctx}
import semantics.Elaborator.State
import hkmc2.Message.MessageContext
import hkmc2.syntax.Tree.DummyTypeDef

class BufferableTransform()(using State, Raise):
  def transform(prog: Program): Program =
    val transformer = new BlockTransformer(SymbolSubst.Id):
      override def applyDefn(defn: Defn)(k: Defn => Block): Block = defn match
        case cls: ClsLikeDefn if cls.k is syntax.Cls =>
          cls.bufferable.fold(super.applyDefn(defn)(k)): bufferable =>
            val companionSym = ModuleOrObjectSymbol(DummyTypeDef(syntax.Mod), new Tree.Ident(cls.sym.nme))
            val clsSizeSym = BlockMemberSymbol("size", Nil, false)
            val clsSizeTermSym = TermSymbol(syntax.ImmutVal, S(companionSym), new Tree.Ident("size"), erasure = S(ErasedType.Int))
            val pubFieldMap: Map[Symbol, Symbol] = cls.publicFields.toMap
            val fields = cls.privateFields ++ cls.publicFields.map(_._2)
            val fieldMap: Map[Symbol, Int] = fields.zipWithIndex.toMap
            def mkSymbolReplacer(params: List[LoweredParamList]): (List[LoweredParamList], Map[SimpleSymbol, SimpleSymbol]) =
              val allVars = params.flatMap(_.allParams).map(_.sym)
              // TODO: https://github.com/hkust-taco/mlscript/pull/504#discussion_r3827173721
              val varMap = allVars
                .map: sym =>
                  (sym, VarSymbol(sym.id, erasedType = N, mut = sym.mut))
                .toMap
              def mapParam(p: Param) =
                Param(p.flags, varMap(p.sym), p.sign, p.modulefulness, p.annotations)(p.toLoc)
              (params.map(pl => LoweredParamList(pl.flags, pl.params.map(mapParam), pl.restParam.map(mapParam))(pl.toLoc)), varMap.toMap)
            def mkFieldReplacer(buf: VarSymbol, baseIdx: VarSymbol, symMap: Map[SimpleSymbol, SimpleSymbol]) =
              // The offsets of the fields in the buffer are never negative, so the accesses index the buffer as plain
              // property keys. A checked index would count a negative index from the end of the buffer.
              def getOffset(off: Int, loc: Opt[Loc])(k: Path => Block): Block =
                val idxSymbol = new TempSymbol(N, initErasedType = S(ErasedType.Int), "idx")
                Scoped(Set.single(idxSymbol), Assign(idxSymbol, Call(State.builtinOpsMap("+").asSimpleRef, (baseIdx.asSimpleRef.asArg :: Value.Lit(Tree.IntLit(off))(N).asArg :: Nil) ne_:: Nil)(CallMetadata.defaultMlsFun, N),
                  k(DynSelect(buf.asSimpleRef.selSN("buf"), idxSymbol.asSimpleRef, DynSelectKind.Unknown)(loc))))
              def assignToOffset(off: Int, r: Result, rst: Block) =
                val idxSymbol = new TempSymbol(N, initErasedType = S(ErasedType.Int), "idx")
                Scoped(Set.single(idxSymbol), Assign(idxSymbol, Call(State.builtinOpsMap("+").asSimpleRef, (baseIdx.asSimpleRef.asArg :: Value.Lit(Tree.IntLit(off))(N).asArg :: Nil) ne_:: Nil)(CallMetadata.defaultMlsFun, N),
                  AssignDynField(buf.asSimpleRef.selSN("buf"), idxSymbol.asSimpleRef, DynSelectKind.Unknown, r, applyBlock(rst))))
              new BlockTransformer(SymbolSubst.Id):
                override def applySimpleSymbol(sym: SimpleSymbol): SimpleSymbol = symMap.getOrElse(sym, sym)
                override def applyBlock(b: Block): Block = b match
                  case Assign(l: (LocalVarSymbol | TermSymbol), r, rst) =>
                    fieldMap.get(l).fold(super.applyBlock(b)): off =>
                      applyResult(r): r2 =>
                        assignToOffset(off, r2, applyBlock(rst))
                  case af @ AssignField(l, n, r, rst) =>
                    af.symbol.flatMap(sym => fieldMap.get(sym).orElse(pubFieldMap.get(sym).flatMap(fieldMap.get)))
                      .fold(super.applyBlock(b)): off =>
                        applyResult(r): r2 =>
                          assignToOffset(off, r2, applyBlock(rst))
                  case Define(defn: ValDefn, rst) =>
                    fieldMap.get(defn.tsym).fold(super.applyBlock(b)): off =>
                      applyResult(defn.rhs): r2 =>
                        assignToOffset(off, r2, applyBlock(rst))
                  case _ => super.applyBlock(b)
                override def applyPath(p: Path)(k: Path => Block): Block = p match
                  case sel: Select =>
                    sel.symbol.fold(super.applyPath(p)(k)): sym =>
                      fieldMap.get(sym).orElse(pubFieldMap.get(sym).flatMap(fieldMap.get(_))).fold(super.applyPath(p)(k)): off =>
                        getOffset(off, p.toLoc): res =>
                          k(res)
                  case r: Value.Ref =>
                    fieldMap.get(r.symbol).fold(super.applyPath(p)(k)): off =>
                      getOffset(off, p.toLoc): res =>
                        k(res)
                  case _ => super.applyPath(p)(k)
            def transformFunDefn(f: FunDefn, isCtor: Bool): FunDefn =
              val buf = VarSymbol(new Tree.Ident("buf"), erasedType = N, mut = false)
              val idx = VarSymbol(new Tree.Ident("idx"), erasedType = S(ErasedType.Int), mut = false)
              val (newParams, symMap) = mkSymbolReplacer(f.params)
              val blk = mkFieldReplacer(buf, idx, symMap).applyBlock(f.body)
              val signature = FunDefn.Signature.fromParams(LoweredParamList.plain(
                Param.simple(buf) :: Param.simple(idx) :: Nil)(N) :: newParams, ErasedResult.fromAnnotations(N, f.annotations))
              val dSym = SymbolRefresher.copyTermSymbol(f.dSym, f.owner, S(signature.erasure))
              // A buffer-based function has another calling convention than the method it derives from, so it is a new
              // definition with its own binding; with `@buffered`, it is all that remains of the method.
              val sym = BlockMemberSymbol(f.sym.nme, Nil, f.sym.nameIsMeaningful)
              FunDefn(f.owner, sym, dSym, signature,
                if isCtor then Begin(blk, Return(idx.asSimpleRef)) else blk)(f.configOverride, f.annotations)
            val fakeCtor = transformFunDefn(FunDefn.withFreshSymbol(
                S(companionSym), 
                BlockMemberSymbol("ctor", Nil, false), 
                cls.paramsOpt.toList ::: cls.auxParams,
                N, Begin(cls.preCtor, cls.ctor),
              )(N, annotations = Nil), true)
            val transformedMethods = cls.methods.map(transformFunDefn(_, false))
            val transformedKeys = cls.methods.zip(transformedMethods).flatMap: (before, after) =>
              cls.methodKeys.get(before.dSym).map(after.dSym -> _)
            .toMap
            val fakeCompanion = ClsLikeBody(
              companionSym,
              fakeCtor :: transformedMethods,
              Nil,
              clsSizeSym -> clsSizeTermSym :: Nil,
              Define(ValDefn(clsSizeTermSym, clsSizeSym, Value.Lit(Tree.IntLit(fields.size))(N))(N, Nil), End()),
              annotations = Nil,
              methodKeys = transformedKeys,
            )
            k:
              ClsLikeDefn(
                cls.owner,
                cls.isym,
                cls.sym,
                cls.ctorSym,
                cls.k,
                if bufferable then cls.paramsOpt else N,
                if bufferable then cls.auxParams else Nil,
                cls.parentPath,
                if bufferable then cls.methods else Nil,
                cls.privateFields,
                cls.publicFields,
                if bufferable then cls.preCtor else End(),
                if bufferable then cls.ctor else End(),
                S(fakeCompanion),
                cls.bufferable,
                cls.termCompanion,
                if bufferable then cls.methodKeys else Map.empty,
              )(cls.configOverride, cls.annotations)
        case _ => super.applyDefn(defn)(k)
    transformer.applyProgram(prog)
