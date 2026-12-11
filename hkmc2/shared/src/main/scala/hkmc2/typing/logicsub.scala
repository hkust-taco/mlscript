package hkmc2
package typing
package logicsub


import scala.collection.mutable.{HashSet, HashMap, ListBuffer}
import scala.annotation.tailrec

import hkmc2.utils.*, shorthands.*
import utils.*

import Message.MessageContext
import semantics.*, Term.*, ucs.FlatPattern
import Elaborator.Ctx
import syntax.*
import Tree.*
import utils.Scope
import hkmc2.syntax.Keyword.out


class Typer(using tl: TL)(using Elaborator.State, Raise, codegen.Erasure, Ctx, Config):
  import tl.{trace, log}
  private val builtinOps = Elaborator.binaryOps ++ Elaborator.unaryOps ++ Elaborator.aliasOps.keySet

  /** Observe an unannotated function at its definition site, while its original
    * bounds are available and before subsequent statements can constrain captures. */
  protected def onInferredSignature(sym: Symbol, signature: InferredSignature): Unit = ()

  private def error(msg: Ls[Message -> Opt[Loc]], extraInfo: => Opt[Any] = N) =
    raise(ErrorReport(msg, extraInfo = extraInfo))
    Bot // TODO: error type?

  private def freshVar(origin: Symbol | Term, hint: Str = "")(using ctx: InfCtx) =
    InfVar(ctx.lvl, InfVarSymbol(origin, hint), false)
  private def freshWildcard(s: Symbol)(using InfCtx) = Wildcard(freshVar(s),freshVar(s))
  private def freshOuter(sym: Symbol)(using ctx: InfCtx): InfVar =
    InfVar(ctx.lvl + 1, InfVarSymbol(sym), true)
  private def freshEnv(sym: Symbol)(using ctx: InfCtx): InfVar =
    val s = InfVarSymbol(sym)
    val state = new InfVarState
    ctx.varSt += s -> state
    val env = InfVar(ctx.lvl, s, false)
    state.upperBounds.prepend(SubOr(env, ctx.outRegAcc))
    state.lowerBounds = ctx.outRegAcc :: Nil
    env

  private def mono(ty: InfType)(using InfCtx): Opt[Type] = ty match
    case x: Type => S(x)
    case PolyFunType(args, ret, eff) =>
      val a = args.map(mono)
      val r = mono(ret)
      if (r::a).exists(_.isEmpty) then N
      else S(InfCtx.funTy(a.flatten, r.get, eff))
    case _ => N

  private def monoOrErr(ty: InfType, sc: Located)(using InfCtx): Type =
    mono(ty).getOrElse(error(msg"General type is not allowed here." -> sc.toLoc :: Nil))

  private def tryMkMono(ty: InfType, sc: Located)(using InfCtx, CCtx, Scope): Type = ty match
    case pt: PolyType => tryMkMono(instantiate(pt), sc)
    case ft: PolyFunType =>
      mono(ft).getOrElse:
        error(msg"Expected a monomorphic type or an instantiable type here, but ${ty.show} found" -> sc.toLoc :: Nil)
    case ty: Type => ty

  private def typeAndSubstType(ty: Term, pol: Bool)
      (using map: Map[LocalSymbol, TypeArg], ctx: InfCtx, cctx: CCtx)
    : InfType =
    def mono(ty: Term, pol: Bool): Type = monoOrErr(typeAndSubstType(ty, pol), ty)
    trace[InfType](s"${ctx.lvl}. Typing type ${ty.showDbg}", r => s"~> ${r.showDbg}"):
      ty match
        case Ref(sym: LocalSymbol) =>
          log(s"Type lookup: ${sym.nme} ${sym.uid} ${map.keySet}")
          map.get(sym) match
            case S(Wildcard(in, out)) => if pol then out else in
            case S(ty: Type) => ty
            case N => ctx.get(sym) match
              case S(ty) => ty
              case _ => error(msg"Variable not found: ${sym.nme}" -> ty.toLoc :: Nil)
        case Term.TyApp(cls, targs) =>
          // log(s"Type application: ${cls.nme} with ${targs}")
          cls.symbol.flatMap(_.asTpe) match
            case S(tpeSym) =>
              if tpeSym.nme === "Any" then Top // FIXME hygiene
              else if tpeSym.nme === "Nothing" then Bot // FIXME hygiene
              else
                val defn = tpeSym.defn.get
                if targs.length != defn.tparams.length then
                  error(msg"Type arguments do not match class definition" -> ty.toLoc :: Nil)
                val ts = defn.tparams.lazyZip(targs).map: (tp, t) =>
                  t match
                  case Term.WildcardTy(in, out) => Wildcard(
                      in.fold(Bot)(t => mono(t, !pol)),
                      out.fold(Top)(t => mono(t, pol))
                    )
                  case _ =>
                    val ta = mono(t, pol)
                    tp.vce match
                      case S(false) => Wildcard.in(ta)
                      case S(true) => Wildcard.out(ta)
                      case N => ta
                val fs = ts.map(_ => false) // TODO
                ClassLikeType(tpeSym, ts, Nil, fs, N)
            case N => error(msg"Not a valid class: ${cls.describe}" -> cls.toLoc :: Nil)
        case FunTy(Term.Tup(params), ret, eff) =>
          val p = params.map {
            case Fld(_, p, _) => typeAndSubstType(p, !pol)
            case spd: Spd => lastWords(s"unexpected spread in function type parameters: $spd")
          }
          val e = eff.fold(Bot): e =>
            typeAndSubstType(e, pol) match
              case t: Type => t
              case _ => error(msg"Effect cannot be polymorphic." -> ty.toLoc :: Nil)
          PolyFunType(p, typeAndSubstType(ret, pol), e)
        case f @ Forall(tvs, outer, body) =>
          val outsym = outer.getOrElse(TempSymbol(S(f), N, "outer"))
          val outVar = freshOuter(outsym)(using ctx)
          val nestCtx = ctx.nestWithOuter(outVar)
          outer.foreach(sym => nestCtx += sym -> outVar)
          given InfCtx = nestCtx
          genPolyType(tvs, outVar, typeAndSubstType(body, pol))
        case Neg(t) => ~mono(t, !pol)
        case CompType(lhs, rhs, pol) =>
          if pol then mono(lhs, pol) | mono(rhs, pol) else mono(lhs, pol) & mono(rhs, pol)
        case UnitVal() => ctx.prim.unitTy
        case Lit(x) => InfCtx.litTy(x)
        case _ => ty.symbol.flatMap(_.asTpe) match
          case S(cls: (ClassSymbol | TypeAliasSymbol)) => typeAndSubstType(Term.TyApp(ty, Nil)(N), pol)
          case _ => error(msg"Invalid type" -> ty.toLoc :: Nil, S(ty)) // TODO

  private def genPolyType(tvs: Ls[QuantVar], outer: InfVar, body: => InfType)
      (using ctx: InfCtx, cctx: CCtx) =
    val bds = tvs.map:
      case qv @ QuantVar(sym, ub, lb) =>
        val tv = freshVar(sym)
        ctx += sym -> tv // TODO: a type var symbol may be better...
        tv -> qv
    bds.foreach:
      case (tv, QuantVar(_, ub, lb)) =>
        val v = ctx.varSt.getOrElseUpdate(tv.sym, new InfVarState)
        ub.foreach(ub => v.upperBounds.prepend(SubOr(tv, typeMonoType(ub))))
        lb.foreach(lb => v.lowerBounds = typeMonoType(lb) :: v.lowerBounds)
        val lbty = ctx.lbs(tv.sym).foldLeft[Type](Bot)(_ | _)
        val ubty = ctx.ubs(tv.sym).foldLeft[Type](Top)(_ & _)
        constrain(lbty, ubty)
    PolyType(bds.map(_._1), S(outer), Nil, body)

  private def typeType(ty: Term)(using ctx: InfCtx, cctx: CCtx): InfType =
    typeAndSubstType(ty, true)(using Map.empty)
  private def typeMonoType(ty: Term)(using InfCtx, CCtx) = monoOrErr(typeType(ty), ty)

  def typePurely(t: Term)(using InfCtx, Scope) =
    val (ty, eff) = typeCheck(t)
    given CCtx = CCtx.init(t, N)
    constrain(eff, Bot)
    ty

  private def constrain(x: Type, y: Type)(using ctx: InfCtx, cctx: CCtx): Unit =
    ctx.constrain(SubOr(x,y,N)) // TODO

  private def fundef(sym: Symbol, lam: Term, sig: Opt[Term])
      (using ctx: InfCtx, cctx: CCtx, scope: Scope) = lam match
    case Term.Lam(params, body) => sig match
      case S(sig) =>
        val sigTy = typeType(sig)
        ctx += sym -> sigTy
        ascribe(lam, sigTy)
        ()
      case N =>
        val outer = freshOuter(TempSymbol(S(lam), N, "outer"))(using ctx)
        given InfCtx = ctx.nestWithOuter(outer)
        val funTyV = freshVar(sym)
        ctx += sym -> funTyV // for recursive functions
        val (res, _) = typeCheck(lam)
        val funTy = tryMkMono(res, lam)
        {
          given CCtx = CCtx.init(lam, N)
          constrain(funTy, funTyV)
          val signature = generalize(funTy, S(outer), ctx.lvl + 1)
          ctx += sym -> signature.scheme
          onInferredSignature(sym, signature)
        }
    case _ =>
      error(msg"Function definition shape not yet supported for ${sym.nme}" -> lam.toLoc :: Nil)

  private class Subst(map: Map[InfVarSymbol, InfVar]) extends TypeMap:
    override def apply(pol: Bool)(t: Type) = t.toBasic match
      case v @ InfVar(_, s, _) => map.get(s).getOrElse(v)
      case t => super.apply(pol)(t)

  private def substMono(map: Map[InfVarSymbol, InfVar])(x: Type): Type =
    Subst(map)(true)(x)

  private def substMono(map: Map[InfVarSymbol, InfVar])(x: SubOr): SubOr = Subst(map)(x)

  private def subst(map: Map[InfVarSymbol, InfVar])(x: InfType): InfType =
    x match
      case _: PolyType => ???
      case PolyFunType(args, ret, eff) =>
        PolyFunType(args.map(subst(map)), subst(map)(ret), substMono(map)(eff))
      case x: Type => substMono(map)(x)

  /** Copies live scheme bounds onto fresh variables, preserving their order.
    * Each copied upper bound gets its own entry in the caller's store, so
    * selecting a fallback here leaves the frozen scheme available to other calls. */
  private def copyBounds(tvs: Ls[InfVar], map: Map[InfVarSymbol, InfVar])(using ctx: InfCtx, cc: CCtx): Unit =
    tvs.foreach: v =>
      ctx.varSt.get(v.sym).foreach: st =>
        val ns = new InfVarState
        ctx.varSt += map(v.sym).sym -> ns
        st.upperBounds.reverseIterator.foreach: c =>
          ctx.constraintScope.store(substMono(map)(c), ns.upperBounds)
        ns.lowerBounds = st.lowerBounds.map(substMono(map))

  private def instantiate(x: PolyType)(using ctx: InfCtx, cctx: CCtx) =
    val PolyType(tvs, outer, xbds, body) = x
    val env = freshEnv(TempSymbol(N, N, "env"))
    val map = (outer.map(_.sym -> env).toList ++ tvs.map(v =>
      val nv = InfVar(ctx.lvl, InfVarSymbol(InstSymbol(v.sym), v.sym.hint), false)
      tl.log(s"instantiate ${v.showDbg} ~> ${nv.showDbg}")
      v.sym -> nv
    )).toMap
    copyBounds(tvs, map)
    // TODO bound scheme
    xbds.foreach(k => ctx.constrain(substMono(map)(k)))
    subst(map)(body)

  private def skolemize(x: PolyType)(using ctx: InfCtx, cctx: CCtx) =
    val PolyType(tvs, outer, xbds, body) = x
    // * Note that by this point, the state is supposed to be frozen/treated as immutable
    // * `outer` is already skolemized when it is declared
    val map = tvs.map(v =>
      val sk = InfVar(ctx.lvl, InfVarSymbol(InstSymbol(v.sym), v.sym.hint), true)
      tl.log(s"skolemize ${v.showDbg} ~> ${sk.showDbg}")
      v.sym -> sk
    ).toMap
    copyBounds(tvs, map)
    // xbds.foreach(k => ctx.constrain(substMono(map)(k)))
    subst(map)(body)

  /** Quantifies the function's inference variables at its definition level.
    * Bounds and their fallbacks can mention variables absent from the function
    * type; each instantiation needs fresh copies of those variables as well. */
  private def generalize(ty: Type, outer: Opt[InfVar], lvl: Int)(using ctx: InfCtx): InferredSignature =
    val vars = List.newBuilder[InfVar]
    object Collect extends BoundTraverser:
      override def visitVariable(v: InfVar): Unit =
        if v.lvl === lvl && !v.isSkolem then
          vars += v
          super.visitVariable(v)
    Collect.visitType(ty)
    val bounds = ctx.constraintScope.extruded.reverseIterator.toList
    bounds.foreach(Collect.visitBound)
    TypeSimplifier.scheme(ty, vars.result(), outer, bounds)

  private def app(lhs: InfType, lhsEff: Type, rhs: Ls[Elem], t: Term)
      (using ctx: InfCtx, cctx: CCtx, scope: Scope)
    : (InfType, Type) = lhs match
    case PolyFunType(params, ret, eff) =>
    // * if the function type is known, we can directly use it
      if params.length != rhs.length
      then (error(msg"Incorrect number of arguments" -> t.toLoc :: Nil), Bot)
      else
        var resEff: Type = lhsEff | eff
        rhs.lazyZip(params).foreach:
          case (f: Fld, t) =>
            val (ty, ef) = ascribe(f.term, t)
            resEff |= ef
          case (spd: Spd, _) => TODO(s"spread arguments: $spd")
        (ret, resEff)
    case ClassLikeType(s, (params: ClassLikeType) :: ret :: eff :: Nil, _,_,_)
        if s === ctx.prim.fnSym => // && params.sym === ctx.prim.objSym =>
      app(PolyFunType(params.refinement.values.toList, ret.posPart, eff.posPart), lhsEff, rhs, t)
    case ty: PolyType => app(instantiate(ty), lhsEff, rhs, t)
    case funTy =>
      val (argTy, argEff) = rhs.flatMap:
          case f: Fld =>
            val (ty, eff) = typeCheck(f.term)
            Left(ty) :: Right(eff) :: Nil
          case spd: Spd => TODO(s"spread arguments: $spd")
        .partitionMap(x => x)
      val effVar = freshVar(TempSymbol(S(t), N, "eff"))
      val retVar = freshVar(TempSymbol(S(t), N, "app"))
      constrain(tryMkMono(funTy, t), InfCtx.funTy(argTy.map(tryMkMono(_, t)), retVar, effVar))
      (retVar, argEff.foldLeft[Type](effVar | lhsEff)((res, e) => res | e))


  private def selproj(t: Term, cls: Term, field: Tree.Ident)(using InfCtx, CCtx, Scope)
    : (InfType, Type) =
    val (ty, eff) = typeCheck(t)
    cls.symbol.flatMap(_.asCls.flatMap(sym => sym.defn.map(sym -> _))) match
      case S(clsSym -> clsDfn) =>
        val map = HashMap[LocalSymbol, TypeArg]()
        val targs = clsDfn.tparams.map {
          case TyParam(_, _, targ) =>
            val ty = freshWildcard(targ)
            map += targ -> ty
            ty
        }
        val fs = targs.map(_ => false) // TODO
        constrain(tryMkMono(ty, t), ClassLikeType(clsSym, targs, Nil, fs, N))
        require(clsDfn.paramsOpt.forall(_.variadic.isEmpty))
        (clsDfn.paramsOpt.fold(Nil)(_.params).map {
          case Param(sym = sym, sign = sign) =>
            if sym.nme === field.name then sign else N
        }.filter(_.isDefined)) match
          case S(res) :: Nil => (typeAndSubstType(res, pol = true)(using map.toMap), eff)
          case _ => (error(msg"${field.name} is not a valid member in class ${clsSym.nme}" -> t.toLoc :: Nil), Bot)
      case N => 
        (error(msg"Not a valid class: ${cls.describe}" -> cls.toLoc :: Nil), Bot)

  private def newobj(cls: Term, args: Ls[Term])(using InfCtx, CCtx, Scope) =
    cls.symbol.flatMap(_.asCls.flatMap(_.defn)) match
    case S(clsDfn: ClassDef.Parameterized) =>
      require(clsDfn.paramsOpt.forall(_.variadic.isEmpty))
      val argsList = args match
        case Nil => Nil
        case Term.Tup(elems) :: Nil => elems.map:
          case PlainFld(term) => term
          case _ => ???
        case _ => ???
      if argsList.length != clsDfn.params.params.length then
        (error(msg"The number of parameters is incorrect" -> cls.toLoc :: Nil), Bot)
      else
        val map = HashMap[LocalSymbol, TypeArg]()
        val targs = clsDfn.tparams.map {
          case TyParam(_, S(_), targ) =>
            val ty = freshVar(targ)
            map += targ -> ty
            ty
          case TyParam(_, N, targ) =>
            // val ty = freshWildcard // FIXME probably not correct
            val ty = freshVar(targ)
            map += targ -> ty
            ty
        }
        val effBuff = ListBuffer.empty[Type]
        require(clsDfn.paramsOpt.forall(_.variadic.isEmpty))
        argsList.iterator.zip(clsDfn.params.params).foreach {
          case (arg, Param(sign = S(sign))) =>
            val (ty, eff) = ascribe(arg, typeAndSubstType(sign, pol = true)(using map.toMap))
            effBuff += eff
          case _ => ???
        }
        val fs = targs.map(_ => false) // TOOD
        (ClassLikeType(clsDfn.sym, targs, Nil, fs, N), effBuff.foldLeft[Type](Bot)((res, e) => res | e))
    case S(clsDfn: ClassDef.Plain) => ??? // TODO
    case N => 
      (error(msg"Not a valid class: ${cls.describe}" -> cls.toLoc :: Nil), Bot)

  private def typeSplit
      (split: Split, sign: Opt[InfType])(using ctx: InfCtx, cc: CCtx, scope: Scope)
      : (InfType, Type) =
    import MatchCtx.*
    val res = sign.getOrElse(freshVar(new TempSymbol(N, N, "res")))
    val eff = freshVar(new TempSymbol(N, N, "eff"))
    val matching = ctx.arm.fold(new SplitTyping)(_.split)
    val incoming = ctx.arm.fold[MatchCtx](Always)(_.path)

    // Return the condition for falling off this subtree, relative to its
    // entry. The enclosing alternative receives both ways the branch can
    // fail, even when the consequent contains more scrutinees or bindings.
    def visit(split: Split, entry: MatchCtx)(using lexical: InfCtx): MatchCtx = split match
      case Split.Cons(Branch(ref, pat, cons), alts) =>
        val pattern = pat match
          case cp: FlatPattern.ClassLike =>
            val sym = cp.constructor.symbol.get.asCls.get
            val params = sym.defn.get.tparams
            S(ClassLikeType(sym, params.map(_ => Wildcard.empty), Nil, params.map(_ => false), N))
          case FlatPattern.Lit(literal) => S(InfCtx.litTy(literal))
          case _ => N
        pattern match
          case S(p) =>
            val s = matching.subject(ref, matching.under(entry, lexical).givenIn:
              tryMkMono(typeCheck(ref)._1, ref))
            val hit = Test(s, p, true)
            val miss = Test(s, p, false)
            val residual = visit(cons, entry.and(hit))
            // miss ∨ (hit ∧ residual) is equivalent to miss ∨ residual.
            val next = miss.or(residual)
            next.and(visit(alts, entry.and(next)))
          case N =>
            error(msg"Unsupported pattern" -> pat.toLoc :: Nil)
            Never
      case Split.Else(e) =>
        matching.under(entry, lexical).givenIn:
          constrain(ascribe(e, res)._2, eff)
        Never
      case Split.Let(name, term, tail) =>
        val nested = matching.under(entry, lexical).nest
        nested.givenIn:
          val (termTy, termEff) = typeCheck(term)
          constrain(termEff, eff)
          nested += name -> termTy
        visit(tail, entry)(using nested)
      case Split.End => Always
      case _ => ???

    val uncovered = incoming.and(visit(split, incoming))
    if uncovered != Never then matching.under(uncovered, ctx).constrain(SubOr(Top, Bot))
    (res, eff)

  def ascribe(lhs: Term, rhs: InfType)(using ctx: InfCtx, scope: Scope): (InfType, Type) = // TODO
  trace[(InfType, Type)](s"${ctx.lvl}. Ascribing ${lhs.showDbg} : ${rhs.showDbg}", res => s"! ${res._2.showDbg}"):
    given CCtx = CCtx.init(lhs, S(rhs))
    (lhs, rhs) match
    case (Term.Lam(PlainParamList(params), body), ft @ PolyFunType(args, ret, eff)) => // * annoted functions
      if params.length != args.length then
        (error(msg"Cannot type this ${lhs.describe} as ${rhs.show}" -> lhs.toLoc :: Nil), Bot)
      else
        val nestCtx = ctx.nest
        val argsTy = params.zip(args).map:
          case (Param(sym = sym), ty) =>
            nestCtx += sym -> ty
            ty
        given InfCtx = nestCtx
        val (_, effTy) = ascribe(body, ret)
        constrain(effTy, eff)
        (ft, Bot)
    case (Term.Lam(params, body), ft @ ClassLikeType(fn, (args: ClassLikeType)::ret::eff::Nil, _,_,_))
        if fn === ctx.prim.fnSym =>
      ascribe(lhs, PolyFunType(args.refinement.values.toList, ret.posPart, eff.posPart))
    case (term, pt @ PolyType(_, outer, _, _)) => // * generalize
      val nextCtx = outer match
        case S(outer) => ctx.nestWithOuter(outer)
        case N => ctx.nextLevel
      given InfCtx = nextCtx
      constrain(ascribe(term, skolemize(pt))._2, Bot) // * never generalize terms with effects
      (pt, Bot)
    case (Term.IfLike(_, IfLikeForm.ReturningIf, split), ty) => // * propagate
      typeSplit(split.getExpandedSplit, S(ty))
    case (Term.Asc(term, ty), rhs) =>
      ascribe(term, typeType(ty))
      ascribe(term, rhs)
    case (lhs, rhs: Type) => rhs.conjuncts.toList match
      case rhs :: Nil =>
        val (lhsTy, eff) = typeCheck(lhs)
        constrain(tryMkMono(lhsTy, lhs), monoOrErr(rhs, lhs))
        (rhs, eff)
      case cs =>
        val e = cs.map(c => ascribe(lhs, c)._2).reduce(_|_)
        (rhs, e)
    case _ =>
      val (lhsTy, eff) = typeCheck(lhs)
      rhs match
        case pf: PolyFunType if mono(pf).isEmpty =>
          (error(msg"Cannot type non-function term ${lhs.toString} as ${rhs.show}" -> lhs.toLoc :: Nil), Bot)
        case _ =>
          constrain(tryMkMono(lhsTy, lhs), monoOrErr(rhs, lhs))
          (rhs, eff)

  def typeCheck(t: Term)(using ctx: InfCtx, scope: Scope): (InfType, Type) =
  trace[(InfType, Type)](s"${ctx.lvl}. Typing ${t.showDbg}", r => s": (${r._1.showDbg}, ${r._2.showDbg})"):
    given CCtx = CCtx.init(t, N)
    t match
      case Term.Error() => (Bot, Bot) // TODO: error type?
      case UnitVal() | OmittedResult() => (ctx.prim.unitTy, Bot)
      case Lit(lit) => (InfCtx.litTy(lit), Bot)
      case r: (Ref| SimpleRef) =>
        ctx.get(r.sym) match
          case Some(ty) => (ty, Bot)
          case _ => (error(msg"Variable not found: ${r.sym.nme}" -> t.toLoc :: Nil), Bot)
      case t @ Term.App(lhs, Term.Tup(rhs)) =>
        val (funTy, lhsEff) = typeCheck(lhs)
        app(funTy, lhsEff, rhs, t)
      case trm @ Term.Sel(t, l) =>
        val (ty, eff) = typeCheck(t)
        val r = freshVar(trm, "")
        constrain(tryMkMono(ty, t) , InfCtx.refinedObj(Ls(l -> r)))
        (r, eff)
      case sel @ Term.SynthSel(Ref(_: TopLevelSymbol), nme) if sel.symbol.isDefined =>
        typeCheck(Ref(sel.symbol.get)(sel.nme, N))
      case Term.SelProj(term, cls, field) => selproj(term, cls, field)
      case Term.Tup(fields) => // TODO tup type
        var eff: Type = Bot
        val fs = fields.zipWithIndex.map:
          case (f: Fld, i) =>
            val (ty, ef) = typeCheck(f.term)
            eff |= ef
            (Tree.Ident(i.toString): Tree.Ident, tryMkMono(ty, f))
          case (spd: Spd, _) => TODO(s"spread arguments: $spd")
        (InfCtx.refinedObj(fs), eff)
      case Term.IfLike(_, IfLikeForm.ReturningIf, split) =>
        typeSplit(split.getExpandedSplit, N)
      case Lam(PlainParamList(params), body) =>
        val nestCtx = ctx.nest
        given InfCtx = nestCtx
        val tvs = params.map:
          case Param(sym = sym, sign = sign) =>
            val ty = sign.map(s => typeType(s)(using nestCtx)).getOrElse(freshVar(sym))
            nestCtx += sym -> ty
            ty
        val (bodyTy, eff) = typeCheck(body)
        (PolyFunType(tvs, bodyTy, eff), Bot)     
      case Blk(stats, res) =>
        val effBuff = ListBuffer.empty[Type]
        def goStats(stats: Ls[Statement]): Unit = stats match
          case Nil => ()
          case (term: Term) :: stats =>
            effBuff += typeCheck(term)._2
            goStats(stats)
          case LetDecl(sym, _) :: DefineVar(sym2, rhs) :: stats =>
            require(sym2 is sym)
            val (rhsTy, eff) = typeCheck(rhs)
            effBuff += eff
            ctx += sym -> rhsTy
            goStats(stats)
          case (td @ TermDefinition(k = Fun, params = ps :: Nil, sign = sig, body = S(body))) :: stats =>
            fundef(td.sym, Term.Lam(ps, body), sig)
            goStats(stats)
          case (td @ TermDefinition(k = Fun, params = Nil, sign = sig, body = S(body))) :: stats =>
            fundef(td.sym, body, sig)  // * may be a case expressions
            goStats(stats)
          case (td1 @ TermDefinition(k = Fun, sign = S(sig), body = None)) :: (td2 @ TermDefinition(k = Fun, body = S(body))) :: stats
           if td1.sym === td2.sym => goStats(td2 :: stats) // * avoid type check signatures twice
          case (td @ TermDefinition(k = Fun, sign = S(sig), body = None)) :: stats =>
            ctx += td.sym -> typeType(sig)
            goStats(stats)
          case (clsDef: ClassDef) :: stats =>
            // typeNames.add(clsDef.sym.nme)
            // clsDef.ext match
            //   case S(Term.New(ty, _, N)) => createADTCtor(clsDef, ty)
            //   case _ => ()
            goStats(stats)
          case (modDef: ModuleOrObjectDef) :: stats =>
            // typeNames.add(modDef.sym.nme)
            goStats(stats)
          case Import(sym, str, pth) :: stats =>
            goStats(stats) // TODO:
          case (_: SetConfig) :: _ =>
          case stat :: _ =>
            TODO(stat)
        goStats(stats)
        val (ty, eff) = typeCheck(res)
        (ty, effBuff.foldLeft(eff)((res, e) => res | e))
      case Term.New(cls, args, N) => newobj(cls, args)
      case Term.Asc(term, ty) =>
        val res = typeType(ty)(using ctx)
        ascribe(term, res)
      case Term.Annotated(Annot.Untyped, _) => (Bot, Bot)
      case _ =>
        (error(msg"The logic-subtyping checker does not support this ${t.describe}." -> t.toLoc :: Nil), Bot)
