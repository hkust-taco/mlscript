package hkmc2
package typing
package logicsub


import scala.collection.mutable.{HashSet, HashMap}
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


/** Visit free variables even in the bounds of a nested polymorphic
  * member. Return true from follow to include a free variable's own
  * bounds. Each binder has a unique identity in the constraint graph. */
private abstract class FreeVariables(using InfCtx) extends BoundTraverser:
  private val bound = HashSet.empty[InfVar]
  override def visitType(t: InfType): Unit = t match
    case p: PolyType =>
      bound ++= p.tvs
      bound ++= p.outer
      super.visitType(p)
    case t => super.visitType(t)
  final override def visitVariable(v: InfVar): Unit =
    if bound(v) || follow(v) then super.visitVariable(v)
  protected def follow(v: InfVar): Bool

/** Collect the free variables owned by this level. Bounds and fallbacks can
  * mention variables absent from the result. Each instantiation needs
  * fresh copies of those variables as well. */
private def quantify(ty: InfType, bounds: Ls[SubOr], roots: IterableOnce[InfType], parameters: InfVar => Bool)
    (using ctx: InfCtx): Ls[InfVar] =
  val vars = List.newBuilder[InfVar]
  object Collect extends FreeVariables:
    protected def follow(v: InfVar): Bool =
      // A recursive call can carry a sibling's rigid parameter into
      // this definition. Abstract it here too. Only this header's own
      // parameters already have binders in the resulting scheme.
      if v.lvl === ctx.lvl && !parameters(v) then
        vars += v
        true
      else false
  Collect.visitType(ty)
  roots.iterator.foreach(Collect.visitType)
  bounds.foreach(Collect.visitBound)
  vars.result()

/** A member refers to its receiver through free variables. Visit the
  * bounds of method-local binders, stopping as soon as we enter the
  * enclosing class. A bound stored on a class variable belongs to the
  * class as a whole, even when it mentions another member's result. */
private[logicsub] object MemberVariables:
  def apply(ty: InfType)(using ctx: InfCtx): Ls[InfVar] =
    val free = List.newBuilder[InfVar]
    object Collect extends FreeVariables:
      protected def follow(v: InfVar): Bool =
        if v.lvl === ctx.lvl then free += v
        false
    Collect.visitType(ty)
    free.result()

  /** After linking an SCC, put the auxiliaries of a deferred call under
    * the method's own binder. A call to another provisional constructor
    * may leave those variables at the common level. Never cross a free
    * receiver variable to reach them. Written binders stay first for
    * explicit specialization. */
  def bindCalls(ty: InfType, receiver: Receiver)(using ctx: InfCtx): InfType =
    // Check the direct dependencies before following any bounds. An
    // unknown variable might also occur in the bounds of a call root,
    // where quantifying it would hide a missing receiver dependency.
    val (roots, others) = apply(ty).partition(ctx.constraintScope.callRoots)
    require(others.forall(receiver.supplies))
    if roots.isEmpty then return ty
    val locals = quantify(Top, Nil, roots, receiver.supplies)
    if locals.isEmpty then ty else ty match
      case p: PolyType => p.copy(tvs = p.tvs ::: locals)
      case f: PolyFunType => PolyType(locals, N, Nil, f)
      case _ => ty

/** Infer types and check uses against their declarations. Clients that
  * inspect declarations after inference can retain the original schemes
  * and class body scopes alongside the types used at call sites. */
class Typer(retainSignatures: Bool)(using tl: TL)(using Elaborator.State, Raise, codegen.Erasure, Ctx, Config):
  import tl.{trace, log}
  import InfCtx.mono
  require(config.language.useNewResolution, "Logic subtyping requires the new resolver")

  private def error(msg: Ls[Message -> Opt[Loc]], extraInfo: => Opt[Any])(using ctx: InfCtx): Type =
    raise(ErrorReport(msg, extraInfo = extraInfo))
    ctx.prim.recovery

  private def failedResolution(t: Term): Bool = t.withoutCaptures match
    case Term.Error() => true
    case node: PossiblyErroneous => node.isErroneous
    case _ => false

  private def typeArgumentError(ty: Term, cls: TypeLikeDef, supplied: Int)(using InfCtx): Type =
    val count = cls.tparams.length
    error(msg"Type '${cls.sym.nme}' expects $count type ${"argument".pluralized(count)}, but got $supplied." ->
      ty.toLoc :: msg"The type is declared here." -> cls.headerLoc :: Nil, N)

  private def freshVar(origin: Symbol | Term, hint: Str)(using ctx: InfCtx) =
    InfVar(ctx.lvl, InfVarSymbol(origin, hint), false)
  private def markLocation(v: InfVar)(using ctx: InfCtx): Unit =
    ctx.varSt.getOrElseUpdate(v.sym, new InfVarState).location = true
  private def freshWildcard(s: Symbol)(using InfCtx) = Wildcard(freshVar(s, ""),freshVar(s, ""))
  private def freshOuter(sym: Symbol)(using ctx: InfCtx): InfVar =
    InfVar(ctx.lvl + 1, InfVarSymbol(sym, ""), true)

  private def monoOrErr(ty: InfType, sc: Located)(using InfCtx): Type =
    mono(ty).getOrElse(error(msg"General type is not allowed here." -> sc.toLoc :: Nil, N))

  private def tryMkMono(ty: InfType, sc: Located, expected: Type)(using InfCtx, CCtx, Scope): Type = ty match
    case w: WhenInhabited[InfType] =>
      nameResult(w.domain, tryMkMono(w.value, sc, expected), summon[CCtx].origin, "app")
    case pt: PolyType => tryMkMono(instantiateFor(pt, expected), sc, expected)
    case ft: PolyFunType =>
      // A later callback can supply surplus arguments without checking
      // their types. A fixed arrow must ignore every such argument.
      val view = if ft.arity.fixed then ft else
        val callback = arrow(expected)
        if ft.arity.hasRest then
          val reason = callback match
            case S(_) => msg"Cannot use variadic function ${ft.show} as ${expected.show}. Its rest parameter would collect surplus arguments."
            case N => msg"The logic-subtyping checker cannot use a variadic function of type ${ft.show} without an expected variadic function type."
          return error(reason -> sc.toLoc :: Nil, N)
        // Optional positions can become required, but none may be hidden.
        if callback.exists(f => f.arity.leading < ft.arity.leading && ft.arity.accepts(f.arity.leading)) then
          return error(msg"Cannot use ${ft.show} as ${expected.show}. An optional parameter would receive a surplus argument." ->
            sc.toLoc :: Nil, N)
        ft.copy(params = ft.params.copy(arity = TupleArity.fixed(ft.arity.leading)))
      mono(view).getOrElse:
        error(msg"Expected a monomorphic type or an instantiable type here, but ${ty.show} found" -> sc.toLoc :: Nil, N)
    case ty: Type => ty

  /** The class argument environment for one annotation. A projection may
    * put the same syntax under both polarities at each invariant application.
    * Cache each interpretation per lexical scope to share nested applications
    * without identifying variables bound by distinct quantifiers. */
  private final class TypeBindings(val arguments: Map[LocalSymbol, TypeArg]):
    val polarized = arguments.valuesIterator.exists:
      case Wildcard(in, out) => in ne out
      case _: Type => false
    lazy val cache = HashMap.empty[(Term, Bool, InfCtx), Type]

  private def classBindings(owner: BaseTypeSymbol, args: Ls[TypeArg]): TypeBindings =
    val params = owner.defn.get.tparams
    require(params.lengthCompare(args) === 0)
    new TypeBindings(params.lazyZip(args).map((p, a) => p.sym -> a).toMap)

  // An overload can check a lambda several times, and every projection
  // reinterprets the same field annotation. Report each ill-formed source
  // combination once, while returning recovery on every interpretation.
  private lazy val invalidCombinations = HashSet.empty[Term]

  /** Close a transparent application over the free binders of its resolved
    * declaration. A syntactically present but unused formal can grow on a
    * recursive edge. Dropping it from the key is necessary for termination. */
  private def applyAlias(alias: semantics.TypeDef, args: Ls[TypeArg], positive: Bool)
      (using bindings: TypeBindings, ctx: InfCtx, cc: CCtx): Type =
    val rhs = alias.rhs.get
    rhs.typeInterpretation.flatMap(_.aliasDependencies) match
      case N => ctx.prim.recovery
      case S(used) =>
        val scope = ctx.constraintScope.aliases
        val template = scope.templates.getOrElseUpdate(alias.sym, {
          new AliasTemplate(scope, alias, used, env =>
            val local = new TypeBindings(env.toMap[LocalSymbol, TypeArg])
            monoOrErr(typeAndSubstType(rhs, true)(using local, ctx, cc.annotation(rhs)), rhs))
        })
        template.bind(args): sym =>
          bindings.arguments.get(sym) match
            case S(w: Wildcard) if !positive => Wildcard(w.out, w.in)
            case S(value) => value
            case N => ctx.get(sym) match
              case S(WhenInhabited(_, value: Type)) => value
              case _ => untyped("type variable", sym, rhs)

  // A bound can mention the class being defined. Check each application
  // in the source once along a recursive path through the bounds.
  private lazy val checkingBounds = HashSet.empty[Term]

  private def boundedArguments(site: Term, params: Ls[TyParam], args: Ls[TypeArg])
      (using bindings: TypeBindings, ctx: InfCtx, cc: CCtx): Ls[TypeArg] =
    if !checkingBounds.add(site) then return args
    try
      val local = new TypeBindings(bindings.arguments ++ params.lazyZip(args).map((p, t) => p.sym -> t))
      def bound(t: Term, positive: Bool) = monoOrErr(typeAndSubstType(t, positive)(using local), t)
      params.lazyZip(args).map: (p, arg) =>
        val lo = p.lower.fold(Bot)(bound(_, true))
        val hi = p.upper.fold(Top)(bound(_, false))
        checkStorage(site, lo, arg.posPart)
        checkStorage(site, arg.negPart, hi)
        arg match
          case _: Wildcard => Wildcard(arg.negPart | lo, arg.posPart & hi)
          case _ => arg
    finally checkingBounds.remove(site)

  private def typeAndSubstType(ty: Term, pol: Bool)
      (using bindings: TypeBindings, ctx: InfCtx, cctx: CCtx)
    : InfType =
    def mono(t: Term, positive: Bool): Type =
      if bindings.polarized then
        bindings.cache.getOrElseUpdate((t, positive, ctx), monoOrErr(typeAndSubstType(t, positive), t))
      else monoOrErr(typeAndSubstType(t, positive), t)
    val map = bindings.arguments
    def lookup(sym: LocalSymbol): InfType =
      log(s"Type lookup: ${sym.nme} ${sym.uid} ${map.keySet}")
      map.get(sym) match
        case S(Wildcard(in, out)) => if pol then out else in
        case S(ty: Type) => ty
        case N => ctx.get(sym) match
          case S(WhenInhabited(d, ty)) if d.isEmpty => ty
          case _ => untyped("type variable", sym, ty)
    trace[InfType](s"${ctx.lvl}. Typing type ${ty.showDbg}", r => s"~> ${r.showDbg}"):
      ty.withoutCaptures match
        case _ if failedResolution(ty) => ctx.prim.recovery
        case DynTy() => ctx.prim.dynamic
        case SimpleRef(sym: LocalSymbol) => lookup(sym)
        case Term.TyApp(cls, targs) =>
          // log(s"Type application: ${cls.nme} with ${targs}")
          cls.completedTypeSymbol match
            case S(tpeSym) =>
              if tpeSym === ctx.prim.builtins.Any then Top
              else if tpeSym === ctx.prim.builtins.Nothing then Bot
              else
                val defn = tpeSym.defn.get
                val transparent = defn match
                  case alias: semantics.TypeDef if alias.rhs.isDefined => S(alias)
                  case _ => N
                if targs.length > defn.tparams.length || targs.length < defn.tparams.length && transparent.isEmpty
                then return typeArgumentError(ty, defn, targs.length)
                // Missing trailing alias arguments receive unrestricted bounds.
                val bounded = defn.tparams.exists(p => p.upper.nonEmpty || p.lower.nonEmpty)
                // A projected Cell[T] must accept only the receiver's
                // input bound, even though it can return its output bound.
                // Interpret a shared argument once per needed polarity.
                def argument(t: Term, variance: Opt[Bool]): TypeArg =
                  lazy val output = mono(t, pol)
                  TypeArg.forParameter(variance, if bindings.polarized then mono(t, !pol) else output, output)
                val written = defn.tparams.lazyZip(targs).map: (tp, t) =>
                  t match
                  case Term.ExactBounds(bound) => argument(bound, N)
                  case Term.WildcardTy(in, out) => Wildcard(
                      in.fold(Bot)(t => mono(t, !pol)),
                      out.fold(Top)(t => mono(t, pol))
                    )
                  case _ => argument(t, if transparent.nonEmpty then N else tp.vce)
                // A declaration supplies shorthand for a plain argument.
                // Apply bounds to the resulting interval exactly as for an
                // explicit interval, without discarding either endpoint.
                val ts = if !bounded then written else
                  boundedArguments(ty, defn.tparams.take(written.length), written)
                transparent match
                  case S(alias) => applyAlias(alias, ts, pol)
                  case N => ClassLikeType(ctx.prim.classTag(tpeSym), ts, Nil, ts.map(_ => false), N)
            case N => error(msg"Not a valid class: ${cls.describe}" -> cls.toLoc :: Nil, N)
        case Term.Rcd(_, stats) =>
          val fields = stats.collect:
            case f: RcdField if f.key.isDefined =>
              val field = FieldType.declared(f, pol)(mono)
              field.write.foreach(in => checkStorage(f.rhs, in, field.read))
              FieldLabel.from(f.key.get) -> field
          if fields.lengthCompare(stats) =/= 0 then ctx.prim.recovery
          else InfCtx.refinedObj(fields.reverse.distinctBy(_._1).reverse)
        case Term.Tup(fields) =>
          val elems = tupleElements(fields)
          if unknownSpread(elems).isDefined then ctx.prim.recovery
          else InfCtx.tupTy(elems.map(e => mono(e.term, pol)))
        case FunTy(Term.Tup(params), ret, eff) =>
          val args = params.map:
            case field: Fld => typeAndSubstType(field.term, !pol)
            case spd: Spd => restElement(typeAndSubstType(spd.term, !pol), spd)
          val e = eff.fold(Bot): e =>
            typeAndSubstType(e, pol) match
              case t: Type => t
              case _ => error(msg"Effect cannot be polymorphic." -> ty.toLoc :: Nil, N)
          PolyFunType(args, typeAndSubstType(ret, pol), e, FunctionParams(params))
        case Constrained(constraints, body) =>
          // Solve while the enclosing quantifier's variables are flexible.
          // Instantiation and skolemization both copy the resulting bounds.
          constraints.foreach: c =>
            val (sub, sup) = c.dir match
              case SubDir.Sub => c.lhs -> c.rhs
              case SubDir.Sup => c.rhs -> c.lhs
            checkStorage(sub, mono(sub, pol), mono(sup, !pol))
          typeAndSubstType(body, pol)
        case f @ Forall(tvs, outer, body) =>
          val outsym = outer.getOrElse(TempSymbol(S(f), N, "outer"))
          val outVar = freshOuter(outsym)(using ctx)
          val nestCtx = ctx.nestWithOuter(outVar)
          outer.foreach(sym => nestCtx += sym -> outVar)
          given InfCtx = nestCtx
          genPolyType(tvs, outVar, pol, typeAndSubstType(body, pol))
        case Neg(t) => ctx.prim.negatedPattern(t)(mono(_, !pol)) match
          case Right(pattern) => pattern
          case Left(Term.Error()) => ctx.prim.recovery
          case Left(invalid) =>
            error(msg"Only runtime patterns can be negated in a type." -> invalid.toLoc :: Nil, N)
        case _: Term.CompType =>
          WellFormed(ctx.prim, cctx.cache.facts).compose[Type](ty)(
            mono(_, pol), (a, b, union) => if union then a | b else intersection(ty, a, b),
            (t, reason) => if invalidCombinations.add(t) then raise(ErrorReport(reason -> t.toLoc :: Nil)))
        case UnitVal() => ctx.prim.unitTy
        case Lit(x) => InfCtx.litTy(x)
        case _ => ty.completedTypeSymbol match
          case S(_) => typeAndSubstType(Term.TyApp(ty, Nil)(N), pol)
          case _ => error(msg"Invalid type" -> ty.toLoc :: Nil, S(ty)) // TODO

  private def checkStorage(site: Term, input: Type, output: Type)(using ctx: InfCtx, cc: CCtx): Unit =
    if input != output && input != Bot && output != Top then ctx.constraintScope.aliases.check:
      ctx.constrain(SubOr(input, output, N))(using cc.annotation(site), tl, summon[Raise])

  /** Combine the structural and nominal views of the same storage.
    * Either reference may write to a mutable field before the other reads
    * it. Check the two cross obligations as well as each view's own bounds. */
  private def intersection(site: Term, left: Type, right: Type)(using ctx: InfCtx, cc: CCtx): Type =
    def refine(base: ClassLikeType, row: ClassLikeType): Type =
      val fields = row.refinement.map: (label, field) =>
        val existing = base.fieldsByLabel.get(label).orElse:
          base.declaration(label).flatMap: (member, declared) =>
            if field.write.isDefined && member.k =/= MutVal then
              error(msg"Field '${FieldLabel.display(label)}' is not mutable." -> site.toLoc ::
                msg"The member is declared here." -> member.toLoc :: Nil, N)
            // Even an unannotated val must contain a value. A method
            // returning Nothing places no such condition on the receiver.
            declared.orElse(Option.when(member.k.isInstanceOf[syntax.Val])(Top))
        val result = existing.fold(field): other =>
          other.write.foreach(checkStorage(site, _, field.read))
          field.write.foreach(checkStorage(site, _, other.read))
          other.meet(field)
        label -> result
      base.copy(refinement = instanceFields(base.refinement, fields))
    ClassLikeType.intersection(ctx.prim, left, right)(refine)

  private def genPolyType(tvs: Ls[QuantVar], outer: InfVar, pol: Bool, body: => InfType)
      (using bindings: TypeBindings, ctx: InfCtx, cctx: CCtx) =
    val variables = bindTypes(tvs, rigid = false)
    installBounds(variables, tvs, pol)
    PolyType(variables, S(outer), Nil, body)

  private def bindTypes(params: Ls[QuantVar], rigid: Bool)(using ctx: InfCtx): Ls[InfVar] =
    params.map: param =>
      val v = InfVar(ctx.lvl, InfVarSymbol(param.sym, ""), rigid)
      ctx += param.sym -> v
      v

  private def installBounds(vars: Ls[InfVar], params: Ls[QuantVar], pol: Bool)
      (using bindings: TypeBindings, ctx: InfCtx, cc: CCtx): Unit =
    vars.lazyZip(params).foreach:
      case (tv, QuantVar(_, ub, lb)) if ub.isDefined || lb.isDefined =>
        val v = ctx.varSt.getOrElseUpdate(tv.sym, new InfVarState)
        // A method's bounds can mention parameters of the declaring class.
        // Project each side in the same direction as a subtype obligation.
        ub.foreach(ub => v.upperBounds.prepend(SubOr(tv, monoOrErr(typeAndSubstType(ub, !pol), ub), N)))
        lb.foreach(lb => v.lowerBounds = monoOrErr(typeAndSubstType(lb, pol), lb) :: v.lowerBounds)
        val lbty = ctx.lbs(tv.sym).foldLeft[Type](Bot)(_ | _)
        val ubty = ctx.ubs(tv.sym).foldLeft[Type](Top)(_ & _)
        constrain(lbty, ubty)
      case _ => ()

  private def typeType(ty: Term)(using ctx: InfCtx, cctx: CCtx): InfType =
    typeAndSubstType(ty, true)(using new TypeBindings(Map.empty))
  private def typeMonoType(ty: Term)(using InfCtx, CCtx) = monoOrErr(typeType(ty), ty)

  def typePurely(t: Term)(using InfCtx, Scope) =
    given CCtx = CCtx.init(t, N)
    val ctx = summon[InfCtx]
    ctx.evaluation.indexWrites(t)
    val (result, effects) = ctx.evaluation.isolated(CallDomain.always)(synthesize(t))
    effects.foreach(e => ctx.constrain(e.domain.guard(SubOr(e.value, Bot, N))))
    observe(result, t)

  private def constrain(x: Type, y: Type)(using ctx: InfCtx, cctx: CCtx): Unit =
    ctx.demand(SubOr(x, y, N))

  /** An inline annotation supplies the expected type of the returned expression.
    * The enclosing lambda retains its parameter types and inferred effects. */
  private def annotatedBody(lam: Term.Lam): Term =
    lam.declaredResult.fold(lam.body)(sign => Term.Asc(lam.body, sign))

  /** A rest annotation describes the collected array. Each argument supplies
    * one element of that array, including when a generic call instantiates T. */
  private def restElement(array: InfType, site: Located)(using ctx: InfCtx): Type = array match
    case ClassLikeType(sym = sym, args = elem :: Nil) if sym === ctx.prim.arrSym => elem.posPart
    case t if t === ctx.prim.recovery => ctx.prim.recovery
    case _ => error(msg"The logic-subtyping checker expects an Array type for a rest parameter." -> site.toLoc :: Nil, N)

  private def arrayOf(elem: TypeArg)(using ctx: InfCtx): Type =
    ClassLikeType(ctx.prim.arrSym, elem :: Nil, Nil, false :: Nil, N)

  /** The public type of a member, with the binders and parameter lists
    * written outside the type expression. A separate signature supplies
    * the whole type, even if the implementation also has annotations. */
  private final case class MemberSignature(header: TermDefinition, inputs: Ls[ParamList], result: Opt[Term]):
    def complete: Bool = result.isDefined && inputs.forall(_.allParams.forall(_.sign.isDefined))

    def toType(using ctx: InfCtx, cc: CCtx): InfType =
      projected(new TypeBindings(Map.empty))

    /** Read a declaration through the type arguments of its receiver.
      * Each argument position reverses the direction of projection. */
    def projected(bindings: TypeBindings)(using ctx: InfCtx, cc: CCtx): InfType =
      val ty = payload(bindings)
      val definition = header.tsym.defn.getOrElse(header)
      wrapResult(definition, ty, definition.params.length, Top)

    def payload(bindings: TypeBindings)(using ctx: InfCtx, cc: CCtx): InfType =
      def declared(using InfCtx): InfType =
        // A missing annotation promises only Any. Retain its slot on the
        // public header across instantiation and calls through a value.
        val resultType = result.fold[InfType](new MissingType(header, N))(typeAndSubstType(_, true)(using bindings))
        inputs.foldRight(resultType): (ps, ret) =>
          val args = ps.allParams.map: p =>
            p.sign match
              case N => new MissingType(header, S(p))
              case S(s) if ps.variadic.exists(_.param is p) => restElement(typeAndSubstType(s, false)(using bindings), p)
              case S(s) => typeAndSubstType(s, false)(using bindings)
          PolyFunType(args, ret, Bot, FunctionParams(ps))
      header.typeParamSymbols match
        case Nil => declared
        case params =>
          val outer = freshOuter(header.sym)
          ctx.nestWithOuter(outer).givenIn:
            genPolyType(params.map(quantifier), outer, true, declared)(using bindings)

  private def memberSignature(td: TermDefinition): Opt[MemberSignature] =
    val header = td.signatureHeader
    header.fullSignature match
      case sign @ S(_) => S(MemberSignature(header, Nil, sign))
      case N =>
        val inputs = header.params
        if inputs.exists(_.flags.ctx) then N
        // An explicit parameter list supplies a calling convention even
        // when every type is missing. A bare name supplies no such signature.
        else if inputs.isEmpty && header.writtenType.isEmpty then N
        else S(MemberSignature(header, inputs, header.writtenType))

  /** Explicit type parameters stand for arbitrary types while checking the
    * definition. An inferred member abstracts over them when it closes. */
  private def rigidParameters(params: Ls[VarSymbol])(using ctx: InfCtx, cc: CCtx): Ls[InfVar] =
    val bounds = params.map(quantifier)
    val variables = bindTypes(bounds, rigid = true)
    installBounds(variables, bounds, true)(using new TypeBindings(Map.empty))
    variables

  private def quantifier(symbol: VarSymbol): QuantVar = symbol.decl match
    case S(param: TyParam) => param.quantified
    case _ => QuantVar(symbol, N, N)

  /** Check the implementation at the signature's own level. A type parameter
    * repeated on the implementation names the corresponding rigid binder. */
  private def checkMember(td: TermDefinition, body: Term, signature: InfType, accessEffect: Type)
      (using ctx: InfCtx, scope: Scope): Unit =
    given CCtx = CCtx.init(body, S(signature))
    // A function literal receives the `return`s of its own body. The body of a definition that
    // has no parameter list is not one, and a `return` in it gives the value of the definition.
    signature match
      case p: PolyType =>
        checkForall(body, p, td.typeParamSymbols, definitionBody = true)
        ()
      case _ =>
        val local = ctx.nextLevel
        local.givenIn:
          withReturns(new ReturnTarget(signature)):
            constrain(ascribe(body, signature)._2, accessEffect)
        ConstraintSolver.extrudeChecked(local, ctx)

  /** A strict initializer in a cycle can call a function or a constructor
    * before its body is checked. Its argument must flow into the parameter
    * through a slot owned by the initializer's scope. */
  private def sharedInput(v: InfVar, shared: InfCtx)(using ctx: InfCtx, cc: CCtx): InfVar =
    val input = if v.lvl <= shared.lvl then v else
      val slot = freshVar(v.sym, "")(using shared)
      ctx.unguarded.constrain(SubOr(slot, v, N))
      slot
    // A call on an inferred receiver can expose this input directly
    // in the caller's parameter bounds. The declaring receiver supplies
    // it to its own methods, but a cousin must bind it at the call.
    shared.constraintScope.callRoots += input
    input

  /** The type available to recursive calls until every body in a component
    * has contributed its constraints. Each definition binds its parameters
    * in a private environment at the component's shared level. */
  private final class PendingFunction(td: TermDefinition, body: Term, group: InfCtx, enclosing: InfCtx, shared: InfCtx, recursive: Bool)
      (using scope: Scope):
    private given local: InfCtx = group.nest
    private given cc: CCtx = CCtx.init(body, N)
    private val explicit = rigidParameters(td.typeParamSymbols)
    private val lambda = body match
      case fn: Term.Lam => S(fn)
      case _ => N
    private val args = lambda.fold(List.empty[InfType])(fn => bindParams(fn.params))
    private val params = lambda.fold(FunctionParams.fixed(0))(fn => FunctionParams(fn.params))
    private val result = lambda.fold(body)(_.body)
    // A recursive call can consume another lambda before inference reaches
    // that lambda's body. Expose its binder structure when an argument has
    // higher rank. Its free inputs and result share the component level.
    private def recursiveArrow(term: Term): Opt[PolyFunType] = term match
      case fn: Term.Lam if !fn.params.flags.ctx && local.lvl === shared.lvl =>
        val next = recursiveArrow(fn.body)
        if next.isEmpty && fn.params.allParams.forall(_.sign.isEmpty) then N else
          val inputs = bindParams(fn.params)(using local.nest)
          Option.when(next.isDefined || inputs.exists(mono(_).isEmpty)):
            PolyFunType(inputs, next.getOrElse(freshVar(fn.body, "ret")), freshVar(fn.body, "eff"), FunctionParams(fn.params))
      case _ => N

    private val continuation = if recursive then recursiveArrow(result) else N
    private val provisional: InfVar | PolyFunType =
      if lambda.isDefined && continuation.isEmpty && params.arity.fixed && args.forall(mono(_).isDefined) then freshVar(td.sym, "")(using shared)
      else
        // Recursive calls need the complete parameter layout and the binders of
        // higher-rank arguments. A monomorphic bound loses this information.
        val domain = if local.lvl === shared.lvl then args else
          // Move only the free inputs across this boundary. A nested forall
          // keeps its binders. The header's unbounded skolems have no usable
          // lower bound at the initializer's level.
          val names = explicit.iterator.map(v => v.sym -> Wildcard.empty).toMap
          val rename = SchemeRenaming(names, shared.lvl + 1, positive = true)
          args.map:
            case v: InfVar if !v.isSkolem => sharedInput(v, shared)
            case t => rename.body(t, false)
        PolyFunType(domain, continuation.getOrElse(freshVar(result, "ret")(using shared)), freshVar(result, "eff")(using shared), params)
    private def binding(ty: PolyFunType | PolyType | InfVar): Binding =
      if lambda.isDefined then WhenInhabited.always(ty) else ty match
        case g: (PolyType | PolyFunType) => new Getter(g)
        case _: InfVar => die
    private val recursion = new RecursiveBinding({
      // The provisional arrow includes the slots of optional and
      // higher-rank arguments. Its nested binders belong to that arrow.
      shared.constraintScope.callRoots ++= MemberVariables(provisional)(using shared)
      binding(provisional)
    })
    enclosing.env.update(td.sym, recursion)

    def checksCaptures: Bool = explicit.nonEmpty || td.writtenType.nonEmpty

    /** Delay tying recursion until later bodies have had a chance to read
      * this binding. An unused recursive result needs no monomorphic view. */
    def infer(): PolyFunType =
      val emitted = if td.generatorAnnotation.isDefined then
        val element = freshVar(TempSymbol(N, N, "yielded"), "")
        bindYield(element)
        element
      else Bot
      val payload = lambda match
        case S(fn) => inferLambda(fn, args, params)
        case N =>
          val (value, effect) = inferFunction(body, CallDomain.always, N)
          PolyFunType(Nil, value, effect, params)
      wrapResult(td, payload, td.params.length.max(1), emitted) match
        case fn: PolyFunType => fn
        case _ => die

    def link(inferred: PolyFunType): InfType = provisional match
      case f: PolyFunType =>
        if recursion.wasRead then
          f.ret match
            case nested: PolyFunType => subsume(inferred.ret, nested, CallDomain.always)
            case other => constrain(recursiveResult(inferred.ret, result), monoOrErr(other, result))
          constrain(inferred.eff, f.eff)
        inferred
      case v: InfVar =>
        mono(inferred) match
          case S(t) =>
            constrain(t, v)
            t
          case N =>
            if recursion.wasRead then
              val ret = recursiveResult(inferred.ret, result)
              constrain(InfCtx.funTy(args.map(monoOrErr(_, body)), ret, inferred.eff, params), v)
            inferred

    def publish(ty: InfType, outer: InfVar): Unit =
      val signature = generalize(ty, S(outer), explicit, Nil)
      // Callers only need the simplified scheme. Keep the original binders
      // with the declaration when a client will inspect generalization.
      val scheme = if retainSignatures then new DefinitionScheme(td, signature) else signature.scheme
      enclosing.env.update(td.sym, binding(scheme))
  end PendingFunction

  /** Recursive calls in an inferred definition share a monomorphic recursion
    * variable. An outer forall can supply an instance for that variable, but
    * a binder under an arrow requires a declared recursive signature. */
  private def recursiveResult(ty: InfType, body: Term)(using InfCtx, CCtx, Scope): Type = ty match
    case p: PolyType => recursiveResult(instantiate(p), body)
    case w: WhenInhabited[InfType] => nameResult(w.domain, recursiveResult(w.value, body), body, "app")
    case t => mono(t).getOrElse:
      error(msg"Provide a function signature for this recursive definition. Its result contains a polymorphic function type." -> body.toLoc :: Nil, N)

  /** Renames a scheme's body and bounds together, preserving shared type nodes.
    * Instantiation gives each quantified parameter one fresh variable.
    * Projecting a member replaces the receiver's parameters by their
    * input and output bounds. */
  private final class SchemeRenaming(names: Map[InfVarSymbol, TypeArg], nestedLevel: Int, positive: Bool)
      extends VariableMap(polarized = names.valuesIterator.exists(_.isInstanceOf[Wildcard])):
    private val outputs = new java.util.IdentityHashMap[InfType, InfType]
    private lazy val inputs = new java.util.IdentityHashMap[InfType, InfType]

    protected def variable(v: InfVar, pol: Bool): Type = names.get(v.sym) match
      case S(arg) => if pol == positive then arg.posPart else arg.negPart
      case N => v

    def body(t: InfType, pol: Bool)(using InfCtx, CCtx): InfType =
      val general = if pol then outputs else inputs
      val prior = general.get(t)
      if prior != null then prior else
        val result = t match
          case mono: Type => apply(pol)(mono)
          case w: WhenInhabited[InfType] => WhenInhabited.mapped(w, apply(pol), body(w.value, pol))
          case p: PolyType => copyScheme(p, names, nestedLevel, pol == positive)._1
          case f: PolyFunType =>
            f.copy(args = f.args.map(body(_, !pol)), ret = body(f.ret, pol), eff = apply(pol)(f.eff))
        general.put(t, result)
        result

  /** Copies a quantified value without opening it. A nested binder owns its
    * own variables and their bounds, which can also refer to enclosing binders. */
  private def copyScheme(p: PolyType, enclosing: Map[InfVarSymbol, TypeArg], level: Int, positive: Bool)
      (using InfCtx, CCtx): (PolyType, Map[InfVar, InfVar]) =
    val fresh = (p.tvs.iterator ++ p.outer).map: v =>
      v -> InfVar(level, InfVarSymbol(v.sym.origin, v.sym.hint), v.isSkolem)
    .toMap
    val map = enclosing ++ fresh.iterator.map((v, copy) => v.sym -> copy)
    val rename = SchemeRenaming(map, level + 1, positive)
    copyBounds(p.tvs, fresh, rename, N)
    PolyType(p.tvs.map(fresh), p.outer.map(fresh), p.xbds.map(rename.apply), rename.body(p.body, true)) -> fresh

  /** Copies live scheme bounds onto fresh variables, preserving their order.
    * An open instance registers its guarded bounds in the caller's scope.
    * A frozen scheme keeps private entries until a caller opens it. */
  private def copyBounds(tvs: Ls[InfVar], fresh: InfVar => InfVar, rename: SchemeRenaming,
      active: Opt[ConstraintScope])
      (using ctx: InfCtx, cc: CCtx): Unit =
    tvs.foreach: v =>
      ctx.varSt.get(v.sym).foreach: st =>
        val ns = new InfVarState
        ns.location = st.location
        ctx.varSt += fresh(v).sym -> ns
        st.upperBounds.reverseIterator.foreach: c =>
          val bound = rename(c)
          active match
            case S(scope) => scope.store(bound, ns.upperBounds)
            case N => ns.upperBounds.prepend(bound)
        ns.lowerBounds = st.lowerBounds.map(rename(true))

  private def openScheme(x: PolyType, captures: Map[InfVarSymbol, TypeArg])
      (using ctx: InfCtx, cctx: CCtx) =
    val PolyType(tvs, outer, xbds, body) = x
    val map = tvs.iterator.map(v =>
      val nv = InfVar(ctx.lvl, InfVarSymbol(InstSymbol(v.sym), v.sym.hint), false)
      tl.log(s"instantiate ${v.showDbg} ~> ${nv.showDbg}")
      v.sym -> nv
    ).toMap
    // The caller fixes the ambient region exactly. A flexible alias with
    // equal bounds would turn a captured outer union into a negative union
    // of rigid and flexible variables when opening a nested scheme. That
    // lets a complement of the rigid variable enter an inferred lower bound.
    val bindings = outer.fold[Map[InfVarSymbol, Type]](map)(v => map.updated(v.sym, ctx.outRegAcc))
    // An exact parameter X serves as both endpoints of a fresh result.
    // In a positive occurrence, adding an output Y with X <: Y would
    // make Y eliminable by choosing its least solution X. Keep the
    // original interval when the scheme itself specifies different bounds.
    val rename = SchemeRenaming(captures ++ bindings, ctx.lvl + 1, positive = true)
    copyBounds(tvs, v => map(v.sym), rename, S(ctx.constraintScope))
    xbds.foreach(k => ctx.demand(rename(k)))
    val result = rename.body(body, true)
    (result, map)

  private def instantiate(x: PolyType)(using InfCtx, CCtx) = openScheme(x, Map.empty)._1

  /** Open a callable scheme and identify parameters free to take their
    * least admissible type. A bound on any variable may constrain the
    * others, including through the alternatives of a guarded bound. */
  private def openCallable(p: PolyType)(using ctx: InfCtx, cc: CCtx): (InfType, Set[InfVar]) =
    val (body, renaming) = openScheme(p, Map.empty)
    val free = p.xbds.isEmpty && p.tvs.forall(v => ctx.varSt.get(v.sym).forall(st =>
      st.lowerBounds.isEmpty && !st.upperBounds.iterator.hasNext))
    (body, if free then renaming.valuesIterator.toSet else Set.empty)

  private def skolemize(x: PolyType, outerBinding: Opt[(InfVarSymbol, InfVar)], names: Ls[VarSymbol])(using ctx: InfCtx, cctx: CCtx) =
    val PolyType(tvs, outer, xbds, body) = x
    // * Note that by this point, the state is supposed to be frozen/treated as immutable
    val map = tvs.map(v =>
      val sk = InfVar(ctx.lvl, InfVarSymbol(InstSymbol(v.sym), v.sym.hint), true)
      tl.log(s"skolemize ${v.showDbg} ~> ${sk.showDbg}")
      v.sym -> sk
    ).toMap ++ outerBinding
    if names.nonEmpty then
      if names.length === tvs.length then names.lazyZip(tvs).foreach((name, v) => ctx += name -> map(v.sym))
      else error(msg"Type parameter count does not match the signature." -> cctx.origin.toLoc :: Nil, N)
    val rename = SchemeRenaming(map, ctx.lvl + 1, positive = true)
    copyBounds(tvs, v => map(v.sym), rename, S(ctx.constraintScope))
    // xbds.foreach(k => ctx.constrain(rename(k)))
    rename.body(body, true)

  /** Follows the bounds that a use of a value can change. Visiting a type at positive polarity
    * stands for a use that gives the type an upper bound, and at negative polarity for one that
    * gives it a lower bound: the type `(A) -> B` of a function lets a call supply an argument,
    * which is a lower bound of `A`, and use the result, which is an upper bound of `B`. An upper
    * bound of a variable reaches the lower bounds of the variable. A lower bound reaches its upper
    * bounds, and the alternatives of each guarded one, which the solver requires once the variable
    * has a value. A variable below `level` belongs to an enclosing scope, where every use shares
    * it: the traversal leaves its bounds out. */
  private class BoundChanges(level: Int)(using ctx: InfCtx) extends TypeTraverser:
    private def nodes = java.util.Collections.newSetFromMap(new java.util.IdentityHashMap[Type, java.lang.Boolean])
    private val positive = nodes
    private val negative = nodes
    private val upper = HashSet.empty[InfVarSymbol]
    private val lower = HashSet.empty[InfVarSymbol]

    /** Whether a visit gave `v` a lower bound: some use can supply a value of the type `v`. */
    def receives(v: InfVar): Bool = lower(v.sym)

    /** Receives each variable of `level` or deeper once, at the first polarity that reaches it. */
    protected def reached(v: InfVar): Unit = ()

    def visit(ty: InfType, pol: Bool): Unit = ty match
      case WhenInhabited(domain, value) =>
        // The value exists where each type of the domain has a value, so a use reads those types.
        domain.types.foreach: t =>
          apply(true)(t)
          if !pol then apply(false)(t)
        visit(value, pol)
      case t: Type => apply(pol)(t)
      case PolyFunType(args, ret, eff, _) =>
        args.foreach(visit(_, !pol))
        visit(ret, pol)
        apply(pol)(eff)
      case PolyType(_, _, bounds, body) =>
        // Opening the scheme requires each bound. A scheme in negative position is one that a
        // caller supplies; its bounds are assumptions there, visited in both directions.
        bounds.foreach: bound =>
          apply(bound)
          if !pol then
            apply(false)(bound.x)
            apply(true)(bound.y)
        visit(body, pol)

    override def apply(pol: Bool)(ty: Type): Unit =
      if (if pol then positive else negative).add(ty) then ty.toBasic match
        case AliasName(_) => super.apply(pol)(ty)
        case v: InfVar =>
          if v.lvl >= level then
            if !upper(v.sym) && !lower(v.sym) then reached(v)
            if pol then
              if upper.add(v.sym) then ctx.varSt.get(v.sym).foreach(_.lowerBounds.foreach(apply(true)))
            else if lower.add(v.sym) then
              ctx.varSt.get(v.sym).foreach(_.upperBounds.iterator.foreach: bound =>
                apply(false)(bound.y)
                bound.cs.foreach(_.foreach(apply)))
        case _ => super.apply(pol)(ty)

  private def generalize(ty: InfType, outer: Opt[InfVar], explicit: Ls[InfVar], members: IterableOnce[InfType])
      (using ctx: InfCtx, cc: CCtx): InferredSignature =
    val bounds = ctx.constraintScope.extruded.reverseIterator.toList
    val quantified = explicit ::: quantify(ty, bounds, members, explicit.toSet ++ outer)
    ty match
      case t: Type if !quantified.exists(_.isSkolem) => TypeSimplifier.scheme(t, quantified, outer, bounds)
      case _ =>
        // Keep explicit quantifiers rigid until use. The monomorphic simplifier
        // also cannot eliminate an outer variable using facts local to a nested
        // forall. Freeze the original scoped graph in both cases.
        val raw = PolyType(quantified, outer, bounds, ty)
        val (scheme, fresh) = copyScheme(raw, Map.empty, ctx.lvl, positive = true)
        InferredSignature(raw, scheme, fresh)

  private type Effects = Vector[WhenInhabited[Type]]
  private type Value = WhenInhabited[InfType]

  @tailrec private def flatten(result: Value): Value = result.value match
    case inner: WhenInhabited[InfType] => flatten(WhenInhabited(result.domain ++ inner.domain, inner.value))
    case _ => result

  /** Consume a strict operand. Evaluating it can raise effects even when
    * there is no value with which to continue. */
  private def evaluate(t: Term)(using ctx: InfCtx, cc: CCtx, scope: Scope): Value =
    val value = synthesize(t)
    ctx.evaluation.returned(value, t)
    value

  private def evaluateChecked(t: Term, expected: => InfType)(using ctx: InfCtx, cc: CCtx, scope: Scope): Value =
    if ctx.evaluation.unreachable(t) then WhenInhabited.always(Bot) else
      val value = checked(t, expected).actual
      ctx.evaluation.returned(value, t)
      value

  private def nameResult(domain: CallDomain, value: Type, term: Term, hint: Str)
      (using ctx: InfCtx, cc: CCtx): Type =
    if domain.isEmpty then value else
      val v = freshVar(TempSymbol(Some(term), None, hint), "")
      ctx.demand(domain.guard(SubOr(value, v, N)))
      v

  private def observe(result: WhenInhabited[InfType], term: Term)(using InfCtx, CCtx, Scope): InfType =
    if result.domain.isEmpty then result.value else result.value match
      case p: PolyType if mono(p.body).isDefined =>
        // Each use opens the returned forall independently. Put the guarded
        // body in that scheme so observing the value cannot instantiate it.
        val level = p.tvs.headOption.orElse(p.outer).fold(summon[InfCtx].lvl + 1)(_.lvl)
        val v = InfVar(level, InfVarSymbol(TempSymbol(Some(term), None, "app"), ""), false)
        p.copy(tvs = v :: p.tvs, xbds = result.domain.guard(SubOr(monoOrErr(p.body, term), v, N)) :: p.xbds, body = v)
      case value if mono(value).isEmpty =>
        // A higher-rank arrow cannot be the lower endpoint of a monomorphic
        // subtype bound. Preserve its binder and guard until the next use.
        result
      case value => nameResult(result.domain, monoOrErr(value, term), term, "app")

  private def observeEffects(es: Effects, live: CallDomain, term: Term)(using InfCtx, CCtx, Scope): Type =
    es.foldLeft[Type](Bot)((sum, e) => sum | nameResult(e.assuming(live).domain, e.value, term, "eff"))

  /** Only a function containing a direct return needs a join with its
    * fall-through value. Keep a higher-rank fall-through value intact when
    * there are no other exits. Nonlocal returns use elaborated handlers. */
  private final class ReturnTarget(result: => InfType):
    var used = false
    lazy val expected: InfType = result

  private var currentReturn: Opt[ReturnTarget] = N
  private def withReturns[A](target: ReturnTarget)(body: => A): A =
    val saved = currentReturn
    currentReturn = S(target)
    try body finally currentReturn = saved

  private def inferFunction(term: Term, live: CallDomain, declared: Opt[Term])
      (using ctx: InfCtx, cc: CCtx, scope: Scope): (InfType, Type) =
    val target = new ReturnTarget(declared.fold[InfType](freshVar(term, "return"))(typeType))
    val (value, effects) = ctx.evaluation.isolated(live):
      val normal = withReturns(target)(synthesize(term))
      if !target.used then normal else
        subsume(normal.value, target.expected, normal.domain)
        WhenInhabited.always(target.expected)
    // A nested function can only be created after its enclosing inputs
    // have values. Requiring those witnesses again can export an internal
    // handler effect as a guarded constraint on an enclosing parameter.
    (observe(value.assuming(live), term), observeEffects(effects, ctx.evaluation.inputs ++ live, term))

  private def inferBody(term: Term, live: CallDomain)(using ctx: InfCtx, cc: CCtx, scope: Scope): (InfType, Type) =
    val (value, effects) = ctx.evaluation.isolated(live)(synthesize(term))
    (observe(value.assuming(live), term), observeEffects(effects, live, term))

  /** Keep the synthesized value when checking it against a wider type.
    * Subsuming Nothing at a polymorphic parameter leaves the call unreachable. */
  private case class Checked(ascribed: InfType, actual: Value)
  private def checkedValue(value: InfType): Checked =
    Checked(value, WhenInhabited.always(value))

  private def checkResult(term: Term, expected: Type)(using ctx: InfCtx, cc: CCtx, scope: Scope): Checked =
    val result = synthesize(term)
    val check = SubOr(tryMkMono(result.value, term, expected), expected, N)
    if result.domain.isEmpty || !cc.cache.facts.below(check.x, check.y) then
      ctx.demand(result.domain.guard(check))
    Checked(expected, result)

  private case class Argument(term: Term, domain: CallDomain, value: Type):
    def named(using InfCtx, CCtx): Type = nameResult(domain, value, term, "app")

  private case class KnownArrow(params: Type, result: InfType, effect: Type):
    def accepts(as: Ls[Type])(using ctx: InfCtx): SubOr = (as, params) match
      case (a :: Nil, TupleType((_, p) :: Nil)) => SubOr(a, p, N)
      case _ => SubOr(InfCtx.tupTy(as), params, N)

  private def solverArrow(t: InfType)(using ctx: InfCtx): Opt[KnownArrow] = t match
    case ClassLikeType(sym = f, refinement = Nil,
        args = Wildcard(params, Top) :: Wildcard(Bot, ret) :: Wildcard(Bot, eff) :: Nil)
        if f === ctx.prim.fnSym => S(KnownArrow(params, ret, eff))
    case _ => N

  /** Expand eager literal spreads shared by tuple values and argument lists.
    * Walking the syntax keeps each operand at its source location and avoids
    * evaluating a nested tuple once for its length and again for its elements. */
  private def tupleElements(fields: Ls[Elem]): Ls[Elem] =
    if !fields.exists(_.isInstanceOf[Spd]) then fields else
      val result = List.newBuilder[Elem]
      def append(elems: Ls[Elem]): Unit = elems.foreach:
        case Spd(SpreadKind.Eager, Term.Tup(inner), _) => append(inner)
        case elem => result += elem
      append(fields)
      result.result()

  /** Evaluate a tuple from left to right, retaining the condition under which
    * each value exists. A matching positional row fixes callback arities.
    * The caller can then check the entire row under a single guard. */
  private def evaluateTuple(fields: Ls[Elem], expected: Opt[Type])
      (using ctx: InfCtx, cc: CCtx, scope: Scope): Ls[Argument] =
    def element(field: Elem, expected: Type): Argument =
      val arg = evaluate(field.term)
      Argument(field.term, arg.domain, tryMkMono(arg.value, field, expected))
    expected match
      case S(TupleType(slots)) if slots.lengthCompare(fields) == 0 =>
        fields.lazyZip(slots).map((f, slot) => element(f, slot._2))
      case _ => fields.map(element(_, Top))

  /** Check a known tuple position by position when the expected type must
    * guide inference, including for arguments with quantified types.
    * A position without a usable type still evaluates its operand. */
  private def checkTuple[A](fields: Ls[Elem], positions: Ls[A])(expected: (A, Elem) => Opt[InfType])
      (using InfCtx, CCtx, Scope): Unit =
    require(fields.lengthCompare(positions) == 0)
    fields.lazyZip(positions).foreach: (field, position) =>
      expected(position, field) match
        case S(tpe) => evaluateChecked(field.term, tpe)
        case N => evaluate(field.term)

  /** Check every possible length of each spread. Even when every array
    * is empty, the fixed fields must cover all required positions. Each
    * operand is evaluated once, regardless of how many slots it can reach. */
  private def checkSpreadTuple(fields: Ls[Elem], fixed: Int, spreads: Int, fn: PolyFunType)
      (using ctx: InfCtx, cc: CCtx, scope: Scope): Unit =
    require(fn.arity.hasRest && fixed >= fn.arity.required)
    val slots = fn.args.toVector
    var before = 0
    var seen = 0
    fields.foreach: field =>
      val spread = field.isInstanceOf[Spd]
      val after = if spread then fixed - before else fixed - before - 1
      val maxBefore = if spread || seen > 0 then Int.MaxValue else before
      val maxAfter = if seen < spreads then Int.MaxValue else after
      val targets = List.newBuilder[InfType]
      fn.arity.destinations(before, maxBefore, after, maxAfter)(i => targets += slots(i))
      // The call reads the spread's elements. It never writes to the array.
      if spread then
        seen += 1
        def element = targets.result().iterator.map(monoOrErr(_, field)).reduceLeft(_ & _)
        evaluateChecked(field.term, arrayOf(Wildcard.out(element)))
      else
        before += 1
        targets.result() match
          case single :: Nil => evaluateChecked(field.term, single)
          case multiple if !ctx.evaluation.unreachable(field.term) =>
            // Checking an intersection can recheck the expression under
            // each conjunct. Share its value and effects across all slots.
            val value = synthesize(field.term)
            multiple.foreach: slot =>
              given CCtx = CCtx.init(field.term, S(slot))
              subsume(value.value, slot, value.domain)
            ctx.evaluation.returned(value, field.term)
          case _ => ()

  private def unknownSpread(args: Ls[Elem])(using InfCtx): Opt[Spd] =
    val spread = args.collectFirst { case spd: Spd => spd }
    spread.foreach: spd =>
      // An invalid spread keeps its unknown length during error recovery.
      if !failedResolution(spd.term) then
        error(msg"The logic-subtyping checker cannot determine the length of this spread." -> spd.toLoc :: Nil, N)
    spread

  /** Check a direct Boolean operation. Only the path where the left operand
    * equals `gate` evaluates the right operand. If that evaluation cannot
    * return, the other path can still supply the result. */
  private def shortCircuit(left: Term, right: Term, gate: Bool, call: Term)
      (using ctx: InfCtx, cc: CCtx, scope: Scope): Value =
    val flow = ctx.evaluation
    val bool = ctx.prim.boolTy
    val first = evaluateChecked(left, bool)
    if flow.dead then return WhenInhabited.always(Bot)
    val actual = tryMkMono(first.value, left, bool)
    // An erroneous condition proves neither branch unreachable.
    val input = if actual === ctx.prim.recovery || cc.cache.facts.apart(actual, bool) then bool else actual
    val run = InfCtx.litTy(BoolLit(gate))
    val skip = InfCtx.litTy(BoolLit(!gate))
    if cc.cache.facts.below(input, run) then
      evaluateChecked(right, bool)
      WhenInhabited.always(bool)
    else if cc.cache.facts.below(input, skip) then
      // Both arguments must be Boolean even when the second cannot run.
      flow.capture(checked(right, bool))
      WhenInhabited.always(skip)
    else
      flow.scoped:
        // Guard both the effects and the result on entering this branch.
        flow.returned(WhenInhabited.always(input & run), call)
        val value = evaluateChecked(right, bool)
        if flow.dead then WhenInhabited.always(input & skip)
        else if flow.guaranteed(value) then WhenInhabited.always(bool)
        else WhenInhabited.always((input & skip) | nameResult(flow.reach, bool, right, "app"))

  private def app(lhs: Value, rhs: Ls[Elem], t: Term)
      (using ctx: InfCtx, cctx: CCtx, scope: Scope): Value =
    val flow = ctx.evaluation
    val target = t match
      case Term.App(fun, _) => fun
      case _ => t // Implicit getter call
    val fields = tupleElements(rhs)
    // Without parameter types to check the arguments against, the call
    // still evaluates them. They can independently report errors, raise
    // effects or stop.
    def unchecked: Value =
      flow.returned(lhs, target)
      fields.foreach(field => evaluate(field.term))
      WhenInhabited.always(ctx.prim.recovery)
    if failedResolution(t) then return unchecked
    // Passing a Boolean operator as a value produces an ordinary strict
    // function. Only direct applications short-circuit during lowering.
    (target, rhs) match
      case (SimpleRef(op: BuiltinSymbol), (left: Fld) :: (right: Fld) :: Nil) if op === Elaborator.State.andSymbol =>
        return shortCircuit(left.term, right.term, true, t)
      case (SimpleRef(op: BuiltinSymbol), (left: Fld) :: (right: Fld) :: Nil) if op === Elaborator.State.orSymbol =>
        return shortCircuit(left.term, right.term, false, t)
      case _ => ()
    val (opened, fresh) = lhs.value match
      case p: PolyType => openCallable(p)
      case ty => (ty, Set.empty[InfVar])
    // An invalid callee has no parameter types. Its diagnostic already
    // explains the failure, whatever the number of arguments.
    opened match
      case ty: Type if ty.toBasic === ctx.prim.recovery => return unchecked
      case ty: Type if ty.toBasic === ctx.prim.dynamic =>
        flow.returned(lhs, target)
        fields.foreach(field => evaluate(field.term))
        return WhenInhabited.always(ctx.prim.dynamic)
      case _ => ()
    val spreads = fields.count(_.isInstanceOf[Spd])
    if spreads > 0 then
      val fixed = fields.length - spreads
      opened match
        case f: PolyFunType if f.arity.hasRest && fixed >= f.arity.required &&
            fields.forall { case s: Spd => s.k == SpreadKind.Eager; case _ => true } =>
          flow.returned(lhs, target)
          checkSpreadTuple(fields, fixed, spreads, f)
          flow.emit(WhenInhabited.always(f.eff))
          return WhenInhabited.result(flow.reach, f.ret)
        case _ =>
          unknownSpread(fields)
          return unchecked
    val callee = opened match
      case f: PolyFunType => f.atArity(fields.length) match
        case S(view) => view
        case N =>
          val site = target.resolvedSym.flatMap(_.toLoc).orElse(target.toLoc)
          error(msg"This call supplies ${fields.length} ${"argument".pluralized(fields.length)}." -> t.toLoc ::
            msg"The function expects ${f.arity.describe}." -> site :: Nil, N)
          return unchecked
      case ty => ty
    callee match
      // A polymorphic parameter or an optional callback needs bidirectional checking.
      case PolyFunType(params, ret, eff, _) if params.exists(mono(_).isEmpty) =>
        flow.returned(lhs, target)
        checkTuple(fields, params)((tpe, _) => S(tpe))
        flow.emit(WhenInhabited.always(eff))
        WhenInhabited.result(flow.reach, ret)
      case _ =>
        val arrow = callee match
          case PolyFunType(params, ret, eff, _) =>
            Some(KnownArrow(InfCtx.tupTy(params.map(monoOrErr(_, t))), ret, eff))
          case _ => solverArrow(callee)
        // A known call constructs its own postcondition from the entire row.
        // Keep the sequential guards on the operand computations themselves.
        val (args, stopped) = flow.scoped:
          flow.returned(lhs, target)
          val args = evaluateTuple(fields, arrow.map(_.params))
          args -> flow.dead
        if stopped then WhenInhabited.always(Bot) else
          arrow match
            case Some(fn) => knownCall(fn, fresh, args, lhs.domain)
            case None =>
              val as = args.map(_.named)
              val ret = freshVar(TempSymbol(Some(t), None, "app"), "")
              val eff = freshVar(TempSymbol(Some(t), None, "eff"), "")
              val application = ctx.prim.functionType(as, ret, eff, Overload.Application(as.length))
              ctx.demand(lhs.domain.guard(SubOr(tryMkMono(callee, t, Top), application, N)))
              // The arrow constraint already guards both outputs on the
              // argument tuple. A second guard hides their shared bounds.
              flow.emit(WhenInhabited.always(eff))
              WhenInhabited.always(ret)

  /** Check a known arrow's input once and keep its result and latent effect
    * conditional on reaching the call. */
  private def knownCall(arrow: KnownArrow, fresh: Set[InfVar], args: Ls[Argument],
      calleeDomain: CallDomain)(using ctx: InfCtx, cctx: CCtx): Value =
    val liveArgs = args.map(_.value)
    val check = arrow.accepts(liveArgs)
    val needsCheck = !cctx.cache.facts.below(check.x, check.y)
    // If an argument's conditional value reaches both the parameter
    // check and the next call's domain, name it once. Repeating its
    // whole history at each subsequent comparison would be quadratic.
    lazy val inputFactors = CallDomain.of(liveArgs.iterator)
    val share = args.exists(_.domain.nonEmpty) &&
      (needsCheck || arrow.effect != Bot && inputFactors.nonEmpty)
    val as = if share then args.map(_.named) else liveArgs
    val inherited = if share then calleeDomain else args.foldLeft(calleeDomain)(_ ++ _.domain)
    if needsCheck then ctx.demand(inherited.guard(if share then arrow.accepts(as) else check))
    val strict = strictParameters(arrow, fresh, as.length)
    lazy val full = inherited ++ (if share then CallDomain.of(as.iterator) else inputFactors)
    // A fresh, strict parameter receives its argument as a lower bound.
    // Reuse that evidence across chains of applications, even when the
    // solver stores the relation as an upper bound on the argument.
    if strict.nonEmpty && ctx.evaluation.guaranteed(full) then
      strict.valuesIterator.foreach(ctx.evaluation.witness)
    def post[A >: Bot.type <: InfType](value: A): WhenInhabited[A] =
      if value === Bot then WhenInhabited.always(value)
      else if strict.isEmpty then WhenInhabited.result(full, value)
      else
        val guaranteed = value match
          case v: Type => CallDomain.of(Iterator.single(v))
          case _ => CallDomain.always
        val needed = as.iterator.zipWithIndex.collect {
          case (a, index) if !strict.get(index).exists(guaranteed.contains) => a
        }
        WhenInhabited.result(inherited ++ CallDomain.of(needed), value)
    ctx.evaluation.emit(post(arrow.effect))
    post(arrow.result)

  /** Finds parameter variables that can stand for the actual argument's
    * least type. They must be fresh, free of scheme bounds and used only
    * covariantly beyond their single parameter slot. If a postcondition
    * requires that variable to be inhabited, it already observes the
    * argument's existence. Keeping the parameter as a name lets several
    * result fields share a compound argument without unfolding it. */
  private def strictParameters(arrow: KnownArrow, fresh: Set[InfVar], arity: Int)
      (using ctx: InfCtx): Map[Int, InfVar] = (arrow.params, arrow.result) match
    case (TupleType(fields), result: Type) if fresh.nonEmpty && fields.length === arity =>
      val choices = HashMap.empty[InfVar, Int]
      val blocked = HashSet.empty[InfVar]
      object Scan extends TypeTraverser:
        private def seen = java.util.Collections.newSetFromMap(new java.util.IdentityHashMap[Type, java.lang.Boolean])
        private val positive = seen
        private val negative = seen
        override def apply(pol: Bool)(t: Type): Unit = if (if pol then positive else negative).add(t) then
          t.toBasic match
            case v: InfVar => if !pol then blocked += v
            case _ => super.apply(pol)(t)
      fields.iterator.zipWithIndex.foreach:
        case ((_, v: InfVar), i) if fresh(v) =>
          if choices.contains(v) then blocked += v else choices += v -> i
        case ((_, other), _) =>
          Scan(false)(other)
          Scan(true)(other)
      Scan(true)(result)
      Scan(true)(arrow.effect)
      choices.iterator.collect { case (v, i) if !blocked(v) => i -> v }.toMap
    case _ => Map.empty


  /** A resolved declaration that supplies a type for an instance selection.
    * A constructor annotation is available even for an imported class.
    * Inferred members use the receiver scheme checked in the defining block. */
  private final case class Projection(owner: BaseTypeSymbol, member: TermSymbol, sign: Opt[Term])

  private def foreign(d: TermDefinition | ClassLikeDef): Bool =
    (d.sym.getState isnt Elaborator.State) || Inheritance.isExternal(d)

  /** Imported definitions have no local inference graph. Only the declared
    * parameter and result types contribute to their public interfaces. */
  private def importedType(td: TermDefinition, bindings: TypeBindings)(using InfCtx, CCtx): InfType =
    memberSignature(td).fold[InfType](new MissingType(td, N))(_.projected(bindings))

  /** Structural checking uses the same member schemes as direct selection.
    * Each proof can instantiate a method independently. Its result and
    * effect must come from that single instantiation. */
  private given MethodProjection with
    def read(view: ClassLikeType, owner: BaseTypeSymbol, symbol: TermSymbol)
        (using ctx: InfCtx, cc: CCtx): Opt[Readable] =
      @tailrec def open(t: InfType): InfType = t match
        case p: PolyType => open(instantiate(p))
        case _ => t
      symbol.defn match
        case S(td) if foreign(td) =>
          // An import contributes only its header, with arguments from
          // the declaring class. No implementation scheme is available.
          val args = view.args.padTo(owner.defn.get.tparams.length, Wildcard.empty)
          mono(open(importedType(td, classBindings(owner, args)))).map(Readable(_, Bot, instanceMethod(symbol)))
        case _ =>
          for
            receiver <- ctx.receiver(owner)
            member <- receiver.members.get(symbol)
            names <- receiver.memberBindings(view, member)
            value = projectMember(member, names)
            field <- member.readType(open(value), instanceMethod(symbol))
          yield field

  /** Substitute the receiver once throughout a member, including the
    * constraints inside its method quantifier. Class constraints have
    * already been checked by the construction that supplied the receiver. */
  private def projectMember(member: MemberType, names: Map[InfVarSymbol, TypeArg])
      (using ctx: InfCtx, cc: CCtx): InfType =
    if names.isEmpty then member.value
    else SchemeRenaming(names, ctx.lvl + 1, positive = true).body(member.value, true)

  private def projectableField(declaration: DefinitionSymbol[?])(using ctx: InfCtx): Opt[Projection] =
    declaration match
      case member: TermSymbol => member.owner match
        case S(owner: BaseTypeSymbol) => member.decl match
          case S(Param(sign = sign @ S(_))) => S(Projection(owner, member, sign))
          case _ if member.defn.exists(foreign) => S(Projection(owner, member, N))
          case _ if owner.asMod.isDefined && member.defn.exists(td => ctx.get(td.sym).isDefined) =>
            S(Projection(owner, member, N))
          case S(_: Param) if ctx.receiver(owner).exists(_.hasInput(FieldLabel.of(member))) => S(Projection(owner, member, N))
          case _ if ctx.receiver(owner).exists(r => r.members.contains(member) || r.pending.contains(member)) =>
            S(Projection(owner, member, N))
          case _ => N
        case _ => N
      case _ => N

  /** A receiver with several possible classes needs a projection for each
    * declaration. An explicit projection can select an inherited declaration. */
  private def projectedFields(sel: NewSel)(using ctx: InfCtx): Ls[Projection] =
    if sel.isErroneous || sel.tupleIndex.nonEmpty || sel.hasAmbiguousClass then Nil
    else
      val declarations = sel.resolvedTargets.distinct
      val fields = declarations.flatMap(projectableField)
      if fields.lengthCompare(declarations) =/= 0 then Nil
      else sel.cls match
        case S(qualifier) => fields match
          case field :: Nil if qualifier.resolvedSym.flatMap(_.asClsOrMod).exists(q =>
              ctx.prim.classTag(q).isSubtagOf(ctx.prim.classTag(field.owner))) => fields
          case _ => Nil
        case N => fields

  /** Request only the fields and private witnesses mentioned in this
    * signature. A read needs an upper bound. A writable location asks for
    * both endpoints, which the receiver relates to the same location. */
  private def projectReceiver(info: Receiver, member: MemberType, args: Ls[TypeArg])(using ctx: InfCtx)
      : (Ls[(FieldLabel, FieldType)], Map[InfVarSymbol, TypeArg]) =
    val fields = List.newBuilder[(FieldLabel, FieldType)]
    val names = Map.newBuilder[InfVarSymbol, TypeArg]
    names ++= info.bindings(args)
    val slots = List.newBuilder[(InfVar, TypeArg)]
    member.dependencies.foreach: v =>
      if !info.explicit(v) then info.label(v) match
        case S(label) =>
          if info.writable(label) then
            val arg = freshWildcard(v.sym)
            names += v.sym -> arg
            fields += label -> Writable(arg.in, arg.out)
          else
            val read = freshVar(v.sym, "")
            names += v.sym -> Wildcard(Bot, read)
            fields += label -> read
        case N =>
          require(info.shared(v))
          val arg = if info.captures.exists(_.readOnly(v)) then Wildcard(Bot, freshVar(v.sym, "")) else freshWildcard(v.sym)
          names += v.sym -> arg
          slots += v -> arg
    CapturedLocations.row(slots.result().iterator).foreach(row => fields += info.captures.get.field(row))
    fields.result() -> names.result()

  /** Project each member against fresh bounds for the receiver. Use the
    * receiver's runtime tag to guard each read when several classes declare
    * the same name. A getter contributes its effect on the read itself. */
  private def projectFields(sel: NewSel | Term.Super, receiver: Value, fields: Ls[Projection])
      (using ctx: InfCtx, cc: CCtx, scope: Scope): InfType =
    val (prefix, id) = sel match
      case s: NewSel => s.prefix -> s.id
      case s: Term.Super => s.receiver -> s.id
    val ty = observe(receiver, prefix)
    // The Array declaration gives length the upper bound Int. A tuple
    // carries the more precise singleton for the same field.
    ty match
      case row: ClassLikeType if row.sym === ctx.prim.arrSym && id.name === "length" =>
        row.fieldsByLabel.get(id) match
          case S(length) => return length.read
          case N => ()
      case _ => ()
    val views = fields.map: field =>
      val owner = field.owner
      val params = owner.defn.get.tparams
      val tag = ctx.prim.classTag(owner)
      val anonymous = tag.anonymous
      val args = anonymous match
        case S(info) => info.parameters.map(v => freshWildcard(v.sym))
        case N => params.map(p => freshWildcard(p.sym))
      val slots = if anonymous.isDefined then List.fill(tag.parentArity)(Wildcard.empty) ::: args else args
      val base = ClassLikeType(tag, slots, Nil, slots.map(_ => false), N)
      field.sign match
        case S(sign) =>
          val bindings = classBindings(owner, args)
          base -> (() => typeAndSubstType(sign, pol = true)(using bindings))
        case N if field.member.defn.exists(foreign) =>
          base -> (() => importedType(field.member.defn.get, classBindings(owner, args)))
        case N if owner.asMod.isDefined =>
          base -> (() => ctx.get(field.member.defn.get.sym).get match
            case g: Getter => observe(app(WhenInhabited.always(g.arrow), Nil, sel), sel)
            case WhenInhabited(domain, ty) => observe(WhenInhabited(domain, ty), sel))
        case N if field.member.decl.exists(_.isInstanceOf[Param]) =>
          // Reading a constructor field on a second instance must select
          // that instance's slot, including during recursive construction.
          val result = freshVar(field.member, "")
          base.copy(refinement = (FieldLabel.of(field.member) -> result) :: Nil) -> (() => result)
        case N =>
          val info = ctx.receiver(owner).get
          val available = info.members.get(field.member).orElse:
            field.member.defn.flatMap(td => ctx.completed(td.sym)).flatMap: (declaring, binding) =>
              // During a cycle the storage row can still grow. Reserve
              // the free variables of this already checked declaration
              // before another receiver can select it.
              val value = memberValue(binding)
              val deps = MemberVariables(value)(using declaring)
              deps.foreach(v => info.capture(v, shared = true)(using declaring))
              // A use of this may need a whole row that has yet to be
              // assembled. Link it at component closure like other cycles.
              Option.when(deps.forall(v => info.supplies(v) && !info.captures.exists(_.result === v)))(
                MemberType(value, binding.isInstanceOf[Getter], deps))
          available match
            case N =>
              // A class in this component may override a member before
              // the parent's body is checked. Its open signature already
              // describes the inherited implementation, including the
              // distinction between a pure getter and a method.
              field.member.defn.filter(openMethod).flatMap(memberSignature).filter(_.complete) match
                case S(signature) => base -> (() => signature.projected(classBindings(owner, args)))
                case N =>
                  val recursion = info.pending(field.member)
                  val storage = info.storage(info.recursiveInputs)
                  val view = info.captures.fold(storage)(c => c.field(c.pending) :: storage)
                  base.copy(args = info.recursiveArgs, refinement = view) -> (() => recursion.read() match
                    case WhenInhabited(_, value) => value
                    case g: Getter => observe(app(WhenInhabited.always(g.arrow), Nil, sel), sel))
            case S(member) =>
              val (view, names) = projectReceiver(info, member, args)
              def read(): InfType =
                val value = projectMember(member, names)
                if member.getter then observe(app(WhenInhabited.always(value), Nil, sel), sel)
                else value
              base.copy(refinement = view) -> (() => read())
    val instance = tryMkMono(ty, prefix, Top)
    // The solver compares each class of the receiver with the view that has
    // its tag, which bounds the arguments of that view alone.
    sel match
      case s: NewSel => s.cls.flatMap(_.resolvedSym).flatMap(_.asClsOrMod).foreach: qual =>
        // The declaration supplies the member type. The qualifier can
        // require a more specific receiver than that declaration does.
        if qual != fields.head.owner then constrain(instance, ctx.prim.classPattern(qual))
      case _ => ()
    // A handler implements an abstract operation structurally. The
    // resolver names its parent declaration, which supplies the argument
    // and response types but cannot name the handler's local effect. An
    // inferred receiver can accept either the ordinary instance or that
    // operation with an additional effect inferred at each call site.
    (instance, fields, views) match
      case (v: InfVar, field :: Nil, (base, read) :: Nil)
          if !v.isSkolem && field.member.defn.exists(td => Inheritance.isAbstract(td) && td.publicParams.nonEmpty) =>
        read() match
          case fn: PolyFunType if mono(fn).isDefined =>
            val operation = fn.copy(eff = fn.eff | freshVar(TempSymbol(S(sel), N, "eff"), ""))
            val row = InfCtx.refinedObj((id -> monoOrErr(operation, sel)) :: Nil)
            constrain(instance, base | row)
            return operation
          case value =>
            constrain(instance, base)
            return value
      case _ => ()
    constrain(instance, views.iterator.map(_._1).reduceLeft[Type](_ | _))
    // Exclude impossible declarations before deciding whether to instantiate
    // any field. A branch can leave a single polymorphic field, whose uses
    // must each open the original binder. The discriminator erases the
    // view's type arguments, as a class test does at runtime.
    val possible = if views.tail.isEmpty then views else
      views.filterNot((view, _) => cc.cache.facts.apart(instance, view.discriminator))
    possible match
      case Nil => Bot
      case (_, read) :: Nil => read()
      case _ =>
        val reads = possible.map: (view, read) =>
          // Reading a getter runs its body only on receivers with this tag.
          // Keep the same guard on the effect even if all result types agree.
          val (fieldType, effects) = ctx.evaluation.capture(read())
          if effects.nonEmpty then
            val selected = CallDomain.of(Iterator.single(instance & view.discriminator))
            effects.foreach(e => ctx.evaluation.emit(WhenInhabited.result(selected ++ e.domain, e.value)))
          view -> tryMkMono(fieldType, sel, Top)
        // A common field type is independent of the receiver's class.
        // Keep it visible to reachability and short-circuit checks, which
        // cannot rely on the current bounds of an inference variable.
        val first = reads.head._2
        if reads.tail.forall(_._2 === first) then return first
        // For a union of nominal instances, the tag tests above already
        // exclude the other owners. No variable or required component can
        // make an alternative disappear at a later call. Expose the union
        // so a pattern test can recognize facts shared by different fields.
        val fixedClasses = instance.disjuncts.forall:
          case c @ ClassLikeType(sym = _: NominalTag) => !c.strictComponents.hasNext
          case _ => false
        if fixedClasses then return reads.iterator.map(_._2).reduceLeft[Type](_ | _)
        // The selection reads the field of the class of the receiver. Each
        // field type flows to the result under the guard "the receiver is no
        // instance of the class, or the field type is below the result". A
        // branch that tests the class of the receiver, and a call that passes
        // an instance of one class to a function with an inferred parameter
        // type, then leave the fields of the other classes out of the result.
        // ConstraintSolver.constrainArrows selects the result of an overloaded
        // function from the class of its argument with the same guard.
        val result = freshVar(sel, "")
        reads.foreach: (view, fieldType) =>
          val pattern = view.discriminator
          val read = SubOr(fieldType, result, N)
          // The type of the receiver can decide the class test on its own, as
          // in a branch that tests the class of the receiver. A receiver within
          // the class reads the field unconditionally: the guard would only
          // exempt a receiver without values, and it would repeat the condition
          // of the branch in an inferred signature.
          if cc.cache.facts.below(instance, pattern) then ctx.demand(read)
          else ctx.demand(SubOr(instance, ~pattern, S(read :: Nil)))
        result

  /** Substituting a written argument removes its binder. Keep its obligations
    * in the residual scheme so each use must satisfy all declared bounds,
    * including bounds referring to another parameter on the same list. */
  private def specialize(scheme: PolyType, written: Ls[Term])(using ctx: InfCtx, cc: CCtx): PolyType =
    val (explicit, inferred) = scheme.tvs.splitAt(written.length)
    require(explicit.lengthCompare(written) === 0)
    // A term application (including a parent constructor) chooses one
    // type for a binder. Both spellings of an exact argument specify it.
    def argument(t: Term): Type = t match
      case Term.ExactBounds(bound) => typeMonoType(bound)
      case Term.WildcardTy(S(input), S(output)) =>
        val in = typeMonoType(input)
        val out = typeMonoType(output)
        if in === out then in
        else error(msg"A type application requires an exact type argument." -> t.toLoc :: Nil, N)
      case _ => typeMonoType(t)
    val names = explicit.lazyZip(written).map((v, t) => v.sym -> argument(t)).toMap
    val bounds = explicit.flatMap: v =>
      ctx.varSt.get(v.sym).toList.flatMap: st =>
        st.lowerBounds.map(t => SubOr(t, v, N)) ::: st.upperBounds.iterator.toList
    copyScheme(scheme.copy(tvs = inferred, xbds = bounds ::: scheme.xbds), names, ctx.lvl + 1, positive = true)._1

  /** Obtain a constructor without entering the body of an imported class.
    * Its type parameters scope over every curried list and the result.
    * Unannotated parameters expose only Any at this boundary. */
  private def constructor(declaration: ClassLikeDef)(using ctx: InfCtx, cc: CCtx): Opt[PolyType] =
    val symbol = declaration.sym.asClsOrMod.get
    ctx.constructor(symbol).orElse:
      Option.when(foreign(declaration)):
        val local = ctx.nextLevel
        local.givenIn:
          val params = declaration.tparams.map(_.quantified)
          val vars = bindTypes(params, rigid = false)
          installBounds(vars, params, true)(using new TypeBindings(Map.empty))
          val result = ClassLikeType(ctx.prim.classTag(symbol), vars, Nil, vars.map(_ => false), N)
          val lists = declaration.paramsOpt.toList ::: declaration.auxParams
          val inputs = lists.map: ps =>
            ps.allParams.map(_.sign.fold[InfType](Top)(typeType)) -> FunctionParams(ps)
          PolyType(vars, N, Nil, constructorArrows(inputs, result, Bot, Map.empty))

  /** Fix the written type parameters of a constructor while leaving its
    * inferred inputs polymorphic. A parent can specify a type argument
    * independently of the value arguments, even one used only in an effect. */
  private def constructorType(cls: Term, declaration: ClassLikeDef, scheme: PolyType)
      (using ctx: InfCtx, cc: CCtx): InfType =
    val specialized = cls.withoutCaptures match
      case Term.TyApp(_, written) =>
        if written.lengthCompare(declaration.tparams) =/= 0 then
          return typeArgumentError(cls, declaration, written.length)
        // Generalization puts the explicit binders before the inferred ones.
        specialize(scheme, written)
      case _ => scheme
    specialized match
      case PolyType(Nil, N, Nil, body) => body
      case p => p

  /** Check the supplied lists in evaluation order. Each list consumes one
    * arrow. Stopping before the final arrow returns a constructor function
    * whose call will evaluate the rest of the construction. */
  private def newobj(t: Term, cls: Term, args: Ls[Term])(using ctx: InfCtx, cc: CCtx, scope: Scope): InfType =
    // Unchecked operands can independently report errors, raise effects or
    // stop. Earlier lists have already contributed their effects.
    def unchecked(remaining: Ls[Term], recovery: Type): Type =
      remaining.foreach:
        case Term.Tup(elems) => elems.foreach(arg => evaluate(arg.term))
        case term => evaluate(term)
      recovery
    if failedResolution(t) || failedResolution(cls) || failedResolution(cls.classHead) then
      return unchecked(args, ctx.prim.recovery)
    val symbol = cls.classHead.resolvedSym.flatMap(_.asClsOrMod)
    val declaration = symbol.flatMap(_.defn) match
      case S(d: (ClassDef | ModuleOrObjectDef)) => d
      case _ => return unchecked(args, error(msg"Not a valid class: ${cls.describe}" -> cls.toLoc :: Nil, N))
    val constructor = this.constructor(declaration) match
      case S(scheme) => constructorType(cls, declaration, scheme)
      case N => return unchecked(args, error(msg"Constructor type unavailable for ${declaration.sym.nme}." -> cls.toLoc :: Nil, N))

    def applyList(callee: InfType, raw: Ls[Elem], remaining: Ls[Term]): InfType =
      val elems = tupleElements(raw)
      if unknownSpread(elems).isDefined then return unchecked(remaining, ctx.prim.recovery)
      val opened = callee match
        case p: PolyType => instantiate(p)
        case other => other
      opened match
        case fn: PolyFunType => fn.atArity(elems.length) match
          case S(view) =>
            checkTuple(elems, view.args)((expected, _) => S(expected))
            ctx.evaluation.emit(WhenInhabited.always(view.eff))
            view.ret
          case N =>
            val site = declaration.sym.asCls.flatMap(_.defn).flatMap(_.ctorLoc).orElse(declaration.headerLoc)
            unchecked(remaining, error(
              msg"This constructor call supplies ${elems.length} ${"argument".pluralized(elems.length)}." -> t.toLoc ::
              msg"The constructor of '${declaration.sym.nme}' expects ${fn.arity.describe}." -> site :: Nil, N))
        case ty if ty === ctx.prim.recovery => unchecked(remaining, ctx.prim.recovery)
        case _ => unchecked(remaining, error(msg"Too many argument lists for constructor '${declaration.sym.nme}'." -> t.toLoc :: Nil, N))

    @tailrec def consume(callee: InfType, remaining: Ls[Term]): InfType = remaining match
      case Nil => callee
      case Term.Tup(fields) :: rest =>
        val result = applyList(callee, fields, remaining)
        if result === ctx.prim.recovery then result else consume(result, rest)
      case _ => unchecked(remaining, error(msg"The logic-subtyping checker does not support this ${t.describe}." -> t.toLoc :: Nil, N))

    // A class with no parameter lists permits both new C and new C().
    // A written empty parameter list, on the other hand, requires a call.
    if args.isEmpty && declaration.paramsOpt.isEmpty && declaration.auxParams.isEmpty then
      applyList(constructor, Nil, Nil)
    else consume(constructor, args)

  private def typeSplit
      (split: Split, form: IfLikeForm, sign: Opt[InfType])(using ctx: InfCtx, cc: CCtx, scope: Scope)
      : Value =
    import MatchCtx.*
    val flow = ctx.evaluation
    var canReturn = false
    var total = true
    val res = if form.isImperative then ctx.prim.unitTy else sign.getOrElse(freshVar(new TempSymbol(N, N, "res"), ""))
    val eff = freshVar(new TempSymbol(N, N, "eff"), "")
    val branches = new flow.Branches
    val matching = ctx.arm.fold(new SplitTyping)(_.split)
    val incoming = ctx.arm.fold[MatchCtx](Always)(_.path)

    def subject(ref: Term.SimpleRef, path: MatchCtx)(using lexical: InfCtx): Subject =
      matching.subject(ref, matching.under(path, lexical).givenIn:
        tryMkMono(typeCheck(ref)._1, ref, Top))

    // A chained pattern can extract fields from a class matched by an
    // earlier test of this same scrutinee. Keep that view on the read.
    def extract(s: Subject, path: MatchCtx, bindings: Ls[(FieldLabel, LocalVarSymbol)],
        structural: Bool)(using lexical: InfCtx): InfCtx =
      val nested = lexical.nest
      matching.under(path, nested).givenIn:
        val fields = bindings.map: (key, sym) =>
          val v = freshVar(sym, "")
          nested += sym -> v
          matching.rememberField(sym, s, key, path)
          // The pattern binds the value of the property, which the consequent can keep.
          key -> (if structural then readRequirement(s.ref, v, method = false) else v)
        val source = summon[InfCtx].arm.flatMap(_.binding(s.ref.sym)).flatMap(mono).getOrElse(s.tpe)
        constrain(source, InfCtx.refinedObj(fields))
      nested

    // Return the condition for falling off this subtree, relative to its
    // entry. The enclosing alternative receives both ways the branch can
    // fail, even when the consequent contains more scrutinees or bindings.
    def visit(split: Split, entry: MatchCtx)(using lexical: InfCtx): MatchCtx = split match
      case Split.Cons(Branch(_, _, cons), alts) if flow.dead =>
        // A scrutinee that never produced a value cannot match or fall
        // through. Visit its continuations only to locate source warnings.
        visit(cons, Never)
        visit(alts, Never)
        Never
      case Split.Cons(Branch(ref, FlatPattern.Record(entries), cons), alts) =>
        // Structural negation preserves the keys. Both outcomes of a
        // record pattern require its fields on every path reaching the
        // test. Only tests on the extracted values can choose the fallback.
        val inside = extract(subject(ref, entry), entry, entries, structural = true)
        val residual = visit(cons, entry)(using inside)
        residual.and(visit(alts, entry.and(residual)))
      case Split.Cons(Branch(ref, pat, cons), alts) =>
        val pattern = pat match
          case cp: FlatPattern.ClassLike => ctx.prim.classPattern(cp.symbol) :: Nil
          case FlatPattern.Lit(literal) =>
            // Floating-point patterns compare numerically. Both signed zeros take the
            // same branch even though their signs are observable in arithmetic.
            val other = literal match
              case MachineNumLit(MachineNum.Float32(n)) if n == 0 => S(MachineNumLit(MachineNum.Float32(-n)))
              case MachineNumLit(MachineNum.Float64(n)) if n == 0 => S(MachineNumLit(MachineNum.Float64(-n)))
              case _ => N
            InfCtx.litTy(literal) :: other.map(InfCtx.litTy).toList
          case _ => Nil
        pattern match
          case p :: rest =>
            val s = subject(ref, entry)
            val hit = rest.foldLeft[MatchCtx](Test(s, p, true))((r, alt) => r.or(Test(s, alt, true)))
            val miss = rest.foldLeft[MatchCtx](Test(s, p, false))((r, alt) => r.and(Test(s, alt, false)))
            // Pattern variables are snapshots taken only after the runtime
            // test succeeds. Constrain their reads under that same test.
            val bindings: Ls[(FieldLabel, LocalVarSymbol)] = pat match
              case FlatPattern.ClassLike(symbol = cls: ClassSymbol, arguments = S(args)) =>
                // Generated tests can omit trailing fields, e.g. the
                // bindings of MatchSuccess when only its output is used.
                cls.destructuredFields.getOrElse(Nil).lazyZip(args).map((field, arg) => FieldLabel.of(field) -> arg._1)
              case _ => Nil
            val accepted = entry.and(hit)
            val inside = if bindings.isEmpty then lexical else extract(s, accepted, bindings, structural = false)
            val residual = visit(cons, accepted)(using inside)
            // miss ∨ (hit ∧ residual) is equivalent to miss ∨ residual.
            val next = miss.or(residual)
            next.and(visit(alts, entry.and(next)))
          case Nil =>
            error(msg"Unsupported pattern" -> pat.toLoc :: Nil, N)
            Never
      case Split.Else(e) =>
        flow.scoped:
          if matching.impossible(entry)(using lexical.unguarded) then
            flow.stop()
          if !branches.unreachable(e) then
            matching.under(entry, lexical).givenIn:
              val (arm, effects) = flow.capture:
                if form.isImperative then synthesize(e) else checked(e, res).actual
              constrain(observeEffects(effects, CallDomain.always, e), eff)
              if flow.mayReturn(arm) then canReturn = true
              if !flow.guaranteed(arm) then total = false
        Never
      case Split.Let(_, term, _) if flow.dead || matching.impossible(entry)(using lexical.unguarded) =>
        flow.scoped:
          flow.stop()
          branches.unreachable(term)
        Never
      case Split.Let(name, term, tail) =>
        branches.reached(term)
        val nested = matching.under(entry, lexical).nest
        flow.scoped:
          nested.givenIn:
            val (value, effects) = flow.capture(synthesize(term))
            constrain(observeEffects(effects, CallDomain.always, term), eff)
            nested.env.update(name, value)
            matching.remember(name, term)
            if !flow.guaranteed(value) then total = false
            flow.returned(value, term)
          visit(tail, entry)(using nested)
      case Split.End => if flow.dead then Never else Always
      case _ => ???

    val uncovered = incoming.and(visit(split, incoming))
    branches.report()
    if uncovered != Never && !flow.dead then
      // A failed test terminates an imperative conditional or loop normally.
      if form.isImperative then
        if !matching.impossible(uncovered)(using ctx.unguarded) then canReturn = true
      else matching.under(uncovered, ctx).demand(SubOr(Top, Bot, N))
    // If every possible arm supplies a value, its fresh join variable
    // also has a witness. No arm alone needs an unconditional lower bound.
    res match
      case v: InfVar if sign.isEmpty && total && canReturn => flow.witness(v)
      case _ => ()
    flow.emit(WhenInhabited.always(eff))
    WhenInhabited.always(if canReturn then res else Bot)

  def ascribe(lhs: Term, rhs: InfType)(using ctx: InfCtx, scope: Scope): (InfType, Type) =
    given CCtx = CCtx.init(lhs, S(rhs))
    val (c, effects) = ctx.evaluation.isolated(CallDomain.always)(checked(lhs, rhs))
    (c.ascribed, observeEffects(effects, CallDomain.always, lhs))

  /** An expected universal type must work for an arbitrary instance. Both
    * term checking and subsumption close over the same rigid parameters. */
  private def withSkolems[A](pt: PolyType, names: Ls[VarSymbol])(f: (InfCtx, InfType) => A)
      (using ctx: InfCtx, cc: CCtx): A =
    val outerBinding = pt.outer.map(v => v.sym -> freshOuter(v.sym))
    val local = outerBinding.fold(ctx.nextLevel)(binding => ctx.nestWithOuter(binding._2))
    val result = f(local, skolemize(pt, outerBinding, names)(using local))
    // An inferred scheme replays residual constraints on instantiation.
    // A written forall must discharge them for every admissible instance.
    ConstraintSolver.extrudeChecked(local, ctx)
    result

  /** Check `term` against an arbitrary instance of `pt`. The type parameters `names` denote the
    * binders of `pt` in the term. `definitionBody` tells whether `term` is the body of a definition
    * that `pt` declares, where a `return` outside any function literal gives a value of that instance. */
  private def checkForall(term: Term, pt: PolyType, names: Ls[VarSymbol], definitionBody: Bool)
      (using ctx: InfCtx, cc: CCtx, scope: Scope): Checked =
    withSkolems(pt, names): (local, expected) =>
      local.givenIn:
        val (inner, effects) = local.evaluation.isolated(CallDomain.always):
          if definitionBody then withReturns(new ReturnTarget(expected))(checked(term, expected))
          else checked(term, expected)
        constrain(observeEffects(effects, CallDomain.always, term), Bot) // * never generalize terms with effects
        Checked(pt, inner.actual)

  private def arrow(t: InfType)(using ctx: InfCtx): Opt[PolyFunType] = t match
    case v @ InfVar(sym = _: AliasName) => arrow(AliasName.head(v))
    case f: PolyFunType => S(f)
    case ArrowType(fields, result, effect, overload) =>
      S(PolyFunType(fields.values.toList, result, effect, overload.params))
    case _ => N

  /** Instantiate a function at the rigid inputs of a required signature
    * when they give the least solution for independent parameters.
    * Keeping the same skolem in the result lets comparisons discharge
    * reflexive obligations before extruding constraints on captures.
    * For example, checking [x, A] against [1, A] only constrains x.
    * A flexible alias for A could otherwise cross the binder separately
    * from A and lose their equality. */
  private def instantiateFor(p: PolyType, expected: InfType)(using ctx: InfCtx, cc: CCtx): InfType =
    if p.tvs.isEmpty then return instantiate(p)
    val inputs = arrow(expected) match
      case S(f) if f.arity.fixed => f.args
      case _ => return instantiate(p)
    val rigid = inputs.iterator.zipWithIndex.collect:
      case (v: InfVar, i) if v.isSkolem => i -> v
    if !rigid.hasNext then return instantiate(p)
    val (body, fresh) = openCallable(p)
    if fresh.isEmpty then return body
    mono(body).flatMap(solverArrow) match
      case S(fn) =>
        val strict = strictParameters(fn, fresh, inputs.length)
        val names = rigid.collect:
          case (i, v) if strict.contains(i) => strict(i).sym -> v
        .toMap
        if names.isEmpty then body else SchemeRenaming(names, ctx.lvl + 1, true).body(body, true)
      case N => body

  /** Checks whether a value of the supplied type meets the expected type.
    * Introduce the expected binders first, so each supplied forall can
    * instantiate at the level of the rigid types it needs to match. */
  private def subsume(supplied: InfType, expected: InfType, domain: CallDomain)
      (using ctx: InfCtx, cc: CCtx, scope: Scope): Unit =
    (supplied, expected) match
      case (_, p: PolyType) =>
        withSkolems(p, Nil): (local, body) =>
          subsume(supplied, body, domain)(using local)
      case (p: PolyType, _) => subsume(instantiateFor(p, expected), expected, domain)
      case (w: WhenInhabited[InfType], _) => subsume(w.value, expected, domain ++ w.domain)
      case (Bot, _) | (_, Top) => ()
      case _ if supplied === ctx.prim.dynamic || expected === ctx.prim.dynamic => ()
      case _ => (mono(supplied), mono(expected)) match
        case (S(x), S(y)) => ctx.demand(domain.guard(SubOr(x, y, N)))
        case _ if supplied === ctx.prim.recovery || expected === ctx.prim.recovery => ()
        case _ => (arrow(supplied), arrow(expected)) match
          case (S(x), S(y)) if x.params.implements(y.params) =>
            if x.arity == y.arity then
              x.args.lazyZip(y.args).foreach((a, b) => subsume(b, a, domain))
            else
              val inputs = y.args.toVector
              val accepted = x.args.toVector
              x.arity.align(y.arity)((i, j) => subsume(inputs(i), accepted(j), domain))
            // A call can omit optional arguments and supply an empty rest.
            val live = domain ++ CallDomain.of(y.requiredInputs.flatMap(mono))
            subsume(x.ret, y.ret, live)
            ctx.demand(live.guard(SubOr(x.eff, y.eff, N)))
          case _ =>
            error(cc.diagnostic(msg"Cannot use a value of type ${supplied.show} where ${expected.show} is expected."), N)
            ()

  /** Types seen by a lambda implementing a different layout. A value can
    * reach several bindings at different arities. Omitted optionals receive
    * null, and a rest that never receives an argument has no elements. */
  private def parameterBindings(arity: TupleArity, expected: PolyFunType)(using InfCtx, CCtx): Ls[InfType] =
    val sources = expected.args.toVector
    val types = Array.fill[InfType](arity.slots)(Bot)
    def add(index: Int, tpe: InfType): Unit =
      types(index) = types(index) match
        case Bot => tpe
        case prev if prev == tpe => prev
        case prev => monoOrErr(prev, summon[CCtx].origin) | monoOrErr(tpe, summon[CCtx].origin)
    arity.align(expected.arity)((i, j) => add(j, sources(i)))
    val supplied = arity.leadingCount(expected.arity.required)
    (supplied until arity.leading).foreach(i => add(i, InfCtx.litTy(UnitLit(true))))
    types.toList

  private def checked(lhs: Term, rhs: InfType)(using ctx: InfCtx, scope: Scope): Checked =
  trace[Checked](s"${ctx.lvl}. Ascribing ${lhs.showDbg} : ${rhs.showDbg}", res => res.ascribed.showDbg):
    given CCtx = CCtx.init(lhs, S(rhs))
    (lhs, rhs) match
    case (lam @ Term.Lam(ps, body), ft @ PolyFunType(args, ret, eff, _)) if !ps.flags.ctx =>
      val params = FunctionParams(ps)
      val arity = params.arity
      if !params.implements(ft.params) then
        checkedValue(error(msg"Cannot type this ${lhs.describe} as ${rhs.show}" -> lhs.toLoc :: Nil, N))
      else
        val nestCtx = ctx.nest
        val bindings = if arity == ft.arity then args else parameterBindings(arity, ft)(using ctx, summon[CCtx])
        ps.allParams.lazyZip(bindings).foreach: (param, ty) =>
          // The expected arrow supplies the binding type. Every position
          // the implementation binds must also satisfy its written type,
          // including positions it could have dropped.
          val rest = ps.variadic.exists(_.param is param)
          param.sign.foreach: sign =>
            val written = typeType(sign)(using ctx)
            val accepted = if rest then restElement(written, param)(using ctx) else written
            if accepted != ctx.prim.recovery then subsume(ty, accepted, CallDomain.always)(using ctx)
          val value = if rest then arrayOf(monoOrErr(ty, param)(using ctx))(using ctx) else ty
          nestCtx += param.sym -> value
        given InfCtx = nestCtx
        val live = CallDomain.of(ft.requiredInputs.flatMap(mono))
        val target = new ReturnTarget(lam.declaredResult.fold(ret)(typeType))
        val (_, effects) = nestCtx.evaluation.isolated(live):
          withReturns(target)(checked(annotatedBody(lam), ret))
        constrain(observeEffects(effects, live, lam.body), eff)
        checkedValue(ft)
    case (Term.Lam(ps, _), ft: ClassLikeType) if !ps.flags.ctx =>
      arrow(ft) match
        case S(fn) => checked(lhs, fn)
        case N => checkResult(lhs, ft)
    case (term, pt: PolyType) => checkForall(term, pt, Nil, definitionBody = false)
    case (Term.IfLike(_, IfLikeForm.ReturningIf, split), ty) => // * propagate
      Checked(ty, typeSplit(split.getExpandedSplit, IfLikeForm.ReturningIf, S(ty)))
    case (Term.Asc(term, ty), rhs) =>
      val written = typeType(ty)
      val operand = checked(term, written)
      // The annotation fixes the type visible to the context. Keep the
      // operand's actual value and effects for reachability.
      subsume(written, rhs, CallDomain.always)
      operand.copy(ascribed = rhs)
    case (lhs, rhs: Type) => rhs.conjuncts.toList match
      case rhs :: Nil =>
        checkResult(lhs, monoOrErr(rhs, lhs))
      case cs =>
        ctx.evaluation.checkAll(cs)(c => checked(lhs, c))
        checkedValue(rhs)
    case _ =>
      rhs match
        case pf: PolyFunType if mono(pf).isEmpty =>
          val value = synthesize(lhs)
          subsume(value.value, rhs, value.domain)
          Checked(rhs, value)
        case _ =>
          checkResult(lhs, monoOrErr(rhs, lhs)).copy(ascribed = rhs)

  def typeCheck(t: Term)(using ctx: InfCtx, scope: Scope): (InfType, Type) =
    given CCtx = CCtx.init(t, N)
    inferBody(t, CallDomain.always)

  /** Whether the members of `owner` belong to instances: `owner` is a class or an object. */
  private def hasInstances(owner: Opt[InnerSymbol]): Bool = owner.exists:
    case _: ClassSymbol => true
    case obj: ModuleOrObjectSymbol => obj.tree.k === Obj
    case _ => false

  /** Whether `member` is a method of a class or of an object. The function that a selection reads
    * from such a member does not hold the instance, so a later call of that function runs the body
    * of the method without `this`. A function of a module reads the module itself in place of
    * `this`, and a member whose definition has no parameter list is a getter, which a selection calls. */
  private def instanceMethod(member: TermSymbol): Bool =
    (member.k is Fun) && member.defn.exists(_.publicParams.nonEmpty) && hasInstances(member.owner)

  /** The method that `t` selects, when the resolver found one: `x.m`, `super.m` or the name of a
    * member inside its class selects a method of an instance (see `instanceMethod`), and a
    * selection from a value of record type can select a method that the record type declares,
    * which a class implements with a method of its instances. A program can only call such a
    * selection (see `synthesize`). A selection whose member the resolver did not find has
    * no known method: the type of its receiver tells whether it reads one (see `Readable`). */
  private def selectedMethod(t: Term): Opt[TermSymbol] =
    def method(target: DefinitionSymbol[?]): Opt[TermSymbol] = target match
      case field: RecordFieldSymbol if field.defn.exists(_.signatureParams.nonEmpty) => S(field)
      // A record that copies or combines fields has the methods of the fields that it derives from.
      // The type of a combined field is a method when each of them is (see `FieldType.meet`).
      case field: RecordFieldSymbol => field.origins match
        case Nil => N
        case origins => if origins.forall(method(_).isDefined) then S(field) else N
      case alternatives: RecordFieldAlternativesSymbol => alternatives.fields.iterator.flatMap(method).nextOption()
      case member: TermSymbol if instanceMethod(member) => S(member)
      case _ => N
    t.withoutCaptures match
      case Term.TyApp(prefix, _) => selectedMethod(prefix)
      case site: (MemberRef | NewSel | UnresolvedRef | Term.Super) if !site.isErroneous =>
        site.resolvedTargets.iterator.flatMap(method).nextOption()
      case _ => N

  /** Synthesize the type of a term whose value the program keeps: it does not apply `t` at once.
    * Such a term cannot select a method, whose value does not hold the instance that the
    * selection read it from (see `selectedMethod`). */
  private def synthesize(t: Term)(using ctx: InfCtx, scope: Scope): Value = selectedMethod(t) match
    case S(method) =>
      error(msg"Method '${method.nme}' cannot be accessed without being called." -> t.toLoc ::
        msg"Method '${method.nme}' is declared here." -> method.toLoc :: Nil, N)
      // The selection has the type of the method, which describes the calls of the reported value.
      synthesizeUse(t, applied = true)
    case N => synthesizeUse(t, applied = false)

  /** Synthesize the type of `t`. The program applies the value of `t` to arguments at once if
    * `applied`, and keeps it otherwise. Only an applied term can select a method. */
  private def synthesizeUse(t: Term, applied: Bool)(using ctx: InfCtx, scope: Scope): Value =
    val flow = ctx.evaluation
    if flow.unreachable(t) then WhenInhabited.always(Bot) else flow.scoped:
      val incoming = flow.reach
      val result = flatten(synthesizeValue(t, applied))
      if flow.dead then WhenInhabited.always(Bot)
      else if flow.reach eq incoming then result
      else WhenInhabited.result(flow.reach ++ result.domain, result.value)

  /** Reading a member through its module path needs no receiver evaluation. */
  private object ModuleMember:
    def unapply(sel: NewSel): Opt[ModuleOrObjectSymbol] = sel.prefix.withoutCaptures match
      case ref: (MemberRef | NewSel) => ref.resolvedSym.flatMap(_.asMod)
      case _ => N

  /** A parameterized class also binds a constructor function. Its references
    * use the same provisional or completed scheme as an explicit construction.
    * Only lexical references and module paths can omit receiver evaluation. */
  private object ConstructorFunction:
    def unapply(ref: Term)(using ctx: InfCtx, cc: CCtx): Opt[InfType] = ref.classHead match
      case _: MemberRef | _: UnresolvedRef | ModuleMember(_) | NewSel(_: SelfRef, _, N) => ref.classHead.resolvedSym match
        case S(ctor: ClassCtorSymbol) =>
          for
            declaration <- ctor.associatedCls.defn
            scheme <- constructor(declaration)
          yield constructorType(ref, declaration, scheme)
        case _ => N
      case _ => N

  /** Reports a use of a definition that the checker gives no type. The use
    * itself resolved: `kind` and `sym` describe the definition that it found. */
  private def untyped(kind: Str, sym: Symbol, use: Term)(using InfCtx): Type =
    error(msg"The logic-subtyping checker has no type for $kind '${sym.nme}'." -> use.toLoc :: Nil, N)

  /** Reports a term reference to a definition that the checker gives no type,
    * such as an object, a class used as a value, or an operator
    * without a signature. */
  private def untypedReference(sym: Symbol, ref: Term)(using InfCtx): Type =
    val kind = sym match
      // A class with a parameter list also declares its constructor function.
      case member: BlockMemberSymbol => member.asClsOrMod.fold(member.describe)(_.describeKind)
      case definition: DefinitionSymbol[?] => definition.describeKind
      case _: BuiltinSymbol => "operator"
      case _ => "variable"
    untyped(kind, sym, ref)

  /** Explains why the checker cannot type a selection from a value. When the
    * selection resolved to a declaration that the checker lacks support for,
    * the explanation states the unsupported property and locates the first
    * such declaration. */
  private def selectionLimitation(sel: NewSel)(using InfCtx): Ls[Message -> Opt[Loc]] =
    def unsupported(what: Str) = msg"The logic-subtyping checker does not support $what." -> sel.toLoc
    def declared(kind: Str, member: TermSymbol) =
      msg"${kind.capitalize} '${member.nme}' is declared here." -> member.toLoc
    val unexplained = unsupported("this selection") :: Nil
    // A runtime lookup and a tuple index have no member declaration to cite,
    // and an ambiguous projection class does not identify one.
    if sel.hasDynamicTarget || sel.keyAccess.nonEmpty || sel.tupleIndex.nonEmpty || sel.hasAmbiguousClass then
      unexplained
    else
      val declarations = sel.resolvedTargets.distinct
      declarations.find(projectableField(_).isEmpty) match
        case S(member: TermSymbol) => (member.owner, member.decl) match
          case (S(_: ClassSymbol), S(Param(sign = N))) =>
            unsupported("selecting a field without a type annotation") :: declared("field", member) :: Nil
          case (S(_: ClassSymbol), S(_: Param)) => unexplained
          case (S(_: ClassSymbol), _) if member.k is Fun =>
            unsupported("selecting a method") :: declared("method", member) :: Nil
          case (S(_: ClassSymbol), _) =>
            unsupported("selecting a field declared in a class body") :: declared("field", member) :: Nil
          case _ => unexplained
        case _ => unexplained

  private def generated(td: TermDefinition): Bool = td.tsym.decl.exists(_.isInstanceOf[Param])

  /** Whether a subclass can override `td`, a member that this compilation unit defines in a class
    * or in an object. A call of such a method and a read of such a field run the implementation of
    * the instance's own class, which only a written type describes. Each of these members therefore
    * requires a written type (see `checkBlock`). Module functions and local definitions have no
    * overriding implementations, and a foreign declaration has no implementation to check. */
  private def overridable(td: TermDefinition): Bool =
    Inheritance.isOpen(td) && td.tsym.defn.exists(_ is td) &&
      !Inheritance.isExternal(td) && hasInstances(td.owner)

  /** A virtual call must have a contract before any implementation in
    * the recursive group is inferred. */
  private def openMethod(td: TermDefinition): Bool = td.k === Fun && overridable(td)

  /** A named pattern's matcher is a delayed computation. Use the same
    * splits as lowering, including any guards, transformations and extracted
    * fields. Recursive matches see the arrow before its body is checked. */
  private final class PendingPattern(pd: PatternDef, group: InfCtx, enclosing: InfCtx)(using Scope, CCtx):
    private given local: InfCtx = group.nest
    private val compiler = new ups.SplitCompiler(inlinePredicates = false, fold = N):
      override protected def forTyping: Bool = true
    private val methods = compiler.compilePattern(pd).collect:
      case (method, _, params, split) if method == pd.sym.unapply || method == pd.sym.unapply.deferred =>
        val nested = local.nest
        val args = bindParams(params)(using nested)
        val arrow = PolyFunType(args, freshVar(TempSymbol(N, N, "matched"), ""), freshVar(TempSymbol(N, N, "eff"), ""), FunctionParams(params))
        group.constraintScope.callRoots ++= MemberVariables(arrow)(using group)
        enclosing += method.term -> arrow
        (method.term, nested, arrow, split)

    def infer(): Unit = methods.foreach: (_, nested, arrow, split) =>
      nested.givenIn:
        val live = CallDomain.of(arrow.requiredInputs.flatMap(mono))
        val (_, effects) = nested.evaluation.isolated(live):
          typeSplit(split, IfLikeForm.ReturningIf, S(arrow.ret))
        constrain(observeEffects(effects, live, pd.body.blk), arrow.eff)

    def publish(outer: InfVar): Unit = methods.foreach: (sym, _, arrow, _) =>
      enclosing += sym -> generalize(arrow, S(outer), Nil, Nil).scheme

  /** Install written signatures before scheduling bodies. A full signature
    * permits polymorphic recursion. A result annotation alone leaves the
    * parameter types and latent effect to inference. */
  private def checkBlock(stats: Ls[Statement], record: Opt[RecordBuilder])(using ctx: InfCtx, cc: CCtx, scope: Scope): Unit =
    val groups = DefinitionGroups(stats)
    def implementation(td: TermDefinition, body: Term): Term = td.params.foldRight(body): (ps, result) =>
      Term.Lam(ps, result)(td.writtenType.filter(_ => td.flags.hasResultAnnotation && (result is body)))

    groups.foreach(_.foreach: node =>
      node.statement match
        case td: TermDefinition if generated(td) => ()
        case td: TermDefinition if openMethod(td) =>
          memberSignature(td) match
            case S(signature) if signature.complete => ctx += td.sym -> signature.toType
            case _ =>
              error(msg"Open method '${td.tsym.nme}' requires a full type signature." -> td.headerLoc ::
                msg"Annotate every parameter and the result, or provide a separate signature." -> N :: Nil, N)
              if td.body.isEmpty then ctx += td.sym -> ctx.prim.recovery
        // The type inferred from the initializer of an open field describes one implementation.
        // The methods of the class read the field of the instance, which an override can define
        // with any type that the written type of the field accepts (see `checkOverrides`).
        case td: TermDefinition if td.k.isInstanceOf[syntax.Val] && overridable(td) && memberSignature(td).isEmpty =>
          error(msg"Open field '${td.tsym.nme}' requires a type annotation." -> td.headerLoc :: Nil, N)
          if td.body.isEmpty then ctx += td.sym -> ctx.prim.recovery
        case td: TermDefinition if td.body.isEmpty || td.k.isInstanceOf[syntax.Val] =>
          memberSignature(td).foreach(sig => ctx += td.sym -> sig.toType)
        case td @ TermDefinition(k = Fun, body = S(body)) =>
          memberSignature(td).foreach: sig =>
            if td.params.isEmpty && !body.isInstanceOf[Term.Lam] then
              val effect = freshVar(body, "eff")
              ctx.constraintScope.callRoots += effect
              val arrow = PolyFunType(Nil, sig.toType, effect, FunctionParams.fixed(0))
              ctx.env.update(td.sym, new Getter(arrow))
            else if sig.inputs.isEmpty then ctx += td.sym -> sig.toType
        case _ => ()
    )

    groups.foreach: members =>
      val recursive = members.tail.nonEmpty || members.head.recursive
      // A strict binding in the cycle has no generalization level of its
      // own. Its recursive references must be usable in the surrounding
      // environment even before the delayed bodies have been checked.
      val strict = recursive && members.exists(_.statement match
        case td: TermDefinition => !DefinitionGroups.delayed(td)
        case _: (DefineVar | Term | RcdField | RcdSpread) => true
        case _ => false)
      val pending = HashMap.empty[Symbol, PendingFunction]
      val patterns = HashMap.empty[PatternSymbol, PendingPattern]
      val functions = List.newBuilder[(PendingFunction, PolyFunType)]
      lazy val outer = freshOuter(TempSymbol(N, N, "outer"))
      lazy val group = if members.exists(_.statement match
          case td: TermDefinition => DefinitionGroups.delayed(td)
          case _: PatternDef => true
          case _ => false) then ctx.nestWithOuter(outer) else ctx.nextLevel
      lazy val shared = if strict then ctx else group
      lazy val links = new RecursiveVariables(shared)
      val classes = HashMap.empty[Symbol, PendingClass]
      val constructors = List.newBuilder[(PendingClass, PolyFunType)]
      members.foreach: node =>
        node.statement match
          case cls: (ClassDef | ModuleOrObjectDef) =>
            classes(cls.sym) = new PendingClass(cls, group, ctx, shared, links)
          case pd: PatternDef =>
            patterns(pd.sym) = new PendingPattern(pd, group, ctx)
          case td @ TermDefinition(body = S(body)) if DefinitionGroups.delayed(td) && !ctx.env.contains(td.sym) &&
              !td.params.exists(_.flags.ctx) =>
            pending(td.sym) = new PendingFunction(td, implementation(td, body), group, ctx, shared, recursive)
          case td: TermDefinition if recursive && td.k.isInstanceOf[syntax.Val] &&
              !generated(td) && !ctx.env.contains(td.sym) =>
            ctx += td.sym -> freshVar(td.sym, "")
          case _ => ()

      members.foreach: node =>
        node.statement match
          case term: Term => evaluate(term)
          case field: RcdField => record.get.add(field)
          case spread: RcdSpread => record.get.spread(spread.rcd)
          case LetDecl(sym, _) =>
            val slot = freshVar(sym, "")
            markLocation(slot)
            ctx += sym -> slot
          case DefineVar(sym, rhs) if node.initializer =>
            if ctx.evaluation.reassigned(sym) then
              val slot = freshVar(sym, "")
              markLocation(slot)
              evaluateChecked(rhs, slot)
              ctx += sym -> slot
            else ctx.env.update(sym, evaluate(rhs))
          case DefineVar(sym, rhs) => assign(sym, rhs)
          case td @ TermDefinition(body = S(body)) if DefinitionGroups.delayed(td) =>
            ctx.evaluation.fresh:
              pending.get(td.sym) match
                case S(fn) => functions += fn -> fn.infer()
                case N =>
                  val impl = implementation(td, body)
                  val checking = if td.generatorAnnotation.isEmpty then ctx else
                    val generator = ctx.nest
                    bindYield(Top)(using generator)
                    generator
                  def payload(ty: InfType): InfType =
                    if resultWrapper(td).isEmpty then ty else
                      memberSignature(td).fold(ty)(_.payload(new TypeBindings(Map.empty)))
                  ctx.get(td.sym) match
                    case S(g: Getter) => g.arrow match
                      case PolyFunType(Nil, declared, effect, _) => checkMember(td, impl, payload(declared), effect)(using checking)
                      case _ => die
                    case S(WhenInhabited(_, declared)) => checkMember(td, impl, payload(declared), Bot)(using checking)
                    case _ => unsupportedStatement(td)
          case td @ TermDefinition(k = Fun, body = None) if ctx.env.contains(td.sym) => ()
          case field: TermDefinition if field.k.isInstanceOf[syntax.Val] =>
            // Elaboration also generates a field for each constructor
            // parameter. Its type and value come directly from the binding.
            if !generated(field) then
              field.body.foreach: value =>
                ctx.env.get(field.sym) match
                  case S(WhenInhabited(_, declared)) => evaluateChecked(value, declared)
                  case _ if field.k === MutVal =>
                    val slot = freshVar(field.sym, "")
                    markLocation(slot)
                    ctx += field.sym -> slot
                    evaluateChecked(value, slot)
                  case _ => ctx.env.update(field.sym, evaluate(value))
          case cls: (ClassDef | ModuleOrObjectDef) =>
            val plan = classes(cls.sym)
            val fn = ctx.evaluation.fresh(plan.infer())
            constructors += plan -> fn
          case pd: PatternDef => patterns(pd.sym).infer()
          case _: (Import | SetConfig) => ()
          // A reference to an abstract type, such as the type that a pattern
          // matches, denotes an opaque nominal type. The declaration itself
          // needs no checking.
          case semantics.TypeDef(rhs = N) => ()
          case alias: semantics.TypeDef =>
            val local = ctx.nextLevel
            local.givenIn:
              val params = rigidParameters(alias.tparams.map(_.sym))
              // Check the full body even if no term uses this declaration.
              AliasName.head(applyAlias(alias, params, true)(using new TypeBindings(Map.empty), local, cc))
              ()
          case stat => unsupportedStatement(stat)
      if pending.nonEmpty || classes.nonEmpty || patterns.nonEmpty then
        val completed = constructors.result()
        ctx.evaluation.fresh:
          val inferred = functions.result().map((fn, ty) => fn -> fn.link(ty))
          completed.foreach((cls, _) => cls.linkMembers())
          if recursive then completed.foreach((cls, _) => cls.linkInputs())
          completed.foreach((cls, _) => cls.recordGuarantees())
          // A strict initializer can force part of a deferred call down
          // to its own level. Its proxies then occur free in the method.
          if strict then ConstraintSolver.extrudeScoped(group, ctx, ctx.constraintScope.callRoots.add)(_ => ())
          else if classes.nonEmpty || inferred.exists(_._1.checksCaptures) then ConstraintSolver.extrudeChecked(group, ctx)
          inferred.foreach((fn, ty) => fn.publish(ty, outer))
          patterns.valuesIterator.foreach(_.publish(outer))
          completed.foreach((cls, fn) => cls.publish(fn))
        completed.foreach((cls, _) => cls.initializeObject())
  end checkBlock

  /** Accumulates a literal's own properties in evaluation order. Named
    * initializers already have a local binding in the block. Reading that
    * binding here preserves sharing with subsequent field expressions. */
  private final class RecordBuilder(record: Term.Rcd)(using ctx: InfCtx, cc: CCtx, scope: Scope):
    private val fields = scala.collection.mutable.LinkedHashMap.empty[FieldLabel, FieldType]
    // A copy receives its own location, including when its source is
    // mutable. Initializers and all later writes constrain the same variable.
    private def store(label: FieldLabel, value: Type, writable: Bool, origin: Term): Unit =
      fields(label) = if writable then
        val slot = freshVar(origin, FieldLabel.display(label))
        markLocation(slot)
        constrain(value, slot)
        Writable(slot, slot)
      else value
    def add(field: RcdField): Unit =
      if !field.field.isInstanceOf[Term.Lit] then evaluate(field.field)
      val value = evaluate(field.rhs)
      field.key match
        case S(k) => store(FieldLabel.from(k), tryMkMono(value.value, field.rhs, Top), field.tsym.mutable, field.rhs)
        case N =>
          error(msg"A structural record requires a statically known field name." -> field.field.toLoc :: Nil, N)
    def spread(term: Term): Unit =
      val value = evaluate(term)
      AliasName.head(tryMkMono(value.value, term, Top)).toBasic match
        case row: ClassLikeType if row.sym === ctx.prim.objSym =>
          // Width subtyping can hide properties that overwrite an earlier
          // initializer. Only a literal without spreads has a closed key set.
          term.withoutCaptures match
            case Term.Rcd(_, stats) if !stats.exists(_.isInstanceOf[RcdSpread]) => ()
            case _ => fields.clear()
          row.refinement.foreach: (l, f) =>
            // The spread reads and copies the properties that the operand holds itself. The type
            // of a property that is not a stored field does not tell whether the operand holds it.
            // An instance leaves its getters and its methods to its class, so its copy has none
            // of them. An object that JavaScript code creates can hold a getter, which the spread
            // calls. The spread therefore has the read effect of every property, and the copy
            // only has the stored fields.
            // A class keeps a public `mut val` in a private field behind a getter and a setter,
            // so its instances do not hold that property either, and the copy misses a field
            // that its type has (see SpreadCopies.mls).
            ctx.evaluation.emit(WhenInhabited.always(f.readEffect))
            if f.strict then store(l, f.read, record.mut, term)
        case Bot => ()
        case ty if ty === ctx.prim.recovery => ()
        case _ =>
          error(msg"Cannot determine the fields of this record spread." -> term.toLoc :: Nil, N)
    def result: Type = InfCtx.refinedObj(fields.toList)

  /** The public operations of a named pattern share a matcher. Its unapply
    * returns the complete match result. The partial function apply returns
    * only the transformed output, since a failed match raises an exception. */
  private def patternValue(pattern: PatternSymbol, site: Term)(using ctx: InfCtx, cc: CCtx): Type =
    val matcher = ctx.get(pattern.unapply.term) match
      case S(WhenInhabited(_, scheme: PolyType)) => instantiate(scheme)
      case S(WhenInhabited(_, arrow: PolyFunType)) => arrow
      case _ => return untypedReference(pattern, site)
    matcher match
      case arrow: PolyFunType =>
        val output = freshVar(TempSymbol(N, N, "output"), "")
        val success = ctx.prim.classPattern(Elaborator.State.matchSuccessClsSymbol)
        constrain(monoOrErr(arrow.ret, site) & success, InfCtx.refinedObj((new Ident("output") -> output) :: Nil))
        InfCtx.refinedObj(
          (new Ident("apply") -> monoOrErr(arrow.copy(ret = output), site)) ::
          (new Ident("unapply") -> monoOrErr(arrow, site)) :: Nil)
      case _ => die

  private def synthesizeValue(t: Term, applied: Bool)(using ctx: InfCtx, scope: Scope): Value =
    given CCtx = CCtx.init(t, N)
    def reference(sym: Symbol): Value = ctx.get(sym) match
      case S(g: Getter) => app(WhenInhabited.always(g.arrow), Nil, t)
      case S(result: WhenInhabited[InfType]) =>
        ctx.arm.flatMap(a => a.split.previous(t, a)).fold(result)(WhenInhabited.always)
      case N if sym.asPat.isDefined => WhenInhabited.always(patternValue(sym.asPat.get, t))
      case N => sym.asMod match
        case S(module) => WhenInhabited.always(InfCtx.mkTag(ctx.prim.classTag(module)))
        case N =>
          val external = t.resolvedSym.getOrElse(sym)
          external.asTrm.flatMap(_.defn).filter(foreign) match
            case S(td) => WhenInhabited.always(importedType(td, new TypeBindings(Map.empty)))
            case N => external.asModOrObj match
              case S(obj) if obj.defn.exists(foreign) => WhenInhabited.always(ctx.prim.classPattern(obj))
              case _ => WhenInhabited.always(untypedReference(sym, t))
    t.withoutCaptures match
      // Failed calls and instantiations evaluate their arguments in app
      // and newobj. A failed selection or type application has one operand.
      case site: (NewSel | Term.TyApp) if failedResolution(site) =>
        site match
          case Term.TyApp(prefix, _) => evaluate(prefix)
          // Reading a module has no effect to preserve, and the checker
          // would report the module as untyped after the failed selection.
          case ModuleMember(_) => ()
          case sel: NewSel => evaluate(sel.prefix)
        WhenInhabited.always(ctx.prim.recovery)
      case r: (MemberRef | UnresolvedRef | Term.Super) if failedResolution(r) =>
        WhenInhabited.always(ctx.prim.recovery)
      case ConstructorFunction(scheme) => WhenInhabited.always(scheme)
      case Term.TyApp(prefix, written) =>
        val function = synthesizeUse(prefix, applied)
        val result = function.value match
          case scheme: PolyType if scheme.tvs.lengthCompare(written) >= 0 =>
            val residual = specialize(scheme, written)
            if residual.tvs.isEmpty then instantiate(residual) else residual
          case ty if ty === ctx.prim.recovery || ty === Bot => ty
          case _ => error(msg"This expression does not accept ${written.length} type ${"argument".pluralized(written.length)}." ->
            t.toLoc :: Nil, N)
        WhenInhabited.result(function.domain, result)
      case sel: NewSel if sel.resolvedTargets match
          case (method: TermSymbol) :: Nil => method.owner.exists(_.isInstanceOf[PatternSymbol]) && ctx.completed(method).isDefined
          case _ => false
        => reference(sel.resolvedTargets.head)
      case r: (SimpleRef | MemberRef) => reference(r.sym)
      case SelfRef(sym) => reference(sym)
      // A lexical class member is selected through its enclosing instance.
      // Only that instance has the class's rigid parameters in this scope.
      case sel @ (ModuleMember(_) | _: UnresolvedRef | NewSel(_: SelfRef, _, N)) =>
        val binding = sel.resolvedSym.flatMap:
          case member: TermSymbol => member.defn.map(_.sym)
          case obj: ModuleOrObjectSymbol => obj.defn.map(_.bsym)
          case pat: PatternSymbol => S(pat)
          case _ => N
        binding match
          case S(sym) => reference(sym)
          case N => WhenInhabited.always(typeTerm(sel, applied))
      case Term.App(lhs, Term.Tup((arg: Fld) :: Nil)) if !failedResolution(t) &&
          lhs.resolvedSym.contains(ctx.prim.builtins.handlers.await) =>
        val value = evaluateChecked(arg.term, promise(Top))
        WhenInhabited.always(awaited(tryMkMono(value.value, arg.term, Top)))
      case Term.Annotated(Annot.InternalCall(), call) => synthesizeValue(call, applied)
      case t @ Term.App(lhs, Term.Tup(rhs)) => app(synthesizeUse(lhs, applied = true), rhs, t)
      case Blk(stats, res) =>
        checkBlock(stats, N)
        synthesize(res)
      case Term.IfLike(_, form, split) => typeSplit(split.getExpandedSplit, form, N)
      case Term.SynthIf(split) => typeSplit(split, IfLikeForm.ReturningIf, N)
      case other => WhenInhabited.always(typeTerm(other, applied))

  /** The async or generator annotation of the function that a statement
    * defines, or whose separate signature it declares. A call of such a
    * function returns a promise or a generator object, whereas its body and
    * its signature describe the payload of that object. */
  private def resultWrapper(td: TermDefinition): Opt[Annot.Async | Annot.Generator] =
    td.resultWrapperAnnotation.orElse(td.tsym.defn.flatMap(_.resultWrapperAnnotation))

  private def promise(payload: Type)(using ctx: InfCtx): Type =
    ClassLikeType(ctx.prim.classTag(ctx.prim.builtins.Promise), Wildcard.out(payload) :: Nil, Nil, false :: Nil, N)

  private val thenName = "then"
  private val thenLabel: FieldLabel = new Ident(thenName)

  /** Whether the type of an instance shows a `then` member that promise resolution can call:
    * a field of its refinement, or a public member of its class or of an ancestor. */
  private def showsThen(value: ClassLikeType): Bool =
    value.fieldsByLabel.contains(thenLabel) || value.member(thenLabel).nonEmpty

  /** Reports the public `then` member that `body` gives to instances of `parent`, when the type of
    * `parent` shows no such member. `awaited` keeps the type of an instance whose class shows no `then`
    * member, which describes every such instance only if no class or instance body below it adds one.
    * `root` tells the body of a class that extends no other class: the type of the class itself shows
    * the member, and the type `Object` promises nothing about it. */
  private def checkThen(body: ObjBody, parent: ClassLikeType, root: Bool)(using ctx: InfCtx): Unit =
    if !root && !showsThen(parent) then
      body.members.get(thenName).flatMap(_.asTrm).filterNot(_.isPrivate).foreach: member =>
        val declared = parent.sym match
          case tag: NominalTag => tag.definition.toList.map: definition =>
            msg"Class '${tag.sym.nme}' declares no 'then' member, so awaiting any of its instances gives that instance." ->
              definition.headerLoc
          case _ => Nil
        error(msg"Member 'then' cannot be added to the instances of '${parent.sym.nme}'." ->
          member.defn.fold(member.id.toLoc)(_.headerLoc) :: declared, N)

  /** Promise resolution recursively adopts the fulfillment of nested
    * promises. An abstract input can itself turn out to be a promise,
    * so it gives no more precise guarantee without a known interface. */
  private def awaited(t: Type)(using ctx: InfCtx): Type = t.toBasic match
    case ClassLikeType(sym = sym, args = arg :: Nil) if sym === ctx.prim.classTag(ctx.prim.builtins.Promise) =>
      awaited(arg.posPart)
    case Union(l, r) => awaited(l) | awaited(r)
    case Bot => Bot
    // Promise resolution calls the `then` member of a value that has one, and adopts what that member
    // passes on. The type of the value does not describe this result. `checkThen` rejects the bodies
    // that would give such a member to an instance whose type does not show it.
    case value: ClassLikeType if showsThen(value) => Top
    case value: ClassLikeType if value.sym.isDisjointFrom(ctx.prim.classTag(ctx.prim.builtins.Promise)) ||
        value.sym.isInstanceOf[LiteralTag] || value === ctx.prim.dynamic => value
    case _ => Top

  /** The iterator's next method runs the generator body and returns a
    * step with a value from either a yield or the terminal return. */
  private def iterator(element: Type, effect: Type)(using ctx: InfCtx): Type =
    val step = InfCtx.refinedObj((new Ident("value") -> element) :: (new Ident("done") -> ctx.prim.boolTy) :: Nil)
    val next = InfCtx.funTy(Nil, step, effect, FunctionParams.fixed(0))
    InfCtx.refinedObj((new Ident("next") -> next) :: Nil)

  private def bindYield(element: Type)(using ctx: InfCtx): Unit =
    def bind(name: Str, arg: Type, effect: Type): Unit =
      val op = Elaborator.State.builtinOpsByArity((name, BuiltinSymbol.Arity.Unary))
      ctx += op -> PolyFunType(arg :: Nil, Top, effect, FunctionParams.fixed(1))
    bind("yield", element, Bot)
    val effect = freshVar(TempSymbol(N, N, "nextEffect"), "")
    bind("yield*", iterator(element, effect), effect)

  /** The source signature types the payload. Only the last physical
    * parameter list produces the externally visible wrapper. */
  private def wrapResult(td: TermDefinition, ty: InfType, lists: Int, emitted: Type)(using ctx: InfCtx): InfType =
    resultWrapper(td) match
      case N => ty
      case S(wrapper) => ty match
        case p: PolyType => p.copy(body = wrapResult(td, p.body, lists, emitted))
        case fn: PolyFunType if lists == 1 && wrapper.isInstanceOf[Annot.Generator] =>
          fn.copy(ret = iterator(emitted | monoOrErr(fn.ret, td), fn.eff), eff = Bot)
        case fn: PolyFunType if lists > 0 => fn.copy(ret = wrapResult(td, fn.ret, lists - 1, emitted))
        case _ if lists == 0 => promise(awaited(monoOrErr(ty, td)))
        case _ => ty

  /** Reports a block statement that the checker cannot type. The value that
    * it defines gets the recovery type, so that its uses raise no further
    * diagnostics. */
  private def unsupportedStatement(stat: Statement)(using ctx: InfCtx): Unit =
    error(msg"The logic-subtyping checker does not support this ${stat.describe}." -> stat.toLoc :: Nil, N)
    stat match
      case td: TermDefinition => ctx += td.sym -> ctx.prim.recovery
      case pd: PatternDef => ctx += pd.bsym -> ctx.prim.recovery
      case LetDecl(sym, _) => ctx += sym -> ctx.prim.recovery
      case _ => ()

  /** Check an implementation against the inherited declaration viewed
    * through the constructed parent. Methods and fields use their written
    * contract, so the check needs no access to a pending ancestor's
    * inference scope. */
  private def checkOverrides(body: Blk, parent: ClassLikeType)(using ctx: InfCtx, scope: Scope): Unit =
    body.stats.foreach:
      case td: TermDefinition if td.tsym.defn.exists(_ is td) && !td.isErroneous =>
        for
          target <- td.tsym.overriddenMembers
          base <- target.defn
          if Inheritance.isOpen(base) && !Inheritance.changesMemberKind(td, base)
          if codegen.OverrideLayout.correspondingParameters(td.publicParams, base.publicParams).isRight
          owner <- target.owner.collect { case s: BaseTypeSymbol => s }
          view <- parent.atAncestor(ctx.prim.classTag(owner), checkingHeader = false)
          binding <- ctx.get(td.sym)
        do
          given cc: CCtx = CCtx.init(td.body.getOrElse(body), N).copy(overrideSite = S(td -> base))
          def arguments = classBindings(owner, view.args)
          val contract = target.decl match
            case S(Param(sign = S(sign))) => S(typeAndSubstType(sign, true)(using arguments))
            case _ => memberSignature(base).filter(_.complete).map(_.projected(arguments))
          contract match
            case S(expected) =>
              // Compare the getter's implicit call without running it. A
              // written value type promises a pure read. Mutable fields
              // also accept writes through the inherited interface.
              binding match
                case g: Getter =>
                  subsume(g.arrow, PolyFunType(Nil, expected, Bot, FunctionParams.fixed(0)), CallDomain.always)
                case WhenInhabited(_, supplied) =>
                  subsume(supplied, expected, CallDomain.always)
                  if td.k === MutVal then subsume(expected, supplied, CallDomain.always)
            // This checker reports the missing type of an open member at its declaration (see
            // `checkBlock`), which it does not visit when another compilation unit declares the member.
            case N if foreign(base) || !overridable(base) =>
              error(msg"Cannot determine the inherited type of '${target.nme}' for this override." -> td.headerLoc ::
                msg"Provide a signature for the inherited member." -> base.headerLoc :: Nil, N)
            case N => ()
      case _ => ()

  /** An overriding field occupies the inherited public slot. Keeping
    * both types would make structural reads and tests for inhabitation
    * disagree about the fields present on this instance. Private labels
    * name declarations and therefore never shadow one another. */
  private def instanceFields(inherited: Ls[(FieldLabel, FieldType)], own: Ls[(FieldLabel, FieldType)]): Ls[(FieldLabel, FieldType)] =
    if inherited.isEmpty then own
    else if own.isEmpty then inherited
    else
      val labels = own.iterator.map(_._1).toSet
      inherited.filterNot((label, _) => labels(label)) ::: own

  /** Keep inferred fields on the instance so that a structural access
    * observes the same location as a selection through the declaration. */
  private def inferredFields(body: Blk)(using ctx: InfCtx): Ls[(FieldLabel, FieldType)] =
    val fields = body.stats.iterator.collect:
      case td: TermDefinition if td.k.isInstanceOf[syntax.Val] && td.sign.isEmpty && !generated(td) => td
    fields.flatMap: td =>
      ctx.get(td.sym).flatMap:
        case WhenInhabited(_, value) => mono(value).map: t =>
          FieldLabel.of(td.tsym) -> (if td.k === MutVal then Writable(t, t) else t)
        case _: Getter => N
    .toList

  /** Check a singleton subclass at the point of its construction. Parent
    * arguments and field initializers run once, in order. Methods form
    * their own recursive groups and can capture the surrounding scope. */
  private def refine(t: Term, parent: InfType, symbol: ClassSymbol, definitions: ObjBody)
      (using ctx: InfCtx, cc: CCtx, scope: Scope): InfType =
    val body = definitions.blk
    val value = flatten(WhenInhabited.always(parent))
    ctx.evaluation.returned(value, t)
    value.value match
      case base: ClassLikeType if base != ctx.prim.recovery =>
        val local = ctx.nest
        local.givenIn:
          // The full type of this can itself depend on a method returning
          // this. Tie the recursive bound once we know all the captures.
          val self = freshVar(TempSymbol(S(t), N, "this"), "")
          local += symbol -> self
          val allocated = local.evaluation.reach
          evaluate(body)
          checkOverrides(body, base)
          checkThen(definitions, base, root = false)
          val captures = List.newBuilder[InfVar]
          object Collect extends FreeVariables:
            // The enclosing scheme will traverse the bounds of a capture.
            // The member template needs only the name of the variable.
            protected def follow(v: InfVar): Bool =
              captures += v
              false
          val members = HashMap.empty[TermSymbol, MemberType]
          body.stats.foreach:
            case td: TermDefinition if !generated(td) =>
              local.get(td.sym).foreach: binding =>
                val ty = memberValue(binding)
                Collect.visitType(ty)
                members(td.tsym) = MemberType(ty, binding.isInstanceOf[Getter], Nil)
            case _ => ()
          val parameters = captures.result()
          local.prim.anonymous(symbol) = new Receiver(parameters, Nil, Nil, Nil, members, Set.empty, N, N, bodyContext = N)
          // Only the anonymous tag has these extra slots. They let an
          // escaping method recover the captures of the selected instance,
          // even across separate instantiations of the enclosing function.
          val tag = local.prim.classTag(symbol)
          require(tag.parentArity === base.args.length)
          val slots = base.args ::: parameters
          // Like a named class, this already has its inherited fields.
          // Requiring its own initializers to have returned here would
          // make any field defined by reading this depend on itself.
          val initial = ClassLikeType(tag, slots, base.refinement, slots.map(_ => false), N)
          local.constrain(allocated.guard(SubOr(initial, self, N)))
          initial.copy(refinement = instanceFields(base.refinement, inferredFields(body)))
      case ty if ty === ctx.prim.recovery || ty === Bot => ty
      // Lowering diagnoses the missing parent argument lists. A partial
      // constructor has no instance on which to evaluate the body.
      case _: (PolyFunType | PolyType) => ctx.prim.recovery
      case _ => die

  /** The final call runs the class body. All earlier calls capture their
    * arguments and return the function for the next list. */
  private def constructorArrows(lists: Ls[(Ls[InfType], FunctionParams)], result: InfType,
      effect: Type, aliases: Map[InfVar, InfVar]): PolyFunType = lists match
    case Nil => PolyFunType(Nil, result, effect, FunctionParams.fixed(0))
    case (types, params) :: rest =>
      val domain = if aliases.isEmpty then types else types.map:
        case v: InfVar => aliases.getOrElse(v, v)
        case other => other
      if rest.isEmpty then PolyFunType(domain, result, effect, params)
      else PolyFunType(domain, constructorArrows(rest, result, effect, aliases), Bot, params)

  /** A constructor and its members share the parameters of the enclosing
    * instance. Each external selection opens a member scheme under the
    * receiver's type arguments and inferred field refinements. */
  private final class PendingClass(cls: ClassDef | ModuleOrObjectDef, group: InfCtx, enclosing: InfCtx,
      shared: InfCtx, links: RecursiveVariables)
      (using scope: Scope):
    private val body = cls.body.blk
    private given cc: CCtx = CCtx.init(body, N)
    private given local: InfCtx = group.nest
    private val explicit = rigidParameters(cls.tparams.map(_.sym))
    private val lists = cls.paramsOpt.toList ::: cls.auxParams
    private val parameterLists = lists.map: ps =>
      // Elaboration rejects spread parameters in constructor headers.
      require(ps.variadic.isEmpty)
      val types = bindParams(ps)
      ps.allParams.lazyZip(types).foreach((p, t) => p.fldSym.foreach(sym => local += sym -> t))
      types -> FunctionParams(ps)

    private def signature(result: InfType, effect: Type, aliases: Map[InfVar, InfVar]): PolyFunType =
      constructorArrows(parameterLists, result, effect, aliases)

    private val symbol = cls.sym.asClsOrMod.get
    private val tag = local.prim.classTag(symbol)
    tag.expansionError.foreach(messages => raise(ErrorReport(messages)))

    // A parameter without an annotation has a different type for each
    // construction. Refinements carry that choice without changing the
    // number or the variance of the written type arguments.
    private val arguments = lists.lazyZip(parameterLists).flatMap: (ps, list) =>
      ps.allParams.lazyZip(list._1).collect:
        case (p, v: InfVar) if p.sign.isEmpty =>
          p.fldSym.flatMap(_.asTrm).fold[FieldLabel](p.sym.id)(FieldLabel.of) -> v
    // An unannotated mutable initializer establishes a lower bound on a
    // per-instance location. All method schemes must share this location,
    // even if it has no corresponding constructor parameter.
    private val mutableFields = body.stats.collect:
      case td: TermDefinition if td.k === MutVal && td.sign.isEmpty && td.body.isDefined => td
    private val inputs = arguments ::: mutableFields.filterNot(generated).map: td =>
      val slot = freshVar(td.sym, "")
      local += td.sym -> slot
      FieldLabel.of(td.tsym) -> slot
    private val recursiveEffect = links.fresh(TempSymbol(S(body), N, "eff"), "")
    private val writable = mutableFields.iterator.map(f => FieldLabel.of(f.tsym)).toSet
    private val sharedInputs = inputs.map: (label, v) =>
      label -> (if writable(label) then links.interval(v.sym) else sharedInput(v, shared))
    // Each recursive use may choose different written type arguments. Keep
    // those choices with the inferred inputs they constrain, separately
    // from both the receiver and other uses of the same constructor.
    private case class Request(args: Ls[InfVar], inputs: Ls[InfVar])
    private val requests = scala.collection.mutable.ListBuffer.empty[Request]
    // The locations captured by a class are only known after checking
    // its body. Earlier views of this and recursive construction results
    // need a place to receive that information once it is available.
    // Only a value that the body computes or inherits can hold storage:
    // a variable, a field, a nested object, or the instance of the parent.
    private val environment = Option.when(cls.ext.isDefined || body.stats.exists:
      case _: (LetDecl | DefineVar | ModuleOrObjectDef) => true
      case td: TermDefinition => !generated(td) && td.k.isInstanceOf[syntax.Val]
      case _ => false
    )(new CapturedLocations(freshVar(symbol, ""), links.fresh(symbol, ""), links.fresh(symbol, "")))
    private val recursiveSlots: Ls[(FieldLabel, InfVar)] =
      environment.fold(inputs)(c => (c.result.sym -> c.result) :: inputs)
    private val receiver = new Receiver(explicit, inputs, sharedInputs,
      cls.tparams.map(p => links.interval(p.sym)), HashMap.empty,
      writable, environment, S(links),
      // Nested objects have their own receivers and nested module functions
      // share this scope. Neither appears in the enclosing lexical environment.
      bodyContext = Option.when(retainSignatures)(local))
    inputs.foreach((label, v) => if receiver.writable(label) then markLocation(v))
    private def storage(slots: Ls[(FieldLabel, InfVar)]): Ls[(FieldLabel, FieldType)] = slots match
      case (_: InfVarSymbol, v) :: rest => environment.get.field(v) :: receiver.storage(rest)
      case _ => receiver.storage(slots)
    private val instance = ClassLikeType(tag, explicit, storage(recursiveSlots), explicit.map(_ => false), N)
    private def provisional(): PolyType =
      def supplied(v: InfVar): InfVar = links.fresh(v.sym, "")
      val request = Request(explicit.map(supplied), recursiveSlots.map(s => supplied(s._2)))
      requests += request
      val slots = recursiveSlots.map: (label, v) =>
        val slot = freshVar(v.sym, "")
        if receiver.writable(label) then markLocation(slot)
        label -> slot
      val aliases = recursiveSlots.lazyZip(slots).map((input, slot) => input._2 -> slot._2).toMap
      // These obligations are opened along with the arrow, after any
      // explicit specialization and under the guard at the use site.
      val written = explicit.lazyZip(request.args).flatMap: (v, arg) =>
        SubOr(v, arg, N) :: SubOr(arg, v, N) :: Nil
      // A writable slot is also an output. Propagate the initializer
      // and writes made by the constructor back to the returned location.
      val bounds = written ::: slots.lazyZip(request.inputs).flatMap: (slot, param) =>
        val forward = SubOr(slot._2, param, N)
        if slot._1.isInstanceOf[InfVarSymbol] then SubOr(param, slot._2, N) :: Nil
        else if receiver.writable(slot._1) then forward :: SubOr(param, slot._2, N) :: Nil
        else forward :: Nil
      val fn = signature(instance.copy(refinement = storage(slots)), recursiveEffect, aliases)
      PolyType(explicit ::: slots.map(_._2), N, bounds, fn)
    enclosing.receivers(symbol) = receiver
    enclosing.constructors(symbol) = if recursiveSlots.isEmpty then
      val scheme = PolyType(explicit, N, Nil, signature(instance, recursiveEffect, Map.empty))
      () => scheme
    else provisional
    local += symbol -> instance
    cls match
      case obj: ModuleOrObjectDef => enclosing += obj.bsym -> instance
      case _ => ()

    // A selection from another owner in this component cannot capture a
    // method-local variable. Give it a placeholder in the component's common
    // scope. Lexical calls use the method group directly, without extrusion.
    body.stats.foreach:
      case td: TermDefinition if td.body.isDefined && !generated(td) =>
        receiver.pending(td.tsym) = new RecursiveBinding({
          val value = links.fresh(td.sym, "")
          if td.k === Fun && td.params.isEmpty && !td.body.exists(_.isInstanceOf[Term.Lam]) then
            new Getter(PolyFunType(Nil, value, links.fresh(td.sym, "eff"), FunctionParams.fixed(0)))
          else WhenInhabited.always(value)
        })
      case _ => ()

    /** Check recursive constructions against a fresh copy of the domain
      * inferred from the body. All constructors in this component share
      * the recursive call sites, including links to a constructor whose
      * input requirements have yet to be installed. */
    def linkInputs(): Unit =
      if requests.nonEmpty then
        val variables = quantify(Top, Nil, recursiveSlots.map(_._2), v => links.contains(v) || receiver.explicit(v))
        val domain = PolyType(variables, N, Nil, Top)
        requests.foreach: request =>
          val (_, names) = openScheme(domain, receiver.bindings(request.args))
          recursiveSlots.lazyZip(request.inputs).foreach: (input, supplied) =>
            val slot = names(input._2.sym)
            val captured = input._1.isInstanceOf[InfVarSymbol]
            if !captured then constrain(supplied, slot)
            if captured || receiver.writable(input._1) then constrain(slot, supplied)

    /** Relate every selected member to the type used by its cousins.
      * Open the nested method in a fresh scope and transfer its bounds
      * to the shared ancestor before any enclosing signature freezes. */
    def linkMembers(): Unit =
      lazy val slots =
        val direct = inputs.lazyZip(sharedInputs).collect:
          case ((label, v), (_, arg)) if writable(label) => v.sym -> arg
        environment match
          case N => direct.toMap
          case S(c) =>
            // The recursive call is monomorphic. All its receivers must
            // supply the same projected inputs and outputs. Equating the
            // locations themselves would preclude a nominal receiver.
            val projected = c.slots.iterator.map(v => v.sym -> links.interval(v.sym)).toMap
            c.row(v => projected.get(v.sym)).foreach(row => local.unguarded.constrain(SubOr(c.pending, row, N)))
            // Returning this returns the row of the selected receiver.
            direct.toMap ++ projected + (c.result.sym -> c.pending)
      body.stats.foreach:
        case td: TermDefinition if receiver.pending.get(td.tsym).exists(_.wasRead) =>
          val target = receiver.pending(td.tsym).read()
          val nested = local.nextLevel
          nested.givenIn:
            // The callee's written class parameters denote the bounds of
            // the selected receiver, even when the caller has its own
            // unrelated rigid parameters at the same numeric level.
            val args = receiver.bindings(receiver.recursiveArgs)
            // A class-level alias can mention the receiver only in a
            // bound (for example, the result of identity(this)). Reopen
            // those bounds with the same projections as the arrow. Leave
            // the recursive links and constructor inputs monomorphic.
            def project(value: InfType): InfType =
              val projected = if slots.isEmpty then value else
                val variables = quantify(value, Nil, Nil, v =>
                  links.contains(v) || receiver.explicit(v) || receiver.inputSet(v) || slots.contains(v.sym)
                )(using local)
                openScheme(PolyType(variables, N, Nil, value), slots)._1
              // Check the method's own obligations for an arbitrary receiver
              // before specializing its public arrow to a particular call.
              @tailrec def specialize(ty: InfType): InfType = ty match
                case p: PolyType => specialize(instantiate(p))
                case _ if args.isEmpty => ty
                case _ => SchemeRenaming(args, nested.lvl + 1, true).body(ty, true)
              specialize(projected)
            (local.get(td.sym), target) match
              case (S(WhenInhabited(_, value)), WhenInhabited(_, v: InfVar)) =>
                constrain(recursiveResult(project(value), body), v)
              case (S(g: Getter), t: Getter) => subsume(project(g.arrow), t.arrow, CallDomain.always)
              case _ => die
          ConstraintSolver.extrudeChecked(nested, local)
        case _ => ()
      receiver.pending.clear()

    /** Tells the variables of this class body that the members of one instance share, and gives the
      * field that holds them in the type of each instance. `parent` is the instance of the parent
      * class that the body extends. Three kinds of variables of the member types are shared:
      *  - a writable location;
      *  - a variable that types storage which the body allocates once for the instance. The body
      *    runs once, so each value that it computes is one value of the instance. A use of that
      *    value which supplies a value of the type `v` writes storage that other uses read: `A` in
      *    the type `Slot[A]` of `val slot = new Slot(1)`, where `Slot` has a mutable field of type
      *    `A`. A function literal allocates nothing until a call, and is no such value;
      *  - a variable whose bounds change with those of a shared variable, such as the result type
      *    of a function that reads a location.
      * Variables allocated when opening a method or linking a recursive call are fresh at each
      * use and do not become part of the enclosing instance. */
    private def captureLocations(c: CapturedLocations, parent: Opt[ClassLikeType], fields: Ls[(FieldLabel, FieldType)]): Ls[(FieldLabel, FieldType)] =
      val state = HashSet.empty[InfVar]
      val stored = new BoundChanges(local.lvl):
        override protected def reached(v: InfVar): Unit = state += v
      def value(sym: Symbol, writable: Bool): Unit = local.get(sym).foreach: binding =>
        stored.visit(memberValue(binding), true)
        // An assignment supplies a value of the type of the binding.
        if writable then stored.visit(memberValue(binding), false)
      parent.foreach(stored(true))
      body.stats.foreach:
        // A deferred binding allocates a location even when all its
        // definitions occur inside methods rather than the class body.
        case LetDecl(sym, _) if local.evaluation.reassigned(sym) => value(sym, true)
        case DefineVar(sym, rhs) =>
          val assigned = local.evaluation.reassigned(sym)
          if assigned || !DefinitionGroups.closure(rhs) then value(sym, assigned)
          else local.get(sym).foreach: binding =>
            // A literal closure defers its body until application. Any
            // storage it closes over takes precedence in bindCalls.
            local.constraintScope.callRoots ++= MemberVariables(memberValue(binding))
        case td: TermDefinition if !generated(td) && td.k.isInstanceOf[syntax.Val] && !DefinitionGroups.delayed(td) =>
          value(td.sym, td.k === MutVal)
        case obj: ModuleOrObjectDef => value(obj.bsym, false)
        case _ => ()
      val candidates = HashSet.empty[InfVar]
      object Collect extends FreeVariables:
        protected def follow(v: InfVar): Bool =
          if v.lvl =/= local.lvl || receiver.inputSet(v) || receiver.explicit(v) then false
          else
            candidates += v
            receiver.capture(v, stored.receives(v))
            true
      body.stats.foreach:
        case td: TermDefinition if !generated(td) =>
          local.get(td.sym).foreach(binding => Collect.visitType(memberValue(binding)))
        case _ => ()
      // A selection that gives a shared variable a bound changes the bounds that this traversal
      // reaches. The members that mention those variables must see the change on the same instance.
      val changed = scala.collection.mutable.Queue.from(c.slots)
      object Changes extends BoundChanges(local.lvl):
        override protected def reached(v: InfVar): Unit =
          if candidates(v) && !c.slots(v) then
            receiver.capture(v, shared = true)
            changed += v
      while changed.nonEmpty do
        val v = changed.dequeue()
        Changes(true)(v)
        Changes(false)(v)
      // A private result can depend on the constructor through an edge
      // stored only on an input. Keep such results with the receiver.
      // A closed expression whose only references are inside a method
      // (for example identity(this)) needs no additional witness.
      val outputs = HashSet.empty[InfVar]
      body.stats.foreach:
        case td: TermDefinition if !generated(td) =>
          local.get(td.sym).foreach: binding =>
            MemberVariables(memberValue(binding)).foreach: v =>
              if state(v) && !receiver.supplies(v) then outputs += v
        case _ => ()
      if outputs.nonEmpty then
        val reachable = quantify(instance.copy(refinement = fields), Nil, c.slots, receiver.explicit)
        reachable.foreach(v => if outputs.remove(v) then c.output(v))
        // The other results are independent of the constructor. A
        // method can reopen their bounds up to the receiver boundary.
        local.constraintScope.callRoots ++= outputs
      val storage = c.instance.toList.map: row =>
        local.unguarded.constrain(SubOr(row, c.result, N))
        c.field(row)
      c.seal()
      storage

    def infer(): PolyFunType =
      val live = CallDomain.of(parameterLists.iterator.flatMap((types, params) => params.arity.requiredInputs(types).flatMap(mono)))
      val flow = local.evaluation
      val (result, effects) = flow.isolated(live):
        val parent = cls.ext match
          case N => S(InfCtx.mkTag(local.prim.objSym))
          case S(site) => evaluate(site).value match
            case row: ClassLikeType if row != local.prim.recovery => S(row)
            case _ => N
        val inherited = parent.fold(Nil)(_.refinement)
        // The parent's construction has established its field refinements
        // before methods in this body can select inherited members on this.
        val initial = instanceFields(inherited, instance.refinement)
        if inherited.nonEmpty then local += symbol -> instance.copy(refinement = initial)
        evaluate(body)
        parent.foreach(checkOverrides(body, _))
        parent.foreach(checkThen(cls.body, _, root = cls.ext.isEmpty))
        val fields = instanceFields(instanceFields(inherited, receiver.storage(inputs)), inferredFields(body))
        receiver.register(fields)
        val storage = environment.toList.flatMap(captureLocations(_, parent, fields))
        WhenInhabited.result(flow.reach, instance.copy(refinement = storage ::: fields))
      val effect = observeEffects(effects, live, body)
      constrain(effect, recursiveEffect)
      signature(result, effect, Map.empty)

    def recordGuarantees(): Unit = receiver.recordGuarantees()

    /** Freeze the variables introduced by calls to a provisional binding.
      * Two different methods can mention the same provisional variable
      * during inference. Bind it at each call's scope without copying
      * any variables or obligations supplied by the receiver. */
    private def closeMethod(ty: InfType): InfType =
      MemberVariables.bindCalls(ty, receiver) match
        case p: PolyType if p ne ty => copyScheme(p, Map.empty, local.lvl + 1, positive = true)._1
        case t => t

    def publish(fn: PolyFunType): Unit =
      val declarations = body.stats.iterator.collect:
        case td: TermDefinition if !generated(td) => td
      val members = declarations.flatMap: td =>
        local.get(td.sym).map(binding => (td, binding, closeMethod(memberValue(binding))))
      .toList
      // Constructor and members form a single scope. The traversal sees
      // occurrences in method bounds, but never quantifies a method binder.
      val inferred = generalize(fn, N, explicit, members.iterator.map(_._3))
      val staged = if lists.sizeIs <= 1 then inferred.scheme else inferred.scheme.stageConstructor(explicit.length)
      val scheme = if retainSignatures then new ConstructorScheme(inferred.raw, staged) else staged
      enclosing.constructors(symbol) = () => scheme
      val methods = members.iterator.collect:
        case (td, _, t) if !td.k.isInstanceOf[syntax.Val] || DefinitionGroups.delayed(td) => t
      val solutions = TypeSimplifier.fieldSolutions(inferred.raw, receiver.derived, methods)
      // Returning this (also through an initializer) must refer to
      // the selected instance's row. Resolve the provisional row
      // inside a substitution before applying it to any member.
      val row = environment.map(c => c.result.sym -> c.instance.getOrElse(Top)).toMap
      val resolve = SchemeRenaming(row, local.lvl + 1, positive = true)
      val aliases = solutions.iterator.collect:
        case (v, t) if MemberVariables(t).forall(receiver.supplies) =>
          v.sym -> (if row.isEmpty then t else resolve(true)(t))
      val names = row ++ aliases
      members.foreach: (td, binding, ty) =>
        val deps = MemberVariables(ty)
        val substitutions = deps.iterator.flatMap(v => names.get(v.sym).map(v.sym -> _)).toMap
        val value = if substitutions.isEmpty then ty else
          SchemeRenaming(substitutions, local.lvl + 1, positive = true).body(ty, true)
        val free = if value eq ty then deps else MemberVariables(value)
        require(free.forall(v => receiver.supplies(v) && !environment.exists(_.result === v)))
        receiver.members(td.tsym) = MemberType(value, binding.isInstanceOf[Getter], free)

    def initializeObject(): Unit = cls match
      case obj: ModuleOrObjectDef =>
        instantiate(enclosing.constructors(obj.sym)())(using enclosing) match
          case fn: PolyFunType =>
            enclosing.evaluation.emit(WhenInhabited.always(fn.eff))
            val value = flatten(WhenInhabited.always(fn.ret))
            enclosing.env.update(obj.bsym, value)
            enclosing.evaluation.returned(value, body)(using enclosing)
          case _ => die
      case _ => ()
  end PendingClass

  private def bindParams(ps: ParamList)(using ctx: InfCtx, cc: CCtx): Ls[InfType] =
    ps.allParams.map: param =>
      if ps.variadic.exists(_.param is param) then
        val array = param.sign.fold[InfType](arrayOf(freshVar(param.sym, "")))(typeType)
        ctx += param.sym -> array
        restElement(array, param)
      else
        val ty = param.sign.map(typeType).getOrElse:
          val inferred = freshVar(param.sym, "")
          // Unannotated optional parameters receive null even without a caller.
          if param.flags.opt then constrain(InfCtx.litTy(UnitLit(true)), inferred)
          inferred
        ctx += param.sym -> ty
        ty

  private def inferLambda(lam: Term.Lam, tvs: Ls[InfType], params: FunctionParams)
      (using InfCtx, CCtx, Scope): PolyFunType =
    // Only the returned value and latent effects can assume that a call
    // witnesses the required inputs. An empty rest needs no element.
    val live = CallDomain.of(params.arity.requiredInputs(tvs).flatMap(mono))
    val (bodyTy, eff) = inferFunction(annotatedBody(lam), live, lam.declaredResult)
    val inferred = lam.params.allParams.lazyZip(tvs).collect:
      case (p, v: InfVar) if p.sign.isEmpty && !lam.params.variadic.exists(_.param is p) => p -> v
    .toList
    val empty = TypeSimplifier.emptyParameters(inferred.map(_._2))
    inferred.foreach: (param, v) =>
      if empty(v) then raise(WarningReport(
        msg"No value can satisfy the inferred type of parameter ${param.sym.nme}." -> param.toLoc ::
        msg"This function body is unreachable." -> lam.body.toLoc :: Nil))
    PolyFunType(tvs, bodyTy, eff, params)

  /** A handler introduces a fresh rigid effect. Operation calls perform it
    * and return the declared response. The continuation accepts that response
    * and returns the result of the entire handled computation. */
  private def handle(h: Term.Handle)(using ctx: InfCtx, cc: CCtx, scope: Scope): InfType =
    val parent = if h.isAbortive then N else
      newobj(h, h.rhs, h.args) match
        case c: ClassLikeType => S(c)
        case _ => N
    val token = InfVar(ctx.lvl + 1, new ScopedEffect(h.lhs), true)
    val local = ctx.nestWithOuter(token)
    val answer = freshVar(h, "answer")
    val residual = freshVar(h, "eff")
    local.givenIn:
      val operations = h.defs.map: handler =>
        val td = handler.td
        val clause = local.nest
        val signature = for
          instance <- parent
          member <- instance.member(td.tsym.id)
          owner <- member.owner.collect { case cls: BaseTypeSymbol => cls }
          view <- instance.atAncestor(ctx.prim.classTag(owner), checkingHeader = false)
          method <- member.defn
          header <- memberSignature(method)
        yield header.projected(classBindings(owner, view.args))
        val (operation, response) = td.params match
          // Elaboration reports a clause that has only the parameter list of its continuation,
          // and keeps the clause without any parameter list.
          case Nil => (local.prim.recovery, local.prim.recovery)
          case ps :: rest =>
            val params = FunctionParams(ps)
            val (args, response) = signature match
              case S(fn: PolyFunType) if rest.isEmpty && params.arity == fn.arity =>
                ps.allParams.lazyZip(fn.args).foreach: (param, ty) =>
                  param.sign.foreach(t => subsume(ty, typeType(t), CallDomain.always))
                  clause += param.sym -> ty
                fn.args -> fn.ret
              case _ if h.isAbortive =>
                bindParams(ps)(using clause) -> Bot
              case _ =>
                error(msg"Handler operation '${td.tsym.nme}' needs a matching method signature." -> td.headerLoc :: Nil, N)
                bindParams(ps)(using clause) -> local.prim.recovery
            (PolyFunType(args, response, token, params), response)
        // Resuming runs the suspended body under this handler. The
        // continuation itself is scoped, even if its body is pure.
        clause += handler.resumeSym -> PolyFunType(response :: Nil, answer, token | residual, FunctionParams.fixed(1))
        (td, clause, operation)
      val fields = operations.map: (td, _, operation) =>
        td.tsym.id -> monoOrErr(operation, td)
      val capability = InfCtx.refinedObj(fields)
      local += h.lhs -> capability
      local += h.derivedClsSym -> capability
      val allowed = token | residual
      def computation(term: Term)(using inner: InfCtx): Unit =
        val (_, effects) = inner.evaluation.capture(checked(term, answer))
        effects.foreach: e =>
          if !cc.cache.facts.below(e.value, allowed) then
            inner.demand(e.assuming(inner.evaluation.inputs).domain.guard(SubOr(e.value, allowed, N)))
      computation(h.body)
      operations.foreach: (td, clause, _) =>
        // A `return` in a clause ends the handled computation with the value that it gives.
        td.body.foreach(body => withReturns(new ReturnTarget(answer))(computation(body)(using clause)))

    var escaped = false
    ConstraintSolver.extrudeScoped(local, ctx, _ => ()): v =>
      if v === token && !escaped then
        escaped = true
        val reason = if h.isAbortive then msg"A nonlocal control transfer escapes its enclosing scope."
          else msg"The effect of '${h.lhs.nme}' escapes its handler."
        error(reason -> h.toLoc :: Nil, N)
    ctx.evaluation.emit(WhenInhabited.always(residual))
    if escaped then ctx.prim.recovery else answer

  /** Writes constrain the location shared by all readers, including earlier
    * closures. No assignment may replace the binding's inferred scheme. */
  private def assign(sym: Symbol, rhs: Term)(using ctx: InfCtx, cc: CCtx, scope: Scope): Type =
    ctx.get(sym) match
      case S(WhenInhabited(_, slot)) => evaluateChecked(rhs, slot)
      case _ =>
        evaluate(rhs)
        error(msg"Cannot assign to '${sym.nme}'." -> rhs.toLoc :: Nil, N)
    ctx.prim.unitTy

  /** Both selection and record pattern extraction evaluate the property.
    * Keep the read effect in the same guarded obligation as its result.
    * The requirement is a `method`, which a method can supply, when the program
    * only calls the property (see `Readable`). */
  private def readRequirement(site: Term, result: Type, method: Bool)(using ctx: InfCtx): Readable =
    val effect = freshVar(TempSymbol(S(site), N, "eff"), "")
    ctx.evaluation.emit(WhenInhabited.always(effect))
    Readable(result, effect, method)

  /** Type `t`, whose value the program applies to arguments at once if `applied` (see `synthesizeUse`). */
  private def typeTerm(t: Term, applied: Bool)(using ctx: InfCtx, scope: Scope): InfType =
  trace[InfType](s"${ctx.lvl}. Typing ${t.showDbg}", _.showDbg):
    given CCtx = CCtx.init(t, N)
    def unsupported() = error(msg"The logic-subtyping checker does not support this ${t.describe}." -> t.toLoc :: Nil, N)
    // A selection needs a receiver before it can check a field. Carry a
    // failed receiver through the selection without inventing a field type.
    def withReceiver(prefix: Term)(select: Value => InfType): InfType =
      val receiver = evaluate(prefix)
      if ctx.evaluation.dead then Bot
      else if receiver.value === ctx.prim.recovery then ctx.prim.recovery
      else select(receiver)
    def structural(prefix: Term, label: FieldLabel, receiver: Value): InfType =
      val result = freshVar(t, "")
      val instance = tryMkMono(receiver.value, prefix, Top)
      val required = AliasName.head(instance).toBasic match
        case row: ClassLikeType if row.fieldsByLabel.get(label).exists(_.strict) => result
        case _ => readRequirement(t, result, method = applied)
      constrain(instance, InfCtx.refinedObj((label -> required) :: Nil))
      result
    t match
      case Term.Error() => ctx.prim.recovery
      case UnitVal() | OmittedResult() => ctx.prim.unitTy
      case Lit(lit) => InfCtx.litTy(lit)
      case h: Term.Handle => handle(h)
      case Term.Ret(value) => currentReturn match
        case S(target) =>
          target.used = true
          evaluateChecked(value, target.expected)
          Bot
        case N => unsupported()
      case Term.Label(_, result, body, _) =>
        val local = ctx.nest
        val join = freshVar(result, "")
        local += result -> join
        checked(body, join)(using local)
        join
      case Term.Break(_, result, value) =>
        ctx.get(result) match
          case S(WhenInhabited(_, join: Type)) =>
            value match
              case S(v) => evaluateChecked(v, join)
              case N => constrain(ctx.prim.unitTy, join)
            Bot
          case _ => unsupported()
      case _: Term.Continue => Bot
      case Term.Throw(value) =>
        evaluate(value)
        Bot
      case Term.Try(body, cleanup) =>
        // A throw or a control transfer also runs the cleanup. Only the
        // normal continuation needs both expressions to have returned.
        val result = synthesize(body)
        evaluate(cleanup)
        result
      case Drop(value) =>
        evaluate(value)
        ctx.prim.unitTy
      // A mutable array can change its length and each of its elements. Its type relates every value
      // that it holds to one element type. The tuple type of the literal gives the initial length and
      // positions, which `pop` and `reverse` change.
      case Term.Mut(Term.Tup(fields)) =>
        val slot = freshVar(TempSymbol(S(t), N, "element"), "")
        markLocation(slot)
        tupleElements(fields).foreach:
          // The literal reads the elements of the array that it spreads.
          case spread: Spd => tryMkMono(evaluate(spread.term).value, spread.term, Top).toBasic match
            // A tuple type has no element type argument, and comparing it with an array type leaves
            // a missing argument unrestricted. Its positions give the types of its elements.
            case TupleType(positions) => positions.foreach((_, element) => constrain(element, slot))
            case elements => constrain(elements, arrayOf(Wildcard.out(slot)))
          case field => constrain(tryMkMono(evaluate(field.term).value, field.term, Top), slot)
        arrayOf(Wildcard(slot, slot))
      case Term.Mut(underlying) => typeTerm(underlying, applied)
      case Assgn(lhs, rhs) => lhs.withoutCaptures match
        case r: (SimpleRef | MemberRef) => assign(r.sym, rhs)
        case DynSel(prefix, key, _, checked) =>
          evaluate(prefix)
          evaluate(key)
          evaluate(rhs)
          if checked then unsupported() else ctx.prim.unitTy
        case sel: NewSel if !sel.hasDynamicTarget && sel.keyAccess.isEmpty && sel.tupleIndex.isEmpty =>
          val receiver = evaluate(sel.prefix)
          val value = evaluate(rhs)
          if !sel.isErroneous && !ctx.evaluation.dead then
            val input = tryMkMono(value.value, rhs, Top)
            // An instance stores a private field under the label of its declaration,
            // which the name of the selection does not reach.
            val label = sel.resolvedTargets match
              case (member: TermSymbol) :: Nil => FieldLabel.of(member)
              case _ => sel.id
            val row = InfCtx.refinedObj((label -> Writable(input, Top)) :: Nil)
            constrain(tryMkMono(receiver.value, sel.prefix, Top), row)
          ctx.prim.unitTy
        case _ => unsupported()
      // A quoted field uses a runtime lookup, but its literal key fixes
      // the label required of the receiver.
      case DynSel(prefix = prefix, fld = key @ Lit(StrLit(name)), arrayIdx = false, checked = true) =>
        withReceiver(prefix)(structural(prefix, new Tree.Ident(name).withLocOf(key), _))
      case DynSel(prefix, key, _, checked) =>
        evaluate(prefix)
        evaluate(key)
        if checked then Top else ctx.prim.dynamic
      case DynNew(cls, args) =>
        evaluate(cls)
        args.foreach:
          case Term.Tup(fields) => fields.foreach(field => evaluate(field.term))
          case arg => evaluate(arg)
        ctx.prim.dynamic
      // The diagnostic names the member, since the checker types other members
      // of the same module. An implicit Predef receiver also has no source
      // location at which to report the module as untyped.
      case sel @ ModuleMember(module) =>
        error(msg"The logic-subtyping checker has no type for member '${sel.id.name}' of module '${module.nme}'." ->
          sel.toLoc :: Nil, N)
      case sup: Term.Super => withReceiver(sup.receiver): receiver =>
        // Resolution fixes the implementation, but its type parameters
        // and inferred fields still come from the current instance.
        sup.resolvedTargets.distinct match
          case target :: Nil if sup.keyAccess.isEmpty =>
            projectableField(target) match
              case S(field) => projectFields(sup, receiver, field :: Nil)
              case N => unsupported()
          case _ => unsupported()
      case sel: NewSel => withReceiver(sel.prefix): receiver =>
        def unsupportedSelection() = receiver.value match
          // A call may hide the failed receiver behind its result variable.
          // Only use current bounds to suppress a redundant diagnostic.
          // Further inference can add bounds to the variable.
          case v: InfVar if ctx.varSt.get(v.sym).exists(st =>
              st.lowerBounds.nonEmpty && st.lowerBounds.forall(_.toBasic === ctx.prim.recovery)) =>
            ctx.prim.recovery
          case _ => error(selectionLimitation(sel), N)
        def read(): InfType =
          val previous = receiver.value match
            case row: ClassLikeType if row.sym === ctx.prim.objSym && sel.keyAccess.isEmpty && sel.cls.isEmpty &&
                sel.resolvedTargets.exists(t => !t.isInstanceOf[RecordFieldSymbol]) =>
              // A handler's lexical receiver has method fields carrying the
              // scoped effect. Its parent only declares the response type.
              row.fieldsByLabel.get(sel.id).map: field =>
                ctx.evaluation.emit(WhenInhabited.always(field.readEffect))
                field.read
            case _ => N
          if previous.isDefined then previous.get
          else if receiver.value === ctx.prim.dynamic then ctx.prim.dynamic
          else if sel.keyAccess.nonEmpty then unsupportedSelection()
          else if sel.hasDynamicTarget then structural(sel.prefix, sel.id, receiver)
          else if sel.resolvedTargets.exists(_.isInstanceOf[RecordFieldSymbol]) then
            // A projection can also select a refined public property.
            // Its receiver must satisfy the qualifier as well as the row.
            sel.cls.flatMap(_.resolvedSym).flatMap(_.asClsOrMod).foreach: cls =>
              constrain(tryMkMono(receiver.value, sel.prefix, Top), ctx.prim.classPattern(cls))
            structural(sel.prefix, sel.id, receiver)
          else if sel.cls.isEmpty && sel.resolvedTargets.isEmpty then
            // Tuple indices and structural selections have no nominal owner.
            // An uncalled function may have no receiver candidates at all.
            structural(sel.prefix, sel.id, receiver)
          else projectedFields(sel) match
            case Nil => unsupportedSelection()
            case fields => projectFields(sel, receiver, fields)
        ctx.arm.fold(read())(arm => arm.split.select(sel, arm)(read()))
      case r @ Term.Rcd(_, stats) =>
        given InfCtx = ctx.nest
        val record = new RecordBuilder(r)
        checkBlock(stats, S(record))
        record.result
      case Term.Tup(fields) =>
        val elems = tupleElements(fields)
        if unknownSpread(elems).isDefined then
          elems.foreach(f => evaluate(f.term))
          ctx.prim.recovery
        else
          val values = evaluateTuple(elems, N)
          InfCtx.tupTy(values.map(_.value))
      case lam @ Lam(ps, _) if !ps.flags.ctx =>
        given InfCtx = ctx.nest
        inferLambda(lam, bindParams(ps), FunctionParams(ps))
      case Term.New(cls, args, N) => newobj(t, cls, args)
      case Term.New(cls, args, S((symbol, body))) =>
        refine(t, newobj(t, cls, args), symbol, body)
      case Term.Asc(term, ty) =>
        val res = typeType(ty)(using ctx)
        checked(term, res).ascribed
      case Term.Annotated(Annot.Untyped, _) => Bot
      case _ => unsupported()
