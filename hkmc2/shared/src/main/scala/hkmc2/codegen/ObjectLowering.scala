package hkmc2
package codegen

import hkmc2.utils.*, shorthands.*
import utils.*
import semantics.*
import semantics.Elaborator.State
import syntax.Tree

/** Lower an object to a class and one allocation at the declaration site.
  * The constructor publishes the instance after its parent returns, so even the
  * first field initializer can call a reader saved before the declaration.
  */
object ObjectLowering:
  def apply(obj: ModuleOrObjectDef, cls: ClsLikeDefn, rest: Block)
      (using state: State, config: Config, ctx: LoweringCtx, erasure: Erasure): Block =
    val local = ctx.localVals.get(obj.sym)
    val instance = obj.sym.asThis
    val className = ctx.objectClasses.get(obj.sym) match
      case S(name) => name
      case N =>
        val binding = BlockMemberSymbol(obj.sym.nme, Nil)
        ctx.collectScopedSym(binding)
        binding
    val classRef = className.asMemberRef(obj.sym)
    val reusable = erasure.isExtended(obj.sym) || Inheritance.isExtensible(obj)
    val previous = local match
      case S(slot) => slot.asSimpleRef
      case N => obj.owner match
        case S(owner) => owner.asThis.sel(obj.sym)
        case N => obj.bsym.asMemberRef(obj.sym)
    val checked = !reusable && config.sanityChecks.isDefined
    val args = instance.asArg :: (if checked then previous.asArg :: Nil else Nil)
    val bind = Call.raw(state.bindClassSymbol.asSimpleRef, args ne_:: Nil)(CallMetadata.defaultMlsFun, obj.toLoc)
    val store = local match
      case S(slot) => Assign(slot, instance, End())
      case N => obj.owner match
        case S(owner) => AssignField(owner.asThis, obj.sym.id, instance, End())(S(MemberStorage.symbol(obj.sym)))
        case N => Define(ValDefn.mk(N, syntax.ImmutVal, obj.bsym, instance, N, obj.annotations), End())
    val publish = Assign(NoSymbol, bind, store)
    val allocate = Instantiate(false, classRef, Nil :: Nil)(InstantiateMetadata.empty, obj.toLoc)
    def define(pre: Block, fields: Block): Block =
      val lowered = cls.copy(owner = N, sym = className, k = syntax.Cls, preCtor = pre, ctor = fields,
        bufferable = N, termCompanion = N)(
        cls.configOverride, cls.annotations)
      Define(lowered, Assign(NoSymbol, allocate, rest))
    if !reusable then define(cls.preCtor, Begin(publish, cls.ctor))
    else
      // A parent can re-enter this constructor, so reserve the first allocation
      // before calling super. Each invocation retains its own decision across the call.
      val pending = ctx.registerTempSymbol(N, S(ErasedType.Bool), "pending")
      val first = TempSymbol(N, S(ErasedType.Bool), "singleton")
      val yes = Tree.BoolLit(true)
      def whenFirst(body: Block, next: Block): Block =
        Match(first.asSimpleRef, (Case.Lit(yes), body) :: Nil, N, next)
      val claim = Assign(pending, Value.Lit(Tree.BoolLit(false))(N), End())
      val init = Scoped(Set.single(first), Assign(first, pending.asSimpleRef,
        whenFirst(claim, Begin(cls.preCtor, whenFirst(publish, End())))))
      val body = if cls.parentPath.isDefined then define(init, cls.ctor)
        else define(End(), Begin(init, cls.ctor))
      Assign(pending, Value.Lit(yes)(N), body)

  /** Whether the entire constructor simply publishes into an unobserved local slot. */
  def unusedPublication(body: Block, used: collection.Set[ScopedSymbol], reused: collection.Set[ScopedSymbol],
      preserved: Set[ScopedSymbol])(using State): Bool = body match
    case Assign(NoSymbol, Call(Value.SimpleRef(State.bindClassSymbol), (_ :: previous) :: Nil),
        Assign(slot: LocalVarSymbol, _: Value.This, _: End)) if !preserved(slot) =>
      previous match
        case Nil => !used(slot)
        case Arg(_, Value.SimpleRef(`slot`)) :: Nil => !reused(slot)
        case _ => false
    case _ => false
end ObjectLowering
