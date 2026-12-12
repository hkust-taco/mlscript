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
  def apply(obj: ClassDef.Singleton, cls: ClsLikeDefn, rest: Block)
      (using state: State, config: Config, ctx: LoweringCtx, erasure: Erasure): Block =
    val local = ctx.localVals.get(obj.value)
    val instance = obj.sym.asThis
    // A local value already has separate storage. An exported or member value
    // keeps its source binding, so the class needs a lexical name for allocation.
    val className = if obj.owner.isEmpty then ctx.classBindings.getOrElse(obj.sym, obj.bsym) else
      val binding = BlockMemberSymbol(obj.sym.nme, Nil)
      ctx.collectScopedSym(binding)
      binding
    val classRef = className.asMemberRef(obj.sym)
    val reusable = erasure.isExtended(obj.sym) || Inheritance.isExtensible(obj)
    val publish = local match
      case S(slot) => Assign(slot, instance, End())
      case N => obj.owner match
        case S(owner) => AssignField(owner.asThis, obj.sym.id, instance, End())(S(obj.value))
        case N => Define(ValDefn(obj.value, obj.bsym, instance)(N, obj.annotations), End())
    val allocate = Instantiate(false, classRef, Nil :: Nil)(InstantiateMetadata.empty, obj.toLoc)
    def define(pre: Block, fields: Block): Block =
      val lowered = cls.copy(owner = N, sym = className, k = syntax.Cls, preCtor = pre, ctor = fields,
        bufferable = N)(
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
  def unusedPublication(body: Block, used: collection.Set[ScopedSymbol],
      preserved: Set[ScopedSymbol]): Bool = body match
    case Assign(slot: LocalVarSymbol, Value.This(cls: ClassSymbol), _: End) =>
      cls.asObjectClass.isDefined && !preserved(slot) && !used(slot)
    case _ => false
end ObjectLowering
