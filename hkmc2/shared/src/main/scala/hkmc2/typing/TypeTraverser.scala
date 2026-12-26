package hkmc2
package typing
package logicsub

import hkmc2.utils.*, shorthands.*
import semantics.InfVarSymbol

class TypeTraverser:
  /** Visits the operands of a bound and its fallbacks. A fallback belongs
    * to the enclosing disjunction and carries no independent obligation. */
  def apply(c: SubOr): Unit =
    apply(true)(c.x)
    apply(false)(c.y)
    c.cs.foreach(_.foreach(apply))

  protected def invariant(pol: Bool, ty: Type): Unit =
    apply(pol)(ty)
    apply(!pol)(ty)

  protected def visitField(pol: Bool, label: FieldLabel, field: FieldType): Unit =
    field.write.foreach(apply(!pol))
    apply(pol)(field.read)
    if !field.strict then apply(pol)(field.readEffect)

  protected def visitInstance(pol: Bool, instance: ClassLikeType): Unit =
    instance.args.foreach:
      case Wildcard(in, out) if in eq out => invariant(!pol, in)
      case Wildcard(in, out) =>
        apply(!pol)(in)
        apply(pol)(out)
      case ty: Type => invariant(pol, ty)
    instance.refinement.foreach((label, field) => visitField(pol, label, field))

  def apply(pol: Bool)(ty: Type): Unit = ty.toBasic match
    case AliasName(name) =>
      name.bindings.foreach: (_, arg) =>
        if arg.negPart eq arg.posPart then invariant(pol, arg.posPart)
        else
          apply(!pol)(arg.negPart)
          apply(pol)(arg.posPart)
    case Union(x, y) => 
      apply(pol)(x)
      apply(pol)(y)
    case Inter(x, y) =>
      apply(pol)(x)
      apply(pol)(y)
    case Neg(ty) => apply(!pol)(ty)
    case instance: ClassLikeType => visitInstance(pol, instance)
    case _ =>

/** Visits the inference variables reachable from a type, including variables
  * mentioned only by an effect, a bound, or a guarded alternative. Each
  * variable's state is visited once, including in recursive types. */
class BoundTraverser(using ctx: InfCtx) extends TypeTraverser:
  private val visited = scala.collection.mutable.HashSet.empty[InfVarSymbol]

  // Reachability does not depend on variance. Walk nested invariant arguments once.
  override protected def invariant(pol: Bool, ty: Type): Unit = apply(pol)(ty)

  def visitType(ty: InfType): Unit = ty match
    case w: WhenInhabited[InfType] =>
      w.domain.types.foreach(visitType)
      visitType(w.value)
    case t: Type => apply(true)(t)
    case PolyFunType(args, ret, eff, _) =>
      args.foreach(visitType)
      visitType(ret)
      visitType(eff)
    case PolyType(vars, outer, bounds, body) =>
      outer.foreach(visitType)
      vars.foreach(visitType)
      visitType(body)
      bounds.foreach(visitBound)

  def visitBound(bound: SubOr): Unit = apply(bound)

  protected def visitVariable(v: InfVar): Unit =
    ctx.varSt.get(v.sym).foreach: st =>
      st.lowerBounds.foreach(lb => visitBound(SubOr(lb, v, N)))
      st.upperBounds.iterator.foreach(visitBound)

  final override def apply(pol: Bool)(t: Type): Unit = t.toBasic match
    case AliasName(name) =>
      if visited.add(name) then super.apply(pol)(t)
    case v: InfVar =>
      if visited.add(v.sym) then visitVariable(v)
    case _ => super.apply(pol)(t)

class TypeMap:
  def apply(c: SubOr): SubOr =
    SubOr(apply(true)(c.x), apply(false)(c.y), c.cs.map(_.map(apply)))

  def applyArg(pol: Bool)(t: TypeArg): TypeArg =
    Wildcard(apply(!pol)(t.negPart), apply(pol)(t.posPart))
  def apply(pol: Bool)(t: Type): Type = t.toBasic match
    case AliasName(name) => name.mapped(this, pol)
    case Bot | Top | _: InfVar => t
    case Union(x, y) => Union(apply(pol)(x), apply(pol)(y))
    case Inter(x, y) => Inter(apply(pol)(x), apply(pol)(y))
    case Neg(x) => Neg(apply(!pol)(x))
    case ClassLikeType(n, args, refine, i,o) =>
      val fields = refine.mapValues:
        case Writable(in, out) => Writable(apply(!pol)(in), apply(pol)(out))
        case Readable(result, eff, method) => Readable(apply(pol)(result), apply(pol)(eff), method)
        case ty: Type => apply(pol)(ty)
      ClassLikeType(n, args.map(applyArg(pol)), fields, i,o)

/** Rewrites variables while preserving shared type nodes and guard clauses.
  * A polarity-sensitive rewrite needs at most two copies of an invariant
  * argument even when many paths in the type graph lead to it. */
private[logicsub] abstract class VariableMap(polarized: Bool) extends TypeMap:
  private val positive = new java.util.IdentityHashMap[Type, Type]
  private val negative = if polarized then new java.util.IdentityHashMap[Type, Type] else positive
  private val clauses = new java.util.IdentityHashMap[SubOr, SubOr]

  protected def variable(v: InfVar, pol: Bool): Type

  override def apply(pol: Bool)(t: Type): Type =
    val memo = if pol then positive else negative
    val prior = memo.get(t)
    if prior != null then prior else
      val result = t.toBasic match
        case AliasName(name) => name.mapped(this, pol)
        case v: InfVar => variable(v, pol)
        case Top if t.isInstanceOf[MissingType] => t // A missing annotation carries its source on the original node.
        case other => super.apply(pol)(other)
      memo.put(t, result)
      result

  override def apply(c: SubOr): SubOr =
    val prior = clauses.get(c)
    if prior != null then prior else
      val result = super.apply(c)
      clauses.put(c, result)
      result
