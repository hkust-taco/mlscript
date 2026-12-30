package hkmc2
package semantics

import hkmc2.utils.*, shorthands.*
import Elaborator.{Ctx, State}
import Message.MessageContext
import codegen.{CanonicalErasedValueType, PrimitiveType}
import scala.collection.mutable

/** Checks resource modifiers against the completed type interpretations of one compilation unit. */
final class ResourceModifierChecker(using Ctx, State, Raise):
  private enum Target:
    case Reference, Unsupported
    case Primitive(prim: PrimitiveType)

  // ownRsc distinguishes an unmodified member from one explicitly marked rsc?.
  private case class Member(target: Target, ownRsc: Opt[Opt[Bool]])
  private def nominal(sym: TypeSymbol): Target =
    PrimitiveType.of(sym).fold(Target.Reference)(Target.Primitive.apply)
  
  private val resolver = summon[State].newResolverState
  private val cache = mutable.Map.empty[TypeResolution, Ls[Member]]
  private val reference = Member(Target.Reference, N) :: Nil
  private def members(node: TypeResolution): Ls[Member] = cache.getOrElse(node, {
    // A valid recursive alias crosses a record, tuple, function or nominal type, all of
    // which stop this traversal. An unguarded cycle has no valid interpretation to check.
    cache(node) = Nil
    def both(left: TypeResolution, right: TypeResolution): Ls[Member] =
      val l = members(left)
      val r = members(right)
      if l.isEmpty || r.isEmpty then Nil else (l ::: r).distinct
    import TypeShape.*
    val underlying = if node.hasErrors then Nil else node.shapes.toList match
      case Nominal(defn) :: Nil => defn.sym match
        case sym: BaseTypeSymbol => Member(nominal(sym), N) :: Nil
        case _ => reference
      case Alias(_, rhs) :: Nil => rhs.fold(reference)(members)
      case Reference(base, _, _, _) :: Nil => members(base)
      case Applied(base, _) :: Nil => members(base)
      case Polymorphic(_, _, body) :: Nil => members(body)
      case Union(left, right) :: Nil => both(left, right)
      case Intersection(left, right) :: Nil => both(left, right)
      case (_: Function | _: Parameter | _: Record | Dynamic | Top) :: Nil => reference
      case _ :: Nil => Member(Target.Unsupported, N) :: Nil
      case _ => Nil
    // Only the primitive kind and written modifier affect these checks. Collapsing
    // equivalent leaves bounds each cached result independently of the number of alias paths.
    val result = node.source match
      case Term.Annotated(Annot.Resource(own), _) => underlying.map(m =>
        m.copy(ownRsc = S(CanonicalErasedValueType.combineRsc(own, m.ownRsc)))).distinct
      case _ => underlying
    cache(node) = result
    result
  })
  private def membersOf(term: Term): Ls[Member] =
    term.typeInterpretation.orElse(resolver.foreignInterpretations.get(term)(using resolver.context)).fold(Nil)(members)

  private def supported(t: Term): Bool = !membersOf(t).exists(_.target == Target.Unsupported)

  /** The written operands to which a modifier applies, in source order. */
  private def rscReach(t: Term): Ls[Term] =
    val result = List.newBuilder[Term]
    def visit(t: Term): Unit = t match
      case Term.CompType(lhs, rhs, true) => visit(lhs); visit(rhs)
      case Term.Forall(_, _, body) => visit(body)
      case Term.Capture(base, _) => visit(base)
      case _ => result += t
    visit(t)
    result.result()
  
  /**
   * Checks a type that a resource modifier denoting `rsc` applies to is valid: it must not denote a primitive type
   * (directly or through an alias). This is an error under `rsc`, and a warning under `rsc?`, which then has no effect.
   *
   * A member of a union, written or through an alias, combines its own modifier with `rsc`.
   */
  private def checkRscTarget(t: Term, rsc: Opt[Bool]): Unit = t match
    // A union member with a modifier of its own is already checked under that modifier. It is checked again only when
    // this modifier is `rsc` and the member's is not, as this one then overrides it.
    case Term.Annotated(Annot.Resource(own), target) =>
      if rsc === S(true) && own =/= S(true) then
        rscReach(target).iterator.filter(supported).foreach(checkRscTarget(_, rsc))
    case Term.Error() => ()
    case _ if !supported(t) =>
      raise(ErrorReport(msg"Resource modifiers on this type are not supported yet." -> t.toLoc :: Nil))
    case _ =>
      val members = membersOf(t)
      // A member is checked here when this modifier decides its resource-ness: always under `rsc`, which overrides the
      // member's own modifier, unless that is `rsc` too. Otherwise, the member's own modifier decides it, and is
      // checked where its alias is defined.
      val decided = members.iterator.filter(m => m.ownRsc.isEmpty || rsc === S(true) && m.ownRsc =/= S(S(true)))
      val prims = decided.collect { case Member(Target.Primitive(prim), _) => prim }.distinct
      prims.foreach(ResourceModifierChecker.checkPrimitive(_, rsc, t.toLoc))
  
  /**
   * Checks a resource modifier denoting `rsc` on `target`:
   *
   * - a type takes at most one modifier written directly on it (e.g. `rsc rsc? C`), while one on a union's member or
   *   inside an alias combines with it instead;
   * - `rsc?` has no effect on a type whose members are all resources of their own, so it is reported as a warning.
   *
   * Also see `checkRscTarget` for the checks on each type that the modifier applies to.
   */
  private def checkRscModifier(rsc: Opt[Bool], target: Term): Unit =
    def directlyModified(t: Term): Opt[Term] = t match
      case Term.Forall(_, _, body) => directlyModified(body)
      case Term.Capture(base, _) => directlyModified(base)
      case mod @ Term.Annotated(Annot.Resource(_), _) => S(mod)
      case _ => N
    directlyModified(target) match
    // Only the nested modifier is reported here - its target is checked under its own modifier.
    case S(mod) => raise(ErrorReport(msg"A type takes at most one resource modifier." -> mod.toLoc :: Nil))
    case N =>
      val reached = rscReach(target)
      reached.foreach(checkRscTarget(_, rsc))
      def isOwnResource(t: Term): Bool = t match
        case Term.Annotated(Annot.Resource(own), _) => own === S(true)
        case _ => requiresResource(t)
      if rsc.isEmpty && reached.forall(isOwnResource) then
        raise(WarningReport(
          msg"Every member of this type is a resource, so 'rsc?' has no effect." -> target.toLoc :: Nil))
  
  /** Whether every alternative of a written type requires a resource, including through aliases. */
  def requiresResource(t: Term): Bool =
    val members = membersOf(t)
    members.nonEmpty && members.forall(_.ownRsc.contains(S(true)))

  /**
   * Checks the operands of an intersection type: a resource modifier inside one is not supported yet. A modifier on
   * one operand leaves the others at their default non-resource-ness, so the operands disagree on their resource-ness
   * and the intersection erases to an unexpected type (e.g. `(rsc C) & D` erases to `Nothing`).
   */
  private def checkRscInIntersection(lhs: Term, rhs: Term): Unit =
    rejectRscModifiersIn(lhs :: rhs :: Nil, "an intersection type")
  
  /**
   * Checks the parameters of a function type: a resource modifier on one is not supported yet, as a function type
   * erases to `Function` without its parameter types, so the modifier would be silently lost.
   */
  private def checkRscInFunParams(params: Term): Unit = params match
    case params: Term.Tup => rejectRscModifiersIn(params.subTerms.toList, "the parameters of a function type")
    case param => rejectRscModifiersIn(param :: Nil, "the parameters of a function type")
  
  /**
   * Reports each resource modifier on a term in `ts`, reached through it by `rscReach` (a union's members, a
   * `forall`'s body) or written on a member of an alias that such a term refers to, as not supported inside the type
   * that `ts` belongs to (e.g. "an intersection type").
   */
  private def rejectRscModifiersIn(ts: Ls[Term], what: Str): Unit =
    ts.iterator.flatMap(rscReach).foreach:
      case mod @ Term.Annotated(Annot.Resource(_), _) =>
        raise(ErrorReport(msg"Resource modifiers inside ${what} are not supported yet." -> mod.toLoc :: Nil))
      case Term.CompType(_, _, false) => () // The nested intersection checks its own operands.
      case t if membersOf(t).exists(_.ownRsc.isDefined) =>
        raise(ErrorReport(msg"Resource modifiers inside ${what} are not supported yet." -> t.toLoc :: Nil))
      case _ => ()
  
  /** Checks one type node; the caller controls traversal and avoids revisiting shared signatures. */
  def checkNode(t: Term): Unit = t match
    case Term.Annotated(Annot.Resource(rsc), target) => checkRscModifier(rsc, target)
    case Term.CompType(lhs, rhs, false) => checkRscInIntersection(lhs, rhs)
    case Term.FunTy(lhs, _, _) => checkRscInFunParams(lhs)
    case _ => ()

object ResourceModifierChecker:
  /** Checks a written resource modifier against a declared or inferred unboxed primitive. */
  def checkPrimitive(prim: PrimitiveType, rsc: Opt[Bool], loc: Opt[Loc])(using Ctx, State, Raise): Unit =
    val name = prim.sym.nme
    rsc match
      case S(true) => raise(ErrorReport(msg"Primitive type '${name}' cannot be a resource." -> loc :: Nil))
      case N => raise(WarningReport(msg"Primitive type '${name}' is never a resource, so 'rsc?' has no effect." -> loc :: Nil))
      case S(false) => lastWords("No source modifier explicitly selects non-resource")
