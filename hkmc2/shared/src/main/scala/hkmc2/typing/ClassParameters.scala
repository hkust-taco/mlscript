package hkmc2
package typing
package logicsub

import scala.collection.mutable
import semantics.*, Term.*
import utils.*, shorthands.*

/** Infers which type arguments must have a value in every instance of a
  * class, and which admit splitting a union by inspecting a single immutable
  * component. The results belong to one set of resolved declarations. */
private[logicsub] final class ClassParameters(prim: PrimCtx):
  final case class Evidence(strict: Set[VarSymbol], congruent: Set[VarSymbol])
  private val empty = Evidence(Set.empty, Set.empty)
  private val known = mutable.HashMap.empty[NominalTag, Evidence]

  /** Solves the reachable declarations together. A recursive edge provides
    * no evidence until a required field or parent supplies it. */
  def apply(root: NominalTag): Evidence = known.getOrElse(root, {
    val pending = mutable.LinkedHashSet.empty[NominalTag]
    val users = mutable.HashMap.empty[NominalTag, mutable.Set[NominalTag]]
    def discover(tag: NominalTag): Unit =
      if !known.contains(tag) then
        known(tag) = empty
        pending += tag
    discover(root)
    while pending.nonEmpty do
      val tag = pending.head
      pending -= tag
      tag.sym.defn.foreach:
        case cls: ClassDef if cls.tparams.nonEmpty =>
          def read(other: NominalTag): Evidence =
            discover(other)
            users.getOrElseUpdate(other, mutable.HashSet.empty) += tag
            known(other)
          val result = infer(cls, read)
          // All transfers are monotone. Each new fact can wake only the
          // declarations that read it. Each slot can gain each property once.
          val previous = known(tag)
          if result != previous then
            assert(previous.strict.subsetOf(result.strict) && previous.congruent.subsetOf(result.congruent))
            known(tag) = result
            users.get(tag).foreach(pending ++= _)
        case _ => ()
    known(root)
  })

  private def infer(cls: ClassDef, read: NominalTag => Evidence): Evidence =
    val params = cls.tparams.iterator.filterNot(_.vce.contains(false)).map(_.sym).toSet
    // A pair of independent A fields witnesses A, but one field could be
    // an Int and the other a Str. Count occurrences even where they give
    // no strictness evidence, e.g. a second field of type () -> A.
    val seen = mutable.HashSet.empty[VarSymbol]
    val blocked = mutable.HashSet.empty[VarSymbol]
    def occurrence(v: VarSymbol, single: Bool): Set[VarSymbol] =
      if !single || !seen.add(v) then blocked += v
      Set.single(v)

    def block(t: Term): Unit = t match
      case SimpleRef(v: VarSymbol) => blocked += v
      case Ref(v: VarSymbol) => blocked += v
      case Forall(vs, _, body) =>
        vs.foreach: param =>
          param.ub.foreach(block)
          param.lb.foreach(block)
        block(body)
      case _ => t.subTerms.foreach(block)

    // A value inhabits both sides of an intersection, but may inhabit
    // either side of a union. A function value need never return a result.
    def required(t: Term, single: Bool): Set[VarSymbol] = t.withoutCaptures match
      case SimpleRef(v: VarSymbol) if params(v) => occurrence(v, single)
      case Ref(v: VarSymbol) if params(v) => occurrence(v, single)
      case CompType(lhs, rhs, union) =>
        val l = required(lhs, false)
        val r = required(rhs, false)
        if union then l.intersect(r) else l.union(r)
      case WildcardTy(in, out) =>
        in.foreach(block)
        out.fold(Set.empty[VarSymbol])(required(_, single && in.isEmpty))
      case TyApp(head, args) =>
        NominalTag.typeSymbol(head.classHead).flatMap(_.defn) match
          case Some(d: ClassDef) if d.tparams.length === args.length =>
            val slots = read(prim.classTag(d.sym))
            d.tparams.lazyZip(args).foldLeft(Set.empty[VarSymbol]):
              case (acc, (p, arg)) if slots.strict(p.sym) =>
                acc ++ required(arg, single && slots.congruent(p.sym))
              case (acc, (_, arg)) =>
                block(arg)
                acc
          case _ =>
            block(t)
            Set.empty
      case _ =>
        block(t)
        Set.empty

    var result = Set.empty[VarSymbol]
    def field(p: Param): Unit =
      if p.flags.isVal then
        if p.flags.opt then p.sign.foreach(block)
        else p.sign.foreach(t => result ++= required(t, !p.flags.mut))
    cls.paramsOpt.foreach(_.params.foreach(field))
    cls.auxParams.foreach(_.params.foreach(field))
    cls.body.publicFlds.foreach: f =>
      if f.body.isDefined then f.sign.foreach(t => result ++= required(t, false))
    cls.ext.foreach(parent => result ++= required(parent.cls, true))
    // Only constructor fields and a known parent have a complete description
    // here. A user-defined member can expose further values of an index even
    // when its signature is inferred.
    val transparent = cls.body.blk.stats.forall:
      case td: TermDefinition => td.tsym.decl.exists(_.isInstanceOf[Param])
      case _ => false
    Evidence(result, if transparent then result -- blocked else Set.empty)
