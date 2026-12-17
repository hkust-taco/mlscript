package hkmc2
package typing
package logicsub

import scala.collection.mutable
import semantics.*, Term.*
import utils.*, shorthands.*

/** Infers which type arguments must have a value in every instance of a
  * class. The results belong to one set of resolved declarations. */
private[logicsub] final class ClassParameters(prim: PrimCtx):
  private val known = mutable.HashMap.empty[NominalTag, Set[VarSymbol]]

  /** Solves the reachable declarations together. A recursive edge provides
    * no evidence until a required field or parent supplies it. */
  def strict(root: NominalTag): Set[VarSymbol] = known.getOrElse(root, {
    val pending = mutable.LinkedHashSet.empty[NominalTag]
    val users = mutable.HashMap.empty[NominalTag, mutable.Set[NominalTag]]
    def discover(tag: NominalTag): Unit =
      if !known.contains(tag) then
        known(tag) = Set.empty
        pending += tag
    discover(root)
    while pending.nonEmpty do
      val tag = pending.head
      pending -= tag
      tag.sym.defn.foreach:
        case cls: ClassDef if cls.tparams.nonEmpty =>
          def read(other: NominalTag): Set[VarSymbol] =
            discover(other)
            users.getOrElseUpdate(other, mutable.HashSet.empty) += tag
            known(other)
          val result = infer(cls, read)
          // All transfers are monotone. Each new fact can wake only the
          // declarations that read it, and each slot can become strict once.
          if result != known(tag) then
            known(tag) = result
            users.get(tag).foreach(pending ++= _)
        case _ => ()
    known(root)
  })

  private def infer(cls: ClassDef, read: NominalTag => Set[VarSymbol]): Set[VarSymbol] =
    val params = cls.tparams.iterator.filterNot(_.vce.contains(false)).map(_.sym).toSet
    // A value inhabits both sides of an intersection, but may inhabit
    // either side of a union. A function value need never return a result.
    def required(t: Term): Set[VarSymbol] = t.withoutCaptures match
      case SimpleRef(v: VarSymbol) if params(v) => Set.single(v)
      case Ref(v: VarSymbol) if params(v) => Set.single(v)
      case CompType(lhs, rhs, union) =>
        val l = required(lhs)
        val r = required(rhs)
        if union then l.intersect(r) else l.union(r)
      case WildcardTy(_, out) => out.fold(Set.empty[VarSymbol])(required)
      case TyApp(head, args) =>
        NominalTag.typeSymbol(head.classHead).flatMap(_.defn) match
          case Some(d: ClassDef) if d.tparams.length === args.length =>
            val slots = read(prim.classTag(d.sym))
            d.tparams.lazyZip(args).foldLeft(Set.empty[VarSymbol]):
              case (acc, (p, arg)) if slots(p.sym) => acc ++ required(arg)
              case (acc, _) => acc
          case _ => Set.empty
      case _ => Set.empty

    var result = Set.empty[VarSymbol]
    def field(p: Param): Unit =
      if p.flags.isVal && !p.flags.opt then p.sign.foreach(t => result ++= required(t))
    cls.paramsOpt.foreach(_.params.foreach(field))
    cls.auxParams.foreach(_.params.foreach(field))
    cls.body.publicFlds.foreach: f =>
      if f.body.isDefined then f.sign.foreach(t => result ++= required(t))
    cls.ext.foreach(parent => result ++= required(parent.cls))
    result
