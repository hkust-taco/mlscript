package hkmc2
package typing
package logicsub

import scala.annotation.tailrec

import syntax.*
import semantics.*
import Message.MessageContext
import hkmc2.utils.*, shorthands.*
import utils.*
import utils.Scope

sealed abstract class NormalForm extends TypeExt

/** Local inclusion and disjointness proofs for normalized tags, field types,
  * and Boolean patterns. They inspect the immutable type DAG and never consult
  * variable bounds. Each comparison memoizes pairs by identity so nested
  * shared fields do not require comparing their unfolded trees. */
private[logicsub] final class StructuralFacts:
  private type Row = java.util.IdentityHashMap[Type, java.lang.Boolean]
  private type Table = java.util.IdentityHashMap[Type, Row]
  private val inclusions = new Table
  private val disjoint = new Table

  private def cached(table: Table, a: Type, b: Type)(compute: => Bool): Bool =
    val row = table.computeIfAbsent(a, _ => new Row)
    val prev = row.get(b)
    if prev != null then prev.booleanValue
    else
      val result = compute
      row.put(b, result)
      result

  def below(a: Type, b: Type): Bool = cached(inclusions, a, b):
    (a eq b) || ((a.toBasic, b.toBasic) match
      case (Bot, _) | (_, Top) => true
      case (p: ClassLikeType, Bot) => p.strictComponents.exists(below(_, Bot))
      case (Inter(l, r), Bot) => below(l, Bot) || below(r, Bot) || apart(l, r)
      case (Neg(t), Bot) => below(Top, t)
      case (x: InfVar, y: InfVar) => x.sym === y.sym
      case (Union(l, r), _) => below(l, b) && below(r, b)
      case (_, Inter(l, r)) => below(a, l) && below(a, r)
      case (Inter(l, r), _) => below(l, b) || below(r, b)
      case (_, Union(l, r)) => below(a, l) || below(a, r)
      case (_, Neg(t)) => apart(a, t)
      case (x: ClassLikeType, y: ClassLikeType) => x.belowClass(y)(below)
      case _ => false)

  def apart(a: Type, b: Type): Bool = cached(disjoint, a, b):
    (a.toBasic, b.toBasic) match
      case (Bot, _) | (_, Bot) => true
      case (Union(l, r), _) => apart(l, b) && apart(r, b)
      case (_, Union(l, r)) => apart(a, l) && apart(a, r)
      case (Inter(l, r), _) => apart(l, b) || apart(r, b)
      case (_, Inter(l, r)) => apart(a, l) || apart(a, r)
      case (Neg(t), _) => below(b, t)
      case (_, Neg(t)) => below(a, t)
      case (x: ClassLikeType, y: ClassLikeType) =>
        x.sym.isDisjointFrom(y.sym) || x.refinement.exists((l, t) =>
          y.fieldsByLabel.get(l).exists(u => (t.strict || u.strict) && apart(t.read, u.read)))
      case _ => false

object NF:
  final case class Inter(v: Ls[ClassLikeType]) extends NormalForm:
    lazy val toBasic = v.foldLeft[Type](Top)(_ & _).toBasic
    def merge(other: Inter): Opt[Inter] =
      other.v.foldLeft(Opt(v))((r, w) => r.flatMap(w.merge(_))).map(Inter(_))

  final case class Union(v: Ls[ClassLikeType]) extends NormalForm:
    lazy val toBasic = v.foldLeft[Type](Bot)(_ | _).toBasic
    // Recursive bounds can exclude the same class on every visit. Keep the
    // normal form stable so the solver recognizes the repeated constraint.
    def merge(other: Union): Union =
      if v.isEmpty then other
      else if other.v.isEmpty then this
      else Union((v.iterator ++ other.v).distinct.toList)

    /** Keeps the exclusions that can overlap the merged positive tag. */
    def restrictTo(positive: Inter, previous: Inter): Union = positive.v match
      // All positive overloads share a tag. Exclusions already filtered against
      // that tag need another pass only if a merge narrows it (e.g. Bool to true).
      case p :: _ if v.nonEmpty && !previous.v.headOption.exists(_.sym === p.sym) =>
        val kept = v.filterNot(_.sym.isDisjointFrom(p.sym))
        if kept eq v then this else Union(kept)
      case _ => this

  object Inter:
    val empty = Inter(Nil)
  object Union:
    val empty = Union(Nil)

final case class Disj(cs: Ls[Conj]) extends NormalForm:
  lazy val toBasic = cs.foldLeft[Type](Bot)(_ | _).toBasic
  def isBot = cs.isEmpty

final case class Conj(
  i: NF.Inter, u: NF.Union,
  v1: Opt[InfVar], v2: Opt[InfVar],
  ps: Ls[InfVar], ns: Ls[InfVar]
) extends NormalForm:
  // Rigid atoms participate in cancellation but cannot receive inferred bounds.
  // Preserve them when this conjunction becomes a bound on a flexible variable.
  lazy val toBasic =
    val base = i.toBasic & ~u.toBasic & v1.getOrElse(Top) & v2.fold(Top)(~_)
    ns.foldLeft(ps.foldLeft(base)(_ & _))((t, v) => t & ~v).toBasic
  /** Leaves the rigid tests that a variable at this level may depend on.
    * Deeper skolems range over every admissible type. Their declared bounds
    * have already contributed the facts available outside their scope. */
  def withinLevel(level: Int): Conj =
    if ps.isEmpty && ns.isEmpty then this
    // Keep escaping effects visible to the scope's extrusion check, even
    // when a flexible intermediate forwards them to a shallower variable.
    else copy(ps = ps.filter(v => v.lvl <= level || v.sym.isInstanceOf[ScopedEffect]), ns = ns.filter(_.lvl <= level))

  def merge(that: Conj)(using TL): Opt[Conj] =
  tl.traceNot[Opt[Conj]](s"merge ${this.showDbg} and ${that.showDbg}", r => s"= ${r.map(_.showDbg)}"):
    val Conj(i1, u1, v1, w1, x1, y1) = this
    val Conj(i2, u2, v2, w2, x2, y2) = that
    val xs = (x1 ++ x2).distinct
    val ys = (y1 ++ y2).distinct
    if xs.intersect(ys).nonEmpty then N
    else i1.merge(i2).flatMap: i =>
      val u = u1.restrictTo(i, i1).merge(u2.restrictTo(i, i2))
      (v1.orElse(v2), w1.orElse(w2)) match
        case (S(v), S(w)) if v.sym === w.sym => N
        case (v,w) => S(Conj(i, u, v, w, xs, ys))

object Conj:
  val empty: Conj = Conj(NF.Inter.empty, NF.Union.empty, N, N, Nil, Nil)
  def mkVar(v: InfVar, pol: Bool) =
    if v.isSkolem then
      if pol then empty.copy(ps = v :: Nil) else empty.copy(ns = v :: Nil)
    else if pol then
      Conj(NF.Inter.empty, NF.Union.empty, S(v), N, Nil, Nil)
    else Conj(NF.Inter.empty, NF.Union.empty, N, S(v), Nil, Nil)
  def mkInter(inter: ClassLikeType) =
    Conj(NF.Inter(Ls(inter)), NF.Union.empty, N, N, Nil, Nil)
  def mkUnion(union: ClassLikeType) =
    Conj(NF.Inter.empty, NF.Union(Ls(union)), N, N, Nil, Nil)
object Disj:
  val bot = Disj(Nil)
  val top = Disj(Ls(Conj.empty))
 
object NormalForm:
  def inter(lhs: Disj, rhs: Disj)(using TL): Disj =
  tl.traceNot[Disj](s"inter ${lhs.showDbg} and ${rhs.showDbg}", r => s"= ${r.showDbg}"):
    if lhs.isBot || rhs.isBot then Disj.bot
    else Disj(lhs.cs.flatMap(lhs => rhs.cs.flatMap(rhs => lhs.merge(rhs) match {
      case S(conj) => conj :: Nil
      case N => Nil
    })))

  def union(lhs: Disj, rhs: Disj): Disj = Disj(lhs.cs ++ rhs.cs)

  def neg(ty: Type)(using TL): Disj =
  tl.traceNot[Disj](s"~Disj ${ty.showDbg} ${ty.getClass} ${ty.toBasic.showDbg}", r => s"= ${r.showDbg}"):
    ty match
    case u: NF.Union => Disj(Ls(Conj(NF.Inter(Nil), u, N, N, Nil, Nil)))
    case AliasName(name) => neg(name.body)
    case v: InfVar => Disj(Ls(Conj.mkVar(v, false)))
    case ct: ClassLikeType => Disj(Ls(Conj.mkUnion(ct)))
    case _ => (~ty.toBasic).toDnf

  def dnf(ty: Type)(using TL): Disj =
  tl.traceNot[Disj](s"Disj ${ty.showDbg} ${ty.getClass}", r => s"= ${r.showDbg}"):
    ty match
    case d: Disj => d
    case c: Conj => Disj(Ls(c))
    case i: NF.Inter => Disj(Ls(Conj(i, NF.Union.empty, N, N, Nil, Nil)))
    case _ => ty.toBasic match
    case Top => Disj.top
    case Bot => Disj.bot
    // The two bounds of a local alias are exact. Retaining its atom beside
    // the expansion, as for a universally quantified skolem, can hide a
    // flexible parameter from the guard rule. Stop at the next constructor.
    case AliasName(name) => name.body.toDnf
    case v: InfVar => Disj(Ls(Conj.mkVar(v, true)))
    case ct: ClassLikeType => Disj(Conj.mkInter(ct) :: Nil)
    case Inter(lhs, rhs) => inter(lhs.toDnf, rhs.toDnf)
    case Union(lhs, rhs) => union(lhs.toDnf, rhs.toDnf)
    case Neg(ty) => neg(ty)
