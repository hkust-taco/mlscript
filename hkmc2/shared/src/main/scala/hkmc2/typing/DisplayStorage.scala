package hkmc2
package typing
package logicsub

import scala.collection.mutable
import hkmc2.utils.*, shorthands.*
import semantics.{Elaborator, InfVarSymbol}

/** Express the constraints on a private storage row in terms of the
  * input and output of each location. These are the same endpoints
  * substituted into a public member on selection. A row can flow through
  * several variables before a selection asks for a subset of its slots. */
private[logicsub] object DisplayStorage:
  import CapturedLocations.{Slot, Slots}
  import TypeSimplifier.{Bound, Result}

  /** A row nested in an instance already projects through its members.
    * Only comparisons of the rows themselves require decomposition. */
  def needed(view: Result)(using ctx: InfCtx): Bool =
    def relevant(c: SubOr): Bool = Slots.possible(c.x) || Slots.possible(c.y) || c.cs.exists(_.exists(relevant))
    view.bounds.exists(b => relevant(b.c)) || view.members.exists(m => needed(m.signature))

  /** A slot contains inhabited zero-argument arrows. Comparing them
    * reduces to ordinary interval containment, even at bottom. A read
    * may demand only a subset of the locations in the supplied row. */
  def comparison(x: Type, y: Type)(using ctx: InfCtx): Opt[Ls[SubOr]] = for
    from <- Slots.unapply(x)
    to <- Slots.unapply(y)
  yield
    val slots = from.toMap
    if to.forall(s => slots.contains(s._1)) then to.flatMap((key, arg) => ctx.subArg(slots(key), arg))
    else SubOr(Top, Bot, N) :: Nil

  def project(view: Result)(using ctx: InfCtx): Result =
    // Each carrier belongs to one declaration. A selection can require
    // only a subset of its slots, and different branches can demand
    // different subsets. Collect the keys on the whole connected component
    // without promoting a conditional comparison to an unconditional one.
    val slotsByVar = mutable.LinkedHashMap.empty[InfVar, mutable.LinkedHashSet[InfVarSymbol]]
    val edges = mutable.HashMap.empty[InfVar, Ls[InfVar]]
    val seen = mutable.HashSet.empty[Identity[SubOr]]
    def observe(c: SubOr): Unit = if seen.add(new Identity(c)) then
      def record(v: InfVar, keys: Ls[(InfVarSymbol, TypeArg)]): Unit =
        slotsByVar.getOrElseUpdate(v, mutable.LinkedHashSet.empty) ++= keys.iterator.map(_._1)
      (c.x.toBasic, c.y.toBasic) match
        case (Slots(slots), v: InfVar) => record(v, slots)
        case (v: InfVar, Slots(slots)) => record(v, slots)
        case (v: InfVar, w: InfVar) =>
          edges(v) = w :: edges.getOrElse(v, Nil)
          edges(w) = v :: edges.getOrElse(w, Nil)
        case _ => ()
      c.cs.foreach(_.foreach(observe))
    // The same row may occur in several scopes. Its shape is shared,
    // while each comparison must stay under its own binder and guards.
    def collect(s: Result): Unit =
      s.bounds.foreach(b => observe(b.c))
      s.members.foreach(m => collect(m.signature))
    collect(view)

    // Only the set of labels flows both ways. The bounds between their
    // endpoints retain the direction of each original subtype constraint.
    val groups = SccAnalysis.sccsFrom((v: InfVar) => edges.getOrElse(v, Nil), slotsByVar.keysIterator)
    val shapes = groups.iterator.flatMap: group =>
      val keys = mutable.LinkedHashSet.empty[InfVarSymbol]
      group.foreach(v => slotsByVar.get(v).foreach(keys ++= _))
      group.iterator.map(_ -> keys)

    // A projected interval can have different endpoints. Quantify both
    // at the same scope as the original row and share them across all uses.
    lazy val symbols = new Elaborator.State
    val binders = mutable.HashMap.empty[InfVar, Ls[InfVar]]
    val replacements = shapes.map: (v, keys) =>
      val variables = List.newBuilder[InfVar]
      def fresh(key: InfVarSymbol): InfVar =
        val variable = InfVar(v.lvl, new InfVarSymbol(key, "")(using symbols), false)
        variables += variable
        variable
      val slots = keys.iterator.map(key => key -> Slot(Wildcard(fresh(key), fresh(key)))).toList
      binders(v) = variables.result()
      v -> InfCtx.refinedObj(slots)
    .toMap
    object Expand extends VariableMap(polarized = false):
      protected def variable(v: InfVar, pol: Bool): Type = replacements.getOrElse(v, v)
      def signature(t: InfType): InfType = t match
        case p: PolyType => p.copy(tvs = p.tvs.flatMap(v => binders.getOrElse(v, v :: Nil)),
          xbds = p.xbds.flatMap(split), body = signature(p.body))
        case f: PolyFunType => f.copy(args = f.args.map(signature), ret = signature(f.ret), eff = apply(true)(f.eff))
        case w: WhenInhabited[InfType] => WhenInhabited.mapped(w, apply(true), signature(w.value))
        case ty: Type => apply(true)(ty)

      // Keep new conjuncts inside the original fallback. When the head
      // itself has a fallback, DisplayBounds prints the conjunction as
      // one disjunct so that it never duplicates the continuation.
      private val splitBounds = mutable.HashMap.empty[Identity[SubOr], Ls[SubOr]]
      def split(c: SubOr): Ls[SubOr] = splitBounds.getOrElseUpdate(new Identity(c), {
        val x = apply(true)(c.x)
        val y = apply(false)(c.y)
        c.cs match
          case N => comparison(x, y).getOrElse(SubOr(x, y, N) :: Nil)
          case S(cs) => SubOr(x, y, S(cs.flatMap(split))) :: Nil
      })
    def expand(s: Result): Result =
      Result(Expand.signature(s.body), s.bounds.flatMap(b => Expand.split(b.c).map(Bound(_, b.owner))),
        s.members.map(m => m.copy(signature = expand(m.signature))))
    expand(view)
