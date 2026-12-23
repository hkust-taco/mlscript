package hkmc2
package typing
package logicsub
import scala.collection.mutable
import hkmc2.utils.*, shorthands.*
import semantics.{BaseTypeSymbol, InfVarSymbol}

class PrettyPrinter(output: String => Unit)(using printScope: Scope, ctx: InfCtx):
  def print(ty: InfType)(using Raise): Unit =
    printProjected("Type", TypeSimplifier.forDisplay(TypeSimplifier.snapshot(ty)), showUnit = false)

  private def printProjected(label: Str, ty: TypeSimplifier.DisplayResult, showUnit: Bool)(using Raise): Unit =
    val (body, bounds) = ty.view(projectBounds = true)
    render(label, body, bounds, implications = true, showUnit = showUnit)(using printScope.nest)

  def printRaw(ty: InfType)(using Raise): Unit =
    val view = TypeSimplifier.snapshot(ty)
    render("Raw type", view.body, view.literalBounds, implications = false, showUnit = false)(using printScope.nest)

  /** Print the formatted block result, then its raw and simplified forms
    * with literal subtype bounds and shared names for surviving variables. */
  def printStages(ty: InfType)(using Raise): Unit =
    val raw = TypeSimplifier.snapshot(ty)
    val simplified = TypeSimplifier.forDisplay(raw)
    printProjected("Type", simplified, showUnit = true)
    renderStages("type", raw, simplified, Map.empty)

  /** Show a named function's simplified, formatted signature. When requested,
    * append its raw and simplified forms with their literal subtype bounds. */
  def printSignature(name: Str, sig: InferredSignature, showStages: Bool)(using Raise): Unit =
    val stored = TypeSimplifier.forDisplay(TypeSimplifier.snapshot(sig.scheme))
    printProjected(s"Signature of $name", stored, showUnit = false)
    if showStages then
      renderStages(s"signature of $name", TypeSimplifier.snapshot(sig.raw), stored, sig.freshened)

  private def renderStages(subject: Str, before: TypeSimplifier.Result, after: TypeSimplifier.DisplayResult,
      freshened: Map[InfVar, InfVar])(using Raise): Unit =
    val names = printScope.nest
    render(s"Raw $subject", before.body, before.literalBounds, implications = false, showUnit = true)(using names)
    // The scheme owns fresh copies of its binders. Preserve their printed names
    // across the copy, including when an eliminated binder had the same hint.
    val schemeNames = names.nest
    freshened.foreach: (original, copy) =>
      schemeNames.addToBindings(copy.sym, names.lookup_!(original.sym, N), shadow = true)
    val (body, bounds) = after.view(projectBounds = false)
    render(s"Simplified $subject", body, bounds, implications = false, showUnit = true)(using schemeNames)

  private def render(label: String, body: InfType, bounds: DisplayBounds, implications: Bool, showUnit: Bool)
      (using names: Scope)(using Raise): Unit =
    var hasGuardedResult = false
    object Names extends BoundTraverser:
      override def visitType(t: InfType): Unit =
        if t.isInstanceOf[WhenInhabited[?]] then hasGuardedResult = true
        super.visitType(t)
      override def visitVariable(v: InfVar): Unit =
        // The body and its Where clause must use the same names across binders.
        bounds.joins.get(v) match
          case None => names.allocateOrGetName(v.sym, v.sym.hint)
          case Some(paths) => for path <- paths; test <- path do
            visitType(test.x)
            visitType(test.y)
    Names.visitType(body)
    bounds.clauses.foreach(Names.visitBound)
    val (rendered, residual) = if hasGuardedResult then PrettyPrinter.guardedText(body) else (body.show, Nil)
    rendered match
      case "()" if !showUnit =>
      case tyStr => output(s"$label: $tyStr")
    if bounds.clauses.nonEmpty || residual.nonEmpty then
      output("Where:")
      renderBounds(bounds.clauses, 2, bounds.head(_, implications))
      residual.foreach(line => output("  " + line))

  /** Each line at the same indentation is a conjunct. A disjunction can
    * continue on one line until its fallback has several conjuncts. */
  private def renderBounds(bounds: Ls[SubOr], indent: Int, head: SubOr => DisplayBounds.Head): Unit =
    bounds.foreach: bound =>
      val premises = new StringBuilder
      val alternatives = new StringBuilder
      def alternative(text: Str): Unit =
        if alternatives.nonEmpty then alternatives ++= " ∨ "
        alternatives ++= text
      def emit(branching: Bool): Unit =
        val line = new StringBuilder(" " * indent)
        if premises.nonEmpty then
          line ++= premises
          line ++= " =>"
          if alternatives.nonEmpty then line += ' '
        line ++= alternatives
        if branching && alternatives.nonEmpty then line ++= " ∨"
        output(line.result())
      @scala.annotation.tailrec
      def disjunction(c: SubOr): Unit =
        // On a single disjunctive path, A ∨ (¬P ∨ B) is P => A ∨ B.
        // Stop collecting premises at a conjunction so that each guard
        // keeps its scope over exactly the alternatives in this branch.
        head(c) match
          case DisplayBounds.Head.Premise(text) =>
            if premises.nonEmpty then premises ++= " ∧ "
            premises ++= text
          case DisplayBounds.Head.Disjunct(text) => alternative(text)
        c.cs match
          case None => emit(branching = false)
          case Some(Nil) =>
            alternative("⊤")
            emit(branching = false)
          case Some(next :: Nil) => disjunction(next)
          case Some(cs) =>
            emit(branching = true)
            renderBounds(cs, indent + 4, head)
      disjunction(bound)

object PrettyPrinter:
  def apply(output: String => Unit)(using Scope, InfCtx): PrettyPrinter = new PrettyPrinter(output)

  /** Display the refinements of an instance, including the variables shared
    * by its methods. The private witnesses have no source field names. */
  private[logicsub] def refinements(instance: ClassLikeType)(using ctx: InfCtx, scope: Scope, raise: Raise): Iterator[Str] =
    val fields = instance.refinement.iterator.flatMap:
      case (key: InfVarSymbol, field) => field match
        case CapturedLocations.Row(slots) => key.origin match
          case owner: BaseTypeSymbol => capturedMembers(instance, ctx.prim.classTag(owner), ctx.receiver(owner), slots)
          case _ => slots.iterator.map((_, arg) => s"captures ${arg.show}")
        case CapturedLocations.Slot(arg) => Iterator.single(s"captures ${arg.show}")
        case ArrowType(Nil, pending, Bot, _) => Iterator.single(s"captures ${pending.show}")
        case Writable(in, out) => Iterator.single(s"captures ${Wildcard(in, out).show}")
        case other => Iterator.single(s"captures ${other.read.show}")
      case (label, field) =>
        val explicit = instance.sym match
          case tag: NominalTag if tag === ctx.prim.objSym => field.strict
          case tag: NominalTag if tag.anonymous.isEmpty =>
            !instance.member(label).exists(member => !field.strict || member.k.isInstanceOf[syntax.Val])
          case _ => false
        Iterator.single(field.showField(label, explicit))
    instance.sym match
      case tag: NominalTag if tag.anonymous.isDefined =>
        val receiver = tag.anonymous.get
        val args = instance.args.drop(tag.parentArity)
        if args.isEmpty then fields else
          val slots = receiver.parameters.lazyZip(args.padTo(receiver.parameters.length, Wildcard.empty))
            .map((v, arg) => v.sym -> arg)
          fields ++ capturedMembers(instance, tag, S(receiver), slots)
      case _ => fields

  // Substitute into the published member types without opening their schemes.
  // Opening a scheme here would create fresh bounds merely by printing a type.
  private def capturedMembers(instance: ClassLikeType, tag: NominalTag, info: Opt[Receiver], slots: Ls[(InfVarSymbol, TypeArg)])
      (using ctx: InfCtx, scope: Scope, raise: Raise): Iterator[Str] =
    val shown = mutable.HashSet.empty[InfVarSymbol]
    val captures = slots.toMap
    val members = info.iterator.flatMap: receiver =>
      val names = if tag.anonymous.isDefined || receiver.parameters.isEmpty then captures else
        val args = instance.atAncestor(tag, checkingHeader = false).map(_.args).getOrElse(Nil)
        receiver.bindings(args.padTo(receiver.parameters.length, Wildcard.empty)) ++ captures
      receiver.members.iterator.toList.sortBy(_._1.nme).iterator.flatMap: (sym, member) =>
        val (params, body) = member.scheme.body match
          case PolyType(vars, _, Nil, result) if vars.forall(v => ctx.varSt.get(v.sym).forall(st =>
              st.lowerBounds.isEmpty && !st.upperBounds.iterator.hasNext)) => vars -> result
          case t => Nil -> t
        member.readType(body).flatMap: raw =>
          val used = mutable.HashSet.empty[InfVarSymbol]
          var closed = true
          object Project extends VariableMap(polarized = false):
            protected def variable(v: InfVar, pol: Bool): Type = names.get(v.sym) match
              case S(a) if a.negPart === a.posPart =>
                if captures.contains(v.sym) then used += v.sym
                a.posPart
              case _ if params.contains(v) => v
              case _ =>
                closed = false
                v
            override def apply(pol: Bool)(t: Type): Type = t match
              // Do not recursively expand a member returning its own instance.
              case c: ClassLikeType if c.refinement.exists(_._1.isInstanceOf[InfVarSymbol]) || (c.sym match
                  case nominal: NominalTag => nominal.anonymous.isDefined
                  case _ => false) =>
                closed = false
                t
              case _ => super.apply(pol)(t)
          val field = Readable(Project.apply(true)(raw.result), Project.apply(true)(raw.effect))
          if !closed || used.isEmpty || params.nonEmpty && field.effect != Bot then N
          else if sym.k.isInstanceOf[syntax.Val] || instance.fieldsByLabel.contains(sym.id) then
            if instance.fieldsByLabel.get(FieldLabel.of(sym)).exists(_.read === field.result) then shown ++= used
            N
          else if sym.isPrivate || instance.sym != tag && !instance.member(sym.id).contains(sym) then N
          else
            shown ++= used
            if params.isEmpty then S(field.showField(sym.id, declaration = false))
            else S(s"${sym.nme}: ${PolyType(params, N, Nil, field.result).show}")
    members ++ slots.iterator.collect { case (v, arg) if !shown(v) => s"captures ${arg.show}" }

  /** Gives residual higher-rank results display names in their enclosing
    * quantifier. Their guarded lower bounds use the ordinary Where notation.
    * These names have no entries in the solver's variable state. */
  private[logicsub] def guardedText(body: InfType)(using scope: Scope, ctx: InfCtx, raise: Raise): (Str, Ls[Str]) =
    // Reserve the real binders first, including any that occur only in a
    // residual. The same routine can render an individual diagnostic type.
    object Names extends BoundTraverser:
      override def visitVariable(v: InfVar): Unit = scope.allocateOrGetName(v.sym, v.sym.hint)
    Names.visitType(body)
    val clauses = List.newBuilder[Str]
    var counter = 0
    def fresh(): Str =
      var name = ""
      while name.isEmpty || scope.inScope(name) do
        name = if counter == 0 then "res" else s"res$counter"
        counter += 1
      "'" + name
    type Aliases = mutable.LinkedHashMap[Identity[WhenInhabited[InfType]], Str]
    def render(t: InfType, aliases: Aliases)(using Scope): Str = t match
      case w: WhenInhabited[InfType] => aliases.getOrElseUpdate(new Identity(w), {
        val name = fresh()
        val result = render(w.value, aliases)
        val arms = w.domain.types.map(t => s"${t.show} <: ⊥")
        clauses += (arms ++ Iterator.single(s"($result) <: $name")).mkString(" ∨ ")
        name
      })
      case p: PolyType => p.quantify:
        val local: Aliases = mutable.LinkedHashMap.empty
        val result = render(p.body, local)
        (result, local.valuesIterator.toList)
      case f: PolyFunType => showArrow(f.renderArgs(render(_, aliases)), render(f.ret, aliases), f.eff)
      case t: Type => t.show
    val text = render(body, mutable.LinkedHashMap.empty)
    (text, clauses.result())

  /** Moves exclusions from a lower intersection to the upper union, using
    * A & ¬B <: C iff A <: C | B. Only top-level conjuncts can move. */
  private[logicsub] def displayBound(x: Type, y: Type): (Type, Type) = x.toBasic match
    case _: Inter =>
      val positive = mutable.ListBuffer.empty[Type]
      val excluded = mutable.ListBuffer.empty[Type]
      def collect(t: Type): Unit = t.toBasic match
        case Inter(l, r) =>
          collect(l)
          collect(r)
        case Neg(n) => excluded += n
        case _ => positive += t
      collect(x)
      if excluded.isEmpty || positive.isEmpty then x -> y
      else
        val upper = mutable.LinkedHashSet.empty[Type]
        def include(t: Type): Unit = t.toBasic match
          case Union(l, r) =>
            include(l)
            include(r)
          case Bot => ()
          case atom => upper += atom
        include(y)
        excluded.foreach(include)
        val rhs = if upper.contains(Top) then Top else upper.iterator.reduceOption[Type](Union.apply).getOrElse(Bot)
        positive.iterator.reduceLeft(Inter.apply) -> rhs
    case _ => x -> y

