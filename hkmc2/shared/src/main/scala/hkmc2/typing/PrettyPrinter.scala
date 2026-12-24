package hkmc2
package typing
package logicsub
import scala.collection.mutable
import hkmc2.utils.*, shorthands.*
import semantics.{BaseTypeSymbol, Elaborator, InfVarSymbol, TermSymbol}
import TypeSimplifier.Heading

/** A signature and its bounds share names and receiver projections. Each
  * member has its own binders but can refer to an enclosing receiver. */
private[logicsub] final class DisplayScope(val names: Scope, val receivers: PrettyPrinter.Receivers):
  def nest: DisplayScope = new DisplayScope(names.nest, receivers)

private[logicsub] object DisplayScope:
  given root(using names: Scope): DisplayScope = new DisplayScope(names, new PrettyPrinter.Receivers(Nil, N))

class PrettyPrinter(output: String => Unit)(using printScope: Scope, ctx: InfCtx):
  def print(ty: InfType)(using Raise): Unit =
    printProjected(Heading("Type", N), TypeSimplifier.forDisplay(TypeSimplifier.snapshot(ty)), showUnit = false)

  private def printProjected(label: Heading, ty: TypeSimplifier.DisplayResult, showUnit: Bool)(using Raise): Unit =
    val source = ty.projectStorage
    val (body, bounds) = source.view(projectBounds = true)
    render(label, body, bounds, source.members, N, showUnit = showUnit)(using printScope.nest)

  def printRaw(ty: InfType)(using Raise): Unit =
    val view = TypeSimplifier.snapshot(ty)
    render(Heading("Raw type", N), view.body, view.literalBounds, view.members, S(printScope.nest), showUnit = false)(using printScope.nest)

  /** Print the formatted block result, then its raw and simplified forms
    * with literal subtype bounds and shared names for surviving variables. */
  def printStages(ty: InfType)(using Raise): Unit =
    val raw = TypeSimplifier.snapshot(ty)
    val simplified = TypeSimplifier.forDisplay(raw)
    printProjected(Heading("Type", N), simplified, showUnit = true)
    renderStages("type", raw, simplified, Map.empty)

  /** Print the block's inferred signatures in declaration order, including
    * the members of named classes, objects and modules. Call this after
    * checking the block with `retainSignatures` so each scheme reflects
    * the final bounds of its free variables. */
  def printSignatures(block: semantics.Term.Blk, showStages: Bool)(using Raise): Unit =
    block.stats.foreach:
      case td: semantics.TermDefinition if td.body.isDefined =>
        ctx.completed(td.sym).foreach: (_, binding) =>
          memberValue(binding) match
            case d: DefinitionScheme if d.origin is td =>
              printSignature(td.tsym, d.signature, binding.isInstanceOf[Getter], showStages)
            case _ => ()
      // Modules share the enclosing scope. Each class or object has its own.
      case mod: semantics.ModuleOrObjectDef if mod.kind is syntax.Mod => printSignatures(mod.body.blk, showStages)
      case cls: (semantics.ClassDef | semantics.ModuleOrObjectDef) =>
        val signatures = ClassSignature(cls, raw = false)
        val originals = if showStages then ClassSignature(cls, raw = true).iterator else Iterator.empty
        signatures.foreach: member =>
          val stored = TypeSimplifier.forDisplay(member.signature)
          printProjected(member.heading, stored, showUnit = true)
          if showStages then
            val original = originals.next()
            require(original.heading === member.heading)
            renderStages(member.heading.text, original.signature, stored, Map.empty)
        require(!originals.hasNext)
      case _ => ()

  /** Show a named function's simplified, formatted signature. When requested,
    * append its raw and simplified forms with their literal subtype bounds. */
  private def printSignature(sym: TermSymbol, sig: InferredSignature, getter: Bool, showStages: Bool)(using Raise): Unit =
    val name = sym.nme
    // The implicit call belongs to lookup. A caller sees the returned value.
    def value(p: PolyType): PolyType = if !getter then p else p.body match
      case PolyFunType(Nil, result, _, _) => p.copy(body = result)
      case _ => die
    val stored = TypeSimplifier.forDisplay(TypeSimplifier.snapshot(value(sig.scheme)))
    printProjected(Heading(s"Signature of $name", N), stored, showUnit = false)
    if showStages then
      val internal = if getter then TypeSimplifier.forDisplay(TypeSimplifier.snapshot(sig.scheme)) else stored
      renderStages(s"signature of $name", TypeSimplifier.snapshot(sig.raw), internal, sig.freshened)

  private def renderStages(subject: Str, before: TypeSimplifier.Result, after: TypeSimplifier.DisplayResult,
      freshened: Map[InfVar, InfVar])(using Raise): Unit =
    val names = printScope.nest
    // A key identifies a location even if its argument has been replaced
    // by a concrete type. Keep that namespace stable across both views.
    val keys = S(printScope.nest)
    render(Heading(s"Raw $subject", N), before.body, before.literalBounds, before.members, keys, showUnit = true)(using names)
    // The scheme owns fresh copies of its binders. Preserve their printed names
    // across the copy, including when an eliminated binder had the same hint.
    val schemeNames = names.nest
    freshened.foreach: (original, copy) =>
      names.lookup(original.sym).foreach(schemeNames.addToBindings(copy.sym, _, shadow = true))
    val (body, bounds) = after.view(projectBounds = false)
    render(Heading(s"Simplified $subject", N), body, bounds, after.members, keys, showUnit = true)(using schemeNames)

  private def render(label: Heading, body: InfType, original: DisplayBounds, members: Ls[TypeSimplifier.Member],
      internal: Opt[Scope], showUnit: Bool)
      (using names: Scope)(using Raise): Unit =
    given DisplayScope = new DisplayScope(names, new PrettyPrinter.Receivers(Nil, internal))
    val implications = internal.isEmpty
    val (rendered, bounds, residual) = PrettyPrinter.signatureText(body, original, getter = false, members, implications)
    rendered.foreach(label): (name, tpe) =>
      if showUnit || tpe =/= "()" then output(s"$name: $tpe")
      if bounds.clauses.nonEmpty || residual.nonEmpty then
        output("Where:")
        PrettyPrinter.renderBounds(bounds.clauses, 2, bounds.head(_, implications), output)
        residual.foreach(line => output(PrettyPrinter.indent(line, 2)))

object PrettyPrinter:
  def apply(output: String => Unit)(using Scope, InfCtx): PrettyPrinter = new PrettyPrinter(output)

  private def projects(instance: ClassLikeType, tag: NominalTag): Bool =
    tag.anonymous.isDefined || instance.refinement.exists(_._1.isInstanceOf[InfVarSymbol])

  /** Expanding a public member can reveal a cycle absent from the original
    * graph. Tie it at the receiver whose projection introduced the cycle.
    * Two instances of one declaration can have unrelated storage. */
  private[logicsub] final class Expansion(val instance: ClassLikeType, val tag: NominalTag, val scope: DisplayScope):
    // Replacing a result with a variable requires a lower bound. Replacing
    // an argument requires an upper bound, including when the same receiver
    // also appears in the result.
    var lower = false
    var upper = false
    var omitted: Ls[Str] = Nil

    // A completed construction includes its inferred vals. An early
    // reference to this can expose the very same vals through the row.
    // Disregard only fields whose entire type the projection reproduces.
    val redundant = mutable.HashSet.empty[FieldLabel]
    def matches(other: ClassLikeType): Bool =
      instance === other || (redundant.nonEmpty && instance.sym === other.sym && instance.args === other.args &&
        instance.fieldsByLabel.removedAll(redundant) === other.fieldsByLabel)

    var reference: Opt[InfVar] = N
    def variable(using current: DisplayScope, raise: Raise): InfVar = reference.getOrElse:
      val v = InfVar(instance.lvl, new InfVarSymbol(tag.sym, "")(using scope.receivers.symbols), false)
      // The back edge can lie under a method binder of the same name.
      // Reserve a name visible along the entire path, including when an
      // inner cycle closes before the outer receiver needs a name.
      val name = current.names.allocateOrGetName(v.sym)
      current.receivers.path.last.scope.names.addToBindings(v.sym, name, shadow = true)
      reference = S(v)
      v

  /** An omitted method belongs to the nominal type. Keep its name
    * separate from the fields so a comment needs no field separator. */
  private[logicsub] final case class Members(fields: Ls[Str], omitted: Ls[Str]):
    def appendTo(out: StringBuilder, structural: Bool): Unit =
      def omission = s"/* omitted recursive expansion of ${omitted.mkString(", ")} */"
      if fields.nonEmpty then
        out ++= (if structural then " & {" else " {")
        if omitted.nonEmpty || fields.exists(_.contains('\n')) || fields.iterator.map(_.length + 2).sum > 80 then
          fields.iterator.map(PrettyPrinter.indent(_, 2)).addString(out, "\n", ",\n", "\n")
          if omitted.nonEmpty then out ++= s"  $omission\n"
          out += '}'
        else fields.iterator.addString(out, "", ", ", "}")
      else if omitted.nonEmpty then out ++= s" $omission"

  /** The public views needed by one signature. Cache the projected
    * members during name reservation, before the quantifiers and Where
    * clauses are printed. Only a back edge requires an extra variable. */
  private[logicsub] final class Receivers(private[PrettyPrinter] val path: Ls[Expansion], val internal: Opt[Scope]):
    // Display variables must not consume compiler symbol IDs or acquire
    // entries in the solver's bound store.
    private[PrettyPrinter] lazy val symbols: Elaborator.State =
      path.headOption.fold(new Elaborator.State)(_.scope.receivers.symbols)
    private val references = new java.util.IdentityHashMap[ClassLikeType, InfVar](0)
    private val fields = new java.util.IdentityHashMap[ClassLikeType, Members](0)
    private val cycles = mutable.LinkedHashMap.empty[ClassLikeType, (InfVar, Expansion)]

    def resolve(t: BasicType): BasicType = t match
      case c: ClassLikeType => Option(references.get(c)).getOrElse(c)
      case _ => t

    def members(instance: ClassLikeType)(using DisplayScope, InfCtx, Raise): Members =
      internal match
        case S(keys) =>
          // Print the actual fields, including the arrows witnessing a
          // private row. A symbol label and a source name are distinct.
          val entries = instance.refinement.map: (key, field) =>
            val name = key match
              case sym: InfVarSymbol => "@" + keys.allocateOrGetName(sym, sym.hint)
              case other => FieldLabel.display(other)
            field.render(name, (t, prec) => t.showAt(prec), declaration = true)
          Members(entries, Nil)
        case N =>
          // A diagnostic can print a type outside a signature.
          Option(fields.get(instance)).getOrElse(Members(refinements(instance, Nil).toList, Nil))

    def project(node: Expansion)(using scope: DisplayScope, ctx: InfCtx, raise: Raise): Unit =
      val instance = node.instance
      cycles.get(instance) match
        case S((v, prior)) =>
          prior.lower ||= node.lower
          prior.upper ||= node.upper
          references.put(instance, v)
        case N => path.find(_.matches(instance)) match
          case S(ancestor) =>
            // Member signatures give polarities relative to their receiver.
            // A self result preserves the outer polarity. Keep both bounds
            // when the cycle passes through a contravariant use.
            if node.upper || path.iterator.takeWhile(_ ne ancestor).exists(_.upper) then
              ancestor.lower = true
              ancestor.upper = true
            references.put(instance, ancestor.variable)
          case N =>
            val projected = refinements(instance, node :: path).toList
            val members = Members(projected, node.omitted.reverse)
            node.reference match
              case N => fields.put(instance, members)
              case S(v) =>
                // Only the defining occurrence unfolds the receiver. All
                // other occurrences, including those in guards, use v.
                val definition = instance.copy()
                fields.put(definition, members)
                references.put(instance, v)
                cycles(definition) = v -> node

    def complete(body: InfType, bounds: DisplayBounds): (InfType, DisplayBounds) =
      if cycles.isEmpty then body -> bounds else
        val result = body match
          case p: PolyType => p.copy(tvs = p.tvs ::: cycles.valuesIterator.map(_._1).toList)
          case _ => body
        val definitions = List.newBuilder[SubOr]
        cycles.foreach: (instance, cycle) =>
          val (v, node) = cycle
          if node.lower then definitions += SubOr(instance, v, N)
          if node.upper then definitions += SubOr(v, instance, N)
        result -> bounds.copy(clauses = bounds.clauses ::: definitions.result())

  private class ReserveNames(using scope: DisplayScope, ctx: InfCtx, raise: Raise) extends BoundTraverser:
    override def visitVariable(v: InfVar): Unit = scope.names.allocateOrGetName(v.sym, v.sym.hint)

  private[logicsub] def guardedResult(result: WhenInhabited[InfType])(using DisplayScope, InfCtx, Raise): Str =
    val (body, bounds, clauses) = signatureText(result, DisplayBounds(Nil, Map.empty), getter = false, Nil, implications = true)
    val lines = List.newBuilder[Str]
    renderBounds(bounds.clauses, 0, bounds.head(_, implications = true), lines += _)
    s"${body.tpe} where ${(lines.result() ::: clauses).mkString(" ∧ ")}"

  /** Only the class owns the member declarations. A generated constructor
    * function has the same result and constraints, without a second body. */
  private final case class Signature(tpe: Str, entries: Ls[Str]):
    def foreach(heading: Heading)(emit: (Str, Str) => Unit): Unit =
      val declaration = if entries.isEmpty then tpe
        else entries.iterator.map(indent(_, 2)).mkString(tpe + " with {\n", "\n", "\n}")
      emit(heading.text, declaration)
      heading.overload.foreach(emit(_, tpe))

  private def signatureText(body: InfType, bounds: DisplayBounds, getter: Bool,
      members: Ls[TypeSimplifier.Member], implications: Bool)
      (using scope: DisplayScope, ctx: InfCtx, raise: Raise): (Signature, DisplayBounds, Ls[Str]) =
    var hasGuardedResult = false
    object Names extends ReserveNames:
      val instances = mutable.LinkedHashMap.empty[Identity[ClassLikeType], Expansion]
      private var exact = false
      override protected def invariant(pol: Bool, ty: Type): Unit =
        // BoundTraverser visits a shared invariant argument only once.
        val previous = exact
        exact = true
        super.invariant(pol, ty)
        exact = previous
      override protected def visitInstance(pol: Bool, instance: ClassLikeType): Unit =
        super.visitInstance(pol, instance)
        instance.sym match
          case tag: NominalTag if scope.receivers.internal.isEmpty && projects(instance, tag) =>
            val node = instances.getOrElseUpdate(new Identity(instance), new Expansion(instance, tag, scope))
            node.lower ||= pol || exact
            node.upper ||= !pol || exact
          case _ => ()
      def visitSignature(t: InfType, pol: Bool): Unit = t match
        case w: WhenInhabited[InfType] =>
          hasGuardedResult = true
          w.domain.types.foreach(this.apply(true))
          visitSignature(w.value, pol)
        case f: PolyFunType =>
          f.args.foreach(visitSignature(_, !pol))
          visitSignature(f.ret, pol)
          this.apply(pol)(f.eff)
        case p: PolyType =>
          p.outer.foreach(visitType)
          p.tvs.foreach(visitType)
          visitSignature(p.body, pol)
          p.xbds.foreach(visitBound)
        case ty: Type => this.apply(pol)(ty)
      override def visitVariable(v: InfVar): Unit =
        // The body and its Where clause must use the same names across binders.
        bounds.joins.get(v) match
          case None => super.visitVariable(v)
          case Some(paths) => for path <- paths; test <- path do
            this.apply(true)(test.x)
            this.apply(false)(test.y)
    Names.visitSignature(body, true)
    bounds.clauses.foreach(Names.visitBound)
    if members.nonEmpty then TypeSimplifier.foreachFree(members)(Names.visitType)
    // Project after reserving names so nested binders cannot shadow a
    // variable that first appears in a later clause of the same signature.
    Names.instances.valuesIterator.foreach(scope.receivers.project)
    @scala.annotation.tailrec def result(t: InfType): Opt[ClassLikeType] = t match
      case p: PolyType => result(p.body)
      case f: PolyFunType => result(f.ret)
      case w: WhenInhabited[InfType] => result(w.value)
      case c: ClassLikeType => S(c)
      case _ => N
    val constructor = if members.isEmpty || scope.receivers.internal.isDefined then N else result(body)
    val entries = members.map: member =>
      val s = member.signature
      val (ty, clauses) = TypeSimplifier.memberView(s, implications)
      val inner = new DisplayScope(scope.names.nest, new Receivers(Nil, scope.receivers.internal))
      memberText(member.heading, ty, clauses, member.getter, s.members, implications)(using inner, ctx, raise)
    // Calculate polarities across every argument list first. Reintroduce
    // the per-call quantifiers only when displaying the surviving binders.
    val staged = (body, constructor) match
      case (p: PolyType, S(instance)) =>
        val first = p.body match
          case PolyFunType(ret = _: PolyFunType) => p.stageConstructor(instance.args.length)
          case _ => p
        if first.tvs.isEmpty && first.outer.isEmpty && !hasGuardedResult then first.body else first
      case _ => body
    val (signature, clauses) = scope.receivers.complete(staged, bounds)
    val (text, residual) =
      if scope.receivers.internal.isEmpty && (hasGuardedResult || getter) then guardedText(signature, getter)
      else (signature.show, Nil)
    (Signature(text, entries), clauses, residual)

  /** A type inside a bound can itself contain a multiline refinement. */
  private[logicsub] def indent(text: Str, depth: Int): Str =
    val prefix = " " * depth
    prefix + text.replace("\n", "\n" + prefix)

  /** Each line at the same indentation is a conjunct. A disjunction can
    * continue on one line until its fallback has several conjuncts. */
  private def renderBounds(bounds: Ls[SubOr], indent: Int, head: SubOr => DisplayBounds.Head, output: Str => Unit): Unit =
    bounds.foreach: bound =>
      val premises = new StringBuilder
      val alternatives = new StringBuilder
      def alternative(text: Str): Unit =
        if alternatives.nonEmpty then alternatives ++= " ∨ "
        alternatives ++= text
      def emit(branching: Bool): Unit =
        val line = new StringBuilder
        if premises.nonEmpty then
          line ++= premises
          line ++= " =>"
          if alternatives.nonEmpty then line += ' '
        line ++= alternatives
        if branching && alternatives.nonEmpty then line ++= " ∨"
        output(PrettyPrinter.indent(line.result(), indent))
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
            renderBounds(cs, indent + 4, head, output)
      disjunction(bound)

  /** Display the refinements of an instance, including the variables shared
    * by its methods. The private witnesses have no source field names. */
  private def refinements(instance: ClassLikeType, path: Ls[Expansion])
      (using ctx: InfCtx, scope: DisplayScope, raise: Raise): Iterator[Str] =
    lazy val facts = new StructuralFacts
    val fields = instance.refinement.iterator.flatMap:
      case (key: InfVarSymbol, CapturedLocations.Row(slots)) => key.origin match
        case owner: BaseTypeSymbol => ctx.receiver(owner).iterator.flatMap: receiver =>
          capturedMembers(instance, ctx.prim.classTag(owner), receiver, slots, path)
        case _ => Iterator.empty
      // Standalone diagnostics can refer to a receiver before its members
      // are available. Only its known declarations have source names.
      case (_: InfVarSymbol, _) => Iterator.empty
      case (label, field) =>
        instance.sym match
          case tag: NominalTag if tag === ctx.prim.objSym =>
            Iterator.single(field.showField(label, field.strict))
          case tag: NominalTag if tag.anonymous.isEmpty =>
            // Compare only the refinements present on this value. Check
            // both endpoints of writable fields, using immutable facts.
            // Opening a member scheme here would allocate solver variables.
            val declaration = instance.declaration(label)
            val known = declaration.flatMap: (member, declared) =>
              declared.orElse:
                for
                  owner <- member.owner.flatMap(_.asClsOrMod)
                  receiver <- ctx.receiver(owner)
                  if receiver.hasInput(label)
                  view <- instance.atAncestor(ctx.prim.classTag(owner), checkingHeader = false)
                  field <- receiver.completedGuarantee(label, view.args)
                yield field
            if known.exists(_.belowField(field)(facts.below)) then Iterator.empty
            else
              val explicit = !declaration.exists((member, _) => !field.strict || member.k.isInstanceOf[syntax.Val])
              Iterator.single(field.showField(label, explicit))
          case _ => Iterator.single(field.showField(label, false))
    instance.sym match
      case tag: NominalTag if tag.anonymous.isDefined =>
        val receiver = tag.anonymous.get
        val args = instance.args.drop(tag.parentArity)
        if args.isEmpty then fields else
          val slots = receiver.parameters.lazyZip(args.padTo(receiver.parameters.length, Wildcard.empty))
            .map((v, arg) => v.sym -> arg)
          fields ++ capturedMembers(instance, tag, receiver, slots, path)
      case _ => fields

  // Substitute into the published member types without opening their schemes.
  // Opening a scheme here would create fresh bounds merely by printing a type.
  private def capturedMembers(instance: ClassLikeType, tag: NominalTag, receiver: Receiver,
      slots: Ls[(InfVarSymbol, TypeArg)], path: Ls[Expansion])(using ctx: InfCtx, scope: DisplayScope, raise: Raise): Iterator[Str] =
    // A method can return the same class with a fresh location at each
    // call. Keep the projections of the new instance, including its own
    // self cycle. Only another change of receiver on this path would
    // require an unbounded sequence of distinct method quantifiers.
    val revisiting = path.drop(1).exists(_.tag === instance.sym)
    val shown = mutable.HashSet.empty[InfVarSymbol]
    val captures = slots.toMap
    val members =
      val args = if tag.anonymous.isDefined || receiver.parameters.isEmpty then Map.empty else
        val view = instance.atAncestor(tag, checkingHeader = false).map(_.args).getOrElse(Nil)
        receiver.bindings(view.padTo(receiver.parameters.length, Wildcard.empty))
      val names = args ++ receiver.inputBindings(instance.fieldsByLabel.get) ++ captures
      // A diagnostic can print an instance directly, before printing any
      // enclosing type. Reserve its free variables in the enclosing scope
      // so that later bounds and sibling methods use the same names.
      val outer = new ReserveNames
      // Prefer public projections. When a private member alone exposes a
      // shared variable, qualify its name as for a private stored field.
      receiver.members.iterator.toList.sortBy((s, _) => (s.isPrivate, s.nme)).iterator.flatMap: (sym, member) =>
        // A recursive instance can carry its storage only through the
        // private row. Project a public val when its field is absent.
        val stored = instance.fieldsByLabel.contains(FieldLabel.of(sym))
        if !stored && !sym.isPrivate && instance.sym != tag && !instance.member(sym.id).contains(sym) then N
        else
          val local = member.localVariables(receiver)
          val scheme = member.scheme.body match
            case p: PolyType => p.copy(tvs = local ::: p.tvs)
            case body => PolyType(local, N, Nil, body)
          // Check relevance before simplifying the local graph. Most
          // declarations do not mention a slot of this particular row.
          var relevant = false
          val snapshot = TypeSimplifier.memberSnapshot(scheme)(v => if captures.contains(v.sym) then relevant = true)
          if !relevant then N else
            val (signature, bounds) = TypeSimplifier.forMember(snapshot).projectStorage.view(projectBounds = true)
            val project = new MemberProjection(names, captures.keySet, outer, if revisiting then path else Nil)
            val body = project.signature(signature, true)
            val constraints = project.constraints(bounds)
            if !project.closed || project.used.isEmpty then N
            else if stored then
              val label = FieldLabel.of(sym)
              val field = instance.fieldsByLabel(label)
              if field.read === body then shown ++= project.used
              if field === body && !sym.isPrivate && sym.k.isInstanceOf[syntax.Val] then
                path.headOption.foreach(_.redundant += label)
              N
            else if sym.isPrivate && project.used.forall(shown) then N
            else if project.expands then
              // Omitted projections cannot stand in for a private member
              // that supplies the only visible name for a location.
              val node = path.head
              node.omitted = FieldLabel.display(FieldLabel.of(sym)) :: node.omitted
              N
            else
              shown ++= project.used
              S(() =>
                val inner = new DisplayScope(scope.names.nest, new Receivers(path, N))
                memberText(Heading(FieldLabel.display(FieldLabel.of(sym)), N), body, constraints, member.getter, Nil, true)(using inner, ctx, raise))
    // Compare the complete field view before following any method result.
    members.toList.iterator.map(_())

  /** Project a member and its constraints through the same receiver.
    * A captured variable can occur solely in a guard or a fallback.
    * A method reappearing in its own result introduces a new binder
    * even when the stored scheme uses the very same symbol. */
  private final class MemberProjection(names: Map[InfVarSymbol, TypeArg], captures: Set[InfVarSymbol],
      outer: ReserveNames, repeated: Ls[Expansion])(using scope: DisplayScope)
      extends VariableMap(polarized = true):
    val used = mutable.HashSet.empty[InfVarSymbol]
    private val local = mutable.HashMap.empty[InfVar, InfVar]
    var closed = true
    var expands = false

    private def bind(v: InfVar): InfVar = local.getOrElseUpdate(v,
      if scope.names.lookup(v.sym).isEmpty then v
      else v.copy(sym = new InfVarSymbol(v.sym.origin, v.sym.hint)(using scope.receivers.symbols)))

    override def apply(pol: Bool)(t: Type): Type =
      val result = super.apply(pol)(t)
      if repeated.nonEmpty then result match
        case c @ ClassLikeType(sym = tag: NominalTag) if projects(c, tag) =>
          if repeated.exists(_.tag === tag) && !repeated.exists(_.matches(c)) then expands = true
        case _ => ()
      result

    protected def variable(v: InfVar, pol: Bool): Type = names.get(v.sym) match
      case S(arg) =>
        if captures(v.sym) then used += v.sym
        val t = if pol then arg.posPart else arg.negPart
        outer.visitType(t)
        t
      case N =>
        local.getOrElse(v, {
          closed = false
          v
        })

    def signature(t: InfType, pol: Bool): InfType = t match
      case p: PolyType =>
        // The snapshot already includes the scheme's explicit bounds.
        p.copy(tvs = p.tvs.map(bind), outer = p.outer.map(bind), xbds = Nil, body = signature(p.body, pol))
      case f: PolyFunType =>
        f.copy(args = f.args.map(signature(_, !pol)), ret = signature(f.ret, pol), eff = this.apply(pol)(f.eff))
      case w: WhenInhabited[InfType] => WhenInhabited.mapped(w, this.apply(pol), signature(w.value, pol))
      case ty: Type => this.apply(pol)(ty)

    def constraints(bounds: DisplayBounds): DisplayBounds =
      bounds.joins.keysIterator.foreach(v => local(v) = v)
      DisplayBounds(bounds.clauses.map(this.apply), bounds.joins.view.mapValues(_.map(_.map(this.apply))).toMap)

  private def memberText(heading: Heading, signature: InfType, original: DisplayBounds, getter: Bool,
      members: Ls[TypeSimplifier.Member], implications: Bool)
      (using DisplayScope, InfCtx, Raise): Str =
    val (body, bounds, residual) = signatureText(signature, original, getter, members, implications)
    val out = new StringBuilder
    body.foreach(heading): (name, tpe) =>
      if out.nonEmpty then out += '\n'
      out ++= name ++= ": " ++= tpe
      if bounds.clauses.nonEmpty || residual.nonEmpty then
        out ++= " where {\n"
        renderBounds(bounds.clauses, 2, bounds.head(_, implications), line => out ++= line += '\n')
        residual.foreach(line => out ++= indent(line, 2) += '\n')
        out += '}'
    out.result()

  /** Gives residual higher-rank results display names in their enclosing
    * quantifier. Their guarded lower bounds use the ordinary Where notation.
    * These names have no entries in the solver's variable state. */
  private def guardedText(body: InfType, getter: Bool)(using scope: DisplayScope, ctx: InfCtx, raise: Raise): (Str, Ls[Str]) =
    val clauses = List.newBuilder[Str]
    var counter = 0
    def fresh(): Str =
      var name = ""
      while name.isEmpty || scope.names.inScope(name) do
        name = if counter == 0 then "res" else s"res$counter"
        counter += 1
      "'" + name
    type Aliases = mutable.LinkedHashMap[Identity[WhenInhabited[InfType]], Str]
    def render(t: InfType, aliases: Aliases, read: Bool)(using DisplayScope): Str = t match
      case w: WhenInhabited[InfType] => aliases.getOrElseUpdate(new Identity(w), {
        val name = fresh()
        val result = render(w.value, aliases, read)
        val arms = w.domain.types.map(t => s"${t.show} <: ⊥")
        clauses += (arms ++ Iterator.single(s"($result) <: $name")).mkString(" ∨ ")
        name
      })
      case p: PolyType => p.quantify:
        val local: Aliases = mutable.LinkedHashMap.empty
        val result = render(p.body, local, read)
        (result, local.valuesIterator.toList)
      // The getter's implicit call carries the read effect. Keep its
      // result and effect under the same method quantifier.
      case PolyFunType(Nil, result, eff, _) if read => field(result, eff, aliases)
      case ArrowType(Nil, result, eff, _) if read => field(result, eff, aliases)
      case f: PolyFunType => showArrow(f.renderArgs(render(_, aliases, false)), render(f.ret, aliases, false), f.eff)
      case t: Type => t.show
    def field(result: InfType, eff: Type, aliases: Aliases)(using DisplayScope): Str =
      if eff === Bot then render(result, aliases, false)
      else
        val value = result match
          case t: Type => t.showAt(TypePrecedence.Atom)
          case _ => s"(${render(result, aliases, false)})"
        s"$value ! ${eff.showAt(TypePrecedence.Atom)}"
    val text = render(body, mutable.LinkedHashMap.empty, getter)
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

