package hkmc2
package typing
package logicsub

import hkmc2.utils.*, shorthands.*
import semantics.{ClassDef, ModuleOrObjectDef, Param, TermDefinition}
import TypeSimplifier.{Heading, Member, Result}

/** Assemble a declaration's constructor and members before simplifying any
  * of their shared variables. The original constructor uses the variables
  * of the class body. Its copy for calls has a different set of binders. */
private[logicsub] object ClassSignature:
  def apply(cls: ClassDef | ModuleOrObjectDef, raw: Bool)(using InfCtx): Ls[Member] =
    signatures(cls, "", raw, nested = false)

  private def signatures(cls: ClassDef | ModuleOrObjectDef, prefix: Str, raw: Bool, nested: Bool)
      (using ctx: InfCtx): Ls[Member] =
    val name = prefix + cls.sym.nme
    val constructor = for
      sym <- cls.sym.asClsOrMod
      receiver <- ctx.receiver(sym)
      local <- receiver.bodyContext
      ctor <- ctx.constructor(sym).collect { case c: ConstructorScheme => c.original }
    yield
      val entries = collect(cls, ctor, receiver, raw)(using local)
      val signature = if nested then TypeSimplifier.memberSnapshot(ctor)(_ => ()).copy(members = entries)
        else TypeSimplifier.interface(ctor, entries)
      // A body-only constructor also has a symbol, but the elaborator only
      // binds it in the term namespace for a primary parameter list.
      val callable = cls.ctorSym.exists(c => cls.bsym.tsym.contains(c))
      Member(Heading(s"class $name", Option.when(callable)(s"fun $name")), false, false, signature)

    // Initialization has already instantiated the constructor. Use that
    // binding, including subsequent writes and aliases in this block.
    val singleton = cls match
      case obj: ModuleOrObjectDef => ctx.completed(obj.bsym).map: (_, binding) =>
        val value = memberValue(binding)
        val signature = if nested then TypeSimplifier.memberSnapshot(value)(_ => ()) else TypeSimplifier.snapshot(value)
        Member(Heading(s"object $name", N), false, false, signature)
      case _ => N
    constructor.toList ::: singleton.toList

  private def collect(cls: ClassDef | ModuleOrObjectDef, ctor: PolyType, receiver: Receiver, raw: Bool)
      (using ctx: InfCtx): Ls[Member] =
    val entries = List.newBuilder[Member]
    val outer = ctor.tvs.toSet
    def add(member: Member): Unit =
      // A monomorphic component has no local variables or bounds to
      // simplify. Its uses participate directly in the enclosing pass.
      val s = member.signature
      if raw || !s.body.isInstanceOf[PolyType] && s.bounds.isEmpty then entries += member
      else entries += member.copy(signature = TypeSimplifier.forMember(s).component)

    def term(name: Str, kind: syntax.TermDefKind, getter: Bool, ty: InfType): Unit =
      add(Member(Heading(s"${kind.str} $name", N), getter, kind === syntax.MutVal,
        TypeSimplifier.memberSnapshot(ty)(_ => ())))

    // Parameter fields have no independent initializer. Their types,
    // including explicit annotations, come from the parameter bindings.
    val lists = cls.paramsOpt.toList ::: cls.auxParams
    lists.foreach(_.allParams.foreach: p =>
      for
        field <- p.fldSym.flatMap(_.asTrm)
        (_, binding) <- ctx.completed(p.sym)
      do
        val kind = if p.flags.mut then syntax.MutVal else syntax.ImmutVal
        term(FieldLabel.display(FieldLabel.of(field)), kind, false, memberValue(binding))
    )

    def declarations(block: semantics.Term.Blk, prefix: Str): Unit =
      block.stats.foreach:
        case td: TermDefinition if !td.tsym.decl.exists(_.isInstanceOf[Param]) &&
            td.sym.tsym.contains(td.tsym) && td.tsym.defn.forall(_ is td) =>
          ctx.completed(td.sym).foreach: (_, binding) =>
            val label = FieldLabel.of(td.tsym)
            val ty = memberValue(binding) match
              case d: DefinitionScheme => if raw then d.signature.raw else d.signature.scheme
              case t => t
            // Variables quantified on selection alone are local to the
            // member. Constructor variables must stay shared across uses.
            val locals = receiver.members.get(td.tsym).toList.flatMap(_.scheme.tvs.filterNot(outer))
            val scheme = if locals.isEmpty then ty else ty match
              case p: PolyType => p.copy(tvs = locals ::: p.tvs)
              case _ => PolyType(locals, N, Nil, ty)
            term(prefix + FieldLabel.display(label), td.k, binding.isInstanceOf[Getter], scheme)
        case mod: ModuleOrObjectDef if mod.kind is syntax.Mod =>
          declarations(mod.body.blk, prefix + mod.sym.nme + ".")
        case nested: (ClassDef | ModuleOrObjectDef) =>
          signatures(nested, prefix, raw, nested = true).foreach(add)
        case _ => ()
    declarations(cls.body.blk, "")
    entries.result()
