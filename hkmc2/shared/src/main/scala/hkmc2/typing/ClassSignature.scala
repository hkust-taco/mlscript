package hkmc2
package typing
package logicsub

import scala.collection.mutable
import hkmc2.utils.*, shorthands.*
import semantics.{ClassDef, ModuleOrObjectDef, Param, TermDefinition}
import TypeSimplifier.{Member, Result}

/** Assemble a declaration's constructor and members before simplifying any
  * of their shared variables. The original constructor uses the variables
  * of the class body. Its copy for calls has a different set of binders. */
private[logicsub] object ClassSignature:
  def apply(cls: ClassDef | ModuleOrObjectDef, raw: Bool)(using ctx: InfCtx): Opt[Result] =
    signature(cls, raw).map((ctor, members) => TypeSimplifier.interface(ctor, members))

  private def signature(cls: ClassDef | ModuleOrObjectDef, raw: Bool)(using ctx: InfCtx): Opt[(PolyType, Ls[Member])] =
    for
      sym <- cls.sym.asClsOrMod
      receiver <- ctx.receiver(sym)
      local <- receiver.bodyContext
      ctor <- ctx.constructor(sym).collect { case c: ConstructorScheme => c.original }
    yield collect(cls, ctor, receiver, raw)(using local)

  private def collect(cls: ClassDef | ModuleOrObjectDef, ctor: PolyType, receiver: Receiver, raw: Bool)
      (using ctx: InfCtx): (PolyType, Ls[Member]) =
    val entries = List.newBuilder[Member]
    val fields = mutable.HashSet.empty[FieldLabel]
    val outer = ctor.tvs.toSet
    def add(name: Str, getter: Bool, writable: Bool, signature: Result): Unit =
      val view = if raw then signature else TypeSimplifier.forMember(signature).component
      entries += Member(name, getter, writable, view)

    // Parameter fields have no independent initializer. Their types,
    // including explicit annotations, come from the parameter bindings.
    val lists = cls.paramsOpt.toList ::: cls.auxParams
    lists.foreach(_.allParams.foreach: p =>
      for
        field <- p.fldSym.flatMap(_.asTrm)
        (_, binding) <- ctx.completed(p.sym)
      do
        val label = FieldLabel.of(field)
        fields += label
        add(FieldLabel.display(label), false, p.flags.mut, TypeSimplifier.memberSnapshot(memberValue(binding))(_ => ()))
    )

    def declarations(block: semantics.Term.Blk, prefix: Str): Unit =
      block.stats.foreach:
        case td: TermDefinition if !td.tsym.decl.exists(_.isInstanceOf[Param]) &&
            td.sym.tsym.contains(td.tsym) && td.tsym.defn.forall(_ is td) =>
          ctx.completed(td.sym).foreach: (_, binding) =>
            val label = FieldLabel.of(td.tsym)
            if prefix.isEmpty then fields += label
            val ty = memberValue(binding) match
              case d: DefinitionScheme => if raw then d.signature.raw else d.signature.scheme
              case t => t
            // Variables quantified on selection alone are local to the
            // member. Constructor variables must stay shared across uses.
            val locals = receiver.members.get(td.tsym).toList.flatMap(_.scheme.tvs.filterNot(outer))
            val scheme = if locals.isEmpty then ty else ty match
              case p: PolyType => p.copy(tvs = locals ::: p.tvs)
              case _ => PolyType(locals, N, Nil, ty)
            add(prefix + FieldLabel.display(label), binding.isInstanceOf[Getter], td.k === syntax.MutVal,
              TypeSimplifier.memberSnapshot(scheme)(_ => ()))
        case mod: ModuleOrObjectDef if mod.kind is syntax.Mod =>
          declarations(mod.body.blk, prefix + mod.sym.nme + ".")
        case nested: (ClassDef | ModuleOrObjectDef) =>
          signature(nested, raw).foreach: (constructor, members) =>
            val s = TypeSimplifier.memberSnapshot(constructor)(_ => ())
            add(prefix + nested.sym.nme, false, false, s.copy(members = members))
        case _ => ()
    declarations(cls.body.blk, "")

    // The declared members supply these refinements directly. Preserve
    // inherited refinements whose declarations belong to another class.
    def nominal(t: InfType): InfType = t match
      case f: PolyFunType => f.copy(ret = nominal(f.ret))
      case w: WhenInhabited[InfType] =>
        if w.domain.isEmpty then nominal(w.value) else WhenInhabited(w.domain, nominal(w.value))
      case c: ClassLikeType =>
        c.copy(refinement = c.refinement.filterNot((label, _) =>
          fields(label) || receiver.captures.exists(_.result.sym === label)))
      case other => other
    ctor.copy(body = nominal(ctor.body)) -> entries.result()
