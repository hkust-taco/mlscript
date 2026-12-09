package hkmc2
package semantics

import scala.collection.mutable
import hkmc2.utils.*, shorthands.*
import syntax.Keyword
import hkmc2.Message.MessageContext
import codegen.Erasure

/** Declaration edges are separate from callable shapes: selecting a base declaration must
  * not replace the implementation flow inferred for an ordinary virtual selection.
  */
private[semantics] final class OverrideLinks extends Host[TermSymbol]:
  def showDbg(using DebugPrinter): Str = "overridden members"
  def members(using Erasure): Ls[TermSymbol] = shapes.toList

object Inheritance:
  def hasModifier(d: Definition, keyword: Keyword.Modifier): Bool = hasModifier(d.annotations, keyword)

  /** Whether `annotations`, the annotations of a definition, include the modifier `keyword`. */
  def hasModifier(annotations: Ls[Annot], keyword: Keyword.Modifier): Bool = annotations.exists:
    case Annot.Modifier(kw) => kw == keyword
    case _ => false

  def isAbstract(d: TermDefinition): Bool =
    d.body.isEmpty && !isExternal(d) && !d.tsym.isInstanceOf[ClassCtorSymbol]

  /** A foreign declaration also supplies the implementation of its nested declarations. */
  def isExternal(d: Definition): Bool = d.hasDeclareModifier.nonEmpty || d.match
    case td: TermDefinition => td.owner.exists(_.asDefnSym.defn.exists(isExternal))
    case cd: ClassLikeDef => cd.owner.exists(_.asDefnSym.defn.exists(isExternal))
    case _ => false

  def isOpen(d: TermDefinition): Bool = d.body.isEmpty || hasModifier(d, Keyword.`open`)

  /** Whether other compilation units can extend this class or the class of this object.
    * Exposed open members of extensible definitions need complete signatures.
    */
  def isExtensible(cls: ClassLikeDef): Bool = cls match
    case _: ClassDef => hasModifier(cls, Keyword.`open`) || hasModifier(cls, Keyword.`abstract`)
    case _: ModuleOrObjectDef => (cls.kind is syntax.Obj) && hasModifier(cls, Keyword.`open`)
    case _: PatternDef => false
  
  /** Symbol states identify compilation units, including all blocks of a worksheet. Source
    * locations cannot establish this boundary: generated classes may have no source location,
    * and imported aliases must retain the defining class's unit rather than the alias's unit.
    */
  def validateParent(child: ClassLikeDef, parent: ClassLikeDef, site: Term.New)(using Erasure, Raise): Unit =
    if (parent.sym.getState isnt child.sym.getState) && !isExtensible(parent) then
      val kind = parent.kind.desc
      val modifiers = if parent.kind is syntax.Obj then "'open'" else "'open' or 'abstract'"
      raise(ErrorReport(
        msg"Cannot extend sealed $kind '${parent.sym.nme}' outside its compilation unit" -> site.toLoc ::
          (msg"${kind.capitalize} '${parent.sym.nme}' is defined here; declare it $modifiers to allow external subclasses" -> parent.toLoc) :: Nil,
        source = Diagnostic.Source.Compilation))

  /** The member that all of `targets` denote, if there is one: the most specific definition that each of
    * them is, overrides, or derives from. An ancestor may itself be a target (one receiver overrides a
    * member, another inherits it). Discard less-specific common ancestors, so a chain of overrides is
    * not an ambiguity.
    *
    * Record fields are the same member if they derive from a common declaration: a field and its copies,
    * or the fields of intersections that share a record type, as in `(A & B) | (A & C)`. A field and its
    * copies hold the same values in the same representation, so the field stands for them. Other fields
    * can differ in representation from the declarations that they share: if `A` declares `item: Any` and
    * `B` and `C` declare `item: Int32`, both intersections store an `Int32`, which the declaration of `A`
    * alone does not tell. Their member is then the symbol that stands for one of these targets, whose
    * representation is the join of theirs (see RecordFieldAlternativesSymbol).
    */
  def commonMember(targets: Ls[DefinitionSymbol[?]])(using Erasure, Elaborator.State): Opt[DefinitionSymbol[?]] =
    def ancestors(sym: DefinitionSymbol[?]): Set[DefinitionSymbol[?]] =
      val seen = mutable.Set.empty[DefinitionSymbol[?]]
      def visit(current: DefinitionSymbol[?]): Unit = if seen.add(current) then
        current.overriddenMembers.foreach(visit)
        // A record field that resolution derives from others is the same member as its origins: a record
        // and its copy, or an intersection and its components, share them (see RecordFieldSymbol).
        current match
          case field: RecordFieldSymbol => field.origins.foreach(visit)
          case _ => ()
      visit(sym)
      seen.toSet
    targets.distinct match
      case Nil => N
      case target :: Nil => S(target)
      case distinct @ (first :: rest) =>
        val common = rest.foldLeft(ancestors(first))((acc, sym) => acc intersect ancestors(sym))
        val fields = distinct.collect { case field: RecordFieldSymbol => field.root }
        if common.isEmpty then N
        else if fields.nonEmpty then
          assert(fields.sizeCompare(distinct) == 0, "Record fields only share ancestors with other record fields")
          fields.distinct match
            case field :: Nil => S(field)
            case alternatives => S(summon[Elaborator.State].newResolverState.context.alternativeField(alternatives))
        else common.filterNot(base => common.exists(other => (other isnt base) && ancestors(other)(base))).toList match
          case target :: Nil => S(target)
          case _ => N

  /** The class, object or pattern that `member` defines for the instances of its owner, if it defines one. */
  private def nested(member: BlockMemberSymbol): Opt[ClassLikeDef] = member.asClsLike.flatMap(_.defn)

  /** Whether an instance stores `member` in a public property. A private member has a property of its own,
    * and a type alias has none.
    */
  private def storedPublicly(member: BlockMemberSymbol): Bool =
    codegen.MemberStorage.sourceStorage(member).contains(Visibility.Public)

  /** The member that `find` gives for the nearest ancestor of `cls` that has one. `parentOf` gives the
    * class-like definition that a definition extends, when resolution found one.
    */
  private def inheritedMember(cls: ClassLikeDef, parentOf: ClassLikeDef => Opt[ClassLikeDef])
      (find: ClassLikeDef => Opt[BlockMemberSymbol]): Opt[BlockMemberSymbol] =
    // `seen` stops the search in an inheritance cycle, which erasure reports.
    def search(current: ClassLikeDef, seen: Set[Identity[ClassLikeDef]]): Opt[BlockMemberSymbol] =
      parentOf(current).filterNot(parent => seen(Identity(parent))).flatMap: parent =>
        find(parent).orElse(search(parent, seen + Identity(parent)))
    search(cls, Set.single(Identity(cls)))

  /** The location that a diagnostic shows for the definition of the class member `member`. */
  private def definitionLoc(member: BlockMemberSymbol): Opt[Loc] =
    nested(member).map(_.sym.toLoc).orElse(member.asTrm.map(_.toLoc)).getOrElse(member.toLoc)

  /** Report the member that the object `obj` defines or inherits under the name of the property in which
    * the JavaScript code of an object stores the class of the object (see `codegen.ObjectClass`).
    *
    * The JavaScript constructor of an object defines that property on the object, and the generated code
    * reads it to match against the object and to extend or instantiate its class. A member of the same name
    * cannot share the property: a field would end up holding the class or fail to initialize, and a method
    * would be out of reach behind the property. Only the object has the property, so the same member is valid
    * in a class, including one that extends the object. A private member has a property of its own, which
    * does not conflict.
    *
    * `parentOf` gives the class-like definition that a definition extends, when resolution found one.
    */
  def validateClassProperty(obj: ModuleOrObjectDef, target: CompilationTarget.JS, parentOf: ClassLikeDef => Opt[ClassLikeDef])(using Raise): Unit =
    val name = codegen.ObjectClass.propertyName
    val reason = msg"when compiled to ${target.displayName}: a property of that name holds its class"
    // Source aliases and symbol-keyed methods do not occupy the string property. A nested class-like
    // declaration still uses its named binding when it has a function companion.
    def conflicting(cls: ClassLikeDef): Opt[BlockMemberSymbol] =
      cls.body.members.get(name).filter: member =>
        member.nme == name && storedPublicly(member) && (member.asClsLike.isDefined || MemberKey.symbol(member).isEmpty)
    conflicting(obj) match
      case S(member) => raise(ErrorReport(
        msg"An object cannot have a member named '${name}' ${reason}" -> definitionLoc(member) :: Nil,
        source = Diagnostic.Source.Compilation))
      case N => inheritedMember(obj, parentOf)(conflicting).foreach: base =>
        raise(ErrorReport(
          msg"Object '${obj.sym.nme}' cannot inherit a member named '${name}' ${reason}" -> obj.headerLoc ::
            (msg"Inherited member '${name}' is defined here" -> definitionLoc(base)) :: Nil,
          source = Diagnostic.Source.Compilation))

  /** Report the members of `cls` that conflict with a class, an object or a pattern that an ancestor of `cls`
    * defines for its instances, and the classes, objects and patterns of `cls` that conflict with any member
    * of an ancestor.
    *
    * An instance stores each such nested definition in a property that is named like the definition, and
    * the code of the ancestor reads that property to use the definition. Resolution binds these uses to the
    * definition of the ancestor. A member of the same name in `cls` would replace the property, so the code
    * of the ancestor would run with a definition that resolution did not consider: for example, a method of
    * the ancestor that matches against its pattern `P` would match against the `P` of the subclass. Nested
    * definitions therefore cannot be overridden, and they cannot override the functions and values of an
    * ancestor either, which `validateMember` does not see. Only the members that an instance stores in a
    * public property conflict: a private member has a property of its own, and a type alias has none.
    *
    * `parentOf` gives the class-like definition that a definition extends, when resolution found one.
    */
  def validateNestedDefinitions(cls: ClassLikeDef, parentOf: ClassLikeDef => Opt[ClassLikeDef])(using Raise): Unit =
    cls.body.members.foreach: (name, member) =>
      if storedPublicly(member) then inheritedMember(cls, parentOf)(_.body.members.get(name).filter(storedPublicly)).foreach: base =>
        def fail(message: Message): Unit = raise(ErrorReport(
          (message -> member.toLoc) :: (msg"Inherited member '${name}' is defined here" -> definitionLoc(base)) :: Nil,
          source = Diagnostic.Source.Compilation))
        (nested(base), nested(member)) match
          case (S(_), _) => fail(msg"Cannot override non-open member '${name}'")
          case (N, S(own)) => fail(msg"${own.sym.describeKind.capitalize} '${name}' cannot override an inherited member")
          // `validateMember` checks the functions and values that override functions and values.
          case (N, N) => ()

  /** Whether an override of `inherited` uses a different kind of definition, such as a `fun` overriding
    * a `val`, or a `mut val` overriding a `val`. A value is computed once when its object is constructed,
    * a mutable value can also be reassigned, and a function is evaluated on each access, so a selection
    * typed through the inherited member would assume the wrong evaluation. Functions with different
    * parameter lists, including a function without any overriding one with a parameter list, are
    * rejected by [[codegen.OverrideLayout]]'s parameter list comparison.
    */
  def changesMemberKind(td: TermDefinition, inherited: TermDefinition): Bool = td.k != inherited.k
  
  /** Check only completed edges; an empty list during resolution can still acquire a parent. */
  def validateMember(td: TermDefinition)(using Erasure, Raise): Unit =
    val bases = td.tsym.overriddenMembers
    def fail(message: Message, base: Opt[TermSymbol]): Unit = raise(ErrorReport(
      (message -> td.toLoc) :: base.toList.map(sym => msg"Inherited member '${sym.nme}' is defined here" -> sym.toLoc),
      source = Diagnostic.Source.Compilation))
    if hasModifier(td, Keyword.`override`) && bases.isEmpty then
      fail(msg"Member '${td.tsym.nme}' is marked 'override' but overrides no inherited member", N)
    // Private members are never overridden: a subclass member with the same name is a distinct member.
    if hasModifier(td, Keyword.`open`) && td.owner.isDefined && td.tsym.isExplicitlyPrivate then
      raise(WarningReport(msg"Private member '${td.tsym.nme}' cannot be overridden, so 'open' has no effect" -> td.toLoc :: Nil,
        source = Diagnostic.Source.Compilation))
    bases.foreach: base =>
      base.defn.foreach: inherited =>
        if !isOpen(inherited) then
          fail(msg"Cannot override non-open member '${base.nme}'", S(base))
        else if inherited.body.nonEmpty && !hasModifier(td, Keyword.`override`) then
          fail(msg"Overriding member '${base.nme}' requires the 'override' modifier", S(base))
        if td.tsym.isPrivate then
          fail(msg"Overriding member '${base.nme}' cannot be private", S(base))
        if changesMemberKind(td, inherited) then
          fail(msg"Overriding member '${base.nme}' is a ${td.k.desc}, but the member it overrides is a ${inherited.k.desc}", S(base))
        // Mixing a data property with an inherited accessor changes initialization and freezing behavior.
        if (td.k is syntax.MutVal) && (inherited.k is syntax.MutVal) &&
            td.annotations.exists(_.isInstanceOf[Annot.PlainField]) !=
              inherited.annotations.exists(_.isInstanceOf[Annot.PlainField]) then
          fail(msg"Overriding mutable field '${base.nme}' must preserve the @js.plainField annotation", S(base))
