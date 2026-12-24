package hkmc2
package semantics

import scala.collection.mutable
import scala.collection.mutable.Buffer

import hkmc2.utils.*, shorthands.*
import syntax.*
import hkmc2.utils.*

import Elaborator.State
import Tree.Ident
import hkmc2.codegen.{ErasedType, ErasedResult, ErasedCallableSignature, ErasedFuncSignature, ErasedGetterSignature, ErasedValueType, HasDelayedErasedType}
import hkmc2.utils.SymbolSubst
import sourcecode.{FileName, Line}


sealed abstract class MaybeSymbol:
  
  def nme: Str
  
  def showDbg(using DebugPrinter): Str =
    this.showAsPlain

end MaybeSymbol


abstract class Symbol(using ownerState: State) extends MaybeSymbol with Located:
  
  def getState: State = ownerState
  
  val uid: Uid[Symbol] = State.suid.nextUid
  
  def showPlainName(using scp: Scope): hkmc2.document.Document =
    import hkmc2.document.*
    scp.allocateOrGetName(this)(using throw _)
  
  def showName(using scp: Scope, cfg: ShowCfg)(using Raise): Str =
    cfg.shownSymbols += this
    import hkmc2.document.*
    val name = nme
    if cfg.showFlowSymbols
    then s"$name${scp.allocateOrGetName(this).stripPrefix(name)}"
    else name
  
  def prefix: Str = ""
  
  def showPrefix(using Scope, ShowCfg, Raise): Str = prefix
  
  def showFullName(using Scope, ShowCfg, Raise): Str =
    showPrefix + showName
  
  override def toString: Str =
    prefix + nme
  
  private[semantics] val directRefs: mutable.Buffer[Term.Ref] = mutable.Buffer.empty
  def ref(id: Tree.Ident =
    Tree.Ident("") // FIXME hack
  )(using currentState: State): Term.Ref =
    val res = new Term.Ref(this)(id, N).withLocOf(id)
    if currentState is ownerState then directRefs += res
    res
  def refsNumber: Int = directRefs.size
  
  def existsNonModuleful: Bool = this match
    case mod: ModuleOrObjectSymbol => !(mod.tree.k is Mod)
    case mem: BlockMemberSymbol =>
      // Some block member symbols do not correspond to a definition
      // Tree, e.g., val definitions of a data class. So, it is supposed
      // that if there is no tree, then it is not moduleful (because
      // modules do have a tree).
      mem.trees.isEmpty
      || mem.trees.exists:
        case t @ Tree.TypeDef(k = Mod) => false
        case _ => true
    case _ => true
  
  def existsModuleful: Bool = 
    this match
    case mod: ModuleOrObjectSymbol => (mod.tree.k is Mod)
    case mem: BlockMemberSymbol => 
      mem.trees.exists:
        case t @ Tree.TypeDef(k = Mod) => true
        case _ => false
    case _ => false
  
  
  def hasTrmDef: Bool = this match
    case trm: TermSymbol => true
    case mem: BlockMemberSymbol => mem.trmTree.nonEmpty
    case _ => false
  
  def asCls: Opt[ClassSymbol] = this match
    case cls: ClassSymbol => S(cls)
    case mem: BlockMemberSymbol => mem.clsTree.flatMap(_.symbol.asCls)
    case _ => N
  def asModOrObj: Opt[ModuleOrObjectSymbol] = this match
    case mod: ModuleOrObjectSymbol => S(mod)
    case mem: BlockMemberSymbol => mem.modOrObjTree.flatMap(_.symbol.asModOrObj)
    case _ => N
  def asMod: Opt[ModuleOrObjectSymbol] = asModOrObj.filter(_.tree.k is Mod)
  def asObj: Opt[ModuleOrObjectSymbol] = asModOrObj.filter(_.tree.k is Obj)
  def asClsOrMod: Opt[ClassSymbol | ModuleOrObjectSymbol] = asCls orElse asModOrObj
  
  // * This is a hack for that `TermDef` currently doesn't have a symbol. 
  // * So, the symbol is from the `TermDefinition`. 
  def asTrm: Opt[TermSymbol] = this match
    case trm: TermSymbol => S(trm)
    case mem: BlockMemberSymbol => mem.tsym
    case _ => N
  def asPat: Opt[PatternSymbol] = this match
    case pat: PatternSymbol => S(pat)
    case mem: BlockMemberSymbol => mem.patTree.flatMap(_.symbol.asPat)
    case _ => N
  def asAls: Opt[TypeAliasSymbol] = this match
    case cls: TypeAliasSymbol => S(cls)
    case mem: BlockMemberSymbol => mem.alsTree.flatMap(_.symbol.asAls)
    case _ => N
  
  def asClsLike: Opt[ClassSymbol | ModuleOrObjectSymbol | PatternSymbol] =
    (asCls: Opt[ClassSymbol | ModuleOrObjectSymbol | PatternSymbol]) orElse asModOrObj orElse asPat
  /** The type of the values that this pattern matches (see `PatternDef.matchedType`). */
  private[semantics] def asMatchedType: Opt[TypeAliasSymbol] = asPat.flatMap(_.defn).flatMap(_.matchedType).map(_.sym)
  def asTpe: Opt[TypeSymbol] = asCls
    .orElse[TypeSymbol](asObj)
    .orElse[TypeSymbol](asAls)
    .orElse[TypeSymbol](asMatchedType)
    .orElse[TypeSymbol](asMod)
  def asNonModTpe: Opt[TypeSymbol] = asCls
    .orElse[TypeSymbol](asObj)
    .orElse[TypeSymbol](asAls)
  
  def asBlkMember: Opt[BlockMemberSymbol] = this match
    case mem: BlockMemberSymbol => S(mem)
    case mem: DefinitionSymbol[?] => mem.bms
    case _ => N
  
  /** Get the symbol corresponding to the "representative" of a set of overloaded definitions,
    * or the sole definition, if it is not overloaded.
    * We should consider the ordering terms > classes/objects/types > modules, for this purpose. */
  def asPrincipal: Opt[TermSymbol | ClassSymbol | ModuleOrObjectSymbol | TypeAliasSymbol | PatternSymbol] =
    val asTrm: Opt[TermSymbol | ClassSymbol | ModuleOrObjectSymbol | TypeAliasSymbol | PatternSymbol] = this.asTrm
    asTrm orElse
    asCls orElse
    asObj orElse
    asAls orElse
    asPat orElse
    asMod
  
  override def equals(x: Any): Bool = this is x
  override def hashCode: Int = uid.hashCode
  
  def subst(using SymbolSubst): Symbol
  
end Symbol


// * Used, eg, as the Assign receiver of intermediate computations whose result is not used
object NoSymbol extends MaybeSymbol:
  def nme: Str = "‹no symbol›"
  override def toString: Str = nme
type NoSymbol = NoSymbol.type


/** Symbols bound by `Program.imports`.
  *
  * Imports bind member symbols or immutable variable symbols. Compiler-generated
  * prelude/runtime imports use the same immutable bindings as source import aliases.
  */
type ImportSymbol = VarSymbol | BlockMemberSymbol


abstract class FlowSymbol(label: Str)(using State) extends Symbol:
  def nme: Str = label
  def toLoc: Option[Loc] = N // TODO track source trees of flows
  import flow.*
  val outFlows: mutable.Buffer[FlowSymbol] = mutable.Buffer.empty
  val consumers: mutable.Buffer[Consumer] = mutable.Buffer.empty
  val producers: mutable.Buffer[ConcreteProd] = mutable.Buffer.empty

object FlowSymbol:
  
  def apply(label: Str)(using State): FlowSymbol =
    ConcreteFlowSymbol(label)
  
  def app()(using State) =
    // FlowSymbol("‹app-res›")
    // FlowSymbol("@")
    FlowSymbol("app")
  
  def pat()(using State) =
    FlowSymbol("pat")
  
  def neww()(using State) =
    FlowSymbol("new")
  
  def sel(nme: Str)(using State) =
    FlowSymbol(s"⋅$nme")
  def synthSel(nme: Str)(using State) =
    FlowSymbol(s"(⋅)$nme")
  def selProj(nme: Str)(using State) =
    FlowSymbol(s"#⋅$nme")
  
  def memSym(sym: MemberSymbol)(using State) =
    FlowSymbol(sym.nme)
  
  def lds(nme: Str)(using State) =
    FlowSymbol(s"Ɛ⋅$nme")
  
end FlowSymbol

class ConcreteFlowSymbol(label: Str)(using State) extends FlowSymbol(label):
  def subst(using s: SymbolSubst): FlowSymbol = s.mapFlowSym(this)


sealed trait LocalSymbol extends Symbol, ShapeHost

sealed trait NamedSymbol extends Symbol:
  def name: Str
  def id: Ident
  def subst(using s: SymbolSubst): NamedSymbol

class LabelSymbol(val trm: Opt[Term], name: Str = "lbl")(using State) extends LocalSymbol:
  def nme = name
  def subst(using s: SymbolSubst): LabelSymbol = s.mapLabelSym(this)
  def toLoc = trm.flatMap(_.toLoc)
  override def prefix: Str = "label:"

/** Symbol representing a named split (join point) introduced during normalization.
  * The `body` field holds the shared split that this symbol references.
  * The `label` field is set during lowering to the corresponding LabelSymbol. */
class SplitSymbol(val body: Split, name: Str = "split")(using State) extends LocalSymbol:
  var label: Opt[LabelSymbol] = N
  def nme = name
  def subst(using s: SymbolSubst): SplitSymbol = s.mapSplitSym(this)
  def toLoc = body.toLoc
  override def prefix: Str = "split:"

type SimpleRefSymbol = LocalVarSymbol | BuiltinSymbol | LabelSymbol

sealed abstract class LocalVarSymbol(name: Str)(using State) extends FlowSymbol(name) with LocalSymbol:
  self: LocalSymbol => // * using `with LocalSymbol` in the `extends` clause makes Scala think there's a bad override
  var decl: Opt[Declaration] = N
  /** The [[ErasedValueType]] of this variable, or `N` if the erased type is not known. */
  def erasedType: Opt[ErasedValueType]
  /** Whether the binding may be reassigned after initialization. Initializing an immutable
    * binding is allowed. Forwarding an uninitialized value (e.g. as an argument) is not a use;
    * actually using it before initialization is undefined behavior. */
  def mut: Bool
  def subst(using s: SymbolSubst): LocalVarSymbol

/** A temporary variable introduced by elaboration or lowering.
  *
  * An initially unknown `erasedType` may be refined once, in two places:
  * - A temp holding a branching term's result is named before those branches are lowered, so
  *   `Normalization.joinTempType` populates it with the join of their representations once they have all
  *   been seen.
  * - For a temp bound by `LetDecl` or `SimpleSplit.Head.Let`, erasure infers the representation
  *   from the values flowing into the binding (see `SourceDeclarations`).
  */
class TempSymbol(val trm: Opt[Term], initErasedType: Opt[ErasedValueType], dbgNme: Str = "tmp")(using State)
    extends LocalVarSymbol(dbgNme):
  // val nameHints: MutSet[Str] = MutSet.empty // * May be useful later?
  private var _erasedType: Opt[ErasedValueType] = initErasedType
  
  override def toLoc: Option[Loc] = trm.flatMap(_.toLoc)
  override def prefix: Str = "tmp:"
  def mut: Bool = true // TODO: support immutable temporary variables (currently the UPS assigns some)
  override def subst(using s: SymbolSubst): TempSymbol = s.mapTempSym(this)
  
  def erasedType: Opt[ErasedValueType] = _erasedType
  
  /** Refines an unknown erased type, or raises a soft assertion if a known type would be replaced. */
  def erasedType_=(newType: Opt[ErasedValueType])(using Line, FileName, Raise): Unit =
    softAssert(_erasedType.isEmpty, s"Erased type of temporary '$nme' initialized more than once")
    if _erasedType.isEmpty then _erasedType = newType


// * When instantiating forall-qualified TVs, we need to duplicate the information
// * for pretty-printing, but each instantiation should be different from each other
// * i.e., UID should be different
class InstSymbol(val origin: Symbol)(using State) extends LocalSymbol:
  override def nme: Str = origin.nme
  override def toLoc: Option[Loc] = origin.toLoc
  def subst(using sub: SymbolSubst): InstSymbol = sub.mapInstSym(this)

class InfVarSymbol(val origin: Symbol | Term, val hint: Str)(using State) extends LocalSymbol:
  override def nme: Str = origin match
    case x: Symbol => x.nme ++ hint
    case x: Term => hint
  override def toLoc: Option[Loc] = origin.toLoc
  def subst(using s: SymbolSubst): InfVarSymbol = s.mapInfVarSym(this)

/** A named binding. When mut is false, its value is fixed after initialization;
  * imports and lowered immutable vals use this to retain stability through IR rewrites.
  */
class VarSymbol(val id: Ident, val mut: Bool)(using State)
    extends LocalVarSymbol(id.name)
    with HasDelayedErasedType[ErasedValueType]
    with NamedSymbol:
  def this(id: Ident, erasedType: Opt[ErasedValueType], mut: Bool)(using State) =
    this(id, mut)
    this.erasedType = erasedType
  val name: Str = id.name
  /** Alternate source spellings of this binding, populated by `Elaborator.param` when a symbolic
    * suffix is removed from its canonical name (e.g. `foo_+` becomes `foo`, with alias `foo_+`).
    * Elaboration copies these names to generated constructor fields and class-local bindings so
    * their scopes and member lookup retain both spellings. Symbol cloning/refreshing preserves them.
    */
  var sourceAliases: Ls[Str] = Nil
  override def toLoc: Opt[Loc] = id.toLoc
  // override def toString: Str = s"$name@$uid"
  override def subst(using s: SymbolSubst): VarSymbol = s.mapVarSym(this)

/** A source type binder instantiated at a static application site. Its inference
  * host starts empty: the source binder's checking witnesses and subscriptions
  * belong to the generic definition, not to any of its applications.
  *
  * `siteBinders` are the explicit type binders in scope at the instantiation
  * site, or N for a synthesized site with no source scope. The bounds published
  * to an instance are templates written at its site (supplied type arguments,
  * argument shapes observed there), so reading them through a substitution also
  * reads those binders (see NewResolver.closure).
  */
final class TypeParameterInstance(val origin: VarSymbol, val siteBinders: Opt[Set[VarSymbol]])(using State)
    extends VarSymbol(origin.id, mut = origin.mut):
  require(!origin.isInstanceOf[TypeParameterInstance], "Instantiate original type binders only")
  decl = origin.decl

object BuiltinSymbol:
  enum Arity(val paramCount: Opt[Int]):
    case Unary extends Arity(S(1))
    case Binary extends Arity(S(2))
    // `super` forwards the selected constructor's arguments, including spreads.
    case Variadic extends Arity(N)

  /** A compiler-generated string operation. Keep the machine on the callee
    * so inlining and symbol substitution preserve it without interpreting
    * ordinary strings as programs. Only the parser takes an actions tuple.
    */
  final class StringPattern(val program: ups.StringCompiler.Program)(using State)
      extends BuiltinSymbol(
        program match
          case _: ups.StringCompiler.Matcher => "matchString"
          case parser: ups.StringCompiler.Parser => s"parse${parser.mode}String",
        if program.isInstanceOf[ups.StringCompiler.Matcher] then Arity.Unary else Arity.Binary,
        isPure = program.isInstanceOf[ups.StringCompiler.Matcher])

sealed class BuiltinSymbol(val nme: Str, val arity: BuiltinSymbol.Arity, val isPure: Bool)(using State)
    extends Symbol:
  def toLoc: Option[Loc] = N
  override def prefix: Str = "builtin:"
  
  def subst(using sub: SymbolSubst): BuiltinSymbol = sub.mapBuiltInSym(this)
  
  def unary: Bool = arity is BuiltinSymbol.Arity.Unary
  def binary: Bool = arity is BuiltinSymbol.Arity.Binary
  def functionLike: Bool = arity is BuiltinSymbol.Arity.Variadic
  
  lazy val erasedType: ErasedValueType = ErasedType.Function(rsc = S(false))
  
  /** Each operator symbol has one calling convention. Operand types stay unknown because these are
    * dynamic host operations; in particular, arithmetic may produce numbers, strings, or big integers.
    * `super` has no fixed signature: its parameters depend on the constructor being invoked.
    */
  lazy val erasedSignature: Opt[ErasedFuncSignature] = arity.paramCount.map: count =>
    val ret = nme match
      case "!" | "==" | "!=" | "===" | "!==" | "<" | "<=" | ">" | ">=" => S(ErasedType.Bool)
      case "typeof" => S(ErasedType.Str)
      case _ => N
    ErasedFuncSignature.Signature(List(List.fill(count)(N)), ErasedResult.Direct(ret))
  
  // * A basic approximation of builtin operator types
  lazy val signature : semantics.flow.Producer =
    import legacy.Type
    import legacy.Type.*
    val typ = arity.paramCount match
      case S(count) => Fun(args = Tup.mk(List.fill(count)(Top)*), ret = Top, eff = N)
      case N => Bot
    semantics.flow.Producer.Typ(typ)


/** This is the outside-facing symbol associated to a possibly-overloaded
  * definition living in a block – e.g., a module or class.
  * `nameIsMeaningful` is `true` when the name comes from the user's source code;
  *   it is false when the name is a default given by the compiler, such as "lambda" when lifting lambdas. */
class BlockMemberSymbol(val nme: Str, val trees: Ls[TypeOrTermDef], val nameIsMeaningful: Bool = true)(using State)
    extends MemberSymbol:
  
  // * This is a hack for that `TermDef` currently doesn't have a symbol. 
  var tsym: Opt[TermSymbol] = N
  var sourceAliases: Ls[Str] = Nil
  
  private var defnListeners: Buffer[() => Unit] = Buffer.empty
  def complete(): Unit = if defnListeners isnt null then
    val listeners = defnListeners
    // Completion callbacks may request this member again. Publish completion
    // first so reentrant listeners run immediately instead of mutating the queue.
    defnListeners = null // free memory and prevent further listening
    listeners.foreach(_())
  /** Called when all the symbols covered by this BMS are present, with their definitions set. */
  def onComplete(f: () => Unit): Unit =
    if defnListeners is null then
      f()
    else
      defnListeners += f
  
  // For constructor and record fields, trees is empty because the member was
  // synthesized. Use the source location of its TermSymbol to locate diagnostics.
  def toLoc: Option[Loc] = Loc(trees).orElse(tsym.flatMap(_.toLoc))
  
  /** The symbols of the definitions that the source declares under this name. */
  private def declaredSymbols = tsym.toList ::: trees.collect:
    case t: Tree.TypeDef => t.symbol
  /** The symbols of all the definitions of this name: those of `declaredSymbols`, and the type that a
    * pattern declares under its name (see `PatternDef.matchedType`). */
  def symbols = declaredSymbols.flatMap(declared => declared :: declared.asMatchedType.toList)
  
  /** The headers of this symbol's definitions (see `Definition.headerLoc`), spanning from the
    * first to the last when the symbol is overloaded. Diagnostics citing a member as a witness
    * use this rather than `toLoc`, which spans the definitions' whole trees, including their bodies. */
  def headerLoc: Option[Loc] =
    Loc.mk(symbols.iterator.flatMap(_.defn.flatMap(_.headerLoc))).orElse(toLoc)
  def describe: Str =
    // A pattern and the type of its matched values come from one source definition, so the description
    // lists the declared symbols only.
    declaredSymbols match
    case Nil => s"symbol"
    case sym :: Nil => s"${sym.describeKind}"
    case sym1 :: sym2 :: Nil => s"overloaded ${sym1.describeKind} and ${sym2.describeKind}"
    case declared => s"overloaded ${enumerate(declared.map(_.describeKind).ne_!, "and")}"
  
  def clsTree: Opt[Tree.TypeDef] = trees.collectFirst:
    case t: Tree.TypeDef if t.k is Cls => t
  def modOrObjTree: Opt[Tree.TypeDef] = modTree orElse objTree
  def objTree: Opt[Tree.TypeDef] = trees.collectFirst:
    case t: Tree.TypeDef if (t.k is Obj) => t
  def modTree: Opt[Tree.TypeDef] = trees.collectFirst:
    case t: Tree.TypeDef if (t.k is Mod) => t
  def alsTree: Opt[Tree.TypeDef] = trees.collectFirst:
    case t: Tree.TypeDef if t.k is Als => t
  def patTree: Opt[Tree.TypeDef] = trees.collectFirst:
    case t: Tree.TypeDef if t.k is Pat => t
  def trmTree: Opt[Tree.TermDef] = trees.collectFirst:
    case t: Tree.TermDef /* if t.k is  */ => t
  def trmImplTree: Opt[Tree.TermDef] = trees.collectFirst:
    case t: Tree.TermDef if t.rhs.isDefined => t
  
  def isParameterizedMethod: Bool = trmTree.exists(_.isParameterizedMethod)
  
  override def prefix: Str = "member:"
  
  def subst(using sub: SymbolSubst): BlockMemberSymbol = sub.mapBlockMemberSym(this)
  
  // * The flow of this symbol, when interpreted as a term (assuming no disambiguation)
  lazy val flow: FlowSymbol = FlowSymbol(s"flow:$nme")(using getState)
  
end BlockMemberSymbol


sealed abstract class MemberSymbol(using State) extends Symbol:
  def nme: Str
  def subst(using SymbolSubst): MemberSymbol
  
  /** Resolution publishes direct override edges; only resolver subscriptions may observe the
    * growing graph. Erasure/lowering read the completed declaration identities, never value flow.
    * The host uses the same consumer-local copies as other inference publishers on imported code.
    * These edges belong to source declarations and are consumed before/while lowering. MIR
    * symbol refreshing does not copy them: lowered selections already contain their chosen target.
    */
  private[semantics] val overrideLinks: OverrideLinks = new OverrideLinks
  def overriddenMembers(using codegen.Erasure): Ls[TermSymbol] = overrideLinks.members


class TermSymbol(val k: TermDefKind, val owner: Opt[InnerSymbol], val id: Tree.Ident)(using State)
    extends MemberSymbol
    with DefinitionSymbol[TermDefinition]
    with NamedSymbol
:
  // `null` means uninitialized. `N` is an initialized, unknown erasure.
  // Generated functions need this slot only for signature reads before `Define` or `ClsLikeDefn` sets `irDefn`.
  private var assignedErasure: Opt[ErasedValueType | ErasedCallableSignature] = null
  def this(k: TermDefKind, owner: Opt[InnerSymbol], id: Tree.Ident,
      erasure: Opt[ErasedValueType | ErasedCallableSignature])(using State) =
    this(k, owner, id)
    initializeErasure(erasure)
  
  /** Whether the source representation can be read, including an initialized unknown representation. */
  def isErasureReady: Bool = assignedErasure != null
  /** Derived fields compute their representation from their declarations. Only a symbol that owns
    * its representation can receive a value from the erasure pass. */
  protected def ownsErasureSlot: Bool = true
  /** Whether erasure must initialize a representation on this symbol. */
  final def needsErasure: Bool = ownsErasureSlot && assignedErasure == null
  
  private def assigned: Opt[ErasedValueType | ErasedCallableSignature] =
    assert(assignedErasure != null, s"Erasure of '$nme' read before initialization")
    assignedErasure
  
  /** The erased signature that `Erasure` assigned to this source definition, or that its creator assigned to a
    * definition generated in the IR. `N` denotes an initialized unknown erasure; reading this before
    * `initializeErasure` is an error.
    *
    * Stored value definitions use the `ErasedValueType` arm, including function-valued slots whose
    * representation is `Function`. Function definitions use the `ErasedCallableSignature` arm:
    * `ErasedFuncSignature` describes one or more physical parameter lists (including an implicit empty list),
    * while `ErasedGetterSignature` describes getters with no physical parameter list.
    *
    * For a getter, `erasedType` exposes the call result's value type, while the stored signature also
    * records the body's result and wrapper kind. For example, an async getter's body returns `Int`
    * but a read yields `Promise`; retaining only `Promise` would lose the payload representation
    * needed when lowering or cloning the body.
    *
    * Only erasure and lowering, which have the `Erasure` capability, read the source erasure. A pass after lowering
    * can give the definition another signature without giving it another symbol, as when async lowering turns its
    * body into a wrapper that returns a promise; code that works on the IR reads [[irErasure]].
    */
  def sourceErasure(using codegen.Erasure): Opt[ErasedValueType | ErasedCallableSignature] = assigned
  
  /** The erased signature of this definition in the current IR: that of its current IR function definition, if it
    * has one, and otherwise the assigned erasure. Values and declarations without bodies keep their assigned erasure.
    */
  def irErasure: Opt[ErasedValueType | ErasedCallableSignature] = irFunDefn match
    case S(fun) => S(fun.signature.erasure)
    case N => assigned
  final def initializeErasure(value: Opt[ErasedValueType | ErasedCallableSignature]): Unit =
    assert(ownsErasureSlot, s"'$nme' does not own an erasure slot")
    assert(assignedErasure == null, "Erasure initialized more than once")
    assert(value != null, "An initialized erasure cannot be null")
    assignedErasure = value
  
  var sourceAliases: Ls[Str] = Nil
  def nme: Str = id.name
  def name: Str = nme
  
  def toLoc: Option[Loc] = id.toLoc
  override def prefix: Str = s"term:${owner.map(o => s"${o.nme}/").getOrElse("")}"
  override def showPrefix(using Scope, ShowCfg, Raise): Str =
    "term:" + owner.map(_.showName + "/").getOrElse("")
  /** The separately written signature of this member, elaborated in its declaration scope. */
  def termDeclaration: Opt[TermDefinition] = decl.collect { case td: TermDefinition => td }
  def isExplicitlyPrivate: Bool = defn.exists(_.visibility is Visibility.Private)
  def isLetOrParamBinding: Bool = (k is LetBind) || (k is ParamBind)
  def isPrivate: Bool =
    // Note: Top-level definitions have no owner and do not use JS private fields;
    //    They are not directly accessible from other modules in source code,
    //    but are actually exported internally under mangled names.
    //    So, we do not consider them private for the purpose of this check.
    owner.isDefined &&
      // Refreshed IR symbols have no source definition. Their current definition
      // retains visibility, including after a method is copied by the inliner.
      (isLetOrParamBinding || visibility.exists(_ is Visibility.Private))
  
  /** The erased type of what a reference to this term evaluates to in the current IR (see [[irErasure]]).
    *
    * A definition with an [[erasedSignature]] evaluates to a closure the compiler builds, i.e. a first-class
    * `Function`. The signature describes calls to the definition, not the type of that closure.
    */
  def erasedType: Opt[ErasedValueType] = TermSymbol.referenceType(irErasure)
  def sourceErasedType(using codegen.Erasure): Opt[ErasedValueType] = TermSymbol.referenceType(sourceErasure)
  
  /** The erased signature of a `fun` definition with parameter lists in the current IR, or `N` if it has none. */
  def erasedSignature: Opt[ErasedFuncSignature] = TermSymbol.funcSignature(irErasure)
  
  /** The complete result behavior in the current IR. Value slots have a direct result; getters retain
    * their wrapper kind without acquiring a first-class function representation.
    */
  def erasedResult: ErasedResult[ErasedValueType] = TermSymbol.result(irErasure)
  def sourceErasedResult(using codegen.Erasure): ErasedResult[ErasedValueType] = TermSymbol.result(sourceErasure)

  /** The representation seen by a caller in the current IR, including async/generator wrapping. */
  def declaredResultType: Opt[ErasedValueType] = erasedResult.callType
  def sourceDeclaredResultType(using codegen.Erasure): Opt[ErasedValueType] = sourceErasedResult.callType

  def subst(using sub: SymbolSubst): TermSymbol = sub.mapTermSym(this)
  def mayRaiseEffects(using Config) =
    defn.forall(_.mayRaiseEffects)

object TermSymbol:
  def fromFunBms(b: BlockMemberSymbol, owner: Opt[InnerSymbol], erasedSignature: Opt[ErasedFuncSignature])(using State) =
    TermSymbol(syntax.Fun, owner, Tree.Ident(b.nme), erasedSignature)
  
  private def referenceType(erasure: Opt[ErasedValueType | ErasedCallableSignature]): Opt[ErasedValueType] =
    erasure match
    case S(_: ErasedFuncSignature) => S(ErasedType.Function(rsc = S(false)))
    case S(sig: ErasedGetterSignature) => sig.ret
    case S(tpe: ErasedValueType) => S(tpe)
    case N => N
  
  private def funcSignature(erasure: Opt[ErasedValueType | ErasedCallableSignature]): Opt[ErasedFuncSignature] =
    erasure match
    case S(sig: ErasedFuncSignature) => S(sig)
    case S(_: ErasedValueType | _: ErasedGetterSignature) | N => N
  
  private def result(erasure: Opt[ErasedValueType | ErasedCallableSignature]): ErasedResult[ErasedValueType] =
    erasure match
    case S(sig: ErasedCallableSignature) => sig.result
    case S(tpe: ErasedValueType) => ErasedResult.Direct(S(tpe))
    case N => ErasedResult.Direct(N)


/** Represents the companion constructor function of parameterized classes,
  * which is the one that is accessed on plain `C` references for a definition like `class C(...)`.
  * Note that the owner of this function is NOT the class; it is the same as the class's own owner. */
class ClassCtorSymbol(
  override val k: syntax.Fun.type,
  override val owner: Opt[InnerSymbol],
  val associatedCls: ClassSymbol,
)(using State) extends TermSymbol(k, owner, associatedCls.id):
  // Constructor functions occupy the class binding, not a private method slot.
  // MemberStorage determines that binding's runtime privacy from the class and module.
  // Their source accessibility is checked through the class and its constructor modifiers.
  override def isPrivate: Bool = false
  override def subst(using sub: SymbolSubst): ClassCtorSymbol = sub.mapClassCtorSym(this)
  override def mayRaiseEffects(using Config) =
    super.mayRaiseEffects || config.checkInstantiateEffect

/** The definition symbol of a record field: a property of the records that a record literal creates, or of the
  * records that a record type describes. `mutable` tells whether the field can be assigned through such a record,
  * and `origin` how the record or the record type comes to have the field.
  *
  * A spread copies a field without converting its value. The copy shares the original field's representation,
  * which erasure infers from the values of the field and from those assigned to its copies (see
  * codegen.Erasure.observations). A field shared by intersected record types must satisfy every declaration,
  * so its erasure is the intersection of their erasures. A selection that reads one of several fields has
  * the join of their erasures, through a target that is no field itself (see RecordFieldAlternativesSymbol).
  */
final class RecordFieldSymbol(id: Tree.Ident, val mutable: Bool, val origin: RecordFieldSymbol.Origin)(using State)
    extends TermSymbol(syntax.RecordField, N, id):
  import RecordFieldSymbol.Origin
  def member: BlockMemberSymbol = defn.get.bsym
  /** The fields that this one derives from, if resolution created it. */
  def origins: Ls[RecordFieldSymbol] = origin match
    case Origin.Declared => Nil
    case Origin.Copied(field) => field :: Nil
    case Origin.Merged(fields) => fields
  /** The declared field whose values a copy holds, and the field itself if it is no copy. */
  def root: RecordFieldSymbol = origin match
    case Origin.Copied(field) => field.root
    case Origin.Declared | _: Origin.Merged => this
  /** Whether a record that has this field holds the same value in it for as long as the record exists.
    * This is the case of the fields of a record literal that does not make them mutable, including its copies of
    * the fields of the records that it spreads. A field of a record type gives no such guarantee, even when the
    * type does not allow assigning it: `{ x: T }` also describes the records that have `x` mutable and the
    * instances of the classes that declare a `mut val x`, which other references can assign. */
  def isImmutableStorage: Bool = !mutable && origin.match
    // Only a record literal gives a field that it declares an initializer (see RcdField.source).
    case Origin.Declared => defn.exists(_.body.isDefined)
    // A spread copies the field into the record literal that contains it.
    case _: Origin.Copied => true
    case _: Origin.Merged => false
  override protected def ownsErasureSlot: Bool = origin == Origin.Declared
  override def isErasureReady: Bool = origin match
    case Origin.Declared => super.isErasureReady
    case Origin.Copied(field) => field.isErasureReady
    case Origin.Merged(fields) => fields.forall(_.isErasureReady)
  private def fieldErasure(declared: => Opt[ErasedValueType | ErasedCallableSignature])
      (read: RecordFieldSymbol => Opt[ErasedValueType]): Opt[ErasedValueType | ErasedCallableSignature] = origin match
    case Origin.Declared => declared
    case Origin.Copied(field) => read(field)
    case Origin.Merged(fields) => S(ErasedType.Intersection(fields.map(read(_).getOrElse(ErasedType.Unknown))))
  override def sourceErasure(using codegen.Erasure): Opt[ErasedValueType | ErasedCallableSignature] =
    fieldErasure(super.sourceErasure)(_.sourceErasedType)
  override def irErasure: Opt[ErasedValueType | ErasedCallableSignature] =
    fieldErasure(super.irErasure)(_.erasedType)

object RecordFieldSymbol:
  /** How a record or a record type comes to have a field. */
  enum Origin:
    /** A record literal or a record type declares the field. */
    case Declared
    /** A record that spreads another one has the field as its own copy of `field`, which the other record has.
      * `mut {...r}` can thus assign a field that `r` has immutable, and `{...r}` cannot assign a field that `r`
      * has mutable. */
    case Copied(field: RecordFieldSymbol)(val spreadLoc: Opt[Loc])
    /** The declarations of this key in the intersected record types, in source traversal order for diagnostics.
      * Each distinct declaration contributes its erasure and any of them can make the field mutable. */
    case Merged(fields: Ls[RecordFieldSymbol])

/** The target of a selection that reads the field of a record that has one of several `fields`, which are the
  * same member (see Inheritance.commonMember). Resolution follows such records separately, and lowering
  * creates this symbol to give the selection one target. The selection reads the value of whichever of
  * these fields the record has, so its erasure is the join of theirs.
  *
  * This is the field of no record and of no record type, hence no RecordFieldSymbol: no member lookup
  * finds it. No field is thus a copy of it or derives from it, and no selection has it among the targets
  * that resolution records, from which lowering computes it.
  */
final class RecordFieldAlternativesSymbol(val fields: Ls[RecordFieldSymbol])(using State)
    extends TermSymbol(syntax.RecordField, N, new Tree.Ident(fields.head.nme)):
  require(fields.sizeIs >= 2, "Alternatives stand for several fields")
  override protected def ownsErasureSlot: Bool = false
  override def isErasureReady: Bool = fields.forall(_.isErasureReady)
  // Unknown is one of the joined representations: it has no common representation with an unboxed primitive.
  private def joined(read: RecordFieldSymbol => Opt[ErasedValueType]): Opt[ErasedValueType] =
    S(ErasedType.Union.mk(fields.map(read(_).getOrElse(ErasedType.Unknown))))
  override def sourceErasure(using codegen.Erasure): Opt[ErasedValueType | ErasedCallableSignature] =
    joined(_.sourceErasedType)
  override def irErasure: Opt[ErasedValueType | ErasedCallableSignature] = joined(_.erasedType)


sealed trait CtorSymbol extends Symbol:
  def nme: Str
  def subst(using sub: SymbolSubst): CtorSymbol = sub.mapCtorSym(this)

case class Extr(isTop: Bool)(using State) extends CtorSymbol:
  def nme: Str = if isTop then "Top" else "Bot"
  def toLoc: Option[Loc] = N
  override def toString: Str = nme

sealed abstract case class LitSymbol(lit: Literal)(using State) extends CtorSymbol:
  def nme: Str = lit.idStr
  def toLoc: Option[Loc] = lit.toLoc
  override def prefix: Str = "lit:"
object LitSymbol:
  def apply(lit: Literal)(using State): LitSymbol =
    State.literalSymbols.getOrElseUpdate(lit, new LitSymbol(lit){})


/** A TypeSymbol that is not an alias. */
type BaseTypeSymbol = ClassSymbol | ModuleOrObjectSymbol

type TypeSymbol = BaseTypeSymbol | TypeAliasSymbol

/**
  * ErrorSymbol is a placeholder symbol denoting error (during symbol
  * resolution in the elaborator / resolver). This helps prevent the
  * same error from throwing multiple times.
  */
case class ErrorSymbol(val nme: Str, tree: Tree)(using State) extends MemberSymbol:
  override def toLoc: Option[Loc] = tree.toLoc
  override def subst(using sub: SymbolSubst): ErrorSymbol = sub.mapErrorSym(this)
  override def prefix: Str = "error:"

sealed trait ClassLikeSymbol extends IdentifiedSymbol:
  self: MemberSymbol & DefinitionSymbol[? <: ClassDef | ModuleOrObjectDef] =>
  def defn: Opt[ClassLikeDef]
  val tree: Tree.TypeDef
  def subst(using sub: SymbolSubst): ClassLikeSymbol

  /** Published by erasure before class bodies are lowered, including for external declarations.
    * Full IR class definitions attach companion modules to their containing class and refresh
    * these headers when rewritten, just as they own `irDefn`.
    * Keeping the header separately is necessary for forward parents and declarations without
    * executable bodies; consumers must not reconstruct it from semantic terms.
    */
  var irClassHeader: Opt[codegen.ClassHeader] = N
  def irTermCompanion: Opt[TermSymbol] = irClassHeader.flatMap(_.termCompanion)

  /** Provided by [[DefinitionSymbol.bms]], which the self type does not expose to clients. */
  def bms: Opt[BlockMemberSymbol]
  /** The innermost class-like definition containing this one, read like [[DefinitionSymbol.bms]]:
    * lifting can move a class to another owner. */
  def owner: Opt[InnerSymbol] = irClsLikeDefn.fold(this.defn.flatMap(_.owner))(_.owner)


type AnyDefinitionSymbol = DefinitionSymbol[?]

/** Symbols that own a class, module, object, or pattern body; excludes the synthetic top-level receiver. */
type ClassLikeDefSymbol = ClassSymbol | ModuleOrObjectSymbol | PatternSymbol

/**
 * A symbol for entities with a definition.
 *
 * This is different from `MemberSymbol` because `BlockMemberSymbol` extends `MemberSymbol`, and its
 * definition is ambiguous in the sense that a `BlockMemberSymbol` corresponds to multiple
 * overloaded definitions. In contrast, a `DefinitionSymbol` corresponds to only one specific
 * definition.
 */
sealed trait DefinitionSymbol[Defn <: Definition] extends MemberSymbol:
  
  private var _defn: Opt[Defn] = N
  def defn: Opt[Defn] = _defn
  /** Deliver the definition once its body has been elaborated, including to an observer of a forward reference. */
  private[semantics] def whenDefined(f: Defn => Unit): Unit = _defn match
    case S(defn) => f(defn)
    case N => defnListeners += f
  def defn_=(d: S[Defn]): Unit =
    require(_defn.isEmpty, s"Cannot reassign defn of ${this} from ${_defn} to ${d}")
    _defn = d
    defnListeners.foreach(_(d.value))
    defnListeners = null // free memory and prevent further listening
  
  // A term member can have a separate signature, or originate from a constructor parameter.
  // Publishing its declaration does not complete the member or notify definition listeners.
  var decl: Opt[Declaration] = N
  
  // * The following accessors read the current IR definition, which owns this symbol once lowering
  // * or a later rewrite has produced it (see `irDefn`), and otherwise the source definition: before
  // * lowering, and for external declarations, which have no IR definition.
  
  def bms: Opt[BlockMemberSymbol] =
    // Lifted captures and handlers can use classes created directly in IR.
    // Such classes have no source definition from which to obtain a binding.
    irDefn.fold(defn.map(_.bsym))(_.sym |> some)
  
  def annotations: Opt[Ls[Annot]] = irDefn.fold(defn.map(_.annotations))(_.annotations |> some)
  
  def visibility: Opt[Visibility] = irDefn.fold(defn.map(_.visibility))(_.visibility |> some)
  
  private var defnListeners: Buffer[Defn => Unit] = Buffer.empty
  
  // * Although the IR is immutable,
  // * we consider that a given symbol is *owned* by the IR Defn node that defines it.
  var irDefn: Opt[codegen.Defn] = N
  def irFunDefn: Opt[codegen.FunDefn] = irDefn.collectFirst:
    case fd: codegen.FunDefn => fd
  def irClsLikeDefn: Opt[codegen.ClsLikeDefn] = irDefn.collectFirst:
    case cd: codegen.ClsLikeDefn => cd
  
  /** Whether we know it's pure when selected (eg getters are not always pure). */
  def isAccessPure: Bool =
    this match
    case _: ModuleOrObjectSymbol => true
    case _ =>
      defn.exists:
        case d: ClassDef => true
        case TermDefinition(k = syntax.MutVal) => false
        case TermDefinition(k = _: syntax.ValLike) => true
        // References to functions are only guaranteed to be pure when the functions have parameter lists
        case d @ TermDefinition(k = syntax.Fun) => d.physicalParams.nonEmpty || !d.mayRaiseEffects
        case _ => false
  
  def subst(using sub: SymbolSubst): DefinitionSymbol[Defn]
  
  def describeKind: Str =
    this match
    case sym: ClassSymbol => s"class"
    case sym: ModuleOrObjectSymbol => if sym.tree.k is Mod then "module" else "object"
    case sym: TypeAliasSymbol => "type alias"
    case sym: PatternSymbol => "pattern"
    case sym: TermSymbol => sym.k.desc
  
end DefinitionSymbol

/** Symbols denoting receivers in semantic terms and IR. Unlike inner receivers,
  * the global object has no class-like definition, private scope, or captured-this proxy. */
sealed trait ThisSymbol extends Symbol:
  def subst(using SymbolSubst): ThisSymbol

/** This is the symbol associated to specific definitions.
  * One overloaded `BlockMemberSymbol` may correspond to multiple `InnerSymbol`s
  * A `Ref(_: InnerSymbol)` represents a `this`-like reference to the current object. */
  // TODO prevent from appearing in Ref
sealed trait InnerSymbol(using State) extends ThisSymbol, ShapePublisher:
  // Ideally, InnerSymbol should extend DefinitionSymbol, but that requires us to specify the type
  // parameter to all occurrences of InnerSymbol. So, we use a self-type annotation instead to
  // ensure that any implementation of InnerSymbol is also a DefinitionSymbol.
  self: DefinitionSymbol[? <: ClassLikeDef] =>
  val privatesScope: Scope = Scope.empty(Scope.Cfg.default) // * Scope for private members of this symbol
  /** The IR class containing this owner's members, shared by instance and static receivers.
    * This is needed because in the IR,
    * a module actually stores its members as static members of its companion class. */
  def irClassContainer: InnerSymbol =
    asClsOrMod.flatMap(_.irClassHeader.flatMap(_.companionClass)).getOrElse(this)
  // TODO(Derppening): Can we meaningfully infer the erased type of `this` from the definition?
  val thisProxy: TempSymbol = TempSymbol(N, initErasedType = N, s"this$$$nme")
  def subst(using SymbolSubst): InnerSymbol
  /** Provided by [[DefinitionSymbol.bms]], which the self type does not expose to clients. */
  def bms: Opt[BlockMemberSymbol]
  def asDefnSym: DefinitionSymbol[? <: ClassLikeDef] & InnerSymbol = this match
    case d: DefinitionSymbol[? <: ClassLikeDef] => d

trait IdentifiedSymbol extends Symbol:
  val id: Tree.Ident

class ClassSymbol(val tree: Tree.TypeDef, val id: Tree.Ident)(using State)
    extends MemberSymbol
    with ClassLikeSymbol
    with CtorSymbol
    with DefinitionSymbol[ClassDef]
    with InnerSymbol
    with NamedSymbol:

  def name: Str = nme
  def nme = id.name
  def toLoc: Option[Loc] = id.toLoc // TODO track source tree of classe here
  override def prefix: Str = "class:"
  /** Compute the arity. */
  def arity: Int = tree.paramLists.headOption.fold(0)(_.fields.length)
  
  /** The fields of the first parameter list in the class header, in positional pattern order.
    * `class C` has no primary list (`N`), even with auxiliary constructor parameters.
    * `class C()` has an empty primary list (`S(Nil)`).
    */
  lazy val destructuredFields: Opt[Ls[TermSymbol]] =
    defn.getOrElse(lastWords(s"Pattern matching requires the elaborated definition of $nme")) match
      case cls: ClassDef.Parameterized => S(cls.primaryFields)
      case _: ClassDef.Plain => N
  
  override def subst(using sub: SymbolSubst): ClassSymbol = sub.mapClsSym(this)

class ModuleOrObjectSymbol(val tree: Tree.TypeDef, val id: Tree.Ident)(using State)
    extends MemberSymbol
    with ClassLikeSymbol
    with CtorSymbol
    with DefinitionSymbol[ModuleOrObjectDef]
    with InnerSymbol
    with NamedSymbol:

  /** The [[ErasedValueType]] of this module or object. */
  val erasedType: Opt[ErasedValueType] = S(ErasedType.ValueLike(rsc = S(false), this))
  
  def name: Str = nme
  def nme = id.name
  def toLoc: Option[Loc] = id.toLoc // TODO track source tree of module here
  override def prefix: Str =
    if tree.k is Obj then "object:"
    else "module:"

  override def subst(using sub: SymbolSubst): ModuleOrObjectSymbol = sub.mapModuleSym(this)

class TypeAliasSymbol(val id: Tree.Ident)(using State)
    extends MemberSymbol
    with DefinitionSymbol[TypeDef]:
  
  def nme = id.name
  def toLoc: Option[Loc] = id.toLoc // TODO track source tree of type alias here
  override def prefix: Str = "type:"

  def subst(using sub: SymbolSubst): TypeAliasSymbol = sub.mapTypeAliasSym(this)

class PatternSymbol(val id: Tree.Ident, val params: Opt[Tree.Tup], val body: Tree)(using State)
    extends MemberSymbol
    with CtorSymbol
    with DefinitionSymbol[PatternDef]
    with InnerSymbol:
  def nme = id.name
  def toLoc: Option[Loc] = id.toLoc // TODO track source tree of pattern here
  override def prefix: Str = "pattern:"

  /** The fixed-point analysis shared by this definition and its `@compile` match sites. */
  var fixedPointPlan: Opt[ups.FixedPointCompiler.Plan] = N

  /** A method that lowering generates for the definition of this pattern (see `ups.SplitCompiler.compilePattern`).
    * It takes the pattern objects that the pattern parameters of the definition stand for, followed by the
    * value to match, and returns a match result.
    *
    * A match against this pattern calls the method, in the compilation unit of the definition and in those
    * that import it. The symbols of the method therefore exist as soon as the pattern has a symbol: `member` is
    * the member under which the class of the pattern defines the method, and `term` is the definition symbol
    * that a match selects. Erasure assigns the signature of `term` when it erases the definition of the pattern.
    */
  final class Method(name: Str):
    val member: BlockMemberSymbol = BlockMemberSymbol(name, Nil)
    val term: TermSymbol = TermSymbol(syntax.Fun, S(PatternSymbol.this), Tree.Ident(name))
    member.tsym = S(term)

    /** A symbol-keyed entry point for nested matches. It takes the same arguments
      * as the public method. It returns a MatchSuccess with a suspended output
      * on success and false on failure. */
    lazy val deferred: Method = Method(name + "$match")
  /** The method that matches a whole value against this pattern. */
  val unapply: Method = Method("unapply")
  /** The method that matches a prefix of a string against this pattern. */
  val unapplyStringPrefix: Method = Method("unapplyStringPrefix")

  override def subst(using sub: SymbolSubst): PatternSymbol = sub.mapPatSym(this)

class TopLevelSymbol(blockNme: Str)(using State)
    extends ThisSymbol:
  def nme = blockNme
  def toLoc: Option[Loc] = N
  override def prefix: Str = "globalThis:"
  
  def subst(using sub: SymbolSubst): TopLevelSymbol = sub.mapTopLevelSym(this)
