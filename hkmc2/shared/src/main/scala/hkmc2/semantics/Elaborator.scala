package hkmc2
package semantics


import scala.collection.mutable
import scala.annotation.tailrec
import scala.language.implicitConversions

import hkmc2.utils.*, shorthands.*
import utils.TraceLogger

import syntax.*
import Tree.*
import BracketKind.*
import Term.{ Blk, Rcd }
import hkmc2.Message.MessageContext

import Keyword.{`and`, `case`, `do`, `else`, `if`, `is`, `let`, `or`, `set`, `then`, `while`, `when`}
import hkmc2.utils.Scope
import SimpleSplit.*
import ucs.{error, unapply}


object Elaborator:
  
  val binaryOps = Set(
    ",", // * Not currently used directly; but `;` (below) maps to it
    "+", "-", "*", "/", "%",
    "==", "!=", "<", "<=", ">", ">=",
    "===", "!==",
    "&&", "||")
  val unaryOps = Set("-", "+", "!", "~", "typeof", "yield", "yield*")
  val anyOps = Set("super")
  val impureOps = Set("super", "yield", "yield*")
  val builtins = binaryOps ++ unaryOps ++ anyOps
  val aliasOps = Map(
    ";" -> ",",
    "+." -> "+",
    "-." -> "-",
    "*." -> "*",
    "/." -> "/")
  private val builtinBinOps = aliasOps ++ (binaryOps.map: op =>
    op -> op).toMap

  val reservedNames = binaryOps.toSet ++ aliasOps.keySet + "NaN" + "Infinity"
  
  // TODO: rename to ScopeKind?
  enum OuterCtx:
    case Function(returnHandlerSymbol: TempSymbol, sym: Opt[DefinitionSymbol[?]])(val isGenerator: Bool, val isAsync: Bool)
    case InnerScope(innerSymbol: InnerSymbol)
    case LocalScope(nameHint: Str, isTopLevel: Bool)
    case LambdaOrHandlerBlock
    case NonReturnContext(sym: Opt[DefinitionSymbol[?]])
    
    def showDbg: Str = this match
      case Function(retSym, sym) => s"fun:${retSym.nme}${sym.fold("")(s => s"‹${s}›")}"
      case InnerScope(inner) => inner.toString
      case LocalScope(nameHint = hint) => hint
      case LambdaOrHandlerBlock => "LambdaOrHandlerBlock"
      case NonReturnContext(sym) => s"NonReturnContext(${sym})"
    
    /** Functions and instantiated class bodies cross lexical resolution boundaries.
      * Function's NonReturnContext already supplies its boundary, so Function must
      * not introduce it again. Modules have no per-instance boundary. Type aliases
      * substitute types without entering any value activation.
      * An object and its subclasses each run the object's body on their own receiver.
      * In C's method, referring to the outer C constructor crosses the old instance
      * boundary too. That capture cancels the old instance exit when the method's
      * result is consumed; the fresh constructor exit belongs to the new instance.
      * A pattern definition matches each of its inputs in an activation of its own, like a
      * function applied to this input (see `NewResolver.checkPatternDefinition`).
      */
    def resolutionBoundary: Opt[AnyDefinitionSymbol] = this match
      case NonReturnContext(S(_: TypeAliasSymbol)) => N
      case NonReturnContext(sym) => sym
      case InnerScope(sym: ClassSymbol) => S(sym)
      case InnerScope(sym: ModuleOrObjectSymbol) if sym.tree.k is syntax.Obj => S(sym)
      case InnerScope(sym: PatternSymbol) => S(sym)
      case _ => N
    
    def inner: Opt[InnerSymbol] = this match
      case InnerScope(inner) => S(inner)
      case _ => N
  
  /** An elaborated signature, parsed into the chain of function types it describes. */
  enum Sig:
    /** A possibly-quantified function type `params -> ret`, together with the resource modifiers written around it
      * (outermost first).
      */
    case Arrow(tpe: Term, mods: Ls[Term], params: Term, ret: Sig)
    /** Anything else, including a resource-modified type that is not a function type. */
    case Result(tpe: Term)
    
    /** The signature as written, including its quantifiers and resource modifiers. */
    val tpe: Term
    
    /** Remove a definition's quantifiers and its `count` consumed arrows, retaining modifiers on its result.
      * Also returns the resource modifiers written around the consumed arrows.
      * The result after the last consumed arrow stays intact, quantifiers included.
      */
    def stripParams(count: Int): (Term, Ls[Term]) = this match
      case Arrow(_, mods, _, ret) if count == 1 => (ret.tpe, mods)
      case Arrow(_, mods, _, ret) if count > 1 =>
        val (result, retMods) = ret.stripParams(count - 1)
        (result, mods ::: retMods)
      case _ => tpe match
        // A standalone signature quantifies the definition even when it is by-name. Leaving
        // these binders on its result would instantiate a fresh scheme on each later call.
        case Term.Forall(_, _, body) => Sig.parse(body).stripParams(0)
        case _ => (tpe, Nil)
  
  object Sig:
    def parse(sign: Term): Sig =
      def go(t: Term, mods: Ls[Term]): Sig = t match
        case Term.Forall(_, _, body) => go(body, mods)
        case Term.Capture(base, _) => go(base, mods)
        case mod @ Term.Annotated(Annot.Resource(_), target) => go(target, mods :+ mod)
        case Term.FunTy(params, ret, _) => Sig.Arrow(sign, mods, params, parse(ret))
        case _ => Sig.Result(sign)
      go(sign, Nil)
  
  /** Label metadata threaded through elaboration. */
  final case class LabelBinding(
      labelSymbol: LabelSymbol,
      resultSymbol: TempSymbol,
      nonLocalHandlerSymbol: TempSymbol,
      nonLocalBreakMethodMarker: TempSymbol,
      nonLocalContinueMethodMarker: TempSymbol,
  )
  
  /** Result of label lookup:
    * - `Found`: label is in direct lexical scope
    * - `AcrossBoundary`: label exists but crossing function/lambda/handler boundaries is required
    * - `NotFound`: no such label
    */
  enum LabelLookup:
    case Found(binding: LabelBinding)
    case AcrossBoundary(binding: LabelBinding)
    case NotFound
  
  enum ReturnHandler:
    case Required(handler: TempSymbol)
    case Direct
    case NotInFunction
    case Forbidden
  
  /** Context used to keep track of underscores representing lambda shorthands, eg in `_ + 1`. */
  // TODO later: use TempSymbol instead of VarSymbol? (currently, trying that creates lot of problems)
  class UnderCtx(val unders: Opt[mutable.ArrayBuffer[VarSymbol]])
  object UnderCtx:
    /** The context of terms that do not delimit implicit lambdas, where `_` placeholders are illegal. */
    val none: UnderCtx = UnderCtx(N)
  
  case class Ctx(
      // Copies that update names preserve lexical identity; only nest creates a scope.
      scope: SrcScope,
      parent: Opt[Ctx],
      env: Map[Str, Ctx.Elem],
      mode: Mode,
      labels: Map[LabelSymbol, LabelBinding],
      wildcardImports: Ls[Ctx.WildcardSource],
  ):
    
    override def toString: Str = s"${parent.fold("")(_.toString+"/")}${outer.showDbg}"
    
    def outer: OuterCtx = scope.outer

    def isTopLevel: Bool = outer match
      case scope: OuterCtx.LocalScope => scope.isTopLevel
      case _ => false

    /** A nominal member can refer to enclosing binders even when its own
      * signature does not mention them, for example through a local type alias.
      */
    lazy val typeBinders: Set[VarSymbol] = parent.fold(Set.empty[VarSymbol])(_.typeBinders) ++
      env.valuesIterator.flatMap(_.symbol).collect:
        case symbol: VarSymbol if symbol.decl.exists(_.isInstanceOf[TyParam]) => symbol
    
    /** The resolution scopes that references from this context capture through. */
    lazy val resolutionBoundaries: Set[ResolutionBoundary] =
      parent.fold(Set.empty[ResolutionBoundary])(_.resolutionBoundaries) ++ outer.resolutionBoundary.map(ResolutionBoundary(_))
    
    def +(local: Str -> RefSymbol): Ctx =
      copy(env = env + local.mapSecond(Ctx.RefElem(_)(N)))
    def ++(locals: IterableOnce[Str -> RefSymbol]): Ctx =
      copy(env = env ++ locals.mapValues(Ctx.RefElem(_)(N)))
    /** Add imports, preserving definitions in this scope and replacing earlier imports. */
    def withImports(imports: IterableOnce[Str -> Ctx.Elem]): Ctx =
      copy(env = env ++ imports.iterator.collect:
        case (name, elem) if env.get(name).forall(_.isImport) =>
          val imported = elem match
            case e: Ctx.ImportedElem => e
            case _ => Ctx.ImportedElem(elem)
          name -> imported)
    
    def withMembers(members: Iterable[Str -> BlockMemberSymbol]): Ctx =
      copy(env = env ++ members.map:
        case (nme, sym) =>
          val elem = outer.inner match
            case S(outer) => Ctx.SelElem(outer, Ident(sym.nme), S(sym))
            case N => Ctx.RefElem(sym)(N)
          nme -> elem
      )
    
    def withLabel(
        labelSym: LabelSymbol,
        resultSym: TempSymbol,
        nonLocalHandlerSym: TempSymbol,
        nonLocalBreakMethodMarker: TempSymbol,
        nonLocalContinueMethodMarker: TempSymbol,
    ): Ctx =
      copy(
        env = env + (labelSym.nme -> Ctx.RefElem(labelSym)(N)),
        labels = labels + (labelSym -> LabelBinding(
          labelSym, resultSym, nonLocalHandlerSym, nonLocalBreakMethodMarker, nonLocalContinueMethodMarker))
      )
    
    def nest(outerCtx: OuterCtx): Ctx =
      Ctx(SrcScope(outerCtx, S(scope)), Some(this), Map.empty, mode, Map.empty, Nil)
    def nestLocal(nameHint: Str, isTopLevel: Bool): Ctx = nest(OuterCtx.LocalScope(nameHint, isTopLevel))
    def nestInner(inner: InnerSymbol): Ctx = nest(OuterCtx.InnerScope(inner))
    
    /** What a pattern declared in this context with the body `body` can read from
      * around itself: the classes, objects and modules around it, and one reference of
      * `body` to a binding of each function, block or pattern around it that binds a
      * name that `body` reads. The list goes from the innermost scope to the top level,
      * which it leaves out (see `PatternDef.Enclosing`).
      */
    def patternEnvironment(body: Pattern): Ls[PatternDef.Enclosing] =
      // The environments tell which scope binds a name. The `Capture` wrappers of a
      // reference do not: a lambda binds its parameters anew on every call and is no
      // resolution boundary, so a reference to one of them has the wrappers of a
      // reference to a binding of the scope around the lambda.
      // Top-level definitions and definitions in modules normally need no
      // search for local variables. Do not retain the environments themselves.
      lazy val reads =
        val refs = mutable.HashMap.empty[Symbol, Term.SimpleRef | Term.MemberRef]
        def visit(s: Statement): Unit = s match
          case ref @ Term.SimpleRef(sym) => refs.getOrElseUpdate(sym, ref)
          case ref @ Term.MemberRef(sym) => refs.getOrElseUpdate(sym, ref)
          case _ => s.subStatements.foreach(visit)
        body.subTerms.foreach(visit)
        refs
      def loop(c: Ctx): Ls[PatternDef.Enclosing] =
        if c.isTopLevel then Nil else
          val rest = c.parent.fold(Ls.empty[PatternDef.Enclosing])(loop)
          c.outer match
            case OuterCtx.InnerScope(owner: (ClassSymbol | ModuleOrObjectSymbol)) => owner :: rest
            case _ =>
              // An import names a binding from elsewhere. Follow the original
              // references in its prefix, which keep their lexical symbols.
              c.env.valuesIterator.collectFirst:
                case Ctx.RefElem(sym) if reads.contains(sym) => reads(sym)
              .fold(rest)(_ :: rest)
      loop(this)

    /** Explicit bindings in any enclosing scope take precedence over every wildcard import. */
    def get(name: Str)(using config: Config): Opt[Ctx.Elem] =
      get(name, config.language.useNewResolution)

    def get(name: Str, captureScopes: Bool)(using config: Config): Opt[Ctx.Elem] =
      getExplicit(name, captureScopes).orElse:
        if config.language.useNewResolution then
          val sources = visibleWildcardImports.iterator.filterNot(_.excluded.contains(name)).distinctBy(_.elem.importKey).toList
          if sources.isEmpty then N else S(Ctx.WildcardElem(Ident(name), sources, NameLookup.Wildcards))
        else N

    private def getExplicit(name: Str, captureScopes: Bool)(using config: Config): Opt[Ctx.Elem] =
      env.get(name).orElse:
        val inherited = parent.flatMap(_.getExplicit(name, captureScopes))
        if captureScopes then inherited.map(capture)
        else inherited

    private def capture(elem: Ctx.Elem): Ctx.Elem =
      outer.resolutionBoundary.fold(elem)(Ctx.CaptElem(elem, _))

    /** Control handlers have no source name, but references to them cross the same
      * lexical boundaries as named bindings. In particular, a return inside a
      * nested class must transport its payload back out of that class. */
    def controlHandler(symbol: TempSymbol): Opt[Ctx.Elem] =
      val owns = outer match
        case OuterCtx.Function(handler, _) => handler is symbol
        case _ => false
      if owns || labels.valuesIterator.exists(_.nonLocalHandlerSymbol is symbol) then S(Ctx.RefElem(symbol)(N))
      else parent.flatMap(_.controlHandler(symbol)).map(capture)

    private lazy val visibleWildcardImports: Ls[Ctx.WildcardSource] =
      val inherited = parent.toList.flatMap(_.visibleWildcardImports)
      wildcardImports ::: inherited.map(source => Ctx.WildcardSource(capture(source.elem), source.excluded)(source.id))
    
    def lookupLabel(name: Str): LabelLookup =
      @tailrec
      def go(
          current: Opt[Ctx],
          crossedFunction: Bool,
          crossedLambdaOrHandler: Bool,
      ): LabelLookup = current match
        case N => LabelLookup.NotFound
        case S(ctx) =>
          ctx.env.get(name) match
            case S(elem) =>
              elem.symbol match
                case S(labelSym: LabelSymbol) =>
                  ctx.labels.get(labelSym) match
                    case S(binding) =>
                      if crossedFunction || crossedLambdaOrHandler
                      then LabelLookup.AcrossBoundary(binding)
                      else LabelLookup.Found(binding)
                    case N =>
                      // Defensive internal consistency check. This path should be unreachable:
                      // every label inserted into `env` via `withLabel` is inserted into
                      // `labels` in the same step. If this fires, context construction is broken.
                      lastWords(s"Missing label binding for symbol ${labelSym.nme} in context ${ctx.outer.showDbg}.")
                case _ =>
                  LabelLookup.NotFound
            case N =>
              val nextCrossedFunction = crossedFunction || (ctx.outer match
                case _: OuterCtx.Function => true
                case _ => false)
              val nextCrossedLambdaOrHandler = crossedLambdaOrHandler || (ctx.outer match
                case OuterCtx.LambdaOrHandlerBlock => true
                case _ => false)
              go(ctx.parent, nextCrossedFunction, nextCrossedLambdaOrHandler)
      go(S(this), false, false)
    
    // Explicit `this` must carry the same intervening captures as a lexical
    // member reference; inherited member results can retain the receiver's scope.
    def getReceiver: Opt[Ctx.Elem] =
      outer.inner.map(Ctx.RefElem(_)(N)).orElse(parent.flatMap(_.getReceiver).map(capture))

    def getOuter: Opt[InnerSymbol] = outer.inner.orElse(parent.flatMap(_.getOuter))
    def getNonLocalRetHandler: Opt[TempSymbol] = outer match
      case OuterCtx.Function(rsym, _) => S(rsym)
      case _ => parent.flatMap(_.getNonLocalRetHandler)
    def getRetHandler: ReturnHandler = outer match
      case OuterCtx.Function(rsym, _) => ReturnHandler.Direct
      case _: (OuterCtx.LambdaOrHandlerBlock.type | OuterCtx.InnerScope) =>
        getNonLocalRetHandler.fold(ReturnHandler.NotInFunction)(ReturnHandler.Required(_))
      case OuterCtx.NonReturnContext(_) => ReturnHandler.Forbidden
      case _: OuterCtx.LocalScope =>
        parent.fold(ReturnHandler.NotInFunction)(_.getRetHandler)
    def inGenerator: Bool = outer match
      case f: OuterCtx.Function => f.isGenerator
      case _: OuterCtx.LocalScope =>
        parent.fold(false)(_.inGenerator)
      case _: (OuterCtx.LambdaOrHandlerBlock.type | OuterCtx.InnerScope | OuterCtx.NonReturnContext) => false
    def inAsync: Bool = outer match
      case f: OuterCtx.Function => f.isAsync
      case _: OuterCtx.LocalScope =>
        parent.fold(false)(_.inAsync)
      case _: (OuterCtx.LambdaOrHandlerBlock.type | OuterCtx.InnerScope | OuterCtx.NonReturnContext) => false
    def potentiallyInstrumented(using Config): Bool = config.effectHandlers.isDefined || inAsync
    
    // * Invariant: We expect that the top-level context only contain hard-coded symbols like `globalThis`
    // * and that built-in symbols like Int and Str be imported into another nested context on top of it.
    // * It should not be possible to shadow these built-in symbols, so user code should always be compiled
    // * in further nested contexts.
    lazy val preludeCtx: Ctx =
      parent match
      case N => lastWords("Cannot find prelude context.")
      case S(par) => if par.parent.isEmpty then this else par.preludeCtx
    
    // * Method `getBuiltin` is used to look up built-in symbols in the context of builtin symbols.
    def getBuiltin(nme: Str): Opt[Ctx.Elem] =
      preludeCtx.env.get(nme)
    
    lazy val builtins: Ctx#MkBuiltins = preludeCtx.MkBuiltins
    private object MkBuiltins extends MkBuiltins
    
    class MkBuiltins:
      assert(Ctx.this is preludeCtx)
      private def assumeBuiltin(nme: Str): Symbol =
        getBuiltin(nme)
          .getOrElse(throw new NoSuchElementException(s"builtin $nme not in ${parent.map(_.env.keySet)}"))
          .symbol.getOrElse(throw new NoSuchElementException(s"builtin symbol $nme"))
      private def assumeBuiltinTpe(nme: Str): TypeSymbol =
        assumeBuiltin(nme).asTpe.getOrElse(throw new NoSuchElementException(
          s"builtin type symbol $nme"))
      private def assumeBuiltinAls(nme: Str): TypeAliasSymbol =
        assumeBuiltin(nme).asAls.getOrElse(throw new NoSuchElementException(
          s"builtin type symbol $nme"))
      private def assumeBuiltinCls(nme: Str): ClassSymbol =
        assumeBuiltin(nme).asCls.getOrElse(throw new NoSuchElementException(
          s"builtin class symbol $nme"))
      private def assumeBuiltinObj(nme: Str): ModuleOrObjectSymbol =
        assumeBuiltin(nme).asObj.getOrElse(throw new NoSuchElementException(
          s"builtin object symbol $nme"))
      private def assumeBuiltinMod(nme: Str): ModuleOrObjectSymbol =
        assumeBuiltin(nme).asMod.getOrElse(throw new NoSuchElementException(
          s"builtin module symbol $nme"))
      val Anything = assumeBuiltinTpe("Anything")
      lazy val Any = assumeBuiltinTpe("Any")
      val Int = assumeBuiltinCls("Int")
      val Int31 = assumeBuiltinCls("Int31")
      val Int32 = assumeBuiltinCls("Int32")
      val Int64 = assumeBuiltinCls("Int64")
      val Num = assumeBuiltinCls("Num")
      val Float32 = assumeBuiltinCls("Float32")
      val Float64 = assumeBuiltinCls("Float64")
      /** The class declaring the fixed-size number type `tpe`, whose applications denote the type's literals. */
      def machineNumClass(tpe: MachineNumType): ClassSymbol = tpe match
        case MachineNumType.Int31 => Int31
        case MachineNumType.Int32 => Int32
        case MachineNumType.Int64 => Int64
        case MachineNumType.Float32 => Float32
        case MachineNumType.Float64 => Float64
      private val machineNumTypes = MachineNumType.values.iterator.map(tpe => machineNumClass(tpe) -> tpe).toMap
      /** The fixed-size number type that `cls` declares, if any. */
      def machineNumType(cls: ClassSymbol): Opt[MachineNumType] = machineNumTypes.get(cls)
      /** The `value` field of the class of each fixed-size number type, mapped to the type. The values of these
        * types are not objects, so these fields store nothing: reading one converts the number to the `Int` or `Num`
        * that the field declares. The fields are only known once the classes are elaborated, hence the laziness. */
      private lazy val machineNumValueFields: Map[TermSymbol, MachineNumType] =
        machineNumTypes.iterator.map: (cls, tpe) =>
          cls.destructuredFields match
            case S(field :: Nil) => field -> tpe
            case fields => lastWords(s"The class of ${tpe.name} must declare a single `value` field, not $fields")
        .toMap
      /** The fixed-size number type whose `value` field `field` is, if any (see `machineNumValueFields`). */
      def machineNumValueField(field: TermSymbol): Opt[MachineNumType] = machineNumValueFields.get(field)
      val Str = assumeBuiltinCls("Str")
      val BigInt = assumeBuiltinCls("BigInt")
      val Function = assumeBuiltinCls("Function")
      lazy val Promise = assumeBuiltinCls("Promise")
      lazy val Iterator = assumeBuiltinAls("Iterator")
      lazy val Indexable = assumeBuiltinAls("Indexable")
      lazy val Awaited = assumeBuiltinAls("Awaited")
      lazy val Nothing = assumeBuiltinTpe("Nothing")
      val Error = assumeBuiltinCls("Error")
      val Bool = assumeBuiltinCls("Bool")
      val Object = assumeBuiltinCls("Object")
      lazy val WeakSet = assumeBuiltinCls("WeakSet")
      lazy val Unit = assumeBuiltinObj("()")
      val Array = assumeBuiltinCls("Array")
      val TypedArray = assumeBuiltinCls("TypedArray")
      lazy val Symbol = assumeBuiltinCls("Symbol")
      // println(s"Builtins: $Int, $Num, $Str, $untyped")
      class VirtualModule private(val module: ModuleOrObjectSymbol, val bms: BlockMemberSymbol):
        def this(module: ModuleOrObjectSymbol) =
          this(
            module,
            getBuiltin(module.nme) match
              case S(Ctx.RefElem(sym = bms: BlockMemberSymbol)) => bms
              case huh => wat(huh),
          )

        def this(parent: VirtualModule, childNme: Str) =
          this(
            VirtualModule.findChildModule(parent.module, childNme),
            parent.assumeObject(childNme),
          )

        protected def assumeObject(nme: Str): BlockMemberSymbol =
          module.tree.definedSymbols.get(nme).getOrElse:
            throw new NoSuchElementException(
              s"builtin module symbol ${module.nme}.$nme")

      object VirtualModule:
        private def findChildModule(parent: ModuleOrObjectSymbol, nme: Str): ModuleOrObjectSymbol =
          def underlyingTypeDef(tree: Tree): Opt[Tree.TypeDef] = tree match
            case td: Tree.TypeDef => S(td)
            case Tree.Annotated(_, body) => underlyingTypeDef(body)
            case Tree.Modified(_, body) => underlyingTypeDef(body)
            case _ => N

          val stmts = parent.tree.bodies.headOption match
            case S(Tree.Block(stmts)) => stmts
            case _ => Nil
          stmts.flatMap(underlyingTypeDef).collectFirst:
            case td if (td.k is syntax.Mod) && td.name.exists(_.name === nme) =>
              td.symbol match
                case sym: ModuleOrObjectSymbol => sym
                case _ => throw new NoSuchElementException(s"builtin nested module ${parent.nme}.$nme")
          .getOrElse(throw new NoSuchElementException(s"builtin nested module ${parent.nme}.$nme"))

      object SymbolModule extends VirtualModule(assumeBuiltinMod("Symbol")):
        val `for` = assumeObject("for")
        val iterator = assumeObject("iterator")
      object source extends VirtualModule(assumeBuiltinMod("source")):
        val line = assumeObject("line")
        val name = assumeObject("name")
        val file = assumeObject("file")
      object unsafe extends VirtualModule(assumeBuiltinMod("unsafe")):
        val undefined = assumeObject("undefined")
      object js extends VirtualModule(assumeBuiltinMod("js")):
        val bitand = assumeObject("bitand")
        val bitnot = assumeObject("bitnot")
        val bitor = assumeObject("bitor")
        val shl = assumeObject("shl")
        val try_catch = assumeObject("try_catch")
        val plainField = assumeObject("plainField")
      object wasm extends VirtualModule(assumeBuiltinMod("wasm")):
        /** The nested modules of `wasm`, which group the instruction intrinsics by the family they emit, e.g.
          * `wasm.i32`.
          */
        private val instrModules: Ls[VirtualModule] =
          module.tree.definedSymbols.valuesIterator
            .filter(_.modOrObjTree.isDefined)
            .map(sym => VirtualModule(wasm, sym.nme))
            .toList

        /** Every instruction intrinsic the prelude declares under [[instrModules]].
          *
          * Neither the modules above nor their members are named one by one, unlike the operator intrinsics below:
          * every function such a module declares *is* an instruction intrinsic, and which instruction each one emits
          * is decided by the backend. Naming them here would only add a list to keep in sync with the prelude, and
          * one whose omissions would be silent - so an intrinsic the backend does not implement is reported at its
          * use site instead.
          */
        val instrIntrinsics: Set[BlockMemberSymbol] =
          instrModules.flatMap(_.module.tree.definedSymbols.values).toSet

        val plus_impl = assumeObject("plus_impl")
        val minus_impl = assumeObject("minus_impl")
        val times_impl = assumeObject("times_impl")
        val div_impl = assumeObject("div_impl")
        val mod_impl = assumeObject("mod_impl")
        val eq_impl = assumeObject("eq_impl")
        val neq_impl = assumeObject("neq_impl")
        val lt_impl = assumeObject("lt_impl")
        val le_impl = assumeObject("le_impl")
        val gt_impl = assumeObject("gt_impl")
        val ge_impl = assumeObject("ge_impl")
        val neg_impl = assumeObject("neg_impl")
        val pos_impl = assumeObject("pos_impl")
        val not_impl = assumeObject("not_impl")
      object debug extends VirtualModule(assumeBuiltinMod("debug")):
        val printStack = assumeObject("printStack")
      object annotations extends VirtualModule(assumeBuiltinMod("annotations")):
        lazy val fresh = assumeObject("fresh")
        lazy val jsSymbol = assumeObject("jsSymbol")
        val untyped = assumeObject("untyped")
        val tailrec = assumeObject("tailrec")
        val tailcall = assumeObject("tailcall")
        val inline = assumeObject("inline")
        val noInline = assumeObject("noInline")
        val generator = assumeObject("generator")
        val async = assumeObject("async")
        val compile = assumeObject("compile")
        lazy val naiveMatching = assumeObject("naiveMatching")
        lazy val refocus = assumeObject("refocus")
        lazy val unfocused = assumeObject("unfocused")
        val buffered = assumeObject("buffered")
        val bufferable = assumeObject("bufferable")
        val pure = assumeObject("pure")
      object handlers extends VirtualModule(assumeBuiltinMod("handlers")):
        val await = assumeObject("await").asTrm.get
      object scope extends VirtualModule(assumeBuiltinMod("scope")):
        val locally = assumeObject("locally")
      object runtime extends VirtualModule(assumeBuiltinMod("runtime")):
        val suspend = assumeObject("suspend")
        val handle_suspension = assumeObject("handle_suspension")
      def getBuiltinOp(op: Str): Opt[Str] =
        if getBuiltin(op).isDefined then builtinBinOps.get(op) else N
      object BuiltInOpIdent:
        def unapply(id: Ident): Opt[Str] =
          getBuiltinOp(id.name)
      /** Classes that have no runtime class value: they cannot be used as terms,
        * and pattern matching does not test their instances with `instanceof`. */
      val virtualClasses: Set[ClassSymbol] =
        Set(Int, Num, Str, Bool, TypedArray) ++ machineNumTypes.keysIterator
      /** Classes whose values are represented as host primitives, and which are therefore siblings of
        * `Object` rather than its descendants.
        *
        * Only the roots of the primitively represented chains are listed: `Int` and `Int31` are covered by
        * descending from `Num`. Consumers must walk the parent chain rather than test membership directly,
        * so that the exclusion stays descendant-closed - a flat set would silently readmit any subclass.
        *
        * TODO: `BigInt` and `Symbol` are also primitively represented in JS, but are not yet excluded here;
        *  they are equally missing from `virtualClasses`, and unifying the two is left to a separate change.
        */
      val primitivelyRepresentedRoots: Set[TypeSymbol] = Set(Num, Str, Bool)
  
  type RefSymbol = SimpleRefSymbol | TermSymbol | BlockMemberSymbol | ThisSymbol | ErrorSymbol
  
  object Ctx:
    /** A receiver whose members can supply otherwise unbound names, except those in `excluded`.
      * The import site identifies the import in diagnostics and does not affect equality.
      */
    final case class WildcardSource(elem: Elem, excluded: Set[Str])(val id: Ident)

    /** A binding or deferred lookup that constructs fresh references in the current context.
      * Saved identifiers locate path segments when selections reconstruct their receivers. */
    sealed abstract class Elem:
      def ref(id: Opt[Ident])(using Elaborator.State, Ctx, Config, NewResolver, ResolutionContext): Term
      def symbol: Opt[Symbol]
      /** Whether this binding was explicitly imported and may be replaced by a later import. */
      final def isImport: Bool = this.isInstanceOf[ImportedElem]
      /** Retain a path occurrence for references reconstructed without a use-site identifier.
        * Copies preserve the selected name, receiver, and intervening captures. */
      def withIdent(id: Ident): Elem = this match
        case e: RefElem => e.copy()(S(id))
        case e: SelElem => e.copy(nme = nameAt(e.nme, S(id)))
        case e: WildcardElem => e.copy(nme = nameAt(e.nme, S(id)))
        case e: CaptElem => e.copy(base = e.base.withIdent(id))
        case e: ImportedElem => e.copy(base = e.base.withIdent(id))
      /** Structural receiver identity for import comparisons, ignoring aliases and source locations.
        * References must use the original element to retain diagnostic locations. */
      lazy val importKey: Elem = this match
        // Ident equality compares names, so selection locations do not affect these keys.
        case e: RefElem => e
        case e: SelElem => e.copy(base = e.base.importKey)
        case e: CaptElem => e.copy(base = e.base.importKey)
        case e: WildcardElem => e.copy(sources = e.sources.map: source =>
          source.copy(elem = source.elem.importKey)(source.id))
        case ImportedElem(base) => base.importKey
    /** Locate a selected name at its use while preserving the lookup name under aliases. */
    private def nameAt(nme: Ident, site: Opt[Ident]): Ident = site match
      case S(id) if id.name === nme.name => id
      case S(id) => new Ident(nme.name).withLocOf(id)
      case N => nme
    /** A lexical symbol reference with an optional saved occurrence for use as a receiver.
      * The occurrence does not affect equality, and an explicit use site takes precedence. */
    final case class RefElem(sym: RefSymbol)(val id: Opt[Ident]) extends Elem:
      def ref(site: Opt[Ident])(using Elaborator.State, Ctx, Config, NewResolver, ResolutionContext): Term =
        val tree = site.orElse(id)
        // * A source identifier can differ from the symbol name due to symbolic
        // * operators, e.g., source spelling "|>" for the symbol named "pipe".
        if config.language.useNewResolution then
          sym match
          case sym: SimpleRefSymbol =>
            Term.SimpleRef(sym)(tree)
          case sym: ThisSymbol =>
            Term.SelfRef(sym)(tree.getOrElse(Ident(sym.nme)))
          case sym: MemberSymbol =>
            // A reference can invoke a by-name definition, instantiating its
            // binders at this site (see NewResolver.instantiateByName).
            val ref = Term.MemberRef(sym)(tree, FlowSymbol.memSym(sym))
            rctx.recordLexicalBinders(ref, ctx.typeBinders)
            rctx.recordAccessSite(ref, ctx.scope)
            ref
        else
          sym.ref(tree.getOrElse(Ident(sym.nme)))
      def symbol = S(sym)
    final case class SelElem(base: Elem, nme: Ident, symOpt: Opt[MemberSymbol]) extends Elem:
      def ref(id: Opt[Ident])(using Elaborator.State, Ctx, Config, NewResolver, ResolutionContext): Term =
        // * Same remark as in RefElem#ref
        val prefix = base.ref(N)
        val name = nameAt(nme, id)
        if config.language.useNewResolution then
          val res = new Term.NewSel(prefix, name, N)(FlowSymbol.synthSel(nme.name)).withLocOf(name)
          rctx.recordLexicalBinders(res, ctx.typeBinders)
          rctx.recordAccessSite(res, ctx.scope)
          summon[NewResolver].newSel(res, ctx.scope)
          res
        else
          Term.SynthSel(prefix, name)(symOpt, FlowSymbol.synthSel(nme.name), N, S(summon)).withLocOf(name)
      def symbol = symOpt
    /** A name looked up in the wildcard imports `sources` and,
      * depending on `lookup`, in implicit namespaces (see Term.UnresolvedRef).
      * Explicitly importing it fixes the lookup name and policy for subsequent uses of its alias. */
    final case class WildcardElem(nme: Ident, sources: Ls[WildcardSource], lookup: NameLookup) extends Elem:
      def ref(id: Opt[Ident])(using Elaborator.State, Ctx, Config, NewResolver, ResolutionContext): Term =
        // Each ref is fresh. Locate its outer capture at the import site too;
        // a chained wildcard reference may already have attached this location.
        val prefixes = sources.map(source => source.elem.ref(S(source.id)).withoutLoc.withLocOf(source.id))
        val name = nameAt(nme, id)
        unresolvedRef(prefixes, name, lookup, name)
      def symbol: Opt[Symbol] = N
    /** A reference to resolve through `prefixes` and implicit namespaces, located at `source`. */
    def unresolvedRef(prefixes: Ls[Term], name: Ident, lookup: NameLookup, source: Located)
        (using Elaborator.State, Ctx, NewResolver, ResolutionContext): Term.UnresolvedRef =
      val res = new Term.UnresolvedRef(prefixes, name)(FlowSymbol.synthSel(name.name), lookup).withLocOf(source)
      rctx.recordLexicalBinders(res, ctx.typeBinders)
      rctx.recordAccessSite(res, ctx.scope)
      summon[NewResolver].unresolvedRef(res, ctx.scope)
      res
    final case class CaptElem(base: Elem, thru: DefinitionSymbol[?]) extends Elem:
      def ref(id: Opt[Ident])(using Elaborator.State, Ctx, Config, NewResolver, ResolutionContext): Term =
        Term.Capture(base.ref(id), thru)
      def symbol = base.symbol
    /** An explicit imported binding for an existing reference path.
      * Aliases preserve the target's receiver and captures without declaring a new value. */
    final case class ImportedElem(base: Elem) extends Elem:
      def ref(id: Opt[Ident])(using Elaborator.State, Ctx, Config, NewResolver, ResolutionContext): Term =
        base.ref(id)
      def symbol = base.symbol
    given Conversion[RefSymbol, Elem] = RefElem(_)(N)
    val empty: Ctx =
      val outer = OuterCtx.LocalScope("top-level", isTopLevel = true)
      Ctx(SrcScope(outer, N), N, Map.empty, Mode.Full, Map.empty, Nil)
    
  /** The interpretation required by the enclosing syntax. Class and pattern
    * targets are resolved by their enclosing construct; types must not request
    * a runtime value merely because they use the same reference syntax.
    */
  enum Interpretation:
    case Trm, Ptrn, Tpe
    /** The receiver of a selection. The root of a chain of selections of a value or a
      * pattern is `chained`: like the value or pattern head itself, it can name a member
      * of an implicit namespace (see NewResolver.unresolvedRef). The selections of types
      * and annotations are paths through explicit bindings and wildcard imports only.
      */
    case Rcvr(chained: Bool)
    /** Interprets a class operand, such as `P` in `new P(args)`. With `allowImplicitNamespaces`,
      * the expected type of the instance can supply a namespace for an unbound capitalized name.
      * For `extends P(args)`, `Parent` marks the synthetic construction. Its operand `P` gets
      * `Clss(allowImplicitNamespaces = false)` because inheritance checks need the parent during elaboration.
      */
    case Clss(allowImplicitNamespaces: Bool)
    /** Marks the `new P(args)` that elaboration generates for `extends P(args)`. Parent construction
      * permits a subclass to extend a sealed object in its defining compilation unit. */
    case Parent
    /** An annotation, which is interpreted as soon as it is elaborated (see annotationSymbol),
      * before flow can reveal implicit namespaces. Otherwise as Trm. */
    case Annt

    /** Whether a name without an explicit binding can name a member of an implicit namespace
      * (see NewResolver.unresolvedRef), rather than only consult the visible wildcard imports. */
    def implicitNamespacing: Bool = this match
      case Trm | Ptrn => true
      case Rcvr(chained) => chained
      case Clss(allowImplicitNamespaces) => allowImplicitNamespaces
      case Tpe | Annt | Parent => false

    /** The interpretation of the receiver of a selection with this interpretation. */
    def selectionReceiver: Interpretation = Rcvr(implicitNamespacing)

    /** The interpretation of the head of an application with this interpretation. */
    def applicationHead: Interpretation = this match
      case Annt => Annt
      case _ => Trm
    
    /** The interpretation of the elements of a tuple or record with this interpretation.
      * Elements are values, even when their aggregate is a receiver or a class operand.
      */
    def elements: Interpretation = this match
      case Tpe => Tpe
      case _ => Trm

  enum Mode:
    case Full
    case Light
  
  type Ctxl[A] = Ctx ?=> Cfg[A]
  
  transparent inline def ctx(using Ctx): Ctx = summon
  
  final case class RuntimeSymbols(
      /** The exact artifact that supplied these symbols, absent when defining the runtime itself. */
      artifact: Opt[CompilerCache.Artifact],
      module: BlockMemberSymbol,
      loopEnd: ModuleOrObjectSymbol,
      tuple: ModuleOrObjectSymbol,
      str: ModuleOrObjectSymbol,
      strPat: ModuleOrObjectSymbol,
      unreachable: TermSymbol,
      assertFail: TermSymbol,
      checkVariadicArgs: TermSymbol,
      continue: ModuleOrObjectSymbol,
      nonLocalReturn: ClassSymbol,
      toJsAsync: TermSymbol,
      tupleGet: TermSymbol,
      tupleSlice: TermSymbol,
      tupleSliceArray: TermSymbol,
      tupleLazySlice: TermSymbol,
      strStartsWith: TermSymbol,
      strGet: TermSymbol,
      strTake: TermSymbol,
      strLeaveOut: TermSymbol,
      strPatMatchWhole: TermSymbol,
      strPatParseWhole: TermSymbol,
      strPatParsePrefix: TermSymbol,
      matchSuccessCls: ClassSymbol,
      matchSuccessTrm: TermSymbol,
      matchFailureCls: ClassSymbol,
      matchFailureTrm: TermSymbol,
      /** The interface of pattern objects (see `Pattern` in Runtime.mls), with its two matching methods. */
      patternCls: ClassSymbol,
      patternApply: TermSymbol,
      patternUnapply: TermSymbol,
      patternUnapplyStringPrefix: TermSymbol,
  )

  object RuntimeSymbols:
    def fromBlock(blk: Term.Blk, artifact: Opt[CompilerCache.Artifact]): RuntimeSymbols =
      val topLevelMembers = ObjBody.extractMembers(blk) match
        case R(members) => members
        case L(errs) =>
          lastWords:
            errs.map(_.mainMsg).mkString("\n")
      val module = topLevelMembers.getOrElse("Runtime", lastWords("Runtime.mls does not define module 'Runtime'."))
      val members =
        module.asMod
          .flatMap(_.defn)
          .fold(lastWords("Runtime.mls does not define module 'Runtime'."))(_.body.members)
      def member(name: Str): BlockMemberSymbol =
        members.getOrElse(name, lastWords(s"Runtime.mls does not define member '$name'."))
      def term(name: Str): TermSymbol =
        member(name).asTrm.getOrElse(lastWords(s"Runtime.mls member '$name' is not a term."))
      def cls(name: Str): ClassSymbol =
        member(name).asCls.getOrElse(lastWords(s"Runtime.mls member '$name' is not a class."))
      def modOrObj(name: Str): ModuleOrObjectSymbol =
        member(name).asModOrObj.getOrElse(lastWords(s"Runtime.mls member '$name' is not a module or object."))
      def moduleMember(module: ModuleOrObjectSymbol, memberName: Str): TermSymbol =
        module.defn
          .flatMap(_.body.members.get(memberName))
          .flatMap(_.asTrm)
          .getOrElse(lastWords(s"Runtime.mls module '${module.nme}' does not define term '$memberName'."))

      def classMember(cls: ClassSymbol, memberName: Str): TermSymbol =
        cls.defn
          .flatMap(_.body.members.get(memberName))
          .flatMap(_.asTrm)
          .getOrElse(lastWords(s"Runtime.mls class '${cls.nme}' does not define term '$memberName'."))

      val tuple = modOrObj("Tuple")
      val str = modOrObj("StrOps")
      val strPat = modOrObj("StrPat")
      val pattern = cls("Pattern")
      RuntimeSymbols(
        artifact = artifact,
        module = module,
        loopEnd = modOrObj("LoopEnd"),
        tuple = tuple,
        str = str,
        strPat = strPat,
        unreachable = term("unreachable"),
        assertFail = term("assertFail"),
        checkVariadicArgs = term("checkVariadicArgs"),
        continue = modOrObj("Continue"),
        nonLocalReturn = cls("NonLocalReturn"),
        toJsAsync = term("toJsAsync"),
        tupleGet = moduleMember(tuple, "get"),
        tupleSlice = moduleMember(tuple, "slice"),
        tupleSliceArray = moduleMember(tuple, "sliceArray"),
        tupleLazySlice = moduleMember(tuple, "lazySlice"),
        strStartsWith = moduleMember(str, "startsWith"),
        strGet = moduleMember(str, "get"),
        strTake = moduleMember(str, "take"),
        strLeaveOut = moduleMember(str, "leaveOut"),
        strPatMatchWhole = moduleMember(strPat, "matchWhole"),
        strPatParseWhole = moduleMember(strPat, "parseWhole"),
        strPatParsePrefix = moduleMember(strPat, "parsePrefix"),
        matchSuccessCls = cls("MatchSuccess"),
        matchSuccessTrm = term("MatchSuccess"),
        matchFailureCls = cls("MatchFailure"),
        matchFailureTrm = term("MatchFailure"),
        patternCls = pattern,
        patternApply = classMember(pattern, "apply"),
        patternUnapply = classMember(pattern, "unapply"),
        patternUnapplyStringPrefix = classMember(pattern, "unapplyStringPrefix"),
      )

  /** Immutable semantic metadata published before a compilation unit is optimized. */
  final case class CompilationUnit(
    modulePath: Str,
    defaultExport: Opt[BlockMemberSymbol],
    config: Config,
    importedModulePaths: Map[ImportSymbol, (Str, ImportKind)],
  ):
    def externalImport(sym: ImportSymbol, isForeign: Bool): Opt[ExternalModuleImport] =
      importedModulePaths.get(sym) match
      case S((path, kind)) => S(ExternalModuleImport.Public(sym, path, kind))
      case N if defaultExport.contains(sym) =>
        S(ExternalModuleImport.Public(sym, modulePath, ImportKind.Default))
      case N => sym match
        case sym: BlockMemberSymbol if isForeign =>
          S(ExternalModuleImport.Private(sym, modulePath))
        case _ => N
  
  end CompilationUnit
  
  /** Immutable JavaScript ABI published after optimization has fixed the emitted definitions. */
  final case class CompilationUnitAbi(
    privateExportNames: Map[BlockMemberSymbol, Str],
  )
  
  enum ExternalModuleImport:
    case Public(sym: ImportSymbol, modulePath: Str, kind: ImportKind)
    case Private(sym: BlockMemberSymbol, modulePath: Str)
  
  class State:
    val newResolverState: NewResolverState = new NewResolverState(this)
    val suid = new Uid.Symbol.State
    given State = this
    // LitSymbol.apply interns literal constructors within this compilation. Their symbols
    // retain this State and a representative source span; a global cache would keep both
    // alive and reuse another compilation's owner and location for the same literal value.
    private[semantics] val literalSymbols = mutable.HashMap.empty[Literal, LitSymbol]
    private var _compilationUnit: Opt[CompilationUnit] = N
    private var _compilationUnitAbi: Opt[CompilationUnitAbi] = N
    /** Publish semantic provenance before optimizing this compilation unit. */
    private[hkmc2] def publishCompilationUnit(unit: CompilationUnit): Unit =
      assert(_compilationUnit.isEmpty)
      assert(unit.defaultExport.forall(_.getState is this))
      assert(unit.importedModulePaths.keysIterator.forall(_.getState is this))
      _compilationUnit = S(unit)
    /** Publish the separately staged JavaScript ABI before caching this compilation unit. */
    private[hkmc2] def publishCompilationUnitAbi(abi: CompilationUnitAbi): Unit =
      assert(_compilationUnit.nonEmpty && _compilationUnitAbi.isEmpty)
      assert(abi.privateExportNames.keysIterator.forall(_.getState is this))
      _compilationUnitAbi = S(abi)
    /** Resolve the one JavaScript import represented by an external symbol reference. */
    def externalModuleImport(sym: ImportSymbol, importingState: State): Opt[ExternalModuleImport] =
      assert(sym.getState is this)
      _compilationUnit.flatMap(_.externalImport(sym, this isnt importingState))
    def compilationUnitPrivateName(sym: BlockMemberSymbol): Opt[Str] =
      _compilationUnitAbi.flatMap(_.privateExportNames.get(sym))
    /** Root worksheet states have no fixed compilation-unit configuration. */
    def compilationUnitConfig: Opt[Config] =
      _compilationUnit.map(_.config)
    val globalThisSymbol = TopLevelSymbol("globalThis")
    private var cachedRuntimeSymbols: Opt[RuntimeSymbols] = N
    def initRuntimeSymbolsFromBlock(blk: Term.Blk): Unit =
      cachedRuntimeSymbols = S(RuntimeSymbols.fromBlock(blk, N))
    def initRuntimeSymbolsFromFile(file: io.Path, prelude: Ctx)(using TL, Raise, CompilerCtx): Unit =
      if cachedRuntimeSymbols.isEmpty then
        val artifact = CompilerCtx.get.getElaboratedBlock(file, prelude)
        cachedRuntimeSymbols = S(RuntimeSymbols.fromBlock(artifact.term, S(artifact)))
    /** The runtime dependency of a unit that links against the runtime. */
    def runtimeArtifact: CompilerCache.Artifact =
      runtimeSymbols.artifact.getOrElse(lastWords("The runtime has no external runtime dependency."))
    /** Whether the runtime's symbols are available. The Prelude and the runtime itself are
      * elaborated and erased before they are. */
    def runtimeSymbolsInitialized: Bool = cachedRuntimeSymbols.isDefined
    private def runtimeSymbols: RuntimeSymbols =
      cachedRuntimeSymbols.getOrElse:
        lastWords("Runtime symbols have not been initialized from Runtime.mls.")
    def runtimeModuleSymbol: BlockMemberSymbol = runtimeSymbols.module
    def loopEndSymbol: ModuleOrObjectSymbol = runtimeSymbols.loopEnd
    def tupleSymbol: ModuleOrObjectSymbol = runtimeSymbols.tuple
    def strSymbol: ModuleOrObjectSymbol = runtimeSymbols.str
    // In JavaScript, `import` can be used for getting current file path, as `import.meta`
    val importSymbol = new VarSymbol(Ident("import"), erasedType = N, mut = false)
    @deprecated("Use the `NoSymbol` singleton instead.")
    val noSymbol = NoSymbol
    val runtimeSymbol = VarSymbol(Ident("runtime"), erasedType = N, mut = false)
    val definitionMetadataSymbol = TempSymbol(N, initErasedType = N, "definitionMetadata")
    val prettyPrintSymbol = TempSymbol(N, initErasedType = N, "prettyPrint")
    lazy val patternHelpers = new ups.PatternHelpers(using this)
    val termSymbol = VarSymbol(Ident("Term"), erasedType = N, mut = false)
    val blockSymbol = VarSymbol(Ident("Block"), erasedType = N, mut = false)
    val optionSymbol = VarSymbol(Ident("option"), erasedType = N, mut = false)
    lazy val nonLocalRetHandlerTrm =
      val id = new Ident("NonLocalReturn")
      val sym = ClassSymbol(DummyTypeDef(syntax.Cls), id)
      val bsym = BlockMemberSymbol("ret", Nil, true)
      val defn = ClassDef(N, syntax.Cls, sym, bsym, N, Nil, Nil, N, ObjBody(Blk(Nil, Term.OmittedResult())), Nil, N,
        auxCtorParams = Nil, ctorAnnotations = Nil)(N, N, N)
      sym.defn = S(defn)
      Term.SynthSel(runtimeSymbol.ref(), id)(S(sym), FlowSymbol.synthSel(id.name), N, N)
    val nonLocalRet =
      val id = new Ident("ret")
      BlockMemberSymbol(id.name, Nil, true)
    def unreachableSymbol: TermSymbol = runtimeSymbols.unreachable
    def assertFailSymbol: TermSymbol = runtimeSymbols.assertFail
    def checkVariadicArgsSymbol: TermSymbol = runtimeSymbols.checkVariadicArgs
    def continueSymbol: ModuleOrObjectSymbol = runtimeSymbols.continue
    def nonLocalReturnSymbol: ClassSymbol = runtimeSymbols.nonLocalReturn
    def toJsAsyncSymbol: TermSymbol = runtimeSymbols.toJsAsync
    def tupleGetSymbol: TermSymbol = runtimeSymbols.tupleGet
    def tupleSliceSymbol: TermSymbol = runtimeSymbols.tupleSlice
    def tupleSliceArraySymbol: TermSymbol = runtimeSymbols.tupleSliceArray
    def tupleLazySliceSymbol: TermSymbol = runtimeSymbols.tupleLazySlice
    def strStartsWithSymbol: TermSymbol = runtimeSymbols.strStartsWith
    def strGetSymbol: TermSymbol = runtimeSymbols.strGet
    def strTakeSymbol: TermSymbol = runtimeSymbols.strTake
    def strLeaveOutSymbol: TermSymbol = runtimeSymbols.strLeaveOut
    def strPatSymbol: ModuleOrObjectSymbol = runtimeSymbols.strPat
    def strPatMatchWholeSymbol: TermSymbol = runtimeSymbols.strPatMatchWhole
    def strPatParseWholeSymbol: TermSymbol = runtimeSymbols.strPatParseWhole
    def strPatParsePrefixSymbol: TermSymbol = runtimeSymbols.strPatParsePrefix
    def matchSuccessClsSymbol: ClassSymbol = runtimeSymbols.matchSuccessCls
    def matchSuccessTrmSymbol: TermSymbol = runtimeSymbols.matchSuccessTrm
    def matchFailureClsSymbol: ClassSymbol = runtimeSymbols.matchFailureCls
    def matchFailureTrmSymbol: TermSymbol = runtimeSymbols.matchFailureTrm
    def patternClsSymbol: ClassSymbol = runtimeSymbols.patternCls
    def patternApplySymbol: TermSymbol = runtimeSymbols.patternApply
    def patternUnapplySymbol: TermSymbol = runtimeSymbols.patternUnapply
    def patternUnapplyStringPrefixSymbol: TermSymbol = runtimeSymbols.patternUnapplyStringPrefix
    val builtinOpsByArity: Map[(Str, BuiltinSymbol.Arity), BuiltinSymbol] =
      import BuiltinSymbol.Arity.*
      List(Unary -> unaryOps, Binary -> binaryOps, Variadic -> anyOps).flatMap: (arity, ops) =>
        ops.map(op => (op, arity) -> BuiltinSymbol(op, arity, isPure = !impureOps(op)))
      .toMap
    val builtinOpsMap =
      import BuiltinSymbol.Arity.*
      // A bare operator denotes its binary function when both arities exist. Direct applications
      // select their own arity in `app`, without affecting aliases or lexically shadowed operators.
      val baseBuiltins = builtins.map: op =>
          op -> builtinOpsByArity.get((op, Binary)).orElse(builtinOpsByArity.get((op, Unary)))
            .getOrElse(builtinOpsByArity((op, Variadic)))
        .toMap
      baseBuiltins ++ aliasOps.map:
        case (alias, base) => alias -> baseBuiltins(base)
    val andSymbol = builtinOpsMap("&&")
    val orSymbol = builtinOpsMap("||")
    def init(using State): Ctx = Ctx.empty.copy(env = Map(
      "globalThis" -> globalThisSymbol,
    ))
    val superSymbol = builtinOpsMap("super")
  transparent inline def State(using state: State): State = state
  
  /** Extracts all parameter lists from a `constructor(...)...` declaration.
    *
    * Constructor declarations are parsed as applied round braces or tuples;
    * for example, `constructor(x, y)(u, v)` becomes
    * `App(Bra(Round, Block(x, y)), Tup(u, v))`.
    * An empty first parameter list is parsed as the unit literal:
    * `constructor()(x)` becomes `App(Unt(), Tup(x))`.
    * A bare `constructor` declaration, which is parsed as `Empty()`, has no parameter lists;
    * it is only useful with modifiers, as in `private constructor`.
    */
  private object ConstructorParamDecl:
    def mkTup(inner: Tree): Tree = inner match
      case t: Tup => t
      case Block(stmts) => Tup(stmts)
      case other => Tup(other :: Nil)

    def unapply(tree: Tree): Opt[Ls[Tree]] = tree match
      case Empty() =>
        S(Nil)
      case Unt() =>
        S(Tup(Nil) :: Nil)
      case Bra(Round, inner) =>
        S(mkTup(inner) :: Nil)
      case App(lhs, rhs @ (_: Tup)) =>
        unapply(lhs).map(_ :+ rhs)
      case App(lhs, Bra(Round, inner)) =>
        unapply(lhs).map(_ :+ mkTup(inner))
      case _ => N
  
  /** Extracts the annotations and the parameter lists of a (desugared) constructor declaration,
    * as in `private constructor(x)`, where `private` desugars into an annotation. */
  private object ConstructorDecl:
    def unapply(tree: Tree): Opt[(Ls[Tree], Ls[Tree])] = tree match
      case PossiblyAnnotated(annotations, Constructor(ConstructorParamDecl(paramLists))) => S(annotations, paramLists)
      case _ => N
  
  /** The modifiers supported on constructor declarations, as in `private constructor(x)`.
    * Class definitions record them in ClassDef.ctorAnnotations. */
  private val constructorModifiers: Set[Keyword] = Set.single(Keyword.`private`)
  
  /** The header of a definition statement (see `Definition.headerLoc`): from its first
    * modifier, such as `declare`, through the end of the definition's head.
    * Modifiers precede the definition's tree, so they are found among the statement's
    * annotations. Other annotations, such as `@foo`, are left out, except when written between
    * a modifier and the definition, since the header is a contiguous span.
    * Only the start of each modifier is used, as a modifier can be located at its whole
    * modified statement: `open` modifiers are, after desugaring an `Open` tree.
    * Desugarings can also reuse modifiers written for other statements, as the ADT constructors
    * desugared by `BlockImpl.desugStmts` do, so modifiers outside the statement are ignored. */
  private def definitionHeaderLoc(defn: TypeOrTermDef, annotations: Ls[Annot], statementLoc: Opt[Loc]): Opt[Loc] =
    val modifiers = annotations.iterator.flatMap:
      case modifier: Annot.Modifier => modifier.toLoc.filter(loc => statementLoc.forall(_.covers(loc))).map(_.left)
      case _ => N
    Loc.mk(modifiers ++ defn.headLoc.orElse(defn.toLoc))
  
end Elaborator


import Elaborator.*
import Elaborator.Interpretation.{Trm, Rcvr, Clss, Ptrn, Tpe, Annt}


class Elaborator(val tl: TraceLogger, val wd: io.Path, val prelude: Ctx)
(using val raise: Raise, val state: State, val cctx: CompilerCtx, val config: Config)
extends Importer:
  import tl.*
  given TraceLogger = tl
  val resolver = new NewResolver(prelude, config)
  export resolver.*
  private given NewResolver = resolver
  private given ResolutionContext = state.newResolverState.context
  
  val lang = config.language
  val newResolution: Bool = lang.useNewResolution
  
  private def syntheticLocalRef(sym: LocalVarSymbol): Term =
    if newResolution then Term.SimpleRef(sym)(N) else sym.ref()
  
  private def debugElaboration[T](annotations: Ls[Annot])(thunk: => T): T =
    tl.traceDefinition(annotations, config)(thunk)
  
  lazy val illegalMemberNameTail =
    msg"Member names must start with a letter or underscore, followed by letters, digits, or underscores." -> N
    :: Nil
  
  def mkLetBinding(sym: LocalVarSymbol | TermSymbol, rhs: Term, annotations: Ls[Annot])(loc: Opt[Loc]): Ls[Statement] =
    LetDecl(sym, annotations)(loc) :: defineVar(sym, rhs)(loc) :: Nil
  
  // TODO: remove in favor of new resolution logic
  def resolveField(srcTree: Tree, base: Opt[Symbol], nme: Ident): Opt[MemberSymbol] =
    base match
    case S(psym: BlockMemberSymbol) =>
      psym.modOrObjTree match
      case S(cls) =>
        cls.definedSymbols.get(nme.name) match
        case s @ S(clsSym) => s
        case N =>
          raise(ErrorReport(msg"${cls.k.desc.capitalize} '${cls.symbol.nme
            }' does not contain member '${nme.name}'" -> srcTree.toLoc :: Nil))
          S(ErrorSymbol(nme.name, srcTree))
      case N =>
        N
    case _ => N
  
  /** Applies the resource modifier `kw`, written at `kwLoc` inside an instantiation (`new rsc C()`),
    * to the elaborated instantiation `inst`. A modifier has no effect if written outside one (`rsc (new C())`).
    */
  def rscInstantiation(kw: Keyword.RscLike, kwLoc: Opt[Loc], inst: Term): Term =
    def reject(msg: Message): Term =
      raise(ErrorReport(msg -> kwLoc :: Nil))
      inst
    inst match
    case _ if !newResolution =>
      reject(msg"Resource instantiation is not supported under legacy resolution.")
    case Term.DynNew(_, _) | Term.Mut(_: Term.DynNew) =>
      reject(msg"Resource instantiation with 'new!' is not supported yet.")
    case _ if kw == Keyword.`rsc?` =>
      raise(Annot.Resource.maybeRscOnVal(kwLoc))
      inst
    case Term.New(_, _, S(_)) | Term.Mut(Term.New(_, _, S(_))) =>
      reject(msg"Resource instantiation with a refinement is not supported yet.")
    // * The modifier wraps the instantiation in an annotation, just as it wraps a type.
    case _ => Term.Annotated(Annot.Modifier(kw)(kwLoc), inst)
  
  /** Message for misplaced instantiation modifiers on the class of an instantiation. */
  private val misplacedNewModifiersMsg: Message =
    msg"Instantiation modifiers belong as part of 'new' or 'new!', each at most once, 'mut' before 'rsc' or 'rsc?'."
  
  /** Rejects instantiation modifiers at the head of `cls` with `message` and returns `cls` without them. */
  def rejectMisplacedNewModifiers(cls: Tree, message: Message): Tree = cls match
    case Apps(Modified(kw @ Keywrd(Keyword.`mut` | Keyword.`rsc` | Keyword.`rsc?`), inner), argss) =>
      raise(ErrorReport(message -> kw.toLoc :: Nil))
      Apps(rejectMisplacedNewModifiers(inner, message), argss)
    case _ => cls
  
  /** Recognizes the application of the class of a fixed-size number type to a single numeric literal, possibly
    * negated, as in `Int32(42)` or `Float64(-1.5)`. Such an application denotes a literal of the type, both as a
    * term and as a pattern, as the values of these types are not instances that the class could construct or
    * destructure. The classes keep their constructors private, so that no other application of them is valid.
    *
    * The callee is recognized by looking its name up, without elaborating it: in a term, a reference to the class
    * would access its private constructor.
    *
    * @return the value or a diagnostic for an invalid literal, or `N` for an ordinary application.
    */
  private def machineNumLiteralApp(callee: Tree, args: Ls[Tree]): Ctxl[Opt[Either[Message, MachineNum]]] =
    if !newResolution then N else (callee, args) match
      case (id: Ident, arg :: Nil) =>
        def read(lit: IntLit | DecLit, negative: Bool): Opt[Either[Message, MachineNum]] =
          ctx.get(id.name).flatMap(_.symbol).flatMap(_.asCls).flatMap(ctx.builtins.machineNumType)
            .map(_.fromLiteral(lit, negative))
        arg match
          case lit @ (_: IntLit | _: DecLit) => read(lit, negative = false)
          case PrefixOpApp(Ident("-"), lit @ (_: IntLit | _: DecLit)) => read(lit, negative = true)
          case _ => N
      case _ => N
  
  /** Locates a fixed-size number literal at its application, reporting any conversion error there. */
  private def machineNumLit(number: Either[Message, MachineNum], loc: Opt[Loc]): Opt[syntax.Literal] =
    number match
    case Right(num) => S(MachineNumLit(num).withLoc(loc))
    case Left(message) =>
      raise(ErrorReport(message -> loc :: Nil))
      N
  
  def annot(tree: Tree): Ctxl[Opt[Annot]] = tree match
    case Keywrd(kw @ (
      Keyword.`abstract`
      | Keyword.`declare`
      | Keyword.`data`
      | Keyword.`staged`
      | Keyword.`virtual`
      | Keyword.`open`
      | Keyword.`override`
      | Keyword.`public`
      | Keyword.`private`
      | Keyword.`rsc`
      | Keyword.`rsc?`
    )) => S(Annot.Modifier(kw)(tree.toLoc))
    case App(Ident("config"), Tup(args)) =>
      val modify = ConfigParser.parseOverrides(args, allowCompilationTarget = false)
      S(Annot.Config(modify)(tree.toLoc))
    case App(Ident("dbg"), Tup(args)) =>
      val modify = ConfigParser.parseDebugDirective(args, definitionLocal = true, wd)
      S(Annot.Debug(modify)(tree.toLoc))
    case App(Ident("affine"), Tup(IntLit(whichParamList) :: Nil)) =>
      S(Annot.Affine(whichParamList.toInt)(tree.toLoc))
    case _ => term(tree, Annt) match
      case Term.Error() => N
      case trm =>
        val symbol = if newResolution then annotationSymbol(trm) else trm.symbol
        if newResolution && symbol.isEmpty then return N
        symbol match
        case S(sym) =>
          sym match
          case ctx.builtins.annotations.fresh =>
            return S(Annot.Fresh()(tree.toLoc))
          case ctx.builtins.annotations.jsSymbol =>
            return trm.withoutCaptures match
              case Term.App(_, Term.Tup(Fld(_, path, N) :: Nil)) =>
                symbolKey(path, required = true).map(Annot.JsSymbol(_)(tree.toLoc))
              case _ =>
                raise(ErrorReport(msg"@jsSymbol requires one stable path to a val marked @annotations.fresh." -> tree.toLoc :: Nil))
                N
          case ctx.builtins.js.plainField =>
            return S(Annot.PlainField()(tree.toLoc))
          case ctx.builtins.unsafe.bms =>
            return S(Annot.Unsafe()(tree.toLoc))
          case ctx.builtins.annotations.untyped =>
            return S(Annot.Untyped()(tree.toLoc))
          case ctx.builtins.annotations.tailcall =>
            return S(Annot.TailCall()(tree.toLoc))
          case ctx.builtins.annotations.tailrec =>
            return S(Annot.TailRec()(tree.toLoc))
          case ctx.builtins.annotations.inline =>
            return S(Annot.Inline()(tree.toLoc))
          case ctx.builtins.annotations.noInline =>
            return S(Annot.NoInline()(tree.toLoc))
          case ctx.builtins.annotations.generator =>
            return S(Annot.Generator()(tree.toLoc))
          case ctx.builtins.annotations.async =>
            return S(Annot.Async()(tree.toLoc))
          case ctx.builtins.annotations.buffered =>
            return S(Annot.Bufferable(false)(tree.toLoc))
          case ctx.builtins.annotations.bufferable =>
            return S(Annot.Bufferable(true)(tree.toLoc))
          case ctx.builtins.annotations.pure =>
            return S(Annot.Pure()(tree.toLoc))
          case _ => ()
        case _ => ()
        S(Annot.Trm(trm)(if newResolution then symbol else legacyAnnotSymbol(trm), tree.toLoc))
  
  private def legacyAnnotSymbol(trm: Term): Opt[Symbol] = trm.withoutCaptures match
    case Term.App(base, _) => legacyAnnotSymbol(base)
    case Term.TyApp(base, _) => legacyAnnotSymbol(base)
    case t => t.symbol
  
  /** The identity used to diagnose a repeated annotation across a split definition. */
  private def annotationKey(a: Annot): Opt[Symbol | Annot | Int] = a match
    case t: Annot.Trm => t.symbol
    // These annotations configure one property even when their arguments differ.
    case _: Annot.Config | _: Annot.Debug | _: Annot.JsSymbol => S(a.ordinal)
    case _ => S(a)
  
  private final case class EffectHandlerMethodSpec(
      methodName: Str,
      valueParamName: Opt[Str],
      methodBody: Opt[VarSymbol] => Term,
  )
  
  private def requireEffectMethodValue(methodName: Str, valueSym: Opt[VarSymbol]): Term =
    valueSym match
      case S(sym) => syntheticLocalRef(sym)
      case N => lastWords(s"Missing value parameter for non-local effect handler method '$methodName'.")
  
  /** Mark a handler method as used via symbol direct references, without emitting code. */
  private def markEffectMethodUsed(methodMarker: TempSymbol, callSiteId: Ident): Unit =
    methodMarker.ref(callSiteId)
    ()
  
  /** Give the synthetic import the same module shape as an ordinary import alias,
    * so compiler-inserted selections use normal member resolution and lowering. */
  private def runtimeMember(symbol: DefinitionSymbol[?])(using Ctx): Term =
    interpretRef(runtimeMemberRef(symbol), Trm)
  
  /** The selection of the member `symbol` of the runtime module, which its user interprets: as a term
    * (see `runtimeMember`), or as the class that a definition extends (see `parentOf`). */
  private def runtimeMemberRef(symbol: DefinitionSymbol[?])(using Ctx): Term =
    if newResolution then
      pipeTerm(Ctx.RefElem(State.runtimeModuleSymbol)(N).ref(N), State.runtimeSymbol)
      Ctx.SelElem(State.runtimeSymbol, Ident(symbol.nme), symbol.bms).ref(N)
    else State.runtimeSymbol.ref().synthSel(symbol)
  
  /** Build an effect handler around `body` for non-local control flow. */
  private def mkEffectHandleAbortive(
      handlerSymbol: TempSymbol,
      effectClassName: Str,
      methods: Ls[EffectHandlerMethodSpec],
      body: Term,
  )(using State, Ctx): Term =
    val clsSym = ClassSymbol(DummyTypeDef(Cls), Ident(effectClassName))
    recordDefinitionScope(clsSym)
    val htds = methods.map: spec =>
      val valueSym = spec.valueParamName.map(nme => VarSymbol(Ident(nme), erasedType = N, mut = false))
      val resumeSym = VarSymbol(Ident("resume"), erasedType = N, mut = false)
      val mtdSym = BlockMemberSymbol(spec.methodName, Nil, true)
      val tsym = TermSymbol(Fun, S(clsSym), Ident(spec.methodName))
      rctx.state.recordMemberScope(tsym, ctx.typeBinders)
      val td = TermDefinition(
        Fun,
        mtdSym,
        tsym,
        PlainParamList(valueSym.fold(Nil)(sym => Param.simple(sym) :: Nil))(N) :: Nil,
        Nil,
        N,
        N,
        S(spec.methodBody(valueSym)),
        TermDefFlags.empty.copy(isMethod = true),
        Modulefulness.none,
        Nil,
        N,
      )(N, N, N)
      mtdSym.tsym = S(tsym)
      tsym.defn = S(td)
      mtdSym.complete()
      HandlerTermDefinition(resumeSym, td, Nil)
    clsSym.defn = S(ClassDef.Plain(ctx.getOuter, Cls, clsSym, BlockMemberSymbol(effectClassName, Nil), Nil, N,
      ObjBody(Blk(htds.map(_.td), unit)), N, Nil, Nil, N, ctorAnnotations = Nil)(body.toLoc, body.toLoc, N))
    val parent = if newResolution then runtimeMember(State.nonLocalReturnSymbol) else state.nonLocalRetHandlerTrm
    val handle = new Term.Handle(handlerSymbol, parent, Term.Tup(Nil)(Tree.DummyTup) :: Nil, clsSym, htds, body)(isAbortive = true)
    if newResolution then resolveHandlerReceiver(handle)
    handle
  
  /** Build a non-local effect invocation on `handlerSymbol`. */
  private def mkNonLocalEffectInvocation(
      handlerSymbol: TempSymbol,
      methodName: Str,
      callSiteId: Ident,
      argTrees: Ls[Tree],
      argTerms: Ls[Term],
  )(using Ctx): Term =
    val rs = FlowSymbol.app()
    val mtdTree = new Ident(methodName)
    val argTree = new Tup(argTrees)
    val selection = if newResolution then
      markEffectMethodUsed(handlerSymbol, callSiteId)
      val receiver = ctx.controlHandler(handlerSymbol).getOrElse(
        lastWords("A non-local control handler must belong to an enclosing scope")).ref(N)
      val sel = withTypeBinders(new Term.NewSel(receiver, mtdTree.withLocOf(callSiteId), N)(
        FlowSymbol.sel(callSiteId.name)).withLocOf(callSiteId))
      rctx.recordAccessSite(sel, ctx.scope)
      newSel(sel, ctx.scope)
      sel
    else Term.Sel(handlerSymbol.ref(callSiteId), mtdTree)(
      S(state.nonLocalRet), FlowSymbol.sel(callSiteId.name), N, S(summon))
    app(selection,
      withTypeBinders(Term.Tup(argTerms.map(term => PlainFld(term)))(argTree)),
    )(Tree.DummyApp, N, rs)
  
  private def mkNonLocalContinueInvocation(
      binding: LabelBinding,
      nme: Ident,
  )(using Ctx): Term =
    markEffectMethodUsed(binding.nonLocalContinueMethodMarker, nme)
    mkNonLocalEffectInvocation(binding.nonLocalHandlerSymbol, "continue", nme, Nil, Nil)
  
  private def wrapNonLocalLabelHandlers(
      body: Term,
      nonLocalHandlerSym: TempSymbol,
      nonLocalBreakMethodMarker: TempSymbol,
      nonLocalContinueMethodMarker: TempSymbol,
  )(using State, Ctx): Term =
    val methods =
      (if nonLocalBreakMethodMarker.directRefs.isEmpty then Nil else
        EffectHandlerMethodSpec("break", S("value"), requireEffectMethodValue("break", _)) :: Nil) :::
      (if nonLocalContinueMethodMarker.directRefs.isEmpty then Nil else
        EffectHandlerMethodSpec("continue", N, _ => runtimeMember(State.continueSymbol)) :: Nil)
    if methods.isEmpty then body else
      mkEffectHandleAbortive(nonLocalHandlerSym, "NonLocalLabelEffect", methods, body)
  
  /** A scrutinee reference retains captures until its pattern has been resolved. */
  private type Reference = () => Term
  
  private type Connective = `do`.type | `then`.type
  
  private given Ordering[Loc] = Ordering.by(l => (l.spanStart, l.spanEnd))
  
  /** Keep track of the locations where `do` and `then` are used as connectives. */
  private var kwLocSets = (mutable.SortedSet.empty[Loc], mutable.SortedSet.empty[Loc])
  
  private def reportInconsistentConnectives(kw: Keywrd[Keyword.SplitLike]): Unit =
    (kwLocSets._1.headOption, kwLocSets._2.headOption) match
      case (Some(doLoc), Some(thenLoc)) =>
        raise(ErrorReport(
          msg"Mixed use of `do` and `then` in the `${kw.kw.name}` expression." -> kw.toLoc
            :: msg"Keyword `then` is used here." -> S(thenLoc)
            :: msg"Keyword `do` is used here." -> S(doLoc) :: Nil
        ))
      case _ => ()
  
  private def topmostDefault: SimpleSplit =
    if kwLocSets._1.nonEmpty then Else(Term.UnitVal())(N) else End
  
  private object `~>`:
    infix def unapply(tree: Tree): Opt[(Tree, Tree \/ (Keywrd[Connective], Tree))] = tree match
      case InfixApp(lhs, Keywrd(`and`), rhs) => S((lhs, L(rhs)))
      case InfixApp(lhs, kwTree @ Keywrd(kw: `then`.type), rhs) =>
        kwLocSets._2 ++= kwTree.toLoc
        S((lhs, R((new Keywrd(kw).withLocOf(kwTree), rhs))))
      case InfixApp(lhs, kwTree @ Keywrd(kw: `do`.type), rhs) =>
        kwLocSets._1 ++= kwTree.toLoc
        S((lhs, R((new Keywrd(kw).withLocOf(kwTree), rhs))))
      case _ => N
  
  private def withScopedConnectives
      (kw: Keywrd[Keyword.SplitLike])(evaluate: => SimpleSplit): (IfLikeForm, SimpleSplit) =
    val savedKwLocSets = kwLocSets
    kwLocSets = (mutable.SortedSet.empty, mutable.SortedSet.empty)
    val split = evaluate
    val (result, form) = kw.kw match
      case `if` | `case` =>
        (split ~~: topmostDefault,
          if kwLocSets._1.nonEmpty then IfLikeForm.ImperativeIf else IfLikeForm.ReturningIf)
      case `while` => (split, IfLikeForm.While)
      case `when` => lastWords("`when` keyword should have been desugared before elaboration.")
    reportInconsistentConnectives(kw)
    kwLocSets = savedKwLocSets
    (form, result)
  
  /** Transform trees into a UCS split. */
  protected def split(t: IfLike): Ctxl[Term.IfLike] =
    val (form, split) = withScopedConnectives(t.kw):
      t.split match
      case block: Block => termSplit(block.desugStmts, identity)
      case other: Tree => termSplit(Ls(other), identity)
    ifLike(t.kw.kw, form, split, t.toLoc)
  
  /** Elaborate `case` expressions */
  protected def caseSplit(scrut: VarSymbol, tree: Case): Ctxl[Term.IfLike] =
    val (form, split) = withScopedConnectives(tree.kw):
      patternBranch(() => syntheticLocalRef(scrut), tree.branches, identity)
    ifLike(tree.kw.kw, form, split, tree.toLoc)
  
  protected def mkSplitLet(binding: LocalVarSymbol, term: Term): Head.Let =
    if newResolution then pipeTerm(term, binding)
    Head.Let(binding, term)
  
  protected def mkMatch(scrutinee: Term, pattern: Pattern, consequent: SimpleSplit)(using SrcScope) =
    log(dbg"mkMatch: scrutinee = ${scrutinee.showDbg}, pattern = ${pattern.showDbg}, consequent = ${consequent.showDbg}")
    matchScrutPat(scrutinee, pattern)
    // Captures carry the scope crossings needed to resolve extracted bindings,
    // but matching the value at runtime only needs the underlying reference.
    val ref = scrutinee.withoutCaptures match
      case ref: (Term.Ref | Term.SimpleRef) => ref
      case _ => lastWords("A pattern scrutinee must be a reference")
    Head.Match(ref, pattern, consequent)
  
  /** Elaborate shorthand expressions. */
  protected def shorthandSplit(tree: Tree)(using UnderCtx): Ctxl[SimpleSplit] =
    val affirmative = Else(Term.Lit(BoolLit(true)))(N)
    val negative = Else(Term.Lit(BoolLit(false)))(N)
    val (scrutinee, pattern) :: matches = disaggregate(tree)
    subterm(scrutinee).reference: scrutinee =>
      lazy val innerSplit: Ctxl[SimpleSplit] = expandMatches(matches)(affirmative)
      pattern match
        case Block(Nil) =>
          val recordPattern = Pattern.Record(Nil).withLocOf(pattern)
          mkMatch(scrutinee(), recordPattern, innerSplit) ~: negative
        case Block(trees) => trees.foldRight(negative):
          case (pattern, alternative) =>
            mkMatch(scrutinee(), this.pattern(pattern), innerSplit) ~: alternative
        case _ =>
          val firstPattern = this.pattern(pattern)
          firstPattern.variables.report
          (ctx ++ firstPattern.variables.bindings).givenIn:
            mkMatch(scrutinee(), firstPattern, innerSplit) ~: negative
  
  /** Desugar a list of trees as a term split. The returned function takes a
    * function, which takes a `Ctx` and returns a `SimpleSplit` representing
    * the _alternative_ split, and returns a `SimpleSplit` representing the
    * split of the given trees. */
  /** Desugar a list of trees as a term split, where `mk` wraps the trees of scrutinees
    * in the prefixes of the enclosing operator splits (see the `OpApp` case of `termBranch`). */
  private def termSplit(ts: Ls[Tree], mk: Tree => Tree): Ctxl[SimpleSplit] =
    val (_, splits) = ts.foldLeft((ctx, Ls[SimpleSplit]())):
      case ((curCtx, splits), t) =>
        termBranch(t, mk)(using curCtx).mapSecond(_ :: splits)
    concatenate(splits)
  
  /** Concatenate a sequence of splits and report warning for splits that come
    * after a split which ends with an `else` branch. */
  private def concatenate(splits: Ls[SimpleSplit]): SimpleSplit =
    // The first element is a list of branches. The second element is
    // - `N` if no `else` branch has been found; or
    // - `S((default, unreachables))` if `default` is the first `else` branch
    //   in the split and all splits thereafter will be added to `unreachables`.
    val z: (Ls[Head], Opt[(Else, Ls[SimpleSplit])]) = (Nil, N)
    val (reachables, elseRest) = splits.reverseIterator.foldLeft(z):
      // This is the case when we haven't found an `else` branch yet.
      case ((branches, N), split) =>
        @tailrec
        def go(acc: Ls[Head], split: SimpleSplit): (Ls[Head], Opt[Else]) =
          split match
            case Cons(branch, tail) => go(branch :: acc, tail)
            case els: Else => (acc, S(els))
            case End => (acc, N)
        go(branches, split).mapSecond(_.map(_ -> (Nil: Ls[SimpleSplit])))
      case ((branches, S((default, unreachables))), split) =>
        (branches, S((default, split :: unreachables)))
    // Report unreachables splits.
    elseRest match
      case S((default, unreachables)) =>
        val messages = unreachables.reverseIterator.map: split =>
          msg"This branch is unreachable." -> split.toLoc
        .toList
        if messages.nonEmpty then
          raise(WarningReport((msg"This catch-all clause makes the following branches unreachable." -> default.toLoc :: messages)))
      case N => ()
    // Reconstruct the split from the reachable `heads`.
    reachables.foldLeft(elseRest.fold(SimpleSplit.End)(_._1)):
      case (innerSplit, branch) => branch ~: innerSplit
  
  /** Handle the common cases of branches in splits. */
  private def branch(using Ctx): Cfg[PartialFunction[Tree, (Ctx, SimpleSplit)]] =
    // Interleaved-`let` bindings like `{ x is A then 0; let x = 1; ... }`.
    case LetLike(Keywrd(`let`), ident: Ident, S(rhsTree), N) =>
      val symbol = VarSymbol(ident, mut = true)
      val head = mkSplitLet(symbol, term(rhsTree, Trm))
      ((ctx + (ident.name -> symbol)), head ~: End)
    // Interleaved-`do` statements like `{ x is A then 0; do log(1); ... }`.
    case PrefixApp(Keywrd(`do`), rhsTree) =>
      (ctx, mkSplitLet(TempSymbol(N, initErasedType = N, "unused"), term(rhsTree, Trm)) ~: End)
    // Although the `else`-clause marks the end of the split, we cannot
    // stop and still have to elaborate the remaining trees.
    case PrefixApp(kwTree @ Keywrd(`else`), elseTree) =>
      (ctx, Else(term(elseTree, Trm))(S(new Keywrd(`else`).withLocOf(kwTree))))
  
  private def expandMatches(matchesTree: Ls[TT])(consequent: Ctxl[SimpleSplit]): Ctxl[SimpleSplit] =
    val z = (ctx, Ls[(Term, Pattern)]())
    // Elaborate the term and the pattern in each match.
    val (innerCtx, matches) = matchesTree.foldLeft(z):
      case ((curCtx, matches), (scrutineeTree, patternTree)) =>
        val scrutinee = term(scrutineeTree, Trm)(using curCtx)
        val pattern = this.pattern(patternTree)(using curCtx)
        pattern.variables.report
        val resCtx = curCtx ++ pattern.variables.bindings
        (resCtx, (scrutinee, pattern) :: matches)
    // As `matches` is reversed, we should process it from the left.
    val split = matches.foldLeft(consequent(using innerCtx)):
      case (innerSplit, (scrutinee, pattern)) =>
        scrutinee.reference: scrutineeRef =>
          mkMatch(scrutineeRef(), pattern, innerSplit) ~: End
    split
  
  private def termBranch(t: Tree, mk: Tree => Tree): Ctxl[(Ctx, SimpleSplit)] = branch.appOrElse(t):
    case block: Block => (ctx, termSplit(block.desugStmts, mk))
    case lhs is rhs => (ctx, term(mk(lhs), Trm).reference(patternBranch(_, rhs, identity)))
    // Several matches followed by `and`, `do`, or `then`.
    case matchesTree ~> consequent =>
      val (coda, patternTree) :: matches = disaggregate(matchesTree)
      def innerSplit(using ctx: Ctx) = expandMatches(matches):
        consequent match
          case L(tree) => termSplit(Ls(tree), identity)
          case R((kw, tree)) => Else(term(tree, Trm))(S(kw))
      val split = coda match
        case Under() => innerSplit
        case coda => term(mk(coda), Trm).reference: scrutinee =>
          val pattern = this.pattern(patternTree)
          val innerCtx = ctx ++ pattern.variables.bindings
          mkMatch(scrutinee(), pattern, innerSplit(using innerCtx)) ~: End
      (ctx, split)
    // Handle splits on binary operators.
    // * Each branch scrutinee `rhs` is elaborated as the tree `lhs op rhs`, as in the non-split form,
    // * so that, eg, the RHS of `|>` delimits underscore lambdas (see `underscoreDelimitingSides`).
    case OpApp(lhs, ident: Ident, rhs :: Nil) =>
      val lhsTerm = if underscoreDelimitingSides(ident)._1 then delimitedTerm(lhs, Trm, alwaysLambda = false) else term(lhs, Trm)
      val split = lhsTerm.reference: lhs =>
        termSplit(rhs :: Nil, ((rhs: Tree) => OpApp(Tree.Trm(lhs()), ident, rhs :: Nil)) andThen mk)
      (ctx, split)
    case OpSplit(lhs, rhss) =>
      val split = term(mk(lhs), Trm).reference: lhs =>
        val (_, splits) = rhss.foldLeft((ctx, Ls[SimpleSplit]())):
          case ((curCtx, splits), t) =>
            operatorBranch(lhs, t)(using curCtx).mapSecond(_ :: splits)
        concatenate(splits)
      (ctx, split)
    // Unrecognized term split.
    case _ =>
      error(msg"Unrecognized term split (${t.describe})" -> t.toLoc)
      (ctx, End)
  
  private def operatorBranch(scrutinee: Reference, rhs: Tree): Ctxl[(Ctx, SimpleSplit)] =
    branch.appOrElse(rhs): rhsTree =>
      termBranch(rhsTree.splitOn(Tree.Trm(scrutinee())), identity)
  
  private def patternBranch(scrutinee: Reference, t: Tree, mk: Tree => Tree): Ctxl[SimpleSplit] = t match
    case prefix: PrefixOpApp => patternBranch(scrutinee, prefix.toApp, mk)
    case block: Block =>
      val (_, splits) = block.desugStmts.foldLeft((ctx, Ls[SimpleSplit]())):
        case ((curCtx, splits), t) =>
          branch(using curCtx).lift(t).getOrElse:
            (curCtx, patternBranch(scrutinee, t, mk)(using curCtx))
          .mapSecond(_ :: splits)
      concatenate(splits)
    case App(ctor: ucs.Ctor, Tup(rhss)) =>
      val nl = (t: Tree) => mk(App(ctor, Tup(t :: Nil)))
      patternBranch(scrutinee, Block(rhss), nl)
    case Annotated(annotation, target) =>
      patternBranch(scrutinee, target, Annotated(annotation, _) |> mk)
    case patternAndMatches ~> consequentTree =>
      val (firstPatternTree, _) :: matches = disaggregate(patternAndMatches)
      val firstPattern = this.pattern(mk(firstPatternTree))
      firstPattern.variables.report
      (ctx ++ firstPattern.variables.bindings).givenIn:
        val split = expandMatches(matches):
          consequentTree match
            case L(tree) =>
              termSplit(Ls(tree), identity)
            case R((kw, tree)) => Else(term(tree, Trm))(S(kw))
        mkMatch(scrutinee(), firstPattern, split) ~: End
    case _ =>
      error(msg"Unrecognized pattern split (${t.describe})." -> t.toLoc)
      Else(Term.Error().withLocOf(t))(N).withLocOf(t) // To inspect the source of errors.
  
  extension (term: Term)
    private inline def reference(continuation: Reference => SimpleSplit): SimpleSplit =
      term match
        // Local bindings already name the scrutinee; other legacy references can
        // expand during resolution and must be evaluated once before sharing.
        case Term.Ref(symbol: LocalVarSymbol) => continuation(() => symbol.ref().withLocOf(term))
        // Captured local references still name a local binding. Other references,
        // including `this`, need one for the simple split's scrutinee cache.
        case _ => term.withoutCaptures match
          case Term.SimpleRef(_: LocalVarSymbol) => continuation(() => term)
          // Member references can invoke getters; evaluate those only once.
          case _ =>
            val symbol = TempSymbol(N, initErasedType = N, "scrut")
            mkSplitLet(symbol, term) ~: continuation(() => syntheticLocalRef(symbol))
  
  private type TT = (Tree, Tree)
  
  /** Decompose a `Tree` of conjunct matches. The tree is from the same line in
   *  the source code and followed by a `then`, or `and` with a continued line.
   *  A formal definition of the conjunction is:
   *
   *  ```bnf
   *  conjunction ::= conjunction `and` conjunction  # conjunction
   *                | term `is` pattern              # pattern matching
   *                | term                           # Boolean condition
   *  ```
   *
   *  Each match is represented by a pair of a _coda_ and a _pattern_ that is
   *  yet to be elaborated. For boolean conditions, the pattern is a `BoolLit`.
   *
   *  This function does not invoke elaboration and the implementation utilizes
   *  functional lists to avoid calling the `reverse` method on the output,
   *  which returns type `List[T]` instead of `::[T]`. See paper _A Novel
   *  Representation of Lists and Its Application to the Function_ for details.
   *
   *  @param tree the tree to desugar
   *  @return a non-empty list of scrutinee and pattern pairs represented in
   *          type `::[T]` (instead of `List[T]`) so that the head element
   *          can be retrieved in a type-safe manner
   */
  private def disaggregate(tree: Tree): ::[TT] =
    def go(tree: Tree, acc: TT => ::[TT]): () => ::[TT] = tree match
      case lhs `and` rhs  => go(lhs, ::(_, go(rhs, acc)()))
      case lhs `or` rhs   =>
        error(msg"Logical `or` is not yet supported." -> tree.toLoc)
        go(lhs, ::(_, go(rhs, acc)())) // FIXME: this is currently copy-pasted from the `and` case
      case scrut `is` pat => () => acc((scrut, pat))
      case test           => () => acc((test, Tree.BoolLit(true)))
    go(tree, ::(_, Nil))()
  
  // Callers specify the interpretation at each elaboration entry point. Keeping
  // it explicit (rather than implicit) prevents a target's interpretation from
  // leaking into its value operands.
  // * In the old underscore syntax, every term delimits the implicit lambda of its `_` placeholders.
  // * In the new syntax, only some positions do (see `delimitedTerm`), and placeholders elsewhere are illegal.
  def term(tree: Tree, interp: Interpretation): Ctxl[Term] =
    if lang.newUnderscoreAndApplicationSyntax then
      trace[Term](dbg"Elab term ${tree.showDbg}", r => s"~> ${r.showDbg}"):
        given UnderCtx = UnderCtx.none
        subterm(tree, interp)
    else delimitedTerm(tree, interp, alwaysLambda = false)
  
  /** Elaborate `tree` as a term that delimits an implicit lambda, whose parameters are the `_` placeholders
    * of `tree` that are not delimited by one of its subterms, as in the body of `=> _ + 1`.
    * An explicit prefix `=>` always creates a lambda; implicit delimiters leave
    * placeholder-free expressions eager. */
  def delimitedTerm(tree: Tree, interp: Interpretation, alwaysLambda: Bool): Ctxl[Term] =
  trace[Term](dbg"Elab term ${tree.showDbg}", r => s"~> ${r.showDbg}"):
    val unders = mutable.ArrayBuffer.empty[VarSymbol]
    given UnderCtx = UnderCtx(S(unders))
    val st = subterm(tree, interp)
    if unders.isEmpty && !alwaysLambda then st
    else
      val params = unders.iterator.map(Param.simple).toList
      withTypeBinders(Term.Lam(PlainParamList(params)(N), st)(N))
  
  /** Record the explicit type binders in scope where `term` is written, for
    * new resolution's binder-support analysis (see NewResolver.shapeSupport).
    * Every lambda, tuple, record, application, construction, type application,
    * pattern target, and async expression is recorded where it is created, before
    * any listener can build its shape: `app` and `mkNew` install resolution
    * listeners immediately, and a tuple is observed as soon as the application
    * consuming it is. References and selections, which can invoke a by-name
    * definition at their site, are recorded too.
    * Legacy-resolution units record these too, since new-resolution consumers
    * can import their syntax.
    */
  private def withTypeBinders(term: Term)(using Ctx): term.type =
    rctx.recordLexicalBinders(term, ctx.typeBinders)
    term
  
  /** Record the type binders and resolution scopes enclosing a class-like
    * definition before elaborating its members, for new resolution (see
    * NewResolver.lexicalBinders and NewResolver.splitReceiverPath). Named type
    * definitions, anonymous refinements, and effect handler classes all have
    * members whose shapes resolution can observe. Legacy-resolution units
    * record these too, since new-resolution consumers can import them.
    */
  private def recordDefinitionScope(symbol: AnyDefinitionSymbol)(using Ctx): Unit =
    rctx.state.recordScope(symbol, ctx.typeBinders, ctx.resolutionBoundaries)
  
  /** A record field is a term definition (see RcdField.apply) written where its
    * record is. A structural projection of the field can instantiate a by-name
    * member there (see NewResolverState.siteBinders).
    */
  private def recordFieldScope(field: RcdField)(using Ctx): RcdField =
    rctx.state.recordMemberScope(field.tsym, ctx.typeBinders)
    if newResolution then
      field.tsym.defn.foreach(_.sign.foreach(registerSignature))
      field.rhs match
        case Term.WildcardTy(input, _) => input.foreach(registerSignature)
        case _ => ()
    val key = field.key.orElse(symbolKey(field.field, required = false))
    field.copy()(field.mut, key)

  /** Elaborate explicit input and output bounds on a type argument or mutable record field. */
  private def wildcardType(tree: Tree)(using Ctx, UnderCtx): Opt[Term.WildcardTy] = tree.deparenthesized match
    case Modified(kw @ Keywrd(Keyword.`in`), input) =>
      S(new Term.WildcardTy(S(subterm(input, Tpe)), N).mkLocWith(kw))
    case Modified(kw @ Keywrd(Keyword.`out`), output) =>
      S(new Term.WildcardTy(N, S(subterm(output, Tpe))).mkLocWith(kw))
    case bounds @ InOut(input, output) =>
      S(new Term.WildcardTy(S(subterm(input, Tpe)), S(subterm(output, Tpe))).withLocOf(bounds))
    case _ => N
  
  /** An async expression wraps the values of `target` in a promise, whose payload
    * reads the binders in scope where the expression is written (see
    * NewResolver.resultType).
    */
  private def annotated(annotation: Annot, target: Term)(using Ctx): Term.Annotated = annotation match
    case _: Annot.Async => withTypeBinders(new Term.Annotated(annotation, target))
    case _ => Term.Annotated(annotation, target)
  
  private def app(lt: Term, rt: Term)(tree: Tree.App, typ: Opt[legacy.Type], resSym: FlowSymbol)(using Ctx): Term =
    val arity = rt match
      case Term.Tup(_ :: Nil) => S(BuiltinSymbol.Arity.Unary)
      case Term.Tup(_ :: _ :: Nil) => S(BuiltinSymbol.Arity.Binary)
      case _ => N
    def select(sym: BuiltinSymbol): BuiltinSymbol =
      arity.flatMap(a => State.builtinOpsByArity.get((sym.nme, a))).getOrElse(sym)
    val appliedFun = lt match
      case ref @ Term.Ref(sym: BuiltinSymbol) =>
        val selected = select(sym)
        if selected is sym then ref else selected.ref(ref.tree)
      case ref @ Term.SimpleRef(sym: BuiltinSymbol) =>
        val selected = select(sym)
        if selected is sym then ref else Term.SimpleRef(selected)(ref.tree).withLocOf(ref)
      case _ => lt
    val res = withTypeBinders(new Term.App(appliedFun, rt)(tree, typ, resSym))
    if newResolution then resolveApplication(res)
    res
  
  /** With the new underscore syntax, some operator operands delimit their own implicit lambdas:
    *  - the RHS of an operator whose name ends with `>` (such as `|>` and `>>`),
    *    so that `x |> _ + 1` means `x |> (y => y + 1)`;
    *  - the LHS of an operator whose name starts with `<` (such as `<|` and `<<`),
    *    so that `_ + 1 <| x` means `(y => y + 1) <| x`.
    * The builtin comparisons `>`, `<`, and `<=` are excluded,
    * so that, eg, `x |> (100 > _)` means `x |> (y => 100 > y)`.
    * Returns whether the LHS and whether the RHS of `op` delimit implicit lambdas. */
  private def underscoreDelimitingSides(op: Tree): (Bool, Bool) = op match
    case Ident(name) if lang.newUnderscoreAndApplicationSyntax =>
      (name.startsWith("<") && name =/= "<" && name =/= "<=", name.endsWith(">") && name =/= ">")
    case _ => (false, false)
  
  /** Named and spread arguments carry syntax around their value; that syntax must survive
    * introducing an implicit lambda or embedding an already elaborated operand. */
  private def mapArgumentValue(arg: Tree)(f: Tree => Tree): Tree = arg match
    case InfixApp(key, kw @ Keywrd(Keyword.`:`), value) => InfixApp(key, kw, f(value)).withLocOf(arg)
    case Spread(kw, S(value)) => Spread(kw, S(f(value))).withLocOf(arg)
    case _ => f(arg)
  
  /** Preserve operator-specific placeholder boundaries before exposing the argument list to `\`.
    * Infix operands also inherit an enclosing underscore lambda when their operator does not delimit one;
    * embedding their elaborated terms preserves that scope even with legacy call-argument delimiters.
    * Non-delimiting prefix operands stay as syntax for the unary type and dereference interpretations. */
  private def operatorApp(tree: PrefixOpApp | OpApp)(using Ctx, UnderCtx): Tree.App =
    def operand(arg: Tree, delimits: Bool): Tree = mapArgumentValue(arg): value =>
      Tree.Trm(if delimits then delimitedTerm(value, Trm, alwaysLambda = false) else subterm(value)).withLocOf(value)
    val (op, args) = tree match
      case PrefixOpApp(op, rhs) =>
        (op, (if underscoreDelimitingSides(op)._2 then operand(rhs, true) else rhs) :: Nil)
      case OpApp(lhs, op, rhss) =>
        val (lhsDelimits, rhsDelimits) = underscoreDelimitingSides(op)
        (op, operand(lhs, lhsDelimits) :: rhss.map(operand(_, rhsDelimits)))
    new App(op, Tup(args)).withLocOf(tree)
  
  /** `f(args) \ a` means `f(args, a)`, and `f \ a` means `f(a)`; returns the corresponding application tree.
    * Prefix and infix operator applications expose their arguments in the same way.
    * Braces around the LHS are transparent, so that `{f \ a} \ b` means `f(a, b)`,
    * which is also what the operator split of `f` on lines `\ a` and `\ b` means,
    * as it is elaborated as `(f \ a) \ b` (`\` being otherwise right-associative).
    * Parentheses are not transparent, as they delimit subexpressions: `(f \ a) \ b` means `f(a)(b)`.
    * With the new underscore syntax, the argument delimits its own implicit lambda,
    * so that `xs.map \ _ + 1` means `xs.map(x => x + 1)`; this is done here rather than in
    * `Tree.desugared`, which does not know the language version. */
  private def backslashApp(lhs: Tree, rhs: Tree)(using Ctx, UnderCtx): Tree.App =
    // These delimiters are implicit: synthesizing a prefix `=>` would also
    // suspend arguments without placeholders instead of passing their values.
    def delimited(value: Tree): Tree =
      Tree.Trm(delimitedTerm(value, Trm, alwaysLambda = false)).withLocOf(value)
    // * Field-shaped arguments, such as `key: a` and `...xs` (see `fld`), are not expressions,
    // * so only their values delimit implicit lambdas.
    val arg =
      if lang.newUnderscoreAndApplicationSyntax then mapArgumentValue(rhs)(delimited)
      else rhs
    def withAppendedArg(lhs: Tree): Opt[Tree.App] = lhs.desugared match
      case InfixApp(lhs, Keywrd(Keyword.backslash), rhs) => withAppendedArg(backslashApp(lhs, rhs))
      case op: (PrefixOpApp | OpApp) => withAppendedArg(operatorApp(op))
      case App(f, Tup(args)) => S(App(f, Tup(args :+ arg)))
      case Bra(BracketKind.Curly, Block(stmt :: Nil)) => withAppendedArg(stmt)
      case _ => N
    withAppendedArg(lhs).getOrElse(App(lhs, Tup(arg :: Nil)))
  
  private def assignment(lhs: Term, rhs: Term)(using Ctx): Term.Assgn =
    // Resolve the term interpretation of the l-value before lowering. The
    // selected definition is recorded even when its value publishes no shape.
    // Use this for synthesized assignments as well as source-level `set`.
    if newResolution then
      listenTerm(lhs)(_ => ())
      assignArrayElement(lhs, rhs)
      assignVariable(lhs, rhs)
      assignField(lhs, rhs, ctx.scope)
    Term.Assgn(lhs, rhs)

  def ifLike(kw: Keyword.SplitLike, form: IfLikeForm, split: SimpleSplit, loc: Opt[Loc]): Term.IfLike =
    val res = new Term.IfLike(kw, form, split).withLoc(loc)
    if newResolution then
      // Imperative branches are evaluated for effects; lowering discards their
      // values and returns unit, including when a loop executes zero iterations.
      if form.isImperative then
        if completesNormally(res) then pipeTerm(unit, res)
      else split.results.foreach: trm =>
          pipeTerm(trm, res)
    res
  
  
  /** Elaborate a tuple literal and give a lazy concatenation the result interface of its runtime constructor. */
  private def tupleLiteral[T <: Term.Tup | Term.CtxTup](tuple: T, interp: Interpretation)(using Ctx, UnderCtx): T =
    withTypeBinders(tuple)
    if interp != Tpe && tuple.hasLazySpread then
      if !newResolution then
        // New-resolution importers can observe values from units that recorded no constructor interface.
        tuple.currentShapes.add(UnknownValueShape.at(tuple))
      else
        val tree = tuple.tree
        // Flatten the operands for positional inference. The runtime constructor independently
        // determines the collection's members, including materialize and its implementation of slice.
        val layout = withTypeBinders(new Term.Tup(tuple.fields.map:
          case spread: Spd => spread.copy(k = SpreadKind.Eager)
          case field => field
        )(tree))
        val constructor = Option.when(State.runtimeSymbolsInitialized):
          val runtimeTuple = runtimeMember(State.tupleSymbol)
          def member(name: Str): Tree = Tree.Sel(Tree.Trm(runtimeTuple), Ident(name)).withLocOf(tree)
          val arguments = tuple.fields.flatMap:
            case Spd(SpreadKind.Lazy, operand, _) =>
              PlainFld(subterm(member("split"))) :: PlainFld(operand) :: Nil
            case element => element :: Nil
          val target = member("lazyConcat")
          app(subterm(target), withTypeBinders(Term.Tup(arguments)(tree)))(
            new Tree.App(target, tree).withLocOf(tree), N, FlowSymbol.app())
        resolveLazyTuple(tuple, layout, constructor)
    tuple

  /** Request the reference's term interpretation in expression positions.
    * Listeners can wait for forward definitions to complete.
    */
  private def interpretRef(ref: Term, interp: Interpretation): Term =
    if newResolution then interp match
      case Trm | Annt => requireTerm(ref)
      case Rcvr(_) => listenReceiver(ref)(_ => ())
      case Tpe => typeResolution(ref).requireType()
      case _ => ()
    ref

  // Most recursive operands are terms. Transparent wrappers must explicitly
  // forward their interpretation; class, pattern, and type operands specify theirs.
  def subterm(tree: Tree, interp: Interpretation = Trm): Ctxl[UnderCtx ?=> Term] =
  trace[Term](dbg"Elab subterm ${tree.showDbg}", r => s"~> ${r.showDbg}"):
    
    def error = Term.Error().withLocOf(tree)

    def invalMLReference(op: => Term): Term =
      if newResolution then
        raise(ErrorReport(msg"InvalML region and reference operations require legacy resolution." -> tree.toLoc :: Nil))
        error
      else op.withLocOf(tree)
    
    /** Elaborate the parameters of a function type. Unlike other tuples, these may be marked optional,
      * as in `(Int, Int?) -> Int`, in which case the parameter type also includes `null`,
      * or droppable, as in `(Int, drop Int) -> Int`. */
    def funTyParams(lhs: Tree): Term = lhs match
      case tree @ Tup(fields) =>
        val namedElems = fields.map:
          case PrefixApp(Keywrd(Keyword.`drop`), field) => fld(field, Tpe) match
            case f: Fld => f.copy(flags = f.flags.copy(droppable = true))
            case spd: Spd => spd.copy(droppable = true)
          case opt @ Optional(t) =>
            Fld(FldFlags.empty.copy(opt = true), optionalType(term(t, Tpe), opt.toLoc), N)
          // * Mirrors the elaboration of named fields in `fld`.
          case field @ InfixApp(Optional(id: Ident), Keywrd(Keyword.`:`), rhs) =>
            Fld(FldFlags.empty.copy(opt = true), Term.Lit(StrLit(id.name).withLocOf(id)), S(optionalType(arg(rhs, Tpe), field.toLoc)))
          case field => fld(field, Tpe)
        // Parameter names label positions; they are not singleton string types.
        // Normalize named fields here so resolution, erasure, and other consumers
        // all read the parameter type from the same tuple element.
        val elems = namedElems.map:
          case f @ Fld(_, _, S(tpe)) => f.copy(term = tpe, asc = N)
          case elem => elem
        fields.lazyZip(elems).foldLeft(ParameterOrder.empty):
          case (order, (field, Fld(flags, _, _))) =>
            order.checkFixed(flags.opt, field.toLoc)
            order.next(flags.opt, false)
          case (order, (field, _: Spd)) =>
            order.checkVariadic(field.toLoc)
            order.next(false, true)
        withTypeBinders(Term.Tup(elems)(tree))
      case _ => subterm(lhs, Tpe)
    
    def mkNew(cls: Term, args: Ls[Term], rft: Opt[ClassSymbol -> ObjBody])(typ: Opt[legacy.Type]): Term.New =
      val res = withTypeBinders(new Term.New(cls, args, rft)(FlowSymbol.neww(), typ).withLocOf(tree))
      // The synthetic parent of an anonymous refinement (below) instantiates the same class at the same site,
      // so only this expression accesses the class's constructor.
      if newResolution then rctx.recordAccessSite(res, ctx.scope)
      rft.foreach: (symbol, body) =>
        // An anonymous refinement is a concrete subclass too. Publish its declaration
        // so override lookup, super references and implementation checks use the same graph.
        // The written class and arguments occur outside the anonymous class's scope.
        // Its synthetic extends clause crosses that boundary just like a named class.
        // Being written in that outer scope, it records the outer type binders,
        // which `resolveNew` consults when instantiating the parent class.
        def captured(term: Term): Term = if newResolution then Term.Capture(term, symbol) else term
        val parent = withTypeBinders(
          new Term.New(captured(cls), args.map(captured), N)(FlowSymbol.neww(), typ).withLocOf(tree))
        if newResolution then resolveNew(parent, asParent = true)
        // The header of an anonymous class is its instantiation, `new C(args)`, without the refinement body.
        val headerLoc = tree.toLoc.map(_.left ++ Loc(cls :: args))
        val definition = ClassDef.Plain(ctx.getOuter, syntax.Cls, symbol,
          BlockMemberSymbol(symbol.nme, Nil), Nil, S(parent), body, N, Nil, Nil, N, ctorAnnotations = Nil)(tree.toLoc, headerLoc, N)
        symbol.defn = S(definition)
        registerInheritance(definition)
      // In `(new C()).class`, elaborateSelection gives the receiver `new C()` the Clss interpretation.
      // The selection can read an instance field named `class`. Constructing the receiver requires
      // the usual direct-construction checks, including that C must be open if it names an object.
      if newResolution then resolveNew(res, asParent = interp == Interpretation.Parent || rft.nonEmpty)
      res
    
    def elaborateProjection(prefix: Term, cls: Term, name: Ident): Term =
      // The qualifier denotes a class even when its source is a stored constructor.
      // Resolve that interpretation on the qualifier itself, as for explicit `.class`.
      val qualifier = withTypeBinders(new Term.NewSel(cls, new Ident("class"), N)(FlowSymbol.sel("class")).withLocOf(cls))
      val res = withTypeBinders(new Term.NewSel(prefix, name, S(qualifier))(FlowSymbol.selProj(name.name)).withLocOf(tree))
      rctx.recordAccessSite(res, ctx.scope)
      newSel(res, ctx.scope)
      interpretRef(res, interp)

    /** Fallback to a normal selection + application when label-specific handling does not apply. */
    def mkNonLabelSelectionApp(tree: App, sel: Sel, args: Ls[Tree]): Term =
      val sym = FlowSymbol.app()
      val lt = subterm(sel)
      val rt = subterm(Tup(args))
      app(lt, rt)(tree, N, sym)
    
    def elaborateSelection(tree: Sel): Term =
      // `.class` chooses the class overload before requesting a receiver value.
      // Interpreting C as a receiver first would also select its companion.
      val preTrm = subterm(tree.prefix,
        if newResolution && tree.name.name == "class" then Clss(allowImplicitNamespaces = false) else interp.selectionReceiver)
      // Virtual modules have no runtime object. Recognize their literal members
      // before constructing a runtime selection, in either resolution mode.
      // Compare symbols so user-defined bindings named `source` or `unsafe` stay ordinary.
      val sym = if newResolution then preTrm.withoutCaptures match
        case Term.MemberRef(bms) if bms === ctx.builtins.source.bms =>
          ctx.builtins.source.module.tree.definedSymbols.get(tree.name.name)
        case Term.MemberRef(bms) if bms === ctx.builtins.unsafe.bms =>
          ctx.builtins.unsafe.module.tree.definedSymbols.get(tree.name.name)
        case _ => N
      else resolveField(tree.name, preTrm.symbol, tree.name)
      if sym.contains(ctx.builtins.source.line) then
        val loc = tree.toLoc.getOrElse(???)
        val (line, _, _) = loc.origin.fph.getLineColAt(loc.spanStart)
        Term.Lit(IntLit(loc.origin.startLineNum + line))
      else if sym.contains(ctx.builtins.source.name) then
        Term.Lit(StrLit(ctx.getOuter.map(_.nme).getOrElse("")))
      else if sym.contains(ctx.builtins.source.file) then
        val loc = tree.toLoc.getOrElse(???)
        Term.Lit(StrLit(loc.origin.fileName.toString))
      else if sym.contains(ctx.builtins.unsafe.undefined) then
        Term.Lit(UnitLit(false).withLocOf(tree))
      else if newResolution then
        val res = withTypeBinders(new Term.NewSel(preTrm, tree.name, N)(FlowSymbol.sel(tree.name.name)).withLocOf(tree))
        rctx.recordAccessSite(res, ctx.scope)
        newSel(res, ctx.scope)
        interpretRef(res, interp)
      else
        Term.Sel(preTrm, tree.name)(sym, FlowSymbol.sel(tree.name.name), N, S(summon))
    
    tree.desugared match
    case Tree.Trm(term) => interpretRef(term, interp)
    case unt @ Unt() => unit.withLocOf(unt)
    // Argument and parameter lists have already been consumed by their enclosing syntax.
    // A remaining parenthesized block would silently discard all but its last expression.
    case Bra(Round, _: Block) =>
      raise(ErrorReport(msg"Parentheses must contain a single expression; use '{ ... }' for a block or record" -> tree.toLoc :: Nil))
      error
    case Bra(k, e) =>
      k match
      case Round =>
      case Curly =>
      case _ =>
        raise(ErrorReport(msg"Unsupported ${k.name} in this position" -> tree.toLoc :: Nil))
      // * In the old syntax, parentheses delimit underscore lambdas, so `e` is elaborated with `term`.
      // * In the new syntax, only `=>` and the RHS of operators ending with `>` delimit them,
      // * so parentheses are transparent, and `x |> (_ + 1)` means `x |> (y => y + 1)`.
      if lang.newUnderscoreAndApplicationSyntax then subterm(e, interp)
      else term(e, interp)
    // Empty braces in term or type position denote a record. Statement bodies
    // use `block` directly and still produce Unit; its expression spelling is `()`.
    case Block(Nil) =>
      withTypeBinders(Term.Rcd(mut = false, Nil)).withLocOf(tree)
    case b: Block =>
      ctx.nestLocal("‹block›", isTopLevel = false).givenIn:
        block(b, hasResult = true, resultInterp = interp)._1 match
        case Term.Blk(Nil, res) => res
        case res => res
    case lit: Literal =>
      Term.Lit(lit)
    case d: Def =>
      subterm(Block(d :: Unt() :: Nil), interp)
    case LetLike(kw @ Keywrd(`let`), lhs, rhso, S(bod)) =>
      subterm(Block(LetLike(kw, lhs, rhso, N) :: bod :: Nil), interp)
    case LetLike(kw @ Keywrd(`let`), lhs, rhso, N) =>
      raise(ErrorReport(
        msg"Expected a body for let bindings in expression position" ->
          tree.toLoc :: Nil))
      block(LetLike(kw, lhs, rhso, N) :: Nil, hasResult = true)._1
    case LetLike(Keywrd(`set`), lhs, S(rhs), N) =>
      assignment(subterm(lhs), subterm(rhs))
    case LetLike(Keywrd(`set`), lhs, N, N) =>
      raise(ErrorReport(
        msg"Expected a right-hand side for this assignment" ->
          tree.toLoc :: Nil))
      error
    case LetLike(Keywrd(`set`), lhs, S(rhs), S(bod)) =>
      // * Backtracking assignment
      if ctx.potentiallyInstrumented then
        raise(ErrorReport(
          msg"Backtracking assignment is not supported with effect handlers enabled" ->
            tree.toLoc :: Nil))
        error
      else
        val lt = subterm(lhs)
        val sym = TempSymbol(S(lt), initErasedType = N, "old")
        Blk(
          LetDecl(sym, Nil)(tree.toLoc) :: defineVar(sym, lt)(tree.toLoc) :: Nil, Term.Try(Blk(
            assignment(lt, subterm(rhs)) :: Nil,
            subterm(bod, interp),
        ), assignment(lt, syntheticLocalRef(sym))))
    case LetLike(Keywrd(Keyword.`set`), _, N, S(_)) =>
      raise:
        ErrorReport(msg"Expected a right-hand side for this assignment" -> tree.toLoc :: Nil)
      error
    case TryFinally(tryBody, finallyBody) =>
      Term.Try(subterm(tryBody, interp), subterm(finallyBody))
    case (hd @ Hndl(id: Ident, c, Block(sts_), S(bod))) => ctx.nest(OuterCtx.LambdaOrHandlerBlock).givenIn:
      
      val sym = VarSymbol(id, erasedType = N, mut = true)
      log(dbg"Processing `handle` statement $id (${sym}) ${ctx.outer}")
      
      val derivedClsSym = ClassSymbol(Tree.DummyTypeDef(syntax.Cls), Tree.Ident(s"Handler$$${id.name}$$"))
      recordDefinitionScope(derivedClsSym)
      val Apps(base, argss) = c
      val cp = subterm(base, Clss(allowImplicitNamespaces = false))
      // A handler always constructs its parent; omitting arguments invokes its
      // first parameter list with no arguments, including optional defaults.
      val args = argss match
        case Nil => withTypeBinders(Term.Tup(Nil)(Tree.DummyTup)) :: Nil
        case args => args.map(subterm(_))
      // The handler exposes its parent interface. Its implementations return
      // handled-block results, which are not the results of effect invocations.
      // Keep them out of the instance interface, and resolve the parent before
      // elaborating methods so their `this` references can find inherited fields.
      val parent = if newResolution then
        val instance = withTypeBinders(new Term.New(
          Term.Capture(cp, derivedClsSym), args.map(Term.Capture(_, derivedClsSym)), N
        )(FlowSymbol.neww(), N).withLocOf(c))
        rctx.recordAccessSite(instance, ctx.scope)
        resolveNew(instance, asParent = true)
        S(instance)
      else N
      derivedClsSym.defn = S(ClassDef(
        N, syntax.Cls, derivedClsSym,
        BlockMemberSymbol(derivedClsSym.name, Nil), N,
        Nil, Nil, parent, ObjBody(Blk(Nil, Term.OmittedResult())), Nil, N, auxCtorParams = Nil, ctorAnnotations = Nil)(
          // The header of the handler class is `handle id = c`, without the handler definitions and body.
          hd.toLoc, hd.toLoc.map(_.left ++ Loc(id, c)), N))
      
      val elabed = ctx.nestInner(derivedClsSym).givenIn:
        block(sts_, hasResult = false)._1
      
      elabed.res match
      case Term.OmittedResult() | Term.Lit(UnitLit(false)) =>
      case trm => raise(WarningReport(msg"Terms in handler block do nothing" -> trm.toLoc :: Nil))
      
      val tds = elabed.stats.map {
          case td @ TermDefinition(k = Fun) =>
            td.params.reverse match
              case ParamList(_, value :: Nil, _) :: newParams =>
                if newParams.isEmpty then
                  raise(ErrorReport(msg"Handler function must have a parameter list before its continuation parameter list" -> td.toLoc :: Nil))
                val newTd = td.copy(params = newParams.reverse, annotations = Nil)(td.toLoc, td.headerLoc, td.scope)
                S(HandlerTermDefinition(value.sym, newTd, td.annotations))
              case _ =>
                raise(ErrorReport(msg"Handler function is missing resumption parameter" -> td.toLoc :: Nil))
                None
              
          case st =>
            raise(ErrorReport(msg"Only function definitions are allowed in handler blocks" -> st.toLoc :: Nil))
            None
        }.collect { case Some(x) => x }
      
      (ctx + (id.name -> sym)).givenIn:
        val handle = new Term.Handle(sym, cp, args, derivedClsSym, tds, subterm(bod, interp))(isAbortive = false)
        if newResolution then resolveHandlerReceiver(handle)
        handle
    case h: Hndl =>
      raise(ErrorReport(
        msg"Unsupported handle binding shape" ->
          h.toLoc :: Nil))
      error
    case kw @ Keywrd(Keyword.`this`) =>
      (if newResolution then ctx.getReceiver else ctx.getOuter.map(Ctx.RefElem(_)(N))) match
      case S(elem) => elem.ref(S(new Ident("this").withLocOf(kw)))
      case N =>
        raise:
          ErrorReport(msg"Cannot use 'this' outside of an object scope" -> tree.toLoc :: Nil)
        error
    case Keywrd(Keyword.`super`) =>
      raise(ErrorReport(msg"'super' must be followed by a member selection" -> tree.toLoc :: Nil))
      error
    case id @ Ident(name) => ident(id, interp).map(interpretRef(_, interp)).getOrElse:
      raise(ErrorReport(msg"Name not found: $name" -> id.toLoc :: Nil))
      error
    case TyApp(lhs, targs) =>
      // The whole type application owns a by-name invocation's binder group.
      // Do not observe its underlying reference before its arguments are available.
      val baseInterp = interp match
        case Trm | Rcvr(_) => Trm
        case _ => interp
      val result = withTypeBinders(Term.TyApp(subterm(lhs, baseInterp),
        targs.map(arg => wildcardType(arg).getOrElse(subterm(arg, Tpe))))(N).withLocOf(tree))
      // A term specialization must validate its arguments even when unused.
      // Record type applications too. In an unused alias, no signature or
      // use site would otherwise request the application's interpretation.
      // Constructor interpretations have their own argument checks.
      if newResolution then interp match
        case Trm => listenTerm(result)(_ => ())
        case Tpe => registerSignature(result)
        case _ => ()
      result
    case InfixApp(TyTup(tvs), Keywrd(Keyword.`->`), body) =>
      val boundVars = mutable.HashMap.empty[Str, VarSymbol]
      def genSym(id: Tree.Ident) =
        val sym = VarSymbol(id, erasedType = N, mut = false)
        sym.decl = S(TyParam(FldFlags.empty, N, sym)(id.toLoc)) // TODO vce
        boundVars += id.name -> sym
        sym
      val syms = (tvs.collect:
        case id: Tree.Ident => (genSym(id), N, N)
        // * The binder is still declared, so its uses in the body resolve.
        case Modified(kw @ Keywrd(_: Keyword.RscLike), id: Tree.Ident) =>
          raise(Annot.Resource.unsupportedOnTyParam(kw.kw, kw.toLoc))
          (genSym(id), N, N)
        case InfixApp(id: Tree.Ident, Keywrd(Keyword.`extends`), ub) => (genSym(id), S(ub), N)
        case InfixApp(id: Tree.Ident, Keywrd(Keyword.`restricts`), lb) => (genSym(id), N, S(lb))
        case InfixApp(InfixApp(id: Tree.Ident, Keywrd(Keyword.`extends`), ub), Keywrd(Keyword.`restricts`), lb) =>
          (genSym(id), S(ub), S(lb))
      )
      val outer = (tvs.collect:
        case Outer(S(name: Tree.Ident)) => genSym(name)
        case Outer(N) => genSym(Tree.Ident("outer"))
      ) match
        case ot :: Nil => S(ot)
        case _ :: rest =>
          raise(ErrorReport(msg"Only one outer variable can be bound." -> tree.toLoc :: Nil))
          N
        case Nil => N
      
      if syms.length + outer.count(_ => true) =/= tvs.length then
        raise(ErrorReport(msg"Illegal forall annotation." -> tree.toLoc :: Nil))
        error
      else
        given Ctx = ctx ++ boundVars
        val bds = syms.map:
          case (sym, ub, lb) =>
            QuantVar(sym, ub.map(ub => subterm(ub, Tpe)), lb.map(lb => subterm(lb, Tpe)))
        Term.Forall(bds, outer, subterm(body, Tpe))
    case InfixApp(lhs, Keywrd(Keyword.`->`), Effectful(eff, rhs)) =>
      Term.FunTy(funTyParams(lhs), subterm(rhs, Tpe), S(subterm(eff, Tpe)))
    case InfixApp(lhs, Keywrd(Keyword.`->`), rhs) =>
      Term.FunTy(funTyParams(lhs), subterm(rhs, Tpe), N)
    case InfixApp(lhs, Keywrd(Keyword.`=>`), rhs) =>
      lhs match
      case Tup(_) => lambda(lhs, N)(term(rhs, Trm))
      case TyTup(tys) =>
        val constraints = tys.flatMap(maybeConstraint)
        val body = term(rhs, interp)
        Term.Constrained(constraints, body)
      case _ => lastWords(s"Unexpected lambda parameter shape: $lhs")
    case Keywrd(Keyword.`dyn`) => Term.DynTy().withLocOf(tree)
    case Keywrd(Keyword.`undefined`) => Term.Lit(bareUndefined(tree))
    case InfixApp(lhs, Keywrd(Keyword.`as`), rhs) =>
      val body = subterm(lhs, interp)
      val sign = subterm(rhs, Tpe)
      if newResolution then checkAscription(body, sign)
      Term.Asc(body, sign)
    case InfixApp(lhs, Keywrd(Keyword.`:`), rhs) =>
      block(Block(tree :: Nil), hasResult = false, resultInterp = interp)._1
    case PrefixApp(kw @ Keywrd(Keyword.`not`), rhs) =>
      app(Ctx.RefElem(State.builtinOpsMap("!"))(N).ref(S(new Ident("not").withLocOf(kw))), withTypeBinders(Term.Tup(
        PlainFld(subterm(rhs)) :: Nil)(DummyTup)))(DummyApp, N, FlowSymbol("not-app"))
    case tree @ InfixApp(lhs, Keywrd(Keyword.`is` | Keyword.`and` | Keyword.`or`), rhs) =>
      ifLike(Keyword.`if`, IfLikeForm.ReturningIf, shorthandSplit(tree), tree.toLoc)
    case InfixApp(Sel(pre, idn: Ident), Keywrd(Keyword.`#`), idp: Ident) =>
      val c = subterm(idn, Clss(allowImplicitNamespaces = false))
      if newResolution then
        elaborateProjection(subterm(pre), c, idp)
      else
        val f = c.symbol.flatMap(_.asCls) match
          case S(cls: ClassSymbol) =>
            cls.tree.allSymbols.get(idp.name) match
            case S(fld: MemberSymbol) => S(fld)
            case _ =>
              raise(ErrorReport(msg"Class '${cls.nme}' does not contain member '${idp.name}'." -> idp.toLoc :: Nil))
              N
          case _ =>
            raise(ErrorReport(msg"Identifier `${idn.name}` does not name a known class symbol." -> idn.toLoc :: Nil))
            N
        Term.SelProj(subterm(pre), c, idp)(f, FlowSymbol.selProj(idp.name), N, S(summon))
    case InfixApp(lhs, op @ Keywrd(Keyword.`|`), rhs) =>
      Term.CompType(subterm(lhs, Tpe), subterm(rhs, Tpe), true)//.withLocOf(tree)
    case InfixApp(lhs, op @ Keywrd(Keyword.`&`), rhs) =>
      Term.CompType(subterm(lhs, Tpe), subterm(rhs, Tpe), false)//.withLocOf(tree)
    case tree @ InfixApp(lhs, Keywrd(Keyword.backslash), rhs) =>
      subterm(backslashApp(lhs, rhs).withLocOf(tree), interp)
    case InfixApp(lhs, kw, rhs) =>
      raise:
        ErrorReport(msg"Unexpected infix use of keyword '${kw.name}' here" -> tree.toLoc :: Nil)
      error
    case OpApp(lhs, Ident(":="), rhs :: Nil) => invalMLReference:
      Term.SetRef(subterm(lhs), subterm(rhs))
    case App(Ident("!"), Tup(rhs :: Nil)) => invalMLReference:
      Term.Deref(subterm(rhs))
    case App(Ident("~"), Tup(rhs :: Nil)) =>
      Term.Neg(subterm(rhs, Tpe)).withLocOf(tree)
    case PrefixApp(Keywrd(Keyword.`|` | Keyword.`&`), rhs) =>
      subterm(rhs, interp)
    case tree @ OpSplit(lhs, rhss) =>
      val tree = rhss.foldLeft(lhs):
        case (acc, rhs) =>
          rhs.splitOn(acc)
      subterm(tree, interp)
    case tree @ App(sel @ Sel(labelId @ Ident(labelName), nme @ Ident("break")), Tup(args)) =>
      // Only a label break needs this value. An ordinary method call elaborates its own
      // arguments, so visiting them here as well would bind each placeholder twice.
      def breakValue: Opt[Term] = args match
        case Nil => N
        case arg :: Nil => S(subterm(arg))
        case _ =>
          raise(ErrorReport(msg"'break' expects at most one argument." -> tree.toLoc :: Nil))
          N
      ctx.lookupLabel(labelName) match
      case LabelLookup.Found(binding) =>
        Term.Break(binding.labelSymbol, binding.resultSymbol, breakValue)
      case LabelLookup.AcrossBoundary(binding) =>
        if !ctx.potentiallyInstrumented then
          mkNonLabelSelectionApp(tree, sel, args)
        else
          markEffectMethodUsed(binding.nonLocalBreakMethodMarker, nme)
          // * As with a local break, a valueless break gives the label the Unit result.
          mkNonLocalEffectInvocation(
            binding.nonLocalHandlerSymbol,
            "break",
            nme,
            args,
            breakValue.getOrElse(unit) :: Nil,
          )
      case LabelLookup.NotFound =>
        mkNonLabelSelectionApp(tree, sel, args)
    case tree @ App(sel @ Sel(labelId @ Ident(labelName), nme @ Ident("continue")), Tup(args)) =>
      def checkNoArgs: Unit = if args.nonEmpty then raise:
        ErrorReport(msg"'continue' does not take arguments." -> tree.toLoc :: Nil)
      ctx.lookupLabel(labelName) match
      case LabelLookup.Found(binding) =>
        checkNoArgs
        Term.Continue(binding.labelSymbol)
      case LabelLookup.AcrossBoundary(binding) =>
        checkNoArgs
        if !ctx.potentiallyInstrumented then
          raise:
            ErrorReport(msg"Non-local 'continue' is only supported with effect handlers enabled."
              -> labelId.toLoc :: Nil)
          error
        else
          mkNonLocalContinueInvocation(binding, nme)
      case LabelLookup.NotFound =>
        mkNonLabelSelectionApp(tree, sel, args)
    case prefix: PrefixOpApp => subterm(operatorApp(prefix), interp)
    case tree @ App(lhs, rhs) =>
      val literal = rhs match
        case Tup(args) => machineNumLiteralApp(lhs, args)
        case _ => N
      literal match
      case S(number) =>
        machineNumLit(number, tree.toLoc).fold(Term.Error().withLocOf(tree))(Term.Lit(_))
      case N =>
        val sym = FlowSymbol.app()
        val lt = subterm(lhs, interp.applicationHead)
        val rt = subterm(rhs)
        app(lt, rt)(tree, N, sym)
    case tree: OpApp => subterm(operatorApp(tree), interp)
    // Under new resolution, a leading-dot selection only consults the implicit namespace
    // that flow requires of its value, or that of its scrutinee's type in a pattern, as a
    // capitalized name can.
    case Sel(Empty(), nme) if newResolution =>
      if interp.implicitNamespacing then
        interpretRef(Ctx.unresolvedRef(Nil, nme, NameLookup.LeadingDot, tree), interp)
      else
        raise(ErrorReport(msg"Leading-dot selection can only be used on term or pattern position." ->
          tree.toLoc :: Nil))
        error
    case Sel(Empty(), nme) =>
      Term.LeadingDotSel(nme)(S(summon)).withLocOf(tree)
    case sel @ Sel(labelId @ Ident(labelName), nme @ Ident("break")) =>
      ctx.lookupLabel(labelName) match
      case LabelLookup.Found(binding) =>
        Term.Break(binding.labelSymbol, binding.resultSymbol, N)
      case LabelLookup.AcrossBoundary(binding) =>
        if !ctx.potentiallyInstrumented then
          raise:
            ErrorReport(msg"Non-local 'break' is only supported with effect handlers enabled."
              -> labelId.toLoc :: Nil)
          error
        else
          markEffectMethodUsed(binding.nonLocalBreakMethodMarker, nme)
          mkNonLocalEffectInvocation(binding.nonLocalHandlerSymbol, "break", nme, Nil, unit :: Nil)
      case LabelLookup.NotFound =>
        elaborateSelection(sel)
    case sel @ Sel(labelId @ Ident(labelName), nme @ Ident("continue")) =>
      ctx.lookupLabel(labelName) match
      case LabelLookup.Found(binding) =>
        Term.Continue(binding.labelSymbol)
      case LabelLookup.AcrossBoundary(binding) =>
        if !ctx.potentiallyInstrumented then
          raise:
            ErrorReport(msg"Non-local 'continue' is only supported with effect handlers enabled."
              -> labelId.toLoc :: Nil)
          error
        else
          mkNonLocalContinueInvocation(binding, nme)
      case LabelLookup.NotFound =>
        elaborateSelection(sel)
    case sel @ Sel(kw @ Keywrd(Keyword.`super`), nme) =>
      (ctx.getOuter, ctx.getReceiver) match
        case (S(owner: (ClassSymbol | ModuleOrObjectSymbol)), S(receiver)) =>
          // Like other written selections, a by-name member selected through
          // `super` is instantiated at this site, within its type binders.
          val res = withTypeBinders(new Term.Super(receiver.ref(S(new Ident("super").withLocOf(kw))),
            owner, nme)(FlowSymbol.sel(nme.name)).withLocOf(sel))
          if newResolution then rctx.recordAccessSite(res, ctx.scope)
          resolveSuper(res)
          interpretRef(res, interp)
        case _ =>
          raise(ErrorReport(msg"Cannot use 'super' outside of an object scope" -> sel.toLoc :: Nil))
          error
    case sel @ Sel(pre, nme) =>
      elaborateSelection(sel)
    case MemberProj(ct, nme) =>
      val c = subterm(ct, Clss(allowImplicitNamespaces = false))
      val f = if newResolution then N else c.symbol.flatMap(_.asCls) match
        case S(cls: ClassSymbol) =>
          cls.tree.allSymbols.get(nme.name) match
          case S(fld: MemberSymbol) => S(fld)
          case _ =>
            raise(ErrorReport(msg"Class '${cls.nme}' does not contain member '${nme.name}'." -> nme.toLoc :: Nil))
            N
        case _ =>
          raise:
            ErrorReport:
              msg"${ct.describe.capitalize} is not a known class." -> ct.toLoc ::
              msg"Note: any expression of the form `‹expression›::‹identifier›` is a member projection;" -> N ::
              msg"  add a space before ‹identifier› to make it an operator application." -> N ::
              Nil
          N
      val self = VarSymbol(Ident("self"), erasedType = N, mut = false)
      val args = VarSymbol(Ident("args"), erasedType = N, mut = false)
      val ps = ParamList.withRest(ParamListFlags.empty,
        Param.simple(self) :: Nil,
        S:
          Param.simple(args)
      )(N)
      val rs = FlowSymbol.app()
      withTypeBinders(Term.Lam(ps,
        app(
          if newResolution then elaborateProjection(syntheticLocalRef(self), c, nme)
          else Term.SelProj(self.ref(), c, nme)(f, FlowSymbol.selProj(nme.name), N, S(summon)),
          syntheticLocalRef(args))(
          App(nme, Tup(Nil)) // FIXME
          , N, rs)
      )(N))
    case tree @ Tup(TermDef(Ins, f, N) :: fs) =>
      tupleLiteral(new Term.CtxTup((f :: fs).map(fld(_, interp.elements)))(tree), interp)
    case Modified(kw @ Keywrd(Keyword.`mut`), tree @ Tup(fields)) =>
      Term.Mut(tupleLiteral(new Term.Tup(fields.map(fld(_, interp.elements)))(tree), interp)).mkLocWith(kw)
    case tree @ Tup(fields) =>
      tupleLiteral(new Term.Tup(fields.map(fld(_, interp.elements)))(tree), interp)
      
    case DynamicNew(cls, mut, rsc) =>
      val Apps(c, args) = rejectMisplacedNewModifiers(cls, misplacedNewModifiersMsg)
      val base = new Term.DynNew(subterm(c), args.map(subterm(_))).withLocOf(tree)
      val withMut = if mut.isDefined then Term.Mut(base) else base
      rsc.fold(withMut)(kw => rscInstantiation(kw.kw, kw.toLoc, withMut))
    // case New(c, rfto) =>
    //   assert(rfto.isEmpty)
    //   Term.New(cls(subterm(c), inAppPrefix = inAppPrefix), params.map(subterm(_)), bodo).withLocOf(tree)
    case ProperNew(body, rfto, mut, rscKw) => // TODO handle Under
      lazy val bodo = rfto.map: rft =>
        val clsSym = new ClassSymbol(DummyTypeDef(syntax.Cls), Ident("$anon"))
        recordDefinitionScope(clsSym)
        ctx.nestInner(clsSym).givenIn:
          clsSym ->
            // TODO integrate context inherited from cls
            // TODO make context with var symbols for class parameters
            ObjBody(block(rft, hasResult = false, resultInterp = Trm)._1)
      body.map(rejectMisplacedNewModifiers(_, misplacedNewModifiersMsg)) match
      case S(Apps(c, args)) =>
        val inner = mkNew(
          // * Note: we'll catch bad `new` targets during type checking
          subterm(c, Clss(allowImplicitNamespaces = interp != Interpretation.Parent && !interp.isInstanceOf[Clss])),
          args.map(subterm(_)),
          bodo
        )(N)
        val withMut = if mut.isDefined then Term.Mut(inner) else inner
        rscKw.fold(withMut)(kw => rscInstantiation(kw.kw, kw.toLoc, withMut))
      case N =>
        val objectRef = Ctx.RefElem(ctx.builtins.Object.bms.get)(N).ref(N)
        // An anonymous object invokes Object's constructor, rather than
        // partially applying its declared optional parameter list.
        mkNew(objectRef, Term.Tup(Nil)(Tree.DummyTup) :: Nil, bodo)(N)
      // case _ =>
      //   raise(ErrorReport(msg"Illegal new expression." -> tree.toLoc :: Nil))
      
    case tree: IfLike => split(tree)
    
    case Assert(kw, rhs, thno, els) =>
      val (fl, ln) = kw.toLoc match
        case S(loc) =>
          val org = loc.origin
          (org.fileName.relativeTo(config.baseDir).getOrElse(org.fileName).toString,
            (org.startLineNum + org.fph.getLineColAt(loc.spanStart)._1).toString)
        case N => ("‹unknown›", "‹unknown›")
      val elsPart = els.fold(PrefixApp(Keywrd(Keyword.`else`),
        App(Tree.Trm(runtimeMember(State.assertFailSymbol)), Tup(StrLit(fl) :: StrLit(ln) :: Nil))
      ))(PrefixApp.apply.tupled)
      subterm:
        IfLike(new Keywrd(Keyword.`if`).withLocOf(kw), Block(
          InfixApp(rhs, new Keywrd(Keyword.`then`), thno.getOrElse(Unt())) :: elsPart :: Nil))
      
    case Quoted(body) => Term.Quoted(subterm(body))
    case Unquoted(body) => Term.Unquoted(subterm(body))
    case tree @ Case(kw, _) =>
      val scrut = VarSymbol(Ident("caseScrut"), mut = false)
      val body = caseSplit(scrut, tree)
      val params = Param.simple(scrut) :: Nil
      withTypeBinders(Term.Lam(PlainParamList(params)(N), body)(N)).mkLocWith(kw)
    case PrefixApp(kw @ Keywrd(Keyword.`return`), body) =>
      ctx.getRetHandler match
      case ReturnHandler.Required(sym) =>
        log(dbg"Non-local return: $sym")
        if !ctx.potentiallyInstrumented then
          raise:
            ErrorReport(msg"Non-local return statements are only supported with effect handlers enabled." -> tree.toLoc :: Nil)
          error
        else
          val callSiteId = new Ident("return").withLocOf(kw)
          mkNonLocalEffectInvocation(sym, "ret", callSiteId, body :: Nil, subterm(body) :: Nil)
      case ReturnHandler.NotInFunction =>
        raise:
          ErrorReport(msg"Return statements are not allowed outside of functions." -> tree.toLoc :: Nil)
        error
      case ReturnHandler.Direct =>
        Term.Ret(subterm(body))
      case ReturnHandler.Forbidden =>
        raise:
          ErrorReport(msg"Return statements are not allowed in this context." -> tree.toLoc :: Nil)
        error
    case PrefixApp(kw @ Keywrd(Keyword.`throw`), body) =>
      Term.Throw(subterm(body)).mkLocWith(kw)
    case PrefixApp(kw @ Keywrd(Keyword.`yield` | Keyword.`yield*`), body) =>
      if ctx.inGenerator then
        val synthIdent = new Tree.Ident(kw.kw.name).withLocOf(kw)
        app(ident(synthIdent, Trm).get, withTypeBinders(Term.Tup(PlainFld(subterm(body)) :: Nil)(DummyTup)))(DummyApp, N, FlowSymbol("yield"))
      else
        raise:
          ErrorReport(msg"Yield expressions are not allowed in this context." -> tree.toLoc :: Nil)
        subterm(body)
    case PrefixApp(kw @ Keywrd(Keyword.`do`), InfixApp(labelId: Ident, Keywrd(Keyword.`:`), body)) =>
      val labelSym = new LabelSymbol(N, labelId.name)
      val resultSym = new TempSymbol(N, initErasedType = N, s"${labelId.name}$$result")
      val nonLocalHandlerSym = TempSymbol(N, initErasedType = N, s"nonLocalHandler$$${labelId.name}")
      val nonLocalBreakMethodMarker = TempSymbol(N, initErasedType = N, s"nonLocalBreakMethod$$${labelId.name}")
      val nonLocalContinueMethodMarker = TempSymbol(N, initErasedType = N, s"nonLocalContinueMethod$$${labelId.name}")
      val bodyTerm = ctx.withLabel(
        labelSym, resultSym, nonLocalHandlerSym, nonLocalBreakMethodMarker, nonLocalContinueMethodMarker).givenIn:
        subterm(body)
      val wrappedBodyTerm = wrapNonLocalLabelHandlers(
        bodyTerm, nonLocalHandlerSym, nonLocalBreakMethodMarker, nonLocalContinueMethodMarker)
      Term.Label(labelSym, resultSym, wrappedBodyTerm, nonLocalContinueMethodMarker.directRefs.nonEmpty).mkLocWith(kw, labelId)
    case PrefixApp(kw @ Keywrd(Keyword.`do`), body) =>
      Blk(subterm(body) :: Nil, unit).mkLocWith(kw)
    case PrefixApp(kw @ Keywrd(Keyword.`drop`), body) =>
      Term.Drop(subterm(body)).mkLocWith(kw)
    case Region(name, body) => invalMLReference:
      name match
        case id: Ident =>
          val sym = VarSymbol(id, erasedType = N, mut = true)
          given Ctx = ctx + (id.name -> sym)
          Term.Region(sym, subterm(body))
        case _ =>
          raise(ErrorReport(msg"Expected an identifier for the region name." -> name.toLoc :: Nil))
          error
    case RegRef(reg, value) => invalMLReference:
      Term.RegRef(subterm(reg), subterm(value))
    case Outer(S(_)) =>
      raise(ErrorReport(msg"Illegal outer binding." -> tree.toLoc :: Nil))
      error
    case Outer(N) => ctx.get("outer") match
      case S(sym) => interpretRef(sym.ref(N).withLocOf(tree), interp)
      case N =>
        raise(ErrorReport(msg"Illegal outer reference." -> tree.toLoc :: Nil))
        error
    case Empty() =>
      raise(ErrorReport(msg"A term was expected in this position, but no term was found." -> tree.toLoc :: Nil))
      error
    case Error() =>
      error
    case TermDef(k, nme, rhs) =>
      raise(ErrorReport(msg"Illegal definition in term position." -> tree.toLoc :: Nil))
      error
    case TypeDef(k, head, rhs) =>
      raise(ErrorReport(msg"Illegal type declaration in term position." -> tree.toLoc :: Nil))
      error
    case Modified(Keywrd(Keyword.`mut`), body: Block) =>
      ctx.nestLocal("‹block›", isTopLevel = false).givenIn:
        blockOrRcd(body, hasResult = true, resultInterp = interp, mutableRecord = true) match
        case (Blk(Nil, Term.UnitVal()), ctx) =>
          withTypeBinders(Rcd(mut = true, Nil)).withLocOf(body)
        case (blk: Blk, ctx) =>
          raise(ErrorReport(msg"Expected a record after 'mut' keyword; found a block" -> blk.toLoc :: Nil))
          blk
        case (rcd: Rcd, _) => rcd
    case Modified(kwt @ Keywrd(kw: Keyword.RscLike), body) =>
      val trm = subterm(body, interp)
      // * An instance's resource modifier is written inside the instantiation, so one written outside has no effect.
      // * This is reported here, as `Lowering` sees both forms as the same term.
      def underlying(t: Term): Term = t match
        case Term.Annotated(_, t) => underlying(t)
        case Term.Capture(base, _) => underlying(base)
        case _ => t
      underlying(trm) match
      case inst @ (Term.New(_, _, _) | Term.DynNew(_, _) | Term.Mut(_: Term.New | _: Term.DynNew)) =>
        raise(Annot.Resource.noEffect(kwt.toLoc, inst, N))
        trm
      case Term.Lam(_, _) | Term.App(_, _) | Term.NewSel(_, _, _) | Term.Ref(_) | Term.MemberRef(_) |
        Term.SelfRef(_) | Term.SimpleRef(_) | Term.Sel(_, _) | Term.Super(_, _, _) | Term.SynthSel(_, _) |
        Term.UnresolvedRef(_, _)
      if kw == Keyword.`rsc?` && interp != Tpe =>
        raise(Annot.Resource.maybeRscOnVal(kwt.toLoc))
        // * Drop the `rsc?` annotation, so that `Lowering` only sees `rsc` (or the lack thereof)
        trm
      case _ => Term.Annotated(Annot.Modifier(kw)(kwt.toLoc), trm)
    case _: InOut =>
      raise(ErrorReport(msg"Input and output bounds require a type argument or a mutable record field type." -> tree.toLoc :: Nil))
      error
    case Modified(kw, body) =>
      raise(ErrorReport(msg"Illegal position for '${kw.name}' modifier." -> kw.toLoc :: Nil))
      subterm(body)
    case PrefixApp(Keywrd(Keyword.`=>`), body) if lang.newUnderscoreAndApplicationSyntax =>
      ctx.nest(OuterCtx.LambdaOrHandlerBlock).givenIn:
        delimitedTerm(body, interp, alwaysLambda = true)
    case PrefixApp(kw, body) =>
      raise(ErrorReport(msg"Illegal position for prefix keyword '${kw.name}'." -> kw.toLoc :: Nil))
      subterm(body)
    case Jux(lhs, rhs) =>
      def go(acc: Term, trees: Ls[Tree]): Term =
        trees match
        case Nil => acc
        case (prefix: PrefixOpApp) :: trees => go(acc, prefix.toApp :: trees)
        
        // * FIXME this `f.name.head.isLetter` test is a big hack...
        // * TODO would be better to keep the fixity of applications part of the Tree repr.
        case (ap @ App(f: Ident, tup @ Tup(lhs :: args))) :: trees if !f.name.head.isLetter =>
          val res = go(acc, lhs :: Nil)
          val sym = FlowSymbol.app()
          val fl = Fld(FldFlags.empty, res, N)
          val ap_ = app(subterm(f), withTypeBinders(Term.Tup(
            fl :: args.map(fld(_, Trm)))(tup)))(ap, N, sym)
          go(ap_, trees)
        case (ap @ App(f, tup @ Tup(args))) :: trees =>
          val sym = FlowSymbol.app()
          go(app(subterm(f),
              withTypeBinders(Term.Tup(Fld(FldFlags.empty, acc, N) :: args.map(fld(_, Trm)))(tup))
            )(ap, N, sym), trees)
        case Block(sts) :: trees =>
          go(acc, sts ::: trees)
        case tree :: trees =>
          raise(ErrorReport(msg"Illegal juxtaposition right-hand side (${tree.describe})." -> tree.toLoc :: Nil))
          go(acc, trees)
      
      go(subterm(lhs), rhs :: Nil)
    case Open(op) =>
      raise(ErrorReport(msg"Illegal position for 'open' statement." -> tree.toLoc :: Nil))
      error
    case ImportIn(op, body) =>
      // Local imports expose the path's members. A statement `open A.b` imports
      // only `b`, so it cannot serve as the expansion of the local import `A.b.{ ... }`.
      ctx.nestLocal("‹block›", isTopLevel = false).givenIn:
        wildcardImport(op).givenIn:
          subterm(body, interp)
    case DynAccess(obj, rhs, dynamic) =>
      rhs match
      case Bra(bk @ (Round | Square), fld) => Term.DynSel(subterm(obj), subterm(fld), bk is Square, !dynamic)
      case fld: Literal => Term.DynSel(subterm(obj), subterm(fld), false, false)
      case id: Ident =>
        Term.DynSel(subterm(obj), Term.Lit(StrLit(id.name)).withLocOf(id), false, false)
      case _ =>
        raise(ErrorReport(msg"Illegal dynamic field access selector (${rhs.describe})." -> tree.toLoc :: Nil))
        error
    case Spread(kw, body) =>
      raise(ErrorReport(msg"Illegal position for '${kw.name}' spread operator." -> kw.toLoc :: Nil))
      error
    case Optional(body) =>
      raise(ErrorReport(msg"Illegal position for an optional marker '?': only parameters and function type parameters can be optional." -> tree.toLoc :: Nil))
      error
    case und: Under =>
      summon[UnderCtx].unders match
      case N =>
        raise:
          if lang.newUnderscoreAndApplicationSyntax then
            ErrorReport(
              msg"Illegal position for '_' placeholder" -> tree.toLoc
              :: msg"Use a prefix '=>' to introduce an implicit lambda, as in `foo(=> _ + 1)`" -> N
              :: Nil)
          else ErrorReport(msg"Illegal position for '_' placeholder." -> tree.toLoc :: Nil)
        error
      case S(unds) =>
        // * The placeholder both declares its implicit lambda parameter and refers to it,
        // * so the parameter and the reference are both located at the `_`,
        // * which lets diagnostics about either point to it.
        val id = new Ident("_" + unds.size).withLocOf(und)
        val sym = VarSymbol(id, mut = false)
        unds += sym
        syntheticLocalRef(sym).withLocOf(und)
    case Annotated(lhs, rhs) =>
      annot(lhs).fold(subterm(rhs, interp))(ann =>
        annotated(ann, subterm(rhs, interp)))
    case Keywrd(kw) =>
      raise(ErrorReport(msg"Unexpected keyword '${kw.name}' in this position." -> tree.toLoc :: Nil))
      error
    case Constructor(delc) =>
      raise(ErrorReport(msg"Unsupported constructor in this position." -> tree.toLoc :: Nil))
      error
    case Reft(base, body) =>
      raise(ErrorReport(msg"Unsupported refinement in this position." -> tree.toLoc :: Nil))
      error
    case Dummy | _: SplitPoint | _: LexicalNew | _: LexicalDynamicNew | _: Effectful =>
      lastWords(s"Unexpected ${tree.describe} in subterm position: $tree")
    case Dummy | _: SplitPoint | _: Pun | _: LetLike | _: TyTup | _: Directive =>
      raise(ErrorReport(msg"Unsupported term in this position (${tree.describe})." -> tree.toLoc :: Nil))
      error
  
  def arg(tree: Tree, interp: Interpretation)(using UnderCtx): Ctxl[Term] =
    // In the legacy syntax only a bare `_` argument, as in `f(a, _, c)` or `f of a, _, c`,
    // inherits the enclosing placeholder scope. In the new syntax every argument inherits it.
    if lang.newUnderscoreAndApplicationSyntax || tree.isInstanceOf[Under] then subterm(tree, interp)
    else term(tree, interp)
  def fld(tree: Tree, interp: Interpretation)(using UnderCtx): Ctxl[Elem] = tree match
    case InfixApp(id: Ident, Keywrd(Keyword.`:`), rhs) =>
      Fld(FldFlags.empty, Term.Lit(StrLit(id.name).withLocOf(id)), S(arg(rhs, interp)))
    case InfixApp(lhs, Keywrd(Keyword.`:`), rhs) =>
      Fld(FldFlags.empty, term(lhs, interp), S(arg(rhs, interp)))
    case Spread(Keywrd(Keyword.`..`), S(trm)) =>
      Spd(SpreadKind.Lazy, arg(trm, interp), false)
    case Spread(Keywrd(Keyword.`...`), S(trm)) =>
      Spd(SpreadKind.Eager, arg(trm, interp), false)
    case _ =>
      val t = arg(tree, interp)
      var flags = FldFlags.empty
      Fld(flags, t, N)
  
  def unit: Term.UnitVal = Term.UnitVal()
  
  
  
  private case class SelectorPath(elem: Ctx.Elem, id: Ident, prefix: Opt[Ctx.Elem]):
    def source: Ctx.WildcardSource = Ctx.WildcardSource(elem, Set.empty)(id)
  
  private enum ImportEntry:
    case Named(path: SelectorPath, name: Ident)
    case Wildcard(path: SelectorPath)
    case Hidden(path: SelectorPath)
  
  private case class Selector(keyword: Keyword, fileRoot: Opt[SelectorPath])
  
  /** Bring selected paths into scope and return the one file dependency, if present.
    * A string supplies a receiver directly, without exposing an intermediate binding.
    * All selectors retain their receivers, including aliases for methods and types. */
  private def importSelector(keyword: Keyword, tree: Tree, loc: Opt[Loc]): Ctxl[(Ctx, Opt[Import])] =
    tree match
    case id: Ident =>
      if lang.warnLegacyImportSyntax then
        raise(WarningReport(msg"Wildcard '${keyword.name}' without an explicit '*' is deprecated; use '${keyword.name} ${id.name}.{ * }'." -> id.toLoc :: Nil))
      (wildcardImport(id), N)
    case _ =>
      def select(root: Opt[SelectorPath]): Ctx =
        applyImportEntries(importEntries(tree, N, Selector(keyword, root), wildcards = true))
      ImportSelection.fileRoot(tree) match
      case N => (select(N), N)
      case S(path) =>
        val alias = tree match
          case InfixApp(_: StrLit, Keywrd(Keyword.`as`), id: Ident) => S(id)
          case _ => N
        val (id, file) = importPath(path, alias)(loc)
        def selectFrom(sym: RefSymbol): Ctx =
          select(S(SelectorPath(Ctx.RefElem(sym)(S(id)), id, N)))
        val imported = file match
          case S(stmt) => selectFrom(stmt.sym)
          // The importer reported the missing file. Resolve its selections against an
          // error symbol so uses need no further diagnostic. The legacy resolver cannot
          // lower such references, so it leaves the names unbound.
          case N if newResolution => selectFrom(ErrorSymbol(id.name, path))
          case N => ctx
        (imported, file)
  
  /** Resolve an imported path relative to its enclosing group, retaining its receiver
    * so aliases and wildcard exclusions refer to the same member. */
  private def selectorPath(path: Tree, base: Opt[Ctx.Elem], selector: Selector): Ctxl[Opt[SelectorPath]] =
    def select(prefix: Ctx.Elem, id: Ident): SelectorPath =
      val sym = if newResolution then N else resolveField(id, prefix.symbol, id)
      SelectorPath(Ctx.SelElem(prefix, id, sym), id, S(prefix))
    path match
    // Only a selector statement loads a file. A local expression such as M.{ ... }
    // needs a receiver in scope, so a string there is an illegal base.
    case _: StrLit if base.isEmpty && selector.fileRoot.nonEmpty => selector.fileRoot
    case id: Ident =>
      val resolved = base match
        case S(prefix) => S(select(prefix, id))
        case N => ctx.get(id.name).map(elem => SelectorPath(elem.withIdent(id), id, N))
      if resolved.isEmpty then
        raise(ErrorReport(msg"Name not found: ${id.name}" -> id.toLoc :: Nil))
      resolved
    case Sel(prefix, id) =>
      selectorPath(prefix, base, selector).map(path => select(path.elem, id))
    case Bra(Round, id @ Ident("*")) => selectorPath(id, base, selector)
    case _ =>
      raise(ErrorReport(msg"Illegal '${selector.keyword.name}' statement base." -> path.toLoc :: Nil))
      N
  
  private def wildcardImport(path: Tree): Ctxl[Ctx] = selectorPath(path, N, Selector(Keyword.`open`, N)) match
    case S(path) => importWildcardSource(path.source)
    case N => ctx
  
  private def importWildcardSource(source: Ctx.WildcardSource): Ctxl[Ctx] =
    if newResolution then
      ctx.copy(wildcardImports = source :: ctx.wildcardImports)
    else source.elem.symbol match
      case S(sym: BlockMemberSymbol) if sym.modOrObjTree.isDefined =>
        ctx.withImports(sym.modOrObjTree.get.definedSymbols.iterator.filterNot((nme, _) => source.excluded.contains(nme)).map:
          case (nme, sym) => nme -> Ctx.SelElem(source.elem, Ident(sym.nme), S(sym)))
      case _ =>
        raise(ErrorReport(msg"Wildcard import not supported for this kind of symbol." -> source.id.toLoc :: Nil))
        ctx
  
  private def importEntries(tree: Tree, base: Opt[SelectorPath], selector: Selector, wildcards: Bool): Ctxl[Ls[ImportEntry]] =
    def members(prefix: Tree, names: Ls[Tree], legacySyntax: Bool): Ls[ImportEntry] =
      if legacySyntax && lang.warnLegacyImportSyntax then
        raise(WarningReport(msg"Selective '${selector.keyword.name}' without a dot is deprecated; add '.' after this path." -> prefix.toLoc :: Nil))
      selectorPath(prefix, base.map(_.elem), selector) match
      case S(path) =>
        // Even an empty selection must validate a written receiver path.
        if newResolution && names.isEmpty then path.elem.ref(S(path.id))
        // Older undotted lists retain their literal operator names; dotted lists
        // admit wildcard entries in every version without changing resolver modes.
        names.flatMap(importEntries(_, S(path), selector, wildcards = !legacySyntax || lang.warnLegacyImportSyntax))
      case N => Nil
    def selected(tree: Tree, renamed: Bool, alias: Opt[Ident]): Ls[ImportEntry] =
      selectorPath(tree, base.map(_.elem), selector) match
      case S(path) =>
        // Validate selected and hidden names even when their bindings are unused.
        if newResolution then path.elem.ref(S(path.id))
        val binding: Opt[Ident] = if renamed then alias else S(path.id)
        val entries = binding match
          case S(name) =>
            if ctx.env.get(name.name).exists(!_.isImport) then
              raise(WarningReport(msg"Imported name '${name.name}' is shadowed by a name already defined in the same scope" -> name.toLoc :: Nil))
            ImportEntry.Named(path, name) :: Nil
          case N => Nil
        if renamed then ImportEntry.Hidden(path) :: entries else entries
      case N => Nil
    def wildcard(path: SelectorPath): Ls[ImportEntry] =
      if newResolution then path.elem.ref(S(path.id))
      ImportEntry.Wildcard(path) :: Nil
    def isWildcard(tree: Tree): Bool = wildcards && (tree match
      case Ident("*") => base.isDefined
      case Sel(_, Ident("*")) => true
      case _ => false)
    tree match
    case ImportIn(prefix, Block(names)) => members(prefix, names, legacySyntax = false)
    case Reft(prefix, Block(names)) => members(prefix, names, legacySyntax = true)
    case Jux(prefix, Block(names)) => members(prefix, names, legacySyntax = true)
    case Ident("*") if wildcards && base.isDefined => wildcard(base.get)
    case Sel(prefix, Ident("*")) if wildcards =>
      selectorPath(prefix, base.map(_.elem), selector) match
      case S(path) => wildcard(path)
      case N => Nil
    case InfixApp(path, Keywrd(Keyword.`as`), alias) =>
      if isWildcard(path) then
        raise(ErrorReport(msg"A wildcard import cannot be renamed or hidden; use '(*)' to select the '*' operator." -> path.toLoc :: Nil))
        Nil
      else alias match
        case id: Ident => selected(path, renamed = true, alias = S(id))
        case _: Under => selected(path, renamed = true, alias = N)
        case _: Error => Nil
        case _ =>
          raise(ErrorReport(msg"Expected an identifier or '_' after 'as' in '${selector.keyword.name}'." -> alias.toLoc :: Nil))
          Nil
    case _: StrLit if base.isEmpty => selected(tree, renamed = false, alias = N)
    case _: Sel | _: Ident => selected(tree, renamed = false, alias = N)
    case Bra(Round, Ident("*")) => selected(tree, renamed = false, alias = N)
    case _ =>
      val msg = if base.isDefined then msg"Illegal '${selector.keyword.name}' statement element." else msg"Illegal '${selector.keyword.name}' statement shape."
      raise(ErrorReport(msg -> tree.toLoc :: Nil))
      Nil
  
  /** Apply one statement's imports from left to right, then add them to the enclosing context.
    * Renames and exclusions remove earlier imports of the same member only within this statement. */
  private def applyImportEntries(imports: Ls[ImportEntry]): Ctxl[Ctx] =
    val (names, sources) = imports.foldLeft((Map.empty[Str, Ctx.Elem], Ls.empty[Ctx.WildcardSource])):
      case ((names, sources), ImportEntry.Named(path, name)) =>
        (names.updated(name.name, path.elem), sources)
      case ((names, sources), ImportEntry.Wildcard(path)) =>
        (names, path.source :: sources)
      case ((names, sources), ImportEntry.Hidden(path)) =>
        val remaining =
          if names.get(path.id.name).exists(_.importKey == path.elem.importKey) then names - path.id.name else names
        val filtered = sources.map: source =>
          if path.prefix.exists(_.importKey == source.elem.importKey) then
            source.copy(excluded = source.excluded + path.id.name)(source.id)
          else source
        (remaining, filtered)
    val importedCtx = sources.reverseIterator.foldLeft(ctx): (imported, source) =>
      imported.givenIn:
        importWildcardSource(source)
    importedCtx.withImports(names)
  
  def block(sts: Ls[Tree], hasResult: Bool)(using UnderCtx): Ctxl[(Blk, Ctx)] =
    block(new Block(sts), hasResult, Trm)
  
  def block(blk: Block, hasResult: Bool, resultInterp: Interpretation)(using UnderCtx): Ctxl[(Blk, Ctx)] =
    blockOrRcd(blk, hasResult, resultInterp, mutableRecord = false) match
    case (blk: Blk, ctx) => (blk, ctx)
    case (rcd: Rcd, ctx) => (Blk(Nil, rcd), ctx)
  
  val supportedOverloadings: Set[(OuterKind, OuterKind)] = Set(
    Cls -> Mod,
    Obj -> Mod,
    Als -> Mod,
  )
  val notYetSupportedOverloadings: Set[(OuterKind, OuterKind)] = Set(
    Fun -> Cls,
    Fun -> Mod,
    ImmutVal -> Mod,
    MutVal -> Mod,
  )
  
  /** Elaborate the signature that a pattern definition writes after its name and parameters, as in
    * `pattern P: Input -> Output = …` (see `PatternDef.Signature`). `tree` is the written type.
    * The result is `N`, with an error reported, unless `tree` is a function type that takes
    * exactly one required input.
    *
    * A pattern matches one value. A tuple input occupies one parameter, as in
    * `([Int, Str]) -> Str`, whereas `(Int, Str) -> Str` declares two inputs. */
  private def patternSignature(tree: Tree)(using Ctx): Opt[PatternDef.Signature] =
    term(tree, Tpe) match
      case arrow @ Term.FunTy(domain, result, _) =>
        registerSignature(arrow)
        domain match
          case Term.Tup((field: Fld) :: Nil) if !field.flags.opt && !field.flags.droppable =>
            S(PatternDef.Signature(field.term, result))
          case _: Term.Tup =>
            raise(ErrorReport(msg"A pattern signature must have exactly one required input." -> domain.toLoc :: Nil))
            N
          case input => S(PatternDef.Signature(input, result))
      case _: Term.Error => N
      case _ =>
        raise(ErrorReport(msg"Expected a pattern signature of the form 'Input -> Output'." -> tree.toLoc :: Nil))
        N

  /** The method `apply` of the object of pattern `patSym`, a definition with pattern parameters,
    * which uses the pattern as a partial function (see `PatternDef.applyMethod`). Its parameters
    * are a pattern object for each parameter in `patternParams`, followed by the value to match.
    *
    * The context must be the pattern's own scope without the pattern's parameters: the method
    * declares its own matcher parameters, and its body refers to the pattern by name. */
  private def patternApplyMethod(patSym: PatternSymbol, patternParams: Ls[Param], loc: Opt[Loc], headerLoc: Opt[Loc])
      (using Ctx): TermDefinition =
    val name = patSym.id
    val member = BlockMemberSymbol("apply", Nil)
    val method = TermSymbol(Fun, S(patSym), new Ident("apply").withLocOf(name))
    rctx.state.recordMemberScope(method, ctx.typeBinders)
    val matchers = patternParams.map: p =>
      val sym = VarSymbol(p.sym.id, mut = false)
      sym.sourceAliases = p.sym.sourceAliases
      val param = p.copy(sym = sym)(p.toLoc)
      sym.decl = S(param)
      param
    val input = VarSymbol(new Ident("input").withLocOf(name), mut = false)
    val params = PlainParamList(matchers :+ Param.simple(input))(headerLoc)
    val body = if ctx.mode is Mode.Light then Term.Missing else
      ctx.nest(OuterCtx.NonReturnContext(S(method))).givenIn:
        // The body is `if input is P(matchers...) as output then output`, built from symbols.
        // Elaborating a syntax tree would let a matcher parameter named `input` or `output`
        // capture these references, and would parse a pattern named `~` as a negation.
        // The head refers to the pattern by name, as a written test does: the resolver only
        // accepts the receiver of the method (`this`) as a value to compare the input with.
        val args = matchers.map(p => constructor(syntheticLocalRef(p.sym), N, p.sym.id))
        val head = constructor(term(name, Ptrn), S(args), name)
        val output = VarSymbol(new Ident("output").withLocOf(name), mut = false)
        val matched = Pattern.Alias(head, output.id)(output)
        val branch = mkMatch(syntheticLocalRef(input), matched, Else(syntheticLocalRef(output))(N))
        ifLike(Keyword.`if`, IfLikeForm.ReturningIf, branch ~: End, name.toLoc)
    // The owner is the pattern's object, so the flags are those of an object member.
    val defn = TermDefinition(Fun, member, method, params :: Nil, Nil, N, N, S(body),
      TermDefFlags.empty, Modulefulness.none, Nil, N)(loc, headerLoc, S(ctx.scope))
    member.tsym = S(method)
    method.defn = S(defn)
    member.complete()
    defn
  
  private def reportLateDeclaration(name: Str, decl: TermDef, impl: TermDef): Unit =
    raise:
      ErrorReport:
        // * A declaration of another shape is no separate signature wherever it is written, so the message does
        // * not suggest moving it.
        if decl.isSeparateSignature then
          msg"The signature of '$name' must be written before its definition" -> decl.toLoc
          :: msg"defined here" -> impl.toLoc
          :: Nil
        else
          msg"A declaration of '$name' cannot follow its definition" -> decl.toLoc
          :: msg"defined here" -> impl.toLoc
          :: msg"Only a signature without parameter lists (`fun f: T`) can be written apart from a definition"
            -> N
          :: Nil
  
  /** Check the member kind and symbolic name shared by the two headers. */
  private def checkSeparateSignature(name: Str, sig: TermDef, impl: TermDef): Unit =
    if sig.k isnt impl.k then raise:
      ErrorReport:
        msg"The signature and the definition of '$name' must be of the same kind" -> N
        :: msg"${sig.k.desc.capitalize} signature here" -> sig.toLoc
        :: msg"${impl.k.desc.capitalize} definition here" -> impl.toLoc
        :: Nil
    // * Like a modifier, a symbolic name belongs on the signature, which declares how callers refer to the member.
    // * `definedSymbols` registers the symbolic names of both sides, so differing ones would both resolve.
    (sig.symbName, impl.symbName) match
    case (S(R(sigName)), S(R(implName))) if sigName.name =/= implName.name => raise:
      ErrorReport:
        msg"The signature and the definition of '$name' must have the same symbolic name" -> N
        :: msg"signature's symbolic name" -> sigName.toLoc
        :: msg"definition's symbolic name" -> implName.toLoc
        :: Nil
    case (N, S(R(implName))) => raise:
      WarningReport:
        msg"This symbolic name belongs on the signature of '$name', not on its definition" -> implName.toLoc
        :: msg"signature here" -> sig.toLoc
        :: Nil
    case _ => ()
  
  /** Combines the annotations in source order so the definition's `@config` and `@dbg` settings take precedence.
    * Reports misplaced annotations at their source and preserves their effect on the member. */
  private def mergeSignatureAnnotations(sig: TermDefinition, annotations: Ls[Annot], statementLoc: Opt[Loc]): Ls[Annot] =
    val name = sig.sym.nme
    def warn(annot: Annot, problem: Message, other: Message -> Opt[Loc]): Unit =
      raise(WarningReport(problem -> annot.toLoc :: other :: Nil))
    // Keep the first occurrence for diagnostic locations.
    val onDefinition = annotations.reverseIterator.flatMap(a => annotationKey(a).map(_ -> a)).toMap
    val inherited = sig.annotations.filter:
      case a @ Annot.Modifier(Keyword.`declare`) =>
        raise(ErrorReport(msg"A 'declare'd signature cannot have a definition" -> a.toLoc
          :: msg"definition here" -> statementLoc :: Nil))
        false
      case _: Annot.Modifier => true
      case a =>
        if Annot.Placement.of(a) is Annot.Placement.Definition then
          warn(a, msg"This annotation belongs on the definition of '$name', not on its signature",
            msg"definition here" -> statementLoc)
        annotationKey(a).flatMap(onDefinition.get).foreach: other =>
          a match
          // * The member is installed under only one key.
          case _: Annot.JsSymbol => raise:
            ErrorReport:
              msg"This annotation must be written only on the signature of '$name'" -> other.toLoc
              :: msg"signature's annotation here" -> a.toLoc
              :: Nil
          case _ =>
            warn(a, msg"This annotation is written on both the signature and the definition of '$name'",
              msg"also written here" -> other.toLoc)
        true
    val sigVisibility = Visibility.written(sig.annotations)
    val sigModifiers = sig.annotations.iterator.collect { case Annot.Modifier(mod) => mod }.toSet
    val extras = annotations.filter:
      case Annot.Modifier(Keyword.`private` | Keyword.`public`) if sigVisibility.nonEmpty => false
      case Annot.Modifier(mod) if sigModifiers(mod) => false
      case Annot.Modifier(Keyword.`declare` | Keyword.`staged`) => true
      case m: Annot.Modifier =>
        warn(m, msg"This modifier belongs on the signature of '$name', not on its definition",
          msg"signature here" -> sig.toLoc)
        true
      case a =>
        if Annot.Placement.of(a) is Annot.Placement.Signature then
          warn(a, msg"This annotation belongs on the signature of '$name', not on its definition",
            msg"signature here" -> sig.toLoc)
        true
    (sigVisibility, Visibility.written(annotations)) match
      case (S(sigVis), S(defnVis)) if sigVis isnt defnVis => raise:
        ErrorReport:
          msg"The signature and the definition of '$name' must have the same visibility" -> N
          :: msg"signature here" -> sig.toLoc
          :: msg"definition here" -> statementLoc
          :: Nil
      case _ => ()
    inherited ::: extras
  
  // * Some blocks do not have a meaningful result,
  // * e.g., constructor blocks or top-level blocks (in MLscript files and diff-tests);
  // * For these, an omitted result lets lowering skip materializing the unit
  // * value. An explicit result, including unsafe.undefined, remains a term.
  def blockOrRcd(blk: Block, hasResult: Bool, resultInterp: Interpretation, mutableRecord: Bool)(using UnderCtx)
    : Ctxl[(Blk | Rcd, Ctx)]
    = trace[(Blk | Rcd, Ctx)](
        pre = dbg"Elab block ${blk.desugStmts.showAsPlain.truncate(100, "[...]")} ${ctx.outer}", r => s"~> ${r._1.showDbg}"
      ):
    
    val members = blk.definedSymbols.toMap
    // A qualified annotation can need a preceding val's receiver before the
    // enclosing block finishes. Publish a member once all its overloads have
    // definitions; waiting for unrelated later statements needlessly hides that
    // receiver. The final completion pass still releases malformed definitions.
    def completeIfReady(member: BlockMemberSymbol): Unit =
      if member.trees.forall:
          case td: Tree.TypeDef => td.symbol.defn.nonEmpty
          case td: Tree.TermDef => member.asTrm.flatMap(_.defn).exists(defn => td.rhs.isEmpty || defn.body.nonEmpty)
      then member.complete()
    val fieldInterpretation = resultInterp.elements
    
    // * Check for double/incompatible definitions and declarations
    blk.definedSymbols.foreach: (name, sym) =>
      if sym.nme === name then // * This is not true when `name` is the symbolic name of a member
        
        sym.trees.foreach: td =>
          td.symbName match
          case S(R(id)) =>
            val mem = members.getOrElse(id.name, die)
            if mem isnt sym then raise:
              ErrorReport:
                msg"Symbolic name '${id.name}' of ${
                    td.name.fold(_ => "this definition", id => "definition '" + id.name + "'")
                  } is already used" -> td.toLoc
                :: msg"by sibling member '${mem.nme}'" -> mem.toLoc
                :: Nil
          case _ => ()
        
        val defns = sym.trees.collect:
          case td: TermDef if td.rhs.isDefined && td.name.exists(_.name === name) => td
          case td: TypeDef if td.name.exists(_.name === name) => td
        if defns.sizeCompare(1) > 0 then
          val groups = defns.groupMapReduce(_.k)(_ :: Nil)(_ ::: _)
          val sortedGroups = groups.toArray.sortBy(_._1)
          sortedGroups.iterator.foreach: (k, group) =>
            if group.size > 1 then
              raise(ErrorReport(msg"Multiple definitions of symbol '$name'" -> N ::
                group.map(msg"defined here" -> _.toLoc)))
            val mainDefn = group.head // * Safe since these `groupMapReduce` groups cannot be empty
            log(dbg"Processing overloadings for '$name'")
            defns.iterator.foreach: defn =>
              if defn.k > k then
                // Only function definitions with parameters create a fresh companion object.
                // A val initializer or parameterless function can yield an existing value;
                // attaching a class to that value would mutate it (and may fail if frozen).
                val functionCompanion = (k is Fun) && mainDefn.paramLists.nonEmpty
                val instanceMethodCompanion = functionCompanion && ctx.outer.inner.exists(_.isInstanceOf[ClassSymbol])
                val bareClassOverload = newResolution && functionCompanion && !instanceMethodCompanion && (defn match
                  case td: TypeDef => (td.k is Cls) && td.paramLists.isEmpty
                  case _ => false)
                val functionModuleOverload = newResolution && functionCompanion && !instanceMethodCompanion && (defn.k is Mod)
                if !supportedOverloadings(k -> defn.k) && !bareClassOverload && !functionModuleOverload then raise:
                  ErrorReport:
                    if ((defn.k is Cls) || (defn.k is Mod)) && instanceMethodCompanion then
                      msg"Not yet supported: ${defn.k.desc} companion '$name' defined as an instance method" -> mainDefn.toLoc
                        :: msg"An instance method is shared by all instances, but its companion is created per instance" -> defn.toLoc
                        :: Nil
                    else if ((defn.k is Cls) || (defn.k is Mod)) && ((k is Fun) || k.isInstanceOf[Val]) && !functionCompanion then
                      msg"A ${defn.k.desc} companion must be a function with a parameter list" -> mainDefn.toLoc
                        :: msg"Arbitrary values cannot be overloaded with ${defn.k.desc} '$name'" -> defn.toLoc
                        :: Nil
                    else if notYetSupportedOverloadings(k -> defn.k)
                    then msg"Not yet supported: overloading of ${k.desc} '$name'" -> mainDefn.toLoc
                      :: msg"with ${defn.k.desc} of the same name" -> defn.toLoc
                      :: Nil
                    else msg"Illegal overloading of ${k.desc} '$name'" -> mainDefn.toLoc
                      :: msg"with ${defn.k.desc} of the same name" -> defn.toLoc
                      :: Nil
        
        val decls = sym.trees.collect:
          case td: TermDef if td.rhs.isEmpty => td
        if decls.length > 1 then
          raise(ErrorReport(msg"Multiple declarations of symbol '$name'" -> N ::
            decls.map(msg"declared here" -> _.toLoc)))
        
        // * A pattern is an object that shares its name with nothing else. The check of definitions above
        // * rejects its overloads with other definitions, but not those with a declaration, such as the
        // * signature `fun P: T`. Code generation stores the object of a class-like definition in the value
        // * of the term of the same name, which a declaration alone never defines.
        sym.patTree.foreach: pat =>
          decls.foreach: decl =>
            raise:
              ErrorReport:
                msg"Illegal overloading of ${pat.k.desc} '$name'" -> pat.toLoc
                :: msg"with ${decl.k.desc} of the same name" -> decl.toLoc
                :: Nil
    
    // TODO extract this into a separate method
    // * @param funs:
    // *  While elaborating a block, we move all function definitions to the top (similar to JS function semantics)
    @tailrec
    def go(sts: Ls[Tree], annotations: Ls[Annot], acc: Ls[Statement])(sourceLoc: Opt[Loc]): Ctxl[(Blk | Rcd, Ctx)] =
      // Annotation wrappers belong to the declaration's source span even when the
      // annotation itself is invalid. Preserve the outer syntax while unwrapping;
      // advancing to another statement starts a fresh span.
      val statementLoc = sourceLoc.orElse(sts.headOption.flatMap(_.toLoc))
      /** Call this function when the following term cannot be annotated. */
      def reportUnusedAnnotations: Unit = reportUnused(annotations)
      /** Call this function when the following term cannot be annotated with `unusedAnnots`. */
      def reportUnused(unusedAnnots: Ls[Annot]): Unit = if unusedAnnots.nonEmpty then raise:
        WarningReport:
          msg"This annotation has no effect" -> (unusedAnnots.foldLeft[Opt[Loc]](N):
            case (acc, ann) => acc match
              case N => ann.toLoc
              case S(loc) => S(loc ++ ann.toLoc)
          ) :: (sts.headOption match
            case N => msg"A target term is expected at the end of block" -> blk.toLoc.map(_.right)
            case S(head) => msg"Annotations are not supported on ${head.describe} terms." -> head.toLoc
          ) :: Nil
      sts match
      case Nil =>
        reportUnusedAnnotations
        (mkBlk(acc, N, hasResult, mutableRecord), ctx)
      // * Constructor blocks support no annotations: they are desugared into sibling classes
      // * (in `BlockImpl.desugStmts`), which ignores their annotations.
      case Constructor(Block(ctors)) :: sts =>
        // TODO properly handle (it currently desugars to sibling classes)
        reportUnusedAnnotations
        go(sts, Nil, acc)(N)
      case (ctorParams @ Constructor(ConstructorParamDecl(_))) :: sts =>
        // * `constructor`, `constructor(x, y)`, or `constructor(x, y)(u, v)` in a class body:
        // * the `Cls` case of type definitions below extracts their parameter lists,
        // * as well as their modifiers, which apply to the class's whole constructor.
        // * Only the body of the class itself can declare its constructor, not a nested block.
        ctx.outer.inner match
        case S(_: ClassSymbol) =>
          reportUnused(annotations.filterNot:
            case Annot.Modifier(kw) => constructorModifiers.contains(kw)
            case _ => false)
          go(sts, Nil, acc)(N)
        case _ =>
          reportUnusedAnnotations
          raise(ErrorReport(msg"'constructor(...)' declarations are only allowed in class bodies"
            -> ctorParams.toLoc :: Nil))
          go(sts, Nil, acc)(N)
      case ImportSelection(keyword, arg) :: sts =>
        reportUnusedAnnotations
        val (importedCtx, file) = importSelector(keyword, arg, statementLoc)
        importedCtx.givenIn:
          go(sts, Nil, file.fold(acc)(_ :: acc))(N)
      
      case (spread @ Spread(Keywrd(Keyword.`...`), S(body))) :: sts =>
        reportUnusedAnnotations
        go(sts, Nil, RcdSpread(term(body, fieldInterpretation)).withLocOf(spread) :: acc)(N)
      case InfixApp(key, Keywrd(Keyword.`:`), rhs) :: sts =>
        val (lhs, fieldMut) = key match
          case Modified(Keywrd(Keyword.`mut`), name) => (name, true)
          case name => (name, false)
        var newCtx = ctx
        // A record type field whose type spells out parameter lists is a method (see TermDefinition).
        val (rlhs, rhs_t, fieldParams) = rhs match
          case _: Under => (lhs, subterm(rhs, fieldInterpretation), Nil)
          case _ =>
            lhs match
            case Apps(base, tups) =>
              val rrhs = tups.foldRight(rhs):
                InfixApp(_, Keywrd(Keyword.`=>`), _)
              val bounds = if (mutableRecord || fieldMut) && fieldInterpretation == Tpe then wildcardType(rrhs) else N
              val rhs_t = bounds.getOrElse(term(rrhs, fieldInterpretation))
              val fieldParams = if newResolution && fieldInterpretation == Tpe && bounds.isEmpty
                then recordFieldParamLists(rrhs, rhs_t, mutableRecord || fieldMut)
                else Nil
              (base, rhs_t, fieldParams)
        val newAcc = rlhs match
          case id: Ident if fieldInterpretation == Tpe =>
            // Record type fields declare interfaces, not local value bindings.
            // Keep their types directly so lookup never follows initializer flow.
            reportUnused(annotations.filterNot(_.isInstanceOf[Annot.JsSymbol]))
            val field = Term.Lit(StrLit(id.name)).withLocOf(id)
            recordFieldScope(RcdField.signature(field, rhs_t, fieldParams, fieldMut, mutableRecord,
              MemberKey.symbol(annotations))) :: acc
          case id: Ident =>
            val sym = new VarSymbol(id, mut = true)
            newCtx += id.name -> sym
            recordFieldScope(RcdField.source(Term.Lit(StrLit(id.name)).withLocOf(id), Ctx.RefElem(sym)(N).ref(S(id)),
                fieldMut, mutableRecord))
              :: defineVar(sym, rhs_t)(Loc(rlhs, rhs))
              :: LetDecl(sym, annotations)(id.toLoc)
              :: acc
          case lit: Literal =>
            reportUnusedAnnotations
            val field = Term.Lit(lit).withLocOf(lit)
            recordFieldScope(if fieldInterpretation == Tpe
              then RcdField.signature(field, rhs_t, fieldParams, fieldMut, mutableRecord, N)
              else RcdField.source(field, rhs_t, fieldMut, mutableRecord)
            ) :: acc
          case Bra(Round, inner) =>
            reportUnusedAnnotations
            val key = term(inner, Trm)
            recordFieldScope(if fieldInterpretation == Tpe then RcdField.signature(key, rhs_t, fieldParams, fieldMut, mutableRecord, N)
              else RcdField.source(key, rhs_t, fieldMut, mutableRecord)) :: acc
          case _ =>
            raise(ErrorReport(msg"Unexpected record key shape." -> rlhs.toLoc :: Nil))
            recordFieldScope(RcdField.source(Term.Error().withLocOf(rlhs), rhs_t, fieldMut, mutableRecord)) :: acc
        newCtx.givenIn:
          go(sts, Nil, newAcc)(N)
      case (hd @ LetLike(kw @ Keywrd(`let`), Apps(id: Ident, tups), rhso, N)) :: sts
      if tups.isEmpty || id.name.headOption.exists(_.isLower) =>
        val sym =
          fieldOrVarSym(LetBind, id)
        log(dbg"Processing `let` statement $id (${sym}) ${ctx.outer}")
        members.get(id.name).foreach: s =>
          raise(ErrorReport(msg"Name '${id.name}' is already used"
            -> hd.toLoc :: msg"by a member declared in the same block" -> s.toLoc :: Nil))
        val newAcc = rhso match
          case S(rhs) =>
            val rrhs = tups.foldRight(rhs):
              InfixApp(_, Keywrd(Keyword.`=>`), _)
            mkLetBinding(sym, term(rrhs, Trm), annotations)(statementLoc) reverse_::: acc
          case N =>
            if tups.nonEmpty then
              raise(ErrorReport(msg"Expected a right-hand side for let bindings with parameters" -> hd.toLoc :: Nil))
            LetDecl(sym, annotations)(statementLoc) :: acc
        (ctx + (id.name -> sym)) givenIn:
          go(sts, Nil, newAcc)(N)
      case (tree @ LetLike(Keywrd(`let`), lhs, _, N)) :: sts =>
        raise(ErrorReport(msg"Unsupported let binding shape" -> tree.toLoc :: Nil))
        go(sts, Nil, Term.Error().withLocOf(tree) :: acc)(N)
      case (definition @ Def(lhs, rhs)) :: sts =>
        reportUnusedAnnotations
        lhs match
        case id: Ident =>
          val r = term(rhs, Trm)
          ctx.get(id.name) match
          case S(elem) =>
            def whoops = raise:
              ErrorReport(msg"Symbol '${id.name
                }' is not a local variable and cannot be explicitly initialized" -> id.toLoc
                :: elem.symbol.flatMap(_.toLoc).match
                  case s @ S(_) => msg"Defined here:" -> s :: Nil
                  case N => Nil)
            elem.symbol match
            case S(sym: LocalVarSymbol) if !sym.mut =>
              whoops
              go(sts, Nil, Term.Error().withLocOf(id) :: acc)(N)
            case S(sym: TermSymbol) if sym.k is ParamBind =>
              whoops
              go(sts, Nil, Term.Error().withLocOf(id) :: acc)(N)
            case S(sym: (LocalSymbol | TermSymbol)) => go(sts, Nil, defineVar(sym, r)(statementLoc) :: acc)(N)
            case S(sym) =>
              whoops
              go(sts, Nil, Term.Error().withLocOf(id) :: acc)(N)
            case N =>
              raise(ErrorReport(msg"Name not found: ${id.name}" -> id.toLoc :: Nil))
              go(sts, Nil, Term.Error().withLocOf(id) :: acc)(N)
          case N =>
            // TODO lookup in members? inherited/refined stuff?
            raise(ErrorReport(msg"Name not found: ${id.name}" -> id.toLoc :: Nil))
            go(sts, Nil, Term.Error().withLocOf(id) :: acc)(N)
        case App(base, args) =>
          go(Def(base, InfixApp(args, Keywrd(Keyword.`=>`), rhs)) :: sts, Nil, acc)(statementLoc)
        case _ =>
          raise(ErrorReport(msg"Unrecognized definitional assignment left-hand side: ${lhs.describe}"
            -> lhs.toLoc :: Nil)) // TODO BE
          go(sts, Nil, Term.Error().withLocOf(lhs) :: acc)(N)
      case (td @ TermDef(k, nme, rhs)) :: sts =>
        td.symbName match
        case S(L(d)) => raise(d)
        case _ => ()
        td.name match
          case R(id) =>
            val sym = members.getOrElse(id.name, die)
            val signatureFor = if rhs.nonEmpty then N else sym.trmImplTree match
              case S(impl) if sym.trees.iterator.takeWhile(_ isnt td).exists(_ is impl) =>
                reportLateDeclaration(id.name, td, impl)
                return go(sts, Nil, acc)(N)
              case impl => impl.filter(_ => td.isSeparateSignature)
            // Multiple declarations have already been diagnosed. Only the first supplies the signature.
            val separate = sym.tsym.filter(_.defn.isEmpty).flatMap(_.termDeclaration)
            if rhs.isEmpty && separate.isDefined then return go(sts, Nil, acc)(N)
            signatureFor.foreach(checkSeparateSignature(id.name, td, _))
            val defnAnnotations = separate.fold(annotations)(mergeSignatureAnnotations(_, annotations, statementLoc))
            val definition = signatureFor.getOrElse(td)
            // Instances are local even inside a class or module.
            val owner = if definition.k is Ins then N else ctx.outer.inner
            if signatureFor.isEmpty && (k is MutVal) && owner.isEmpty then
              raise:
                ErrorReport:
                  msg"Mutable 'val' definitions are only valid as members of a module, object, or class definition" -> statementLoc
                  :: Nil
              return go(sts, Nil, acc)(N)
            if signatureFor.isEmpty && owner.isDefined && !identifierPattern.matches(id.name) then
              raise:
                ErrorReport:
                  msg"Illegal ${k.desc} member name: '${id.name}'" -> nme.toLoc
                  :: illegalMemberNameTail
              return go(sts, Nil, acc)(N)
            val paramLists = td.paramLists match
              case pss @ (_ :: _) if k.isInstanceOf[Val] =>
                raise:
                  ErrorReport:
                    msg"${k.desc.capitalize} definitions cannot have parameter lists" -> Loc(pss)
                    :: Nil
                Nil
              case pss => pss
            val isMethod = owner.exists(_.isInstanceOf[ClassSymbol])
            
            val tsym = separate.map(_.tsym).getOrElse:
              val tsym = TermSymbol(definition.k, owner, definition.name.getOrElse(die))
              rctx.state.recordMemberScope(tsym, ctx.typeBinders)
              tsym
            val bindingScope = ctx.scope
            
            val headerCtx = ctx.nest(OuterCtx.NonReturnContext(S(tsym)))
            val newAcc = debugElaboration(defnAnnotations):
              given Ctx = headerCtx
              
              log(dbg"Processing term definition $nme")
              val tps = td.typeParams.map(typeParams)
              val own = tps.iterator.flatten.map(_.sym).toList
              if newResolution then registerTypeParameters(tsym, own)
              var newCtx = headerCtx ++ own.iterator.map(p => p.name -> p)
              // Lists beyond the public method's last arrow belong to its returned function.
              // Elaborating them as lambdas also puts their parameters in the lambda's lexical scope.
              val (methodLists, resultLists) = separate match
                case S(decl) if newResolution && (k is Fun) => paramLists.splitAt(decl.signatureParams.length)
                case _ => (paramLists, Nil)
              val pss = methodLists.map: ps =>
                val (res, newCtx2) = funParams(ps)(using newCtx)
                newCtx = newCtx2
                res
              
              val resultTree = td.annotatedResultType
              val resultTypeTree = resultTree.map:
                case TypeDef(Mod, tpe, N) => tpe
                case tpe => tpe
              val sign = resultTypeTree.filter(_ => resultLists.isEmpty).map(term(_, Tpe)(using newCtx))
              // * A result annotation that follows parameter lists of the returned function declares the result of
              // * that function, not the result of this definition.
              val returnedResultTree = resultTypeTree.filter(_ => resultLists.nonEmpty)
              val signatureParams = separate match
                case S(decl) => decl.signatureParams
                case N if newResolution && (k is Fun) && pss.isEmpty =>
                  sign.toList.flatMap(signatureParamLists(resultTree.get, _))
                case _ => Nil
              if newResolution && k.isInstanceOf[Val] then resultTree.foreach(rejectParamLists(_, k.desc))
              val missingLists = signatureParams.length - pss.length
              val literal = rhs.filter(_ => missingLists > 0).flatMap(literalParamLists(_, missingLists))
              val literalPss = literal.fold(Nil)(_.params).map: ps =>
                val (res, newCtx2) = funParams(ps)(using newCtx)
                newCtx = newCtx2
                res
              // * The scrutinee of a `case` function is its parameter. The parameters of an implicit lambda are its
              // * placeholders, which elaborating its body determines.
              val caseParams = literal.flatMap(_.last).collect:
                case _: Case => PlainParamList(Param.simple(VarSymbol(Ident("caseScrut"), mut = false)) :: Nil)(N)
              val placeholders = literal.flatMap(_.last).collect:
                case _: PrefixApp => mutable.ArrayBuffer.empty[VarSymbol]
              softTODO(placeholders.isEmpty || (ctx.mode is Mode.Full),
                "Lightweight elaboration cannot determine the parameters of an implicit lambda without its body")
              val writtenBeforeBody = pss ::: literalPss ::: caseParams.toList
              def register(lists: Ls[ParamList]): Unit =
                if newResolution then separate.flatMap(_.writtenType).orElse(sign).foreach: publicType =>
                  registerDefinitionSignature(tsym, lists, own, signatureParams, publicType,
                    definitionHeaderLoc(td, annotations, statementLoc))
                else separate.flatMap(_.writtenType).foreach(checkSignatureOptionality(lists, _))
              if placeholders.isEmpty && (rhs.nonEmpty || signatureFor.isEmpty && (k is MutVal)) then register(writtenBeforeBody)
              writtenBeforeBody.foreach(seedRestParameter)
              
              val body: Opt[Term] = rhs match
                case N => N
                case _ if ctx.mode is Mode.Light => S(Term.Missing)
                case S(rhs) => S:
                  val hasGeneratorAnnotation = defnAnnotations.exists(_.isInstanceOf[Annot.Generator])
                  val hasAsyncAnnotation = defnAnnotations.exists(_.isInstanceOf[Annot.Async])
                  val hasParamLists = writtenBeforeBody.nonEmpty || placeholders.nonEmpty
                  if !hasParamLists && hasGeneratorAnnotation then
                    raise(ErrorReport(msg"Generators are not supported on functions without a parameter list" -> statementLoc :: Nil))
                  // * Elaborate a function body with `elaborate`, in a context where an explicit `return` returns from
                  // * that function. A `return` in a lambda nested in the body reaches the function through the
                  // * handler that the body then installs.
                  def functionBody(isGenerator: Bool, isAsync: Bool)(elaborate: Ctxl[Term])(using Ctx): Term =
                    val nonLocalRetHandler = TempSymbol(N, initErasedType = N, s"nonLocalRetHandler$$${id.name}")
                    ctx.nest(OuterCtx.Function(nonLocalRetHandler, S(tsym))(isGenerator, isAsync)).givenIn:
                      val b = elaborate
                      if nonLocalRetHandler.directRefs.isEmpty then b else
                        mkEffectHandleAbortive(
                          nonLocalRetHandler,
                          "‹non-local return effect›",
                          EffectHandlerMethodSpec("ret", S("value"), requireEffectMethodValue("ret", _)) :: Nil,
                          b,
                        )
                  // * The function that takes the parameter list `params` and then the lists `rest`, which the
                  // * definition writes after those of its signature. The last list binds the parameters of the
                  // * written body, so that body is the body of the function that takes this list: a `return` in
                  // * `fun f(x)(y) = ...` returns from the application to `y` even when `f` itself only takes `x`.
                  // * Leaving the body in the enclosing definition would make that `return` a non-local one, to a
                  // * call of `f` that has already returned.
                  // * A result annotation follows the last list, so it declares the result of the same function.
                  def returnedFunction(params: Tree, rest: Ls[Tree])(using Ctx): Term = rest match
                    case next :: rest => lambda(params, N)(returnedFunction(next, rest))
                    case Nil => lambda(params, returnedResultTree):
                      functionBody(isGenerator = false, isAsync = false)(term(rhs, Trm))
                  functionBody(hasParamLists && hasGeneratorAnnotation, hasAsyncAnnotation)(literal match
                    case S(FunctionLiteral(_, caseTree: Case, S(_))) => caseSplit(caseParams.get.params.head.sym, caseTree)
                    case S(FunctionLiteral(_, PrefixApp(_, body), S(_))) =>
                      given UnderCtx = UnderCtx(placeholders)
                      subterm(body, Trm)
                    case S(FunctionLiteral(_, body, _)) => term(body, Trm)
                    case N => resultLists match
                      case Nil => term(rhs, Trm)
                      case params :: rest => returnedFunction(params, rest)
                  )(using newCtx)
              
              val mfn = if sign.nonEmpty && resultTree.exists(_.isModified(Mod)) then Modulefulness.ofSign(sign)(true) else Modulefulness.none
              
              val placeholderParams = placeholders.map(ps => PlainParamList(ps.iterator.map(Param.simple).toList)(N))
              placeholderParams.foreach: ps =>
                register(writtenBeforeBody ::: ps :: Nil)
                seedRestParameter(ps)
              
              val tdf = TermDefinition(definition.k, sym, tsym, writtenBeforeBody ::: placeholderParams.toList,
                if separate.isEmpty then signatureParams else Nil, tps, sign, body,
                TermDefFlags.empty.copy(isMethod = isMethod, hasResultAnnotation = signatureFor.isEmpty &&
                  sign.isDefined && (separate.nonEmpty || signatureParams.isEmpty)), mfn, defnAnnotations, N)(
                statementLoc, definitionHeaderLoc(td, annotations, statementLoc), S(bindingScope))
              
              sym.tsym = S(tsym)
              if newResolution then sign.foreach(registerSignature)
              if signatureFor.nonEmpty then
                tsym.decl = S(tdf)
                acc
              else
                val r = FlowSymbol(s"‹result of ${sym}›")
                tsym.defn = S(tdf)
                completeIfReady(sym)
                tdf :: acc
            
            go(sts, Nil, newAcc)(N)
          case L(d) =>
            reportUnusedAnnotations
            raise(d)
            go(sts, Nil, acc)(N)
      case (td @ TypeDef(k, head, rhs)) :: sts =>
        val owner = ctx.outer.inner
        
        softTODO((k is Als) || (k is Cls) || (k is Mod) || (k is Obj) || (k is Pat), k.desc + " not yet supported")
        val body = td.bodies match
          case Nil => N
          case hd :: Nil => S(hd)
          case hd :: hd2 :: tl =>
            raise(ErrorReport(msg"Multiple type definition bodies are not supported." -> hd2.toLoc :: Nil))
            S(hd)
        
        td.symbName match
        case S(L(d)) => raise(d)
        case _ => ()
        val nme = td.name match
          case R(id) => id
          case L(d) =>
            raise(d)
            return go(sts, Nil, acc)(N)
        
        val headerLoc = definitionHeaderLoc(td, annotations, statementLoc)
        
        if owner.isDefined && !identifierPattern.matches(nme.name) then
          raise:
            ErrorReport:
              msg"Illegal ${k.desc} member name: '${nme.name}'" -> nme.toLoc
              :: illegalMemberNameTail
          return go(sts, Nil, acc)(N)
        
        val sym = members.getOrElse(nme.name, lastWords(s"Symbol not found: ${nme.name}"))
        
        val outerCtx = ctx
        recordDefinitionScope(td.symbol)
        
        var newCtx = S(td.symbol).collectFirst:
            case s: InnerSymbol => s
          .fold(ctx.nest(OuterCtx.NonReturnContext(S(td.symbol))))(ctx.nestInner(_))
        
        val tps = td.typeParams match
          case S(ts) =>
            ts.tys.flatMap: targ =>
              def mk(id: Ident, vce: Opt[Bool]): Ls[TyParam] =
                val vs = VarSymbol(id, erasedType = N, mut = false)
                val res = TyParam(FldFlags.empty, vce, vs)(targ.toLoc)
                vs.decl = S(res)
                res :: Nil
              // * A variance and a resource modifier may each be written at most once, in either order.
              def go(t: Tree, vce: Opt[Bool], rscd: Bool): Ls[TyParam] = t match
                case id: Ident =>
                  mk(id, vce)
                case Modified(Keywrd(Keyword.`in`), body) if vce.isEmpty =>
                  go(body, S(false), rscd)
                case Modified(Keywrd(Keyword.`out`), body) if vce.isEmpty =>
                  go(body, S(true), rscd)
                // * The parameter is still declared, so its uses resolve.
                case Modified(kw @ Keywrd(_: Keyword.RscLike), body) if !rscd =>
                  raise(Annot.Resource.unsupportedOnTyParam(kw.kw, kw.toLoc))
                  go(body, vce, rscd = true)
                case _ =>
                  raise(ErrorReport(msg"Unsupported type parameter shape: ${targ.describe}" -> targ.toLoc :: Nil))
                  Nil
              go(targ, N, rscd = false)
          case N => Nil
        
        newCtx ++= tps.map(tp => tp.sym.name -> tp.sym) // TODO: correct ++?
        if newResolution && (k isnt Als) then registerTypeParameters(td.symbol, tps.map(_.sym))
        // The definition's own scope, in which its value parameters are not bound.
        val unparameterizedCtx = newCtx
        
        val isDataClass = annotations.exists:
          case Annot.Modifier(Keyword.`data`) => true
          case _ => false
        
        val pss = debugElaboration(annotations):
          td.paramLists.map: ps =>
            val (res, newCtx2) =
              given Ctx = newCtx
              params(ps, isDataClass, k is Pat, inFunction = false, inConstructor = k is Cls)
            newCtx = newCtx2
            withoutVariadic(res)
        
        def withFields(extraParams: Ls[ParamList])(using Ctx)(fn: (Ctx) ?=> (Term.Blk, Ctx)): (Term.Blk, Ctx) =
          softAssert(pss.sizeCompare(td.clsParams) === 0,
            s"mismatched parameter list numbers ${pss} vs ${td.clsParams}")
          
          lazy val owner = td.symbol match
            // Any MemberSymbol should be an InnerSymbol, except for TypeAliasSymbol,
            // but type aliases should not call this function.
            case s: InnerSymbol => S(s)
            case _: TypeAliasSymbol => die
          
          // For class-like types, "desugar" the parameters into additional class fields.
          // The kind of the field's term symbol `tsym` tells whether the field is mutable.
          def paramField(p: Param, tsym: TermSymbol, isPublicField: Bool): Ls[Statement] =
            val fsym = BlockMemberSymbol(p.sym.nme, Nil)
            fsym.sourceAliases = p.sym.sourceAliases
            tsym.sourceAliases = p.sym.sourceAliases
            tsym.decl = S(p)
            val fdef = TermDefinition(
              tsym.k,
              fsym,
              tsym,
              Nil, Nil, N, N,
              if newResolution
                then S(Term.Capture(Term.SimpleRef(p.sym)(N), tsym))
                else S(p.sym.ref())
              ,
              TermDefFlags.empty,
              p.modulefulness,
              if isPublicField then p.fieldAnnotations else Annot.Private :: Nil,
              N,
            )(p.toLoc, p.toLoc, S(ctx.scope))
            assert(p.fldSym.isEmpty)
            p.fldSym = S(fsym)
            fsym.tsym = S(tsym)
            tsym.defn = S(fdef)
            // A generated field is written inside its class, like a member.
            rctx.state.recordMemberScope(tsym, ctx.typeBinders)
            // The parameter's annotation lives in the constructor scope, one scope outside the field.
            if newResolution && (tsym.k is MutVal) then
              p.sign.foreach(seedField(tsym, _))
            fsym.complete()
            fdef :: Nil
          
          // Keep these immutable bindings lexical: constructor parameters may share names with members.
          def paramBinding(p: Param): Ls[Statement] =
            val psym = TermSymbol(ParamBind, owner, p.sym.id)
            psym.sourceAliases = p.sym.sourceAliases
            rctx.state.recordMemberScope(psym, ctx.typeBinders)
            val decl = LetDecl(psym, Nil)(p.toLoc) // TODO: never use term symbols on LetDecl LHS
            val defn = defineVar(psym, syntheticLocalRef(p.sym))(p.toLoc)
            p.fldSym = S(psym)
            decl :: defn :: Nil
          
          val fields: Ls[Statement] = pss.zip(td.clsParams).flatMap: (ps, cps) =>
            // TODO: handle this gracefully (could be caused by erroneous input code)
            softTODO(ps.params.sizeCompare(cps) === 0,
              s"mismatched param list lengths ${ps.params} vs ${cps}")
            ps.params.zip(cps).flatMap: (p, cp) =>
              val isPublicField = p.flags.isVal || isDataClass
              if isPublicField
                || newResolution // TODO: rm `|| newResolution`
              then paramField(p, cp, isPublicField)
              else paramBinding(p)
          
          // Parameters of constructor(...) declarations become fields only when marked `val`.
          val ctorFields: Ls[Statement] = extraParams.flatMap: ps =>
            ps.params.flatMap: p =>
              if p.flags.isVal then
                val k = if p.flags.mut then MutVal else ImmutVal
                paramField(p, TermSymbol(k, owner, p.sym.id), isPublicField = true)
              else paramBinding(p)
          
          val allFields = fields ::: ctorFields
          
          val ctxWithFields =
            val valParams = allFields.flatMap:
              case f: TermDefinition =>
                (f.sym.nme -> f.sym) :: f.sym.sourceAliases.map(_ -> f.sym)
              case _ =>
                Nil
            val params = allFields.flatMap:
              case (f: LetDecl) =>
                val aliases = f.sym match
                  case sym: TermSymbol => sym.sourceAliases
                  case _ => Nil
                (f.sym.nme -> f.sym) :: aliases.map(_ -> f.sym)
              case _ =>
                Nil
            ctx.withMembers(valParams) ++ params
          
          val (blk, c) = fn(using ctxWithFields)
          val blkWithFields: Blk = blk.copy(stats = allFields ::: blk.stats)
          ObjBody.extractMembers(blkWithFields) match
            case R(_) =>
              (blkWithFields, c)
            case L(errs) =>
              errs.foreach(raise)
              (blk, c)
        
        def mkBody(extraParams: Ls[ParamList])(using Ctx) = withFields(extraParams):
          body match
          case N | S(Error()) => (new Blk(Nil, Term.OmittedResult()), ctx)
          case S(b: Block) => block(b, hasResult = false, resultInterp = Trm)
          case S(t) =>
            raise(ErrorReport(
              msg"Illegal body of ${k.desc} definition (should be a block; found ${t.describe})." -> t.toLoc :: Nil))
            (new Blk(Nil, Term.OmittedResult()), ctx)
        
        // `open` permits extending a class and overriding a function or a value. A pattern can
        // be neither extended nor overridden (see `Inheritance.validateNestedDefinitions`).
        if k is Pat then annotations.foreach:
          case modifier @ Annot.Modifier(Keyword.`open`) => raise(ErrorReport(
            msg"Pattern '${nme.name}' cannot be 'open', as it can be neither extended nor overridden" ->
              modifier.toLoc :: Nil,
            source = Diagnostic.Source.Compilation))
          case _ => ()
        
        val defn = debugElaboration(annotations)(k match
        case Als =>
          val alsSym = td.symbol.asInstanceOf[TypeAliasSymbol] // TODO improve `asInstanceOf`
          // newCtx.nest(S(alsSym)).givenIn:
          newCtx.nestLocal.givenIn:
            assert(pss.isEmpty)
            assert(body.isEmpty)
            val d =
              given Ctx = newCtx
              semantics.TypeDef(owner, alsSym, sym, tps, rhs.map(term(_, Tpe)), N, annotations)(statementLoc, headerLoc)
            alsSym.defn = S(d)
            d
        case Pat =>
          val patSym = td.symbol.asInstanceOf[PatternSymbol] // TODO improve `asInstanceOf`
          newCtx.givenIn:
            if pss.length > 1 then raise:
                ErrorReport:
                  msg"Multiple parameter lists are not supported for this definition." ->
                    statementLoc :: Nil
            // Pattern definition should not have a body like class definition.
            assert(body.isEmpty)
            val ps = pss.headOption
            val allParams = ps.fold(Nil):
              _.params.flatMap:
                // Only `pat` flag is `true`.
                // (Optional and droppable parameters were already reported by `params`.)
                case p @ Param(flags = FldFlags(false, false, true, false, _, _)) => S(p)
                // All flags are `false`.
                case p @ Param(flags = FldFlags(false, false, false, false, _, _)) => S(p)
                case Param(flags = flags, sym = sym) =>
                  raise(ErrorReport(msg"Unexpected pattern parameter ${sym.name} with modifiers: ${
                    flags.show(false)}" -> sym.toLoc :: Nil))
                  N
            // The following iteration filters out:
            // 1. pattern parameters, e.g., `T` in `pattern Nullable(pattern T) = ...`;
            // 2. extraction bindings, e.g., `value` in `pattern Middle(value) = ...`; and
            // 3. the rest are reported as invalid parameters.
            val (patternParams, extractionParams) = allParams.partition(_.flags.pat)
            log(dbg"`${patSym.nme}`'s pattern parameters: ${patternParams.map(_.showDbg).mkString("[", ", ", "]")}")
            log(dbg"`${patSym.nme}`'s extraction parameters: ${extractionParams.map(_.showDbg).mkString("[", ", ", "]")}")
            val signature = if newResolution then td.annotatedResultType.flatMap(patternSignature) else N
            // Empty pattern body is considered as wildcard patterns.
            val rhs = td.rhs.getOrElse:
              raise(ErrorReport(msg"Pattern definitions must have a body." -> statementLoc :: Nil))
              Tree.Under()
            // Elaborate the pattern body with the pattern parameters.
            if newResolution then patternParams.foreach(p => rctx.recordPatternParameter(p.sym))
            val extractionBindings = extractionParams.iterator.map(p => p.sym.name -> p).toMap
            val pat = pattern(rhs, S(extractionBindings))(
              using ctx ++ patternParams.iterator.map(p => p.sym.name -> p.sym))
            pat.variables.report
            extractionParams.foreach: param =>
              val name = param.sym.name
              val visible = extractionBindings(name).sym
              if visible isnt param.sym then
                raise(ErrorReport(msg"Extraction parameter '$name' has no binding because a later parameter shadows it." ->
                  param.sym.toLoc :: msg"The later parameter is declared here." -> visible.toLoc :: Nil))
              // Local or invalid aliases already have a diagnostic at the offending sub-pattern.
              else if !pat.variables.varMap.contains(name) && !pat.variables.invalidVars.exists(_._1.id.name == name)
                  && !pat.variables.locals.exists(_.binding.first.id.name == name) then
                raise(ErrorReport(msg"Pattern '${patSym.nme}' does not bind extraction parameter '$name'." ->
                  param.sym.toLoc :: Nil))
            scoped("ucs:ups")(log(dbg"elaborated pattern body: ${pat.showDbg}"))
            scoped("ucs:ups:tree")(log(dbg"elaborated pattern body: ${pat.showAsTree}"))
            // A definition without pattern parameters defines a pattern object (see `PatternDef.isPatternObject`):
            // its class extends the `Pattern` class of the runtime, from which it inherits the method `apply`.
            // The methods of any other definition also take pattern objects, so it has its own `apply`.
            val (ext, applyMethod) =
              if patternParams.isEmpty then
                val parent = Tree.Trm(runtimeMemberRef(State.patternClsSymbol))
                val base = signature match
                  case S(sig) => Tree.TyApp(parent, Tree.Trm(sig.input) :: Tree.Trm(sig.output) :: Nil)
                  case N => parent
                (parentOf(S(base)), N)
              else (N, S:
                patternApplyMethod(patSym, patternParams, statementLoc, headerLoc)(using unparameterizedCtx))
            // The name of the pattern is also the type of the values that it matches (see
            // `PatternDef.matchedType`). An abstract type declaration gives the name the lookup of a type
            // name and an unknown representation. It takes the visibility of the pattern, since the two are
            // one member for users.
            val matchedType = Option.when(newResolution):
              val typeSym = TypeAliasSymbol(nme)
              recordDefinitionScope(typeSym)(using outerCtx)
              val visibility = annotations.collect:
                case modifier @ Annot.Modifier(Keyword.`private` | Keyword.`public`) => modifier
              val declaration = semantics.TypeDef(owner, typeSym, sym, tps, N, N, visibility)(statementLoc, headerLoc)
              typeSym.defn = S(declaration)
              declaration
            // `paramsOpt` is set to `N` because we don't want parameters to
            // appear in the generated class's constructor.
            val pd = PatternDef(owner, patSym, sym, tps, allParams,
              patternParams, extractionParams, signature, pat, ext, applyMethod, matchedType, annotations)(outerCtx.patternEnvironment(pat), statementLoc, headerLoc)
            patSym.defn = S(pd)
            if newResolution then checkPatternDefinition(pd, ctx.typeBinders)
            pd
        case k: (Mod.type | Obj.type) =>
          val modSym = td.symbol.asInstanceOf[ModuleOrObjectSymbol] // TODO: improve `asInstanceOf`
          newCtx.givenIn:
            trace(dbg"Processing module/object definition $nme"):
              val comp = sym.asCls match
                case comp @ S(_) =>
                  assert(sym.asAls.isEmpty)
                  comp
                case N => sym.asAls
              log(dbg"Companion: ${comp}")
              val md =
                val (bod, c) = mkBody(Nil)
                ModuleOrObjectDef(owner, modSym, sym,
                  tps, pss.headOption, pss.tailOr(Nil), newOf(td), k, ObjBody(bod), comp, annotations)(outerCtx.scope, statementLoc, headerLoc)
              modSym.defn = S(md)
              md
        case Cls =>
          val clsSym = td.symbol.asInstanceOf[ClassSymbol] // TODO: improve `asInstanceOf`
          // Extract the param lists and modifiers of the constructor declarations in the class body.
          // Handles single param lists: constructor(x, y),
          // multi param lists: constructor(x, y)(u, v),
          // and modified declarations, possibly without param lists: private constructor
          // The statement loop (see `go`) reports the unsupported annotations of these declarations.
          val ctorDecls: Ls[(Tree, Ls[Tree], Ls[Tree])] = body match
            case S(blk: Block) => blk.desugStmts.collect:
              case decl @ ConstructorDecl(annotationTrees, paramTrees) => (decl, annotationTrees, paramTrees)
            case _ => Nil
          val auxCtorParamTrees: Ls[Tree] = ctorDecls.flatMap(_._3)
          // Only the declarations with parameter lists extend the constructor's parameters.
          val ctorLoc = Loc.mk:
            ctorDecls.iterator.flatMap:
              case (decl, _, _ :: _) => decl.toLoc
              case _ => N
          val ctorAnnotations = ctorDecls.flatMap(_._2).collect:
            case kw @ Keywrd(mod) if constructorModifiers.contains(mod) => Annot.Modifier(mod)(kw.toLoc)
          val auxCtorPss = auxCtorParamTrees.map: ps =>
            val (res, newCtx2) =
              given Ctx = newCtx
              // Unlike main parameters, constructor(...) parameters of data classes are not
              // implicitly `val`: they only become fields when explicitly marked.
              params(ps, false, false, inFunction = false, inConstructor = true)
            newCtx = newCtx2
            withoutVariadic(res)
          newCtx.givenIn:
            trace(dbg"Processing class definition $nme"):
              val comp = sym.asMod
              log(dbg"Companion: ${comp}")
              val allCtorPss = pss ::: auxCtorPss
              val tsym = if allCtorPss.nonEmpty then
                val ctsym = ClassCtorSymbol(Fun, owner, clsSym)
                val resultType = if newResolution then interpretRef(Ctx.RefElem(sym)(N).ref(N), Tpe) else clsSym.ref()
                val ctdef =
                  TermDefinition(
                    Fun,
                    sym,
                    ctsym,
                    allCtorPss,
                    Nil,
                    S(tps.map(tp => Param(FldFlags.empty, tp.sym, N, Modulefulness.none, Nil)(tp.toLoc))),
                    S(resultType),
                    N,
                    TermDefFlags.empty,
                    Modulefulness.none,
                    annotations.collect:
                      case a @ Annot.Modifier(Keyword.`declare` | Keyword.`private` | Keyword.`public`) => a
                    ,
                    S(clsSym),
                  )(statementLoc, headerLoc, S(outerCtx.scope))
                if pss.nonEmpty then sym.tsym = S(ctsym)
                ctsym.defn = S(ctdef)
                // Note: do NOT set sym.tsym for constructor(...) classes; they are not callable as functions.
                S(ctsym)
              else N
              val cd =
                val (bod, c) = mkBody(auxCtorPss)
                ClassDef(owner, Cls, clsSym, sym, tsym, tps, pss, newOf(td), ObjBody(bod), annotations, comp,
                  auxCtorParams = auxCtorPss, ctorAnnotations = ctorAnnotations)(statementLoc, headerLoc, ctorLoc)
              clsSym.defn = S(cd)
              cd
        case Trt | Mxn => lastWords(s"Unexpected type definition kind here: $k")
        )
        completeIfReady(sym)
        // The type that a pattern declares is a definition of the same block (see `PatternDef.matchedType`).
        val defns = defn match
          case PatternDef(matchedType = S(declaration)) => defn :: declaration :: acc
          case _ => defn :: acc
        go(sts, Nil, defns)(N)
      // * `Tree.desugared` lifts a resource modifier written on a definition to an annotation. It is rejected here,
      // * where the definition is known, and dropped, keeping the definition.
      case Annotated(kw @ Keywrd(_: Keyword.RscLike), target @ PossiblyAnnotated(_, d: TypeOrTermDef)) :: sts =>
        raise(ErrorReport(msg"Resource modifiers apply to types, not to ${d.k.desc} definitions." -> kw.toLoc :: Nil))
        go(target :: sts, annotations, acc)(statementLoc)
      case Annotated(annotation, target) :: sts =>
        go(target :: sts, annotations ++ annot(annotation), acc)(statementLoc)
      // * With tight right precedence, `#config(args)` is parsed as `App(Directive(config, Tup()), Tup(args))`.
      // * Reconstruct as `Directive(config, Tup(args))` and re-process.
      case App(Directive(prefix, _), args) :: sts =>
        go(Directive(prefix, args) :: sts, annotations, acc)(statementLoc)
      case (directive @ Directive(Ident("config"), Tup(args))) :: sts =>
        reportUnusedAnnotations
        val modify = ConfigParser.parseOverrides(args, allowCompilationTarget = ctx.isTopLevel)
        go(sts, Nil, SetConfig(modify)(statementLoc) :: acc)(N)
      case (directive @ Directive(Ident("lang"), Tup(args))) :: sts =>
        reportUnusedAnnotations
        val modify = ConfigParser.parseLanguageDirective(args)
        go(sts, Nil, SetConfig(modify)(statementLoc) :: acc)(N)
      case Directive(Ident("dbg"), Tup(args)) :: sts =>
        reportUnusedAnnotations
        val modify = ConfigParser.parseDebugDirective(args, definitionLocal = false, wd)
        go(sts, Nil, SetConfig(modify)(statementLoc) :: acc)(N)
      case Directive(Ident(name), _) :: sts =>
        raise(ErrorReport(
          msg"Unknown directive '#${name}'" -> sts.headOption.flatMap(_.toLoc) :: Nil,
          source = Diagnostic.Source.Compilation))
        go(sts, annotations, acc)(N)
      case (dir @ Directive(prefix, _)) :: sts =>
        raise(ErrorReport(
          msg"Expected a directive name after '#', but found ${prefix.describe}" -> prefix.toLoc :: Nil,
          source = Diagnostic.Source.Compilation))
        go(sts, annotations, acc)(N)
      case (st: Tree) :: sts =>
        // TODO reject plain term statements? Currently, `(1, 2)` is allowed to elaborate (tho it should be rejected in type checking later)
        val interpretation = if sts.isEmpty then resultInterp else Trm
        // * In the old syntax, each term statement delimits its own underscore lambdas.
        // * In the new syntax, blocks are transparent like parentheses, so that, eg,
        // * the placeholder in `x |>` followed by an indented `_ + 1` is delimited by `|>`.
        val st_t =
          if lang.newUnderscoreAndApplicationSyntax then subterm(st, interpretation)
          else term(st, interpretation)
        val res = annotations.foldLeft(st_t):
          case (acc, ann) => annotated(ann, acc)
        sts match
        case Nil => (mkBlk(acc, S(res), hasResult, mutableRecord), ctx)
        case _ => go(sts, Nil, res :: acc)(N)
    end go
    
    val res = ctx.withMembers(members).givenIn:
      go(blk.desugStmts, Nil, Nil)(N)
    
    members.valuesIterator.foreach(_.complete())
    members.valuesIterator.foreach: bms =>
      // Check completed definitions so declaration order cannot affect visibility. A public
      // class/module cannot be reached through a private companion; a public companion may
      // hide its implementation class. Constructor privacy is independent of class visibility.
      // None of the definitions of a rejected name is compiled, nor are references to them
      // (see Lowering.erroneousRef and MemberStorage.sourcePrivateDefinition).
      def checkCompanion(definition: Definition, companion: Definition): Unit =
        if (definition.visibility is Visibility.Public) && (companion.visibility is Visibility.Private) then
          raise:
            ErrorReport(
              msg"Public ${definition.describeRef} cannot have a private companion" -> definition.toLoc ::
                msg"Private companion declared here" -> companion.toLoc :: Nil,
              source = Diagnostic.Source.Compilation)
          bms.symbols.foreach(_.defn.foreach(_.isErroneous = true))
      bms.asCls.flatMap(_.defn).foreach: cls =>
        bms.asMod.flatMap(_.defn).foreach(checkCompanion(cls, _))
      bms.symbols.foreach:
        case sym: (ClassLikeSymbol & InnerSymbol) =>
          sym.defn.foreach: d => // erroneous code may not have a defn even after the BMS is completed
            registerInheritance(d)
            // A declaration supplies no fresh function object to hold a companion.
            // Generated constructor functions also have no source body, but lowering creates them.
            // Foreign class-like declarations produce no companion initialization at all.
            bms.asTrm.filterNot(_.isInstanceOf[ClassCtorSymbol]).flatMap(_.defn).foreach: term =>
              checkCompanion(d, term)
              if d.hasDeclareModifier.isEmpty then
                if term.body.isEmpty || term.hasDeclareModifier.isDefined then raise:
                  ErrorReport:
                    msg"A term declaration cannot have an implemented ${sym.describeKind} companion" -> term.toLoc
                      :: msg"Companion '${sym.nme}' is defined here" -> d.toLoc
                      :: Nil
            publishClassParent(sym, d)
        case sym: InnerSymbol =>
          // TODO: patterns
        case _ => ()
    
    res
  
  
  def mkBlk(acc: Ls[Statement], res: Opt[Term], hasResult: Bool, mutableRecord: Bool)(using Ctx): Blk | Rcd =
    // TODO forbid certain kinds of terms in records
    val isRcd = acc.exists:
      case _: (RcdField | RcdSpread) => true
      case _ => false
    if isRcd then withTypeBinders(new Term.Rcd(mutableRecord, (res.toList ::: acc).reverse))
    else Blk(acc.reverse, res.getOrElse:
      if hasResult
        then unit
        else Term.OmittedResult()
    )
  
  def newOf(td: TypeDef): Ctxl[Opt[Term.New]] = parentOf(td.extension)
  
  /** The instantiation of its parent class that a definition performs, where `extension` is the class of
    * its extension clause with the arguments of that class, if any. */
  private def parentOf(extension: Opt[Tree]): Ctxl[Opt[Term.New]] =
    extension
    match
    // Inheritance checks need the parent class while this definition is elaborated.
    case S(ext) =>
      val cls = rejectMisplacedNewModifiers(ext, msg"A parent class takes no instantiation modifiers.")
      S(term(ProperNew(S(cls), N, N, N), Interpretation.Parent))
    case N => N
    match
    case S(n: Term.New) => S(n)
    case S(trm) =>
      raise:
        ErrorReport:
          msg"Unexpected shape of extension clause: ${trm.describe}" -> trm.toLoc :: Nil
      N
    case N => N
  
  def fieldOrVarSym(k: TermDefKind, id: Ident)(using Ctx): TermSymbol | VarSymbol =
    if ctx.outer.inner.isDefined then TermSymbol(k, ctx.outer.inner, id)
    else VarSymbol(id, mut = true)
  
  def param(t: Tree, inUsing: Bool, inDataClass: Bool, inConstructor: Bool): Ctxl[Diagnostic \/ (Param, Opt[SpreadKind], Ls[Str])] =
    t.desugared.asParam(inUsing).map:
      case pt @ ParamTree(flags, id, sign, spd, modifiers, annotations, rscModifiers) =>
        log(dbg"Elaborating ParamTree: ${pt}")
        val flg = flags.copy(isVal = flags.isVal || inDataClass)
        val (canonicalId, aliases) = symbolicSuffixBase(id.name) match
          case S(base) =>
            new Ident(base).withLocOf(id) -> (id.name :: Nil)
          case N =>
            id -> Nil
        val writtenSig = sign.map: tpe =>
          term(rscModifiers.foldRight(tpe)((kw, inner) => Modified(kw, inner)), Tpe)
        val mfn = Modulefulness.ofSign(writtenSig)(Mod in modifiers)
        // * The argument of an optional parameter may be omitted, in which case the parameter is `null`,
        // * so the annotation of `y?: T` denotes `T | null` both for callers and in the body.
        val sig = if flg.opt then writtenSig.map(optionalType(_, t.toLoc)) else writtenSig
        if newResolution then sig.foreach(registerSignature)
        val sym = VarSymbol(canonicalId, mut = false)
        sym.sourceAliases = aliases
        // Constructor parameter annotations apply to the generated field; the parameter binding stays immutable.
        val fieldAnnotations = annotations.flatMap(annot).filter:
          case _: Annot.PlainField if inConstructor && flg.isVal => true
          case annotation =>
            raise(WarningReport(msg"This annotation is not supported on this parameter." -> annotation.toLoc :: Nil))
            false
        // A modifier without a written type leaves the parameter available for shape inference.
        val paramAnnotations = if sign.isDefined then fieldAnnotations else rscModifiers.headOption.fold(fieldAnnotations): kw =>
          rscModifiers.iterator.drop(1).foreach: dup =>
            raise(ErrorReport(msg"A type takes at most one resource modifier." -> dup.toLoc :: Nil))
          Annot.Modifier(kw.kw)(kw.toLoc) :: fieldAnnotations
        val p = Param(flg, sym, sig, mfn, paramAnnotations)(t.toLoc)
        sym.decl = S(p)
        if newResolution then
          // Optional parameters admit null regardless of which calls we observe.
          // Add null to unannotated parameters without giving them an annotation
          // that would hide the shapes inferred from their arguments.
          val initial = sig.orElse:
            if flg.opt then S(Term.Lit(UnitLit(true).withLoc(t.toLoc))) else N
          initial.foreach(seedParameter(sym, _))
        (p, spd, aliases)
  
  /** Variadic parameters are not supported in class parameters. Report them and keep their trailing parameters. */
  def withoutVariadic(ps: ParamList): ParamList = ps.variadic match
    case S(v) =>
      raise(ErrorReport(msg"Spread parameters are not supported in class parameters." -> v.param.toLoc :: Nil))
      ps.copy(params = ps.params ::: v.trailing, variadic = N)(ps.toLoc)
    case N => ps
  
  /** The type of an optional parameter or optional function type parameter annotated with `tpe`,
    * where `loc` is the location of the optional parameter, which explains the `null` part. */
  def optionalType(tpe: Term, loc: Opt[Loc]): Term =
    Term.CompType(tpe, Term.Lit(Tree.UnitLit(true).withLoc(loc)), true)
  
  /** A separate signature, as in `fun f: (Int, Int?) -> Int` followed by `fun f(x, y?) = ...`,
    * determines how the function can be called, so it must agree with the implementation's
    * parameter lists on which parameters are optional. */
  def checkSignatureOptionality(pss: Ls[ParamList], sign: Term): Unit = (pss, sign) match
    case (_, Term.Forall(_, _, body)) => checkSignatureOptionality(pss, body)
    case (ps :: pss, Term.FunTy(Term.Tup(fields), rhs, _)) =>
      ps.params.lazyZip(fields).foreach:
        case (p, fld @ Fld(flags, _, _)) if p.flags.opt != flags.opt =>
          def describe(opt: Bool) = if opt then "optional" else "required"
          raise(ErrorReport(
            msg"Parameter '${p.sym.name}' is ${describe(p.flags.opt)}..." -> p.toLoc ::
            msg"...but the corresponding parameter of the function's signature is ${describe(flags.opt)}." -> fld.toLoc :: Nil))
        case _ => ()
      checkSignatureOptionality(pss, rhs)
    case _ => ()
  
  /** The number of parameter lists that the function signature `tree` spells out: one for each
    * unparenthesized arrow, including the arrows of its result, as in `Int -> Int -> Int`. A quantifier,
    * as in `[A] -> A -> A`, spells out no list. Parentheses, aliases, and other type operators end the
    * lists: `Int -> (Int -> Int)` has a single list and returns a function value. */
  private def spelledParamListCount(tree: Tree): Int = tree match
    case InfixApp(TyTup(_), Keywrd(Keyword.`->`), body) => spelledParamListCount(body)
    case InfixApp(_, Keywrd(Keyword.`->`), Effectful(_, result)) => 1 + spelledParamListCount(result)
    case InfixApp(_, Keywrd(Keyword.`->`), result) => 1 + spelledParamListCount(result)
    case _ => 0
  
  /** The parameter lists that the function signature `tree`, elaborated as `sign`, spells out (see
    * [[spelledParamListCount]]) in source order.
    * In new resolution, these make `fun f: (Int, Int) -> Int` a method with an `(Int, Int)` parameter list.
    * Each parameter retains the corresponding domain type in the signature's scope.
    */
  private def signatureParamLists(tree: Tree, sign: Term)(using State): Ls[ParamList] = (tree, sign) match
    case (InfixApp(TyTup(_), Keywrd(Keyword.`->`), body), Term.Forall(_, _, bodyTerm)) =>
      signatureParamLists(body, bodyTerm)
    case (InfixApp(domain, Keywrd(Keyword.`->`), result), Term.FunTy(domainTerm, resultTerm, _)) =>
      val resultTree = result match
        case Effectful(_, result) => result
        case result => result
      signatureParamList(domain, domainTerm) :: signatureParamLists(resultTree, resultTerm)
    case _ =>
      softAssert(spelledParamListCount(tree) == 0 || sign.isInstanceOf[Term.Error],
        "An elaborated signature must retain the arrows that its tree spells out")
      Nil
  
  /** A body written as an immediate function literal, which writes parameter lists of the definition (see
    * [[literalParamLists]]): the parameter lists of its leading lambdas, followed by its rest `body`. When `last`
    * is defined, `body` is a `case` function or an implicit lambda `=> ...`, which writes the last list. */
  private case class FunctionLiteral(params: Ls[Tup], body: Tree, last: Opt[Case | PrefixApp])
  
  /** The `count` parameter lists that the definition body `body` writes as an immediate function literal, or `N`
    * if it is no such literal. A literal writes the parameter lists of its leading `=>` lambdas, as in `x => y => x`,
    * and those of the `case` function or implicit lambda (`=> _ + _`) that may end them. The literal or any of its
    * nested lambdas can stand on an indented line of its own or in braces. A parenthesized literal is an ordinary
    * expression, which writes no list: `fun f: Int -> Int = (x => x)` is an error. */
  private def literalParamLists(body: Tree, count: Int): Opt[FunctionLiteral] = body match
    case _ if count == 0 => S(FunctionLiteral(Nil, body, N))
    // A body on an indented line of its own or in braces is a block of one statement, which evaluates to that
    // statement.
    case Block(literal :: Nil) => literalParamLists(literal, count)
    case InfixApp(params: Tup, Keywrd(Keyword.`=>`), rest) =>
      literalParamLists(rest, count - 1).map(literal => literal.copy(params = params :: literal.params))
    case last: Case if count == 1 => S(FunctionLiteral(Nil, last, S(last)))
    case last @ PrefixApp(Keywrd(Keyword.`=>`), _) if count == 1 && lang.newUnderscoreAndApplicationSyntax =>
      S(FunctionLiteral(Nil, last, S(last)))
    case _ => N
  
  /** The parameter list described by the domain `domain` of a function type, elaborated as `domainTerm`
    * by `funTyParams`. A labeled parameter type, as in `(x: Int) -> Int`, names its parameter; the others
    * have the empty name, which no source name can be, and diagnostics refer to them by their positions. */
  private def signatureParamList(domain: Tree, domainTerm: Term)(using State): ParamList =
    def label(field: Tree): Opt[Ident] = field match
      case PrefixApp(Keywrd(Keyword.`drop`), field) => label(field)
      case InfixApp(Optional(id: Ident), Keywrd(Keyword.`:`), _) => S(id)
      case InfixApp(id: Ident, Keywrd(Keyword.`:`), _) => S(id)
      case _ => N
    def param(flags: FldFlags, field: Tree, tpe: Term): Param =
      val id = label(field).getOrElse(new Ident("").withLocOf(field))
      val sym = VarSymbol(id, mut = false)
      val p = Param(flags, sym, S(tpe), Modulefulness.none, Nil)(field.toLoc)
      sym.decl = S(p)
      p
    (domain, domainTerm) match
    case (Tup(fields), Term.Tup(elems)) =>
      // `funTyParams` elaborates each field into one element.
      softAssert(fields.sizeCompare(elems) == 0, "A function type domain has one element per field")
      val params = fields.lazyZip(elems).map:
        case (field, Fld(flags, tpe, _)) => L(param(flags, field, tpe))
        case (field, spd: Spd) => R(param(FldFlags.empty.copy(droppable = spd.droppable), field, spd.term))
      // `funTyParams` reports any spread after the first one; such a spread is kept as a trailing parameter.
      val (leading, rest) = params.span(_.isLeft)
      val variadic = rest match
        case R(rest) :: trailing => S(Variadic(rest, trailing.map(_.merge)))
        case _ => N
      ParamList(ParamListFlags.empty, leading.map(_.merge), variadic)(domain.toLoc)
    case _ => ParamList(ParamListFlags.empty, param(FldFlags.empty, domain, domainTerm) :: Nil, N)(domain.toLoc)
  
  /** The parameter lists of a record type field whose type is `tree`, elaborated as `tpe`. A field whose
    * type spells out parameter lists is a method (see TermDefinition). A method cannot be assigned, so
    * a `mutable` field must parenthesize its function type to hold a function value.
    */
  private def recordFieldParamLists(tree: Tree, tpe: Term, mutable: Bool)(using State): Ls[ParamList] =
    if mutable then
      rejectParamLists(tree, "mutable record field")
      Nil
    else signatureParamLists(tree, tpe)
  
  /** Report the parameter lists that the type `tree` of a `kind`, such as a `val` definition or a mutable record
    * field, spells out: values cannot have parameter lists, so their function types must be parenthesized. */
  private def rejectParamLists(tree: Tree, kind: Str): Unit =
    if spelledParamListCount(tree) > 0 then raise(ErrorReport(
      msg"A ${kind} cannot have parameter lists" -> tree.toLoc ::
      msg"A parenthesized function type declares a ${kind} that holds a function." -> N :: Nil))
  
  /** Elaborate the function whose parameter list is `params`. Its body `body` and the result type
    * `declaredResult` that it may declare (see `Term.Lam`) are elaborated in the context of the function,
    * which includes these parameters. */
  private def lambda(params: Tree, declaredResult: Opt[Tree])(body: Ctxl[Term]): Ctxl[Term] =
    ctx.nest(OuterCtx.LambdaOrHandlerBlock).givenIn:
      val (syms, nestCtx) = funParams(params)
      seedRestParameter(syms)
      val result = declaredResult.map(term(_, Tpe)(using nestCtx))
      val bodyTerm = body(using nestCtx)
      if newResolution then result.foreach(checkDeclaredResult(bodyTerm, _))
      withTypeBinders(Term.Lam(syms, bodyTerm)(result))
  
  def funParams(t: Tree): Ctxl[(ParamList, Ctx)] =
    val ps_ctx = params(t, inDataClass = false, inPattern = false, inFunction = true, inConstructor = false)
    def checkFlags(p: Param): Unit =
      if p.flags.isVal || p.flags.mut then
        raise(ErrorReport(msg"Illegal function parameter modifiers: ${
          p.flags.show(false)}" -> p.sym.toLoc :: Nil))
    ps_ctx._1.params.foreach(checkFlags)
    ps_ctx._1.variadic.foreach(_.allParams.foreach(checkFlags))
    ps_ctx
  
  /** An unannotated rest parameter has Array's interface even before any call.
    * Seed bottom elements as an inferred shape, not an annotation: argument
    * tuples must still supply their element shapes and positional information.
    * Call after registering separate signatures so those interfaces remain authoritative.
    */
  private def seedRestParameter(ps: ParamList)(using Ctx): Unit = if newResolution then
    ps.variadic.map(_.param).filter(parameterSignature(_).isEmpty).foreach: p =>
      def builtin(name: Str): Term =
        prelude.getBuiltin(name).get.ref(N)
      val initial = Term.TyApp(builtin("Array"), builtin("Nothing") :: Nil)(N).withLoc(p.toLoc)
      // Builtins ignore local name shadowing, but their interfaces still enter
      // the parameter's lexical scopes. Without these captures a generic Array
      // method mixes inference inside the function with inference outside it.
      seedParameter(p.sym, ctx.scope.captureFromRoot[Term](initial)(Term.Capture(_, _)))
  
  /** Elaborate a subtyping constraint. */
  def constraint(lhs: Tree, op: "<:<" | ">:>", rhs: Tree): Ctxl[SubConstraint] =
    val l = term(lhs, Tpe)
    val r = term(rhs, Tpe)
    val dir = op match
      case "<:<" => SubDir.Sub
      case ">:>" => SubDir.Sup
    SubConstraint(l, r, dir)
  
  /** Elaborate a subtyping constraint that may be malformed. */
  def maybeConstraint(t: Tree): Ctxl[Option[SubConstraint]] =
    t match
    case OpApp(lhs, Ident(op : ("<:<" | ">:>")), rhs :: Nil) =>
      S(constraint(lhs, op, rhs))
    case _ =>
      raise(ErrorReport(msg"Illegal constraint syntax." -> t.toLoc :: Nil))
      N

  /** Elaborate a parameter list of a term or a definition.
   * @param inDataClass Whether the parameter list belongs to a data class.
   * @param inPattern Whether the parameter list belongs to a pattern definition.
   *                  If `inPattern` is `true`, only parameters with `pat` flag
   *                  will be added to the context.
   * @param inFunction Whether the parameter list belongs to a function or lambda,
   *                   whose parameters may be optional or droppable.
   * @param inConstructor Whether the parameter list belongs to a class constructor.
   */
  def params(t: Tree, inDataClass: Bool, inPattern: Bool, inFunction: Bool, inConstructor: Bool): Ctxl[(ParamList, Ctx)] = t match
    case Tup(ps) =>
      // * `acc` accumulates the leading parameters in reverse order, and `variadic` the variadic
      // * parameter together with the trailing parameters following it, also in reverse order.
      def go(ps: Ls[Tree], acc: Ls[Param], variadic: Opt[(Param, Ls[Param])], ctx: Ctx, flags: ParamListFlags,
          order: ParameterOrder): (ParamList, Ctx) =
        ps match
        case Nil =>
          (ParamList(flags, acc.reverse, variadic.map((p, trailing) => Variadic(p, trailing.reverse)))(t.toLoc), ctx)
        case hd :: tl =>
          val isCtxParam = hd.isModified(Ins)
          val inUsing = flags.ctx || isCtxParam
          param(hd, inUsing, inDataClass, inConstructor)(using ctx) match
          case R((p, spd, aliases)) =>
            if isCtxParam && acc.nonEmpty then
              raise(ErrorReport(msg"Keyword `using` must occur before all parameters." -> hd.toLoc :: Nil))
            if p.flags.droppable && !inFunction then
              raise(ErrorReport(msg"Droppable parameters are only supported in function and lambda parameter lists." -> hd.toLoc :: Nil))
            // * The arguments of a call are assigned to the parameters as follows: the required leading
            // * parameters and the trailing parameters (which are all required) take the first and last
            // * arguments, the optional leading parameters take the remaining ones from left to right,
            // * and the variadic parameter takes the rest (see `ParamList` and `Lowering.setupFunctionDef`).
            if p.flags.opt then
              if !inFunction && !inConstructor then
                raise(ErrorReport(msg"Optional parameters are only supported in function, lambda, and constructor parameter lists." -> hd.toLoc :: Nil))
              else if inUsing then
                raise(ErrorReport(msg"Contextual parameters cannot be optional." -> hd.toLoc :: Nil))
              else if spd.isDefined then
                raise(ErrorReport(msg"Variadic parameters cannot be optional." -> hd.toLoc :: Nil))
              else order.checkFixed(true, hd.toLoc)
            else if spd.isEmpty then order.checkFixed(false, hd.toLoc)
            spd.foreach(_ => order.checkVariadic(hd.toLoc))
            val nextOrder = order.next(p.flags.opt, spd.nonEmpty)
            val bindings = (p.sym.name -> p.sym) :: aliases.map(_ -> p.sym)
            val newCtx = if !inPattern || p.flags.pat then ctx ++ bindings else ctx
            val newFlags = flags.copy(ctx = inUsing)
            (spd, variadic) match
            case (S(spd), N) =>
              if spd is SpreadKind.Lazy then
                raise(ErrorReport(msg"Lazy spread parameters not allowed." -> hd.toLoc :: Nil))
              go(tl, acc, S(p -> Nil), newCtx, newFlags, nextOrder)
            case (S(_), S((vp, trailing))) =>
              // * Keep the parameter as a trailing one so that its references remain bound.
              go(tl, acc, S(vp -> (p :: trailing)), newCtx, newFlags, nextOrder)
            case (N, S((vp, trailing))) => go(tl, acc, S(vp -> (p :: trailing)), newCtx, newFlags, nextOrder)
            case (N, N) => go(tl, p :: acc, N, newCtx, newFlags, nextOrder)
          case L(d) => raise(d); go(tl, acc, variadic, ctx, flags, order)
      go(ps, Nil, N, ctx, ParamListFlags.empty, ParameterOrder.empty)
    case _ =>
      raise:
        ErrorReport:
          msg"Expected a parameter list (a tuple of parameters), but found ${t.describe}" -> t.toLoc :: Nil
      (ParamList(ParamListFlags.empty, Nil, N)(t.toLoc), ctx)
  
  // Imported legacy signatures are also consumed by the new resolver. Keep
  // their lexical type captures even though legacy term lookup ignores scopes.
  def ident(id: Ident, interp: Interpretation)(using Ctx): Ctxl[Opt[Term]] =
    ctx.get(id.name, newResolution || interp == Tpe) match
      case candidate @ (S(_: Ctx.WildcardElem) | N) =>
        // An explicit alias keeps its stored lookup name and policy. Only an unbound
        // occurrence chooses its namespaces and considers implicit operator bindings here.
        // Primitive operators are implicit bindings outside the Ctx environments;
        // like explicit bindings, they take precedence over wildcard sources.
        state.builtinOpsMap.get(id.name) match
          case S(bi) => S(Ctx.RefElem(bi)(N).ref(S(id)))
          case N if newResolution =>
            // New resolution looks the name up in the visible wildcard imports, if any, and
            // reports a missing name once its block is resolved, uniformly. A capitalized
            // value, instantiated class, or pattern head, or the root of a chain of selections
            // of one, can also name a member of an implicit namespace (see
            // Interpretation.implicitNamespacing). Types and their paths only consult their wildcard imports.
            val sources = candidate.collect { case wildcard: Ctx.WildcardElem => wildcard.sources }.getOrElse(Nil)
            val lookup = if id.name.isCapitalized && interp.implicitNamespacing then NameLookup.NamespacesThenWildcards
              else NameLookup.Wildcards
            S(Ctx.WildcardElem(id, sources, lookup).ref(S(id)))
          case N => candidate.map(_.ref(S(id)))
      case S(elem) => S(elem.ref(S(id)))
  
  def pattern(t: Tree): Ctxl[Pattern] = pattern(t, N)

  /** The constructor pattern that tests a value against `target`, which refers to a class, an
    * object, a pattern, or a pattern parameter. `arguments` are the patterns written in its
    * parameter list, if any, and `source` is the tree that locates the pattern in diagnostics. */
  private def constructor(target: Term, arguments: Opt[Ls[Pattern]], source: Tree)(using Ctx): Pattern.Constructor =
    // Constructor tests synthesize nominal interfaces with omitted type
    // arguments. Record the lexical scope of their bounds before
    // constructorPattern registers resolution listeners.
    val res = new Pattern.Constructor(withTypeBinders(target), arguments)
    if newResolution then res.withLocOf(source)
    constructorPattern(res)
    res

  private def bareUndefined(tree: Tree): Literal =
    raise(WarningReport(msg"Direct use of 'undefined' is discouraged; use 'unsafe.undefined' for JavaScript interoperation."
      -> tree.toLoc :: Nil))
    UnitLit(false).withLocOf(tree)

  /** Elaborate a pattern in one binding scope. A definition exports its declared
    * extraction parameters. Matches and transformations export every common name.
    */
  private def pattern(t: Tree, extractionBindings: Opt[Map[Str, Param]]): Ctxl[Pattern] =
    import ucs.{Ctor, unapply, error}, ucs.extractors.*, Keyword.{constructor as _, *}, Pattern.*
    // Track source occurrences, since nested alternatives can bind unrelated
    // variables with the same name. Only diagnostics depend on free-name analysis.
    lazy val usedInGuards = mutable.HashSet.empty[Binding]
    def bind(pattern: Pattern, id: Ident): Alias =
      val symbol = extractionBindings.flatMap(_.get(id.name)) match
        case declaration @ S(param) =>
          // Each occurrence has its own flow and retains the assignment
          // rules and diagnostic origin of the declared extraction.
          val site = VarSymbol(param.sym.id, mut = param.sym.mut)
          site.decl = declaration
          site
        case N => VarSymbol(id, mut = true)
      Alias(pattern, id)(symbol)
    /** String range bounds must be single characters. */
    def isInvalidStringBounds(lo: StrLit, hi: StrLit)(using Raise): Bool =
      val ds = collection.mutable.Buffer.empty[(Message, Option[Loc])]
      // A bound is a single character when it is one code point; astral
      // characters (two UTF-16 code units) are accepted.
      def isSingleCharacter(s: Str): Bool =
        s.nonEmpty && s.codePointCount(0, s.length) == 1
      if !isSingleCharacter(lo.value) then
        ds += msg"The lower bound of character ranges must be a single character." -> lo.toLoc
      if !isSingleCharacter(hi.value) then
        ds += msg"The upper bound of character ranges must be a single character." -> hi.toLoc
      if ds.nonEmpty then error(ds.toSeq*)
      ds.nonEmpty
    /** Legacy pattern lookup. We need to perform a very preliminary check to
     *  determine whether this identifier refers to a pattern, a class, an
     *  object, or creates a new binding.
     *
     *  FIXME: This routine is insufficient to look up definitions defined
     *  later in the program. */
    def ident(id: Ident)(using Ctx): Ctxl[Opt[Term]] = scoped("ucs:pattern:resolution"):
      log(dbg"resolve ${id}")
      ctx.get(id.name) match
      case S(elem) =>
        log("has elem!")
        elem.symbol.flatMap:
          case vs: VarSymbol => vs.decl match
            case S(d) if d.isPatternConstructor => S(elem.ref(S(id)))
            case S(_) | N => N
          case sym: Symbol => sym.asCls.orElse(sym.asObj).orElse(sym.asPat) match
            case S(_) => S(elem.ref(S(id)))
            case N => N
      case N =>
        state.builtinOpsMap.get(id.name) match
        case S(bi) => S(bi.ref(id))
        case N => N
    /** Elaborate arrow patterns like `p => t`. Meanwhile, report all invalid
     *  variables we found in `p`. */
    def arrow(lhs: Tree, rhs: Tree): Ctxl[Pattern] =
      // A transform consumes its inner bindings; they are not extraction
      // parameters of the surrounding definition, even if their names coincide.
      val pattern = this.pattern(lhs)
      pattern.variables.report
      // The symbol allocated here will be bound in `split` to the values
      // destructed from the scrutinee.
      val variables = pattern.variables.bindings
      // The `VarSymbol` created here is used as the parameters of the
      // lambda expression generated by extraction (such as `p => t`).
      // To avoid duplicating `t`, we generate a lambda function before the
      // branch starts, which will be called if the `split` succeeds.
      // - `contextEntries` will be added to the context
      // - `correspondence` is mapping from symbols representing variables
      //   in the pattern to symbols for parameters to be used in the `term`.
      val (contextEntries, correspondence) = variables.map:
        case (name, symbol) =>
          // We create a symbol specifically for `Param` for each variable to
          // avoid redundantly redeclaring symbols in `Scope` during code
          // generation, which triggers the assertion in `Scope.addToBindings`.
          val parameterSymbol = VarSymbol(symbol.id, erasedType = N, mut = false)
          // A transform and its inner pattern share a lexical scope. Forward
          // each binding to its lambda parameter once, retaining the activation
          // on the event. Matching another input needs no new subscription.
          if newResolution then symbol.subscribeToShapes(event => parameterSymbol.inferenceHost.publish(event))
          (name -> parameterSymbol, symbol -> parameterSymbol)
      .toList.unzip
      Transform(pattern, correspondence, term(rhs, Trm)(using ctx ++ contextEntries))
    /** Elaborate tuple patterns like `[p1, p2, ...ps, pn]`. */
    def tuple(ts: Ls[Tree], source: Tree): Ctxl[Pattern.Tuple] =
      // We are accumulating two components: the leading patterns, the spread
      // part including the trailing patterns.
      val z = (Ls[Pattern](), N: Opt[(SpreadKind, Pattern, Ls[Pattern])])
      val (leading, spread) = ts.foldLeft(z):
        case (acc @ (_, S(_)), t: Spread) =>
          // Found two `...p`s in the same tuple pattern. Report an error.
          raise(ErrorReport(msg"Multiple spread patterns are not supported." -> t.toLoc :: Nil))
          acc // Do not modify the accumulator and skip this `Spread`.
        case ((leading, N), Spread(ellipsis, S(t))) =>
          // Found `...p`, elaborate `p` and assign it to the spread pattern.
          (leading, S(SpreadKind.fromKw(ellipsis), go(t), Nil))
        case ((leading, N), Spread(ellipsis, N)) =>
          // Found `...` (no following patterns), which means the spread part
          // will not be further matched. Set the spread pattern to `Wildcard`.
          (leading, S(SpreadKind.fromKw(ellipsis), Wildcard(), Nil))
        case ((leading, N), t) =>
          // Found a tuple field while the spread pattern is not set. Add the
          // elaborated pattern to the leading patterns.
          (go(t) :: leading, N)
        case ((leading, S((spreadKind, spread, trailing))), t) =>
          // Found a tuple field while the spread pattern has been set. Add the
          // elaborated pattern to the trailing patterns.
          (leading, S((spreadKind, spread, go(t) :: trailing)))
      // Both accumulators prepend, so each lists its patterns in reverse source order.
      val res = new Tuple(leading.reverse, spread.map: (spreadKind, middle, trailing) =>
        (spreadKind, middle, trailing.reverse)).withLocOf(source)
      if newResolution && !preservesInput(res) then
        val output = rctx.recordTuplePatternOutput(res)
        // A lazy spread needs the runtime constructor's interface as well as its positions.
        // The output slots already supply every operand, so there are no lambda placeholders.
        tupleLiteral(output.term, Trm)(using ctx, UnderCtx.none)
        decideOutput(output, res :: Nil)
      res
    /** Elaborate record patterns like `(a: p1, b: p2, ...pn)`. */
    def record(ps: Ls[Tree]): Ctxl[Pattern.Record] =
      val entries = ps.iterator.map(_.desugared).foldLeft(List[(Ident, Pattern)]()):
        case (acc, InfixApp(id: Ident, Keywrd(Keyword.`:`), p)) => (id, go(p)) :: acc
        case (acc, InfixApp(key: StrLit, Keywrd(Keyword.`:`), p)) =>
          ((Ident(key.value): Ident).withLocOf(key), go(p)) :: acc
        case (acc, Pun(false, p)) => (p, bind(Pattern.Wildcard(), p)) :: acc
        case (acc, t) =>
          raise(ErrorReport(msg"Unexpected record property pattern." -> t.toLoc :: Nil))
          acc
      val res = new Record(entries.reverse)
      // Record patterns implicitly select their input's members. These selections
      // may invoke generic parameterless functions, so record the enclosing type
      // parameters that their inferred type arguments can depend on.
      if newResolution && res.fields.nonEmpty then rctx.recordPatternReads(res, ctx.typeBinders)
      // The heads of the sub-patterns are not resolved here, so each of them may name a pattern
      // definition that returns another value than its input (see `listenPreservation`).
      if newResolution && !preservesInput(res) then
        rctx.recordRecordPatternOutput(res, ctx.typeBinders)
        rctx.recordPatternOutput(res).foreach(decideOutput(_, res :: Nil))
      res
    /** Elaborate a pattern argument. */
    def arg(t: Tree): Ctxl[Pattern \/ Pattern] = t match
      case TypeDef(syntax.Pat, body, N) => L(go(body))
      case _ => R(go(t))
    def go(t: Tree): Ctxl[Pattern] = trace[Pattern](dbg"Elab pattern ${t.showDbg}", r => s"~> ${r.showDbg}"):
      t match
      case prefix: PrefixOpApp => go(prefix.toApp)
      // Annotated patterns like `@compile P`.
      case Tree.Annotated(annotation, target) =>
        go(target).annotate(term(annotation, Trm), t.toLoc)
      // Brackets.
      case Bra(BracketKind.Round | BracketKind.Curly, t) => go(t)
      // Tuple patterns like `[p1, p2, ...ps, pn]`. Their location spans the brackets, which no sub-pattern covers.
      case TyTup(ps) => tuple(ps, t)
      case Tup(ps) => tuple(ps, t)
      case t: syntax.Literal => Literal(t)
      case Keywrd(Keyword.`undefined`) => Literal(bareUndefined(t))
      // Negation patterns: `~p`
      case App(Ident("~"), Tup(p :: Nil)) => Negation(go(p))
      // Negative integer and decimal literals.
      case app @ App(Ident("-"), Tup(IntLit(n) :: Nil)) =>
        Literal(IntLit(-n).withLocOf(app))
      case app @ App(Ident("-"), Tup(DecLit(n) :: Nil)) =>
        Literal(DecLit(-n).withLocOf(app))
      // Union and intersection patterns: `p | q` and `p & q`
      case PrefixApp(Keywrd(Keyword.`|` | Keyword.`&`), rhs) =>
        go(rhs) // unary uses of `|` and `&` are no-ops
      case InfixApp(lhs, Keywrd(op @ (Keyword.`|` | Keyword.`&`)), rhs) =>
        val result = new Composition(op is Keyword.`|`, go(lhs), go(rhs)).withLocOf(t)
        if newResolution && !result.polarity then
          val output = rctx.recordTuplePatternOutput(result)
          tupleLiteral(output.term, Trm)(using ctx, UnderCtx.none)
        result
      // Constructor patterns with pattern arguments and arguments.
      case App(ctor: Ctor, Tup(argTrees)) => // TODO: rm this weird `: Ctor` guard
        // A literal of a fixed-size number type, as in `Int32(42)`, matches the value it denotes.
        machineNumLiteralApp(ctor, argTrees) match
        case S(number) =>
          machineNumLit(number, t.toLoc).fold(Pattern.Wildcard())(Literal(_))
        case N => constructor(term(ctor, Ptrn), S(argTrees.map(go(_))), t)
      // `[p1, p2, ...ps, pn] => term`: All patterns are in the `TyTup`.
      case (lhs: TyTup) `=>` rhs => arrow(lhs, rhs)
      // `pattern => term`: Note that `pattern` is wrapped in a `Tup`.
      case Tup(lhs) `=>` rhs => lhs match
        case p @ Pun(false, _) :: Nil => record(p)
        case p @ InfixApp(_: Ident, Keywrd(Keyword.`:`), _) :: Nil => record(p)
        case lhs :: Nil => arrow(lhs, rhs)
        case _ :: _ | Nil => ??? // TODO: this case reached by, eg, `pattern p = () => Unit`
      case p as q => q match
        // New resolution distinguishes bindings from constructors by capitalization.
        case id: Ident if newResolution =>
          if id.name.isUncapitalized then bind(go(p), id)
          else Chain(go(p), constructor(term(id, Ptrn), N, id))
        // Legacy resolution classifies the name by eager lookup.
        case id: Ident => ident(id) match
          case S(target) if target.symbol.exists(_.isInstanceOf[VarSymbol]) =>
            // If the target is a variable, we should shadow it. This check is
            // probably insufficient as there are more cases.
            bind(go(p), id)
          case S(target) => Chain(go(p), constructor(target, N, id))
          case N => bind(go(p), id) // Fallback to alias.
        // `p as q` where `q` is not an identifier is elaborated into chain.
        case _: Tree => Chain(go(p), go(q))
      case p where t =>
        val q = go(p)
        val guard = term(t, Trm)(using ctx ++ q.variables.bindings)
        q.variables.varMap.foreach: (name, binding) =>
          if guard.freeVars.contains(name) then usedInGuards += binding
        Guarded(q, guard)
      case Under() => Pattern.Wildcard().withLocOf(t)
      // Singleton blocks like `{1}`.
      case Block(p :: Nil) => go(p)
      // Record patterns like `(a: p1, b: p2, ...pn)`.
      case Block(ps) => record(ps)
      // A single pun pattern is a record pattern.
      case p @ Pun(false, _) => record(p :: Nil)
      // A single record field is a record pattern.
      case p @ InfixApp(_, Keywrd(Keyword.`:`), _) => record(p :: Nil)
      // Range patterns. We can also desugar them into disjunctions of all the
      // literals in the range.
      case (lower: StrLit) to (incl, upper: StrLit) =>
        if isInvalidStringBounds(lower, upper) then Pattern.Wildcard()
        else Pattern.Range(lower, upper, incl)
      case (lower: IntLit) to (incl, upper: IntLit) => Pattern.Range(lower, upper, incl)
      case (lower: DecLit) to (incl, upper: DecLit) => Pattern.Range(lower, upper, incl)
      case (lower: syntax.Literal) to (_, upper: syntax.Literal) =>
        raise(ErrorReport(msg"The upper and lower bounds of range patterns should be literals of the same type." -> t.toLoc :: Nil))
        Pattern.Wildcard()
      // String concatenation patterns: `p ~ q`. Currently, not supported by the
      // pattern compilation. We elaborate them to keep the consistency with the
      // pattern translation.
      case OpApp(lhs, Ident("~"), rhs :: Nil) => Pattern.Concatenation(go(lhs), go(rhs))
      // Chain patterns: `p >> q` matches the output of `p` against `q`. As an operator, `>>` binds
      // tighter than `|`, `&` and `as`, so `Step >> Steps | _` chains before it offers the alternative.
      // `p as q` denotes the same chain when `q` is not a variable to bind.
      case OpApp(lhs, Ident(">>"), rhs :: Nil) => Chain(go(lhs), go(rhs))
      // Constructor patterns can be written in the infix form.
      case OpApp(lhs, op, rhss) => constructor(term(op, Ptrn), S(go(lhs) :: rhss.map(go)), t)
      // Constructor patterns without arguments
      case id @ Ident(name) if name.isUncapitalized => bind(Pattern.Wildcard(), id)
      case id: Ident if newResolution => constructor(term(id, Ptrn), N, id)
      case id @ Ident(name) => ident(id) match
        case S(target) => constructor(target, N, id)
        case N =>
          raise:
            ErrorReport(msg"Pattern name not found: ${id.name}." -> id.toLoc :: Nil)
          Pattern.Wildcard()
      case sel: Sel => term(sel, Ptrn) match
        // Virtual-module selections such as `unsafe.undefined` are literal patterns,
        // so negation and narrowing must see the literal rather than a constructor.
        case Term.Lit(lit) => Literal(lit)
        case target => constructor(target, N, sel)
      case _: Tree =>
        raise(ErrorReport(msg"Unrecognized pattern (${t.describe})." -> t.toLoc :: Nil))
        Pattern.Wildcard()
    val result = go(t)
    val variables = result.variables
    def used(binding: Binding): Bool = usedInGuards.contains(binding) || (binding match
      case join: Join => used(join.left) || used(join.right)
      case _: Alias => false)
    def warnIfUnused(binding: Binding): Unit =
      if !used(binding) then
        raise(WarningReport(msg"Unused pattern binding: ${binding.symbol.name}." -> binding.first.toLoc :: Nil))
    extractionBindings.foreach: parameters =>
      variables.varMap.foreach: (name, binding) =>
        if !parameters.contains(name) then warnIfUnused(binding)
    variables.locals.foreach: local =>
      val name = local.binding.symbol.name
      // Another field can supply a same-named extraction. Its symbol is
      // independent of this local and its guards.
      if extractionBindings.exists(_.contains(name)) && !variables.varMap.contains(name) then
        error(msg"Extraction parameter '$name' must be bound in every alternative." -> local.binding.first.id.toLoc,
          msg"The variable is missing from this sub-pattern." -> local.missingFrom.toLoc)
      else warnIfUnused(local.binding)
    result
  
  private def typeParams(t: TyTup): Ls[Param] =
    def mk(id: Ident): Ls[Param] =
      val sym = VarSymbol(id, erasedType = N, mut = false)
      sym.decl = S(TyParam(FldFlags.empty, N, sym)(id.toLoc))
      Param.simple(sym) :: Nil
    t.tys.flatMap:
      case id: Ident => mk(id)
      // * The parameter is still declared, so its uses resolve.
      case Modified(kw @ Keywrd(_: Keyword.RscLike), id: Ident) =>
        raise(Annot.Resource.unsupportedOnTyParam(kw.kw, kw.toLoc))
        mk(id)
      case t =>
        raise(ErrorReport(msg"Unsupported type parameter shape: ${t.describe}" -> t.toLoc :: Nil))
        Nil
  
  def importFrom(sts: Block, exports: Ls[BlockMemberSymbol]): Ctxl[(Blk, Ctx)] = rctx.resolving(raise, tl):
    given UnderCtx = UnderCtx.none
    val (res, newCtx) = block(sts, hasResult = false, resultInterp = Trm)
    // TODO handle name clashes
    if newResolution then rctx.state.workspace.resolvedValues.observeBlock(res, resolver):
      settleUnboundReferences()
      InterfaceExposure(resolver).check(exports, Nil)
    rctx.completeBlock(res)
    (res, newCtx)
  
  def topLevel(sts: Block): Ctxl[(Blk, Ctx)] = rctx.resolving(raise, tl):
    given UnderCtx = UnderCtx.none
    val (res, ctx) = block(sts, hasResult = false, resultInterp = Trm)
    if newResolution then rctx.state.workspace.resolvedValues.observeBlock(res, resolver):
      settleUnboundReferences()
      val exports = res.stats.collect:
        case d: Definition if InterfaceExposure.isPublic(d) => d.bsym
      val values = res.stats.collect:
        case DefineVar(sym: LocalVarSymbol, rhs) => Term.SimpleRef(sym)(N) -> rhs.toLoc
      InterfaceExposure(resolver).check(exports, (res.res -> res.res.toLoc) :: values)
    rctx.completeBlock(res)
    (res, ctx)
  
end Elaborator
