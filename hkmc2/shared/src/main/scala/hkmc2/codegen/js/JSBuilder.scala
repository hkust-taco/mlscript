package hkmc2
package codegen
package js

import hkmc2.utils.*, shorthands.*
import utils.*
import document.*
import document.Document.{braced, bracketed}

import hkmc2.Message.MessageContext
import hkmc2.syntax.{Tree, MutVal, ImmutVal, SpreadKind}
import hkmc2.semantics.*
import Elaborator.{State, Ctx, ExternalModuleImport}
import hkmc2.codegen.Lambda

import Scope.scope
import hkmc2.syntax.Tree.UnitLit
import hkmc2.semantics.Elaborator.ctx
import hkmc2.syntax.Tree.{IntLit, StrLit}
import scala.annotation.tailrec
import scala.collection.mutable.LinkedHashMap


/** Emits JavaScript for one lowered program. */
class JSBuilder(p: Program)(using Config, TL, State, Ctx, Raise):
  import JSBuilder.*
  private given PostCondAnalysis = new PostCondAnalysis
  
  def checkMLsCalls: Bool = false
  def checkSelections: Bool = false
  def freezeDefinitions: Bool = false
  
  val freeze = if !config.noFreeze then "globalThis.Object.freeze" else ""
  lazy val freezeDefns = if freezeDefinitions && !config.noFreeze then "globalThis.Object.freeze" else ""
  /** The objects whose class the program reads, which it can then extend or instantiate. */
  private val objectsWithClassUses = collection.mutable.Set.empty[InnerSymbol]
  private val privateAccessorSymbols = LinkedHashMap.empty[DefinitionSymbol[?], semantics.TempSymbol]
  
  /** Collects string operations in this module and chooses direct JavaScript
    * or a shared, lazily decoded table for each group of call sites.
    */
  private object StringPatterns:
    // The same packed machine can occur after inlining or with different
    // transformation closures. Only its decoded graph belongs to the module.
    private val sites = LinkedHashMap.empty[BuiltinSymbol.StringPattern, Site]
    final class Runner(name: Str) extends TempSymbol(N, initErasedType = N, name)
    private final class Site(val program: ups.StringCompiler.Program):
      val body = StringPatternJS.emit(program)
      var uses = 0
      var runner: Opt[Runner] = N

      // The emitter embeds machine integers and escaped string literals.
      // Evaluate actions and input once, outside its private variable scope.
      def direct(code: Document, actuals: Document)(using Raise, Scope): Document = program match
        case _: ups.StringCompiler.Matcher => doc"((s) => $code)($actuals)"
        case p: ups.StringCompiler.Parser =>
          if p.slots > 0 then doc"((a,s,R,U) => $code)($actuals, $runtimeVar.StrPat, $unitValue)"
          else doc"((a,s,R) => $code)($actuals, $runtimeVar.StrPat)"

      // Pass the mode at each call. The graph alone determines the
      // decoding, even if whole and prefix callers share a program.
      def packed(name: Str, actuals: Document): Document = program match
        case _: ups.StringCompiler.Matcher => doc"$name($actuals)"
        case p: ups.StringCompiler.Parser => doc"$name($actuals,${(p.mode == ups.StringCompiler.Mode.Prefix).toString})"

      def emit(actuals: Document, loc: Opt[Loc])(using Raise, Scope): Document = runner match
        case S(sym) => packed(scope.lookup_!(sym, loc), actuals)
        case N =>
          val source = body.getOrElse(lastWords("Missing packed string runner"))
          direct(braced(Document.text(source)), actuals)

      // Count the wrappers exactly and omit the identical arguments. Use
      // the unindented body as a lower bound so close decisions favor JS.
      def savings(name: Str)(using Raise, Scope): Long =
        val wrapper = direct(doc"{}", Document.empty).mkString().length
        val call = packed(name, Document.empty).mkString().length
        (body.fold(0L)(_.length.toLong) + wrapper - call) * uses

    def record(op: BuiltinSymbol.StringPattern): Unit =
      sites.getOrElseUpdate(op, new Site(op.program)).uses += 1

    def emit(op: BuiltinSymbol.StringPattern, actuals: Document, loc: Opt[Loc])(using Raise, Scope): Document =
      sites(op).emit(actuals, loc)

    def declarations()(using Raise, Scope): Document =
      if sites.isEmpty then return Document.empty
      // The packed formats have different section counts (four for
      // recognition, six for parsing). A table uniquely selects its decoder.
      val groups = LinkedHashMap.empty[Str, Ls[Site]]
      sites.valuesIterator.foreach: call =>
        if config.optimizer.compactStringAutomata || call.body.isEmpty then
          val table = call.program.table
          groups(table) = call :: groups.getOrElse(table, Nil)

      val decls = List.newBuilder[Document]
      groups.iterator.zipWithIndex.foreach:
        case ((table, calls), index) =>
          val field = TempSymbol(N, initErasedType = N, s"strTable$index")
          val runner = new Runner(s"strRun$index")
          // Measure with the names the module would allocate, without
          // reserving names when the direct code wins.
          val trial = scope.nest
          val slot = trial.allocateName(field)
          val name = trial.allocateName(runner)
          val literal = makeStringLiteral(table)
          val engine = doc"$runtimeVar.StrPat"
          val run = calls.head.program match
            case _: ups.StringCompiler.Matcher =>
              doc"(s)=>$engine.matchDecoded($slot??=$engine.decodeMatcher($literal),s)"
            case _: ups.StringCompiler.Parser =>
              doc"(a,s,p)=>$engine.parseDecoded($slot??=$engine.decodeProgram($literal),a,s,p)"
          val decl = doc"let $slot;const $name=$run;"
          // A shared table pays for one declaration regardless of the
          // number of inlined sites or distinct transformation closures.
          if calls.exists(_.body.isEmpty) || calls.iterator.map(_.savings(name)).sum > decl.mkString().length + 1L then
            scope.addToBindings(field, slot, shadow = false)
            scope.addToBindings(runner, name, shadow = false)
            calls.foreach(_.runner = S(runner))
            decls += decl
          else calls.foreach(_.runner = N)
      decls.result().mkDocument(doc" # ")

  private def withModuleDecls(imports: Document)(using Raise, Scope): Document =
    val prelude = withPrivateAccessorDecls(imports)
    val machines = StringPatterns.declarations()
    if machines.isEmpty then prelude else prelude :/: machines

  // TODO use this to avoid parens when we generate recomposed expressions later
  enum Context:
    case TopLevel
    case SelectionPrefix
    case Argument
    case Operand(prec: Int)
  
  def mkErr(errMsg: Message)(using Raise, Scope): Document =
    doc"throw globalThis.Error(${result(Value.Lit(syntax.Tree.StrLit(errMsg.show))(N))})"
  
  def errExpr(errMsg: Message)(using Raise, Scope): Document =
    raise(ErrorReport(errMsg -> N :: Nil,
      source = Diagnostic.Source.Compilation))
    doc"(()=>{${mkErr(errMsg)}})()"
  
  /** Reports `errMsg` at `loc`, returning an expression that throws the error at runtime. */
  def locatedErrExpr(errMsg: Message, loc: Opt[Loc])(using Raise, Scope): Document =
    raise(ErrorReport(errMsg -> loc :: Nil, source = Diagnostic.Source.Compilation))
    doc"(()=>{${mkErr(errMsg)}})()"
  
  def errStmt(errMsg: Message)(using Raise, Scope): Document =
    raise(ErrorReport(errMsg -> N :: Nil,
      source = Diagnostic.Source.Compilation))
    doc" # ${mkErr(errMsg)};"
  
  private def getPrivateAccessorSymbol(ts: DefinitionSymbol[?])(using Raise): semantics.TempSymbol =
    // Accessor symbols are shared only within this emitted module. Allocating a
    // fresh symbol in an importer cannot reach the defining module's accessor.
    softAssert(ts.getState is State, s"Cannot generate a cross-file access to private member '${ts.nme}'")
    privateAccessorSymbols.getOrElseUpdate(ts, semantics.TempSymbol(N, initErasedType = N, s"${ts.nme}$$accessorSymbol"))
  
  /** Private names belong to the containing IR class, shared by its instance and static members.
    * Accesses outside that class's lexical scope need an accessor. */
  private def privateScopeIn(owner: InnerSymbol, inScopeClasses: Set[InnerSymbol]): Opt[Scope] =
    val cls = owner.irClassContainer
    Option.when(inScopeClasses.contains(cls))(cls.privatesScope)
  
  private def selectPrivateField(sym: DefinitionSymbol[?], loc: Opt[Loc])(using Raise, Scope): Opt[Document] =
    val stored = MemberStorage.symbol(sym)
    MemberStorage.privateOwner(stored).map: owner =>
      privateScopeIn(owner, scope.inScopeClasses) match
      case S(privates) => doc".#${privates.allocateOrGetName(stored)}"
      case N => doc"[${scope.lookup_!(getPrivateAccessorSymbol(stored), loc)}]"

  /** Whether a member field is stored in a private JavaScript field of its class and read and written
    * through a generated getter and setter: each public mutable field is, unless its definition is
    * marked `@js.plainField`, which makes it an ordinary property. A field's initializer and its
    * class's accessor declarations both consult this property of the field, so they agree.
    */
  private def hasBackingField(field: TermSymbol): Bool =
    (field.k is MutVal) && field.owner.isDefined && !field.isPrivate && !field.annotations.getOrElse(
      lastWords(s"Missing definition for mutable field '${field.nme}'")).exists(_.isInstanceOf[Annot.PlainField])

  /** The private JavaScript field that stores `field` (see `hasBackingField`), selected from the
    * receiver `owner`. JavaScript resolves private names lexically, so the selection is valid only
    * in code emitted inside the class that declares the field, which is where the field's
    * initializer and accessors are emitted.
    */
  private def backingField(owner: InnerSymbol, field: TermSymbol)(using Raise, Scope): Document =
    val names = privateScopeIn(owner, scope.inScopeClasses).getOrElse:
      lastWords(s"Backing field '${field.nme}' accessed outside its declaring class")
    doc"${result(owner.asThis)}.#${names.allocateOrGetName(field)}"

  private def withPrivateAccessorDecls(doc: Document)(using Raise, Scope): Document =
    val accessors = (
      privateAccessorSymbols.iterator.toList.sortBy(_._1.uid).map: (ts, sym) =>
        val name = scope.allocateOrGetName(sym)
        doc"""const $name = globalThis.Symbol(${makeStringLiteral(ts.nme)});"""
    ).mkDocument(doc" # ")
    if accessors.isEmpty then doc else doc :/: accessors

  private def allocatePrivateAccessorNames()(using Raise, Scope): Unit =
    privateAccessorSymbols.iterator.toList.sortBy(_._1.uid).foreach: (_, sym) =>
      scope.allocateOrGetName(sym)

  // Scan before emission: an earlier class may need an accessor or a reusable constructor
  // because of a reference later in the program.
  locally:
    var inScopeClasses: Set[InnerSymbol] = Set.empty
    def withClass(cls: InnerSymbol)(body: => Unit): Unit =
      val oldClasses = inScopeClasses
      inScopeClasses += cls
      body
      inScopeClasses = oldClasses
    def needsAccessor(sym: DefinitionSymbol[?]): Bool =
      MemberStorage.privateOwner(sym).exists(privateScopeIn(_, inScopeClasses).isEmpty)
    def note(sym: Opt[MemberSymbol]): Unit =
      sym.collect { case member: DefinitionSymbol[?] => MemberStorage.symbol(member) } match
      case S(stored) if needsAccessor(stored) =>
        getPrivateAccessorSymbol(stored)
      case _ =>
    new BlockTraverser:
      applyBlock(p.main)
      override def applyResult(r: Result): Unit =
        r match
          case Call(Value.SimpleRef(op: BuiltinSymbol.StringPattern), _) =>
            StringPatterns.record(op)
          case _ => ()
        super.applyResult(r)
      override def applyPath(p: Path): Unit = p match
        case sel @ Select(qual, _) =>
          p match
            case ObjectClass(obj) => obj.targetSymbol.flatMap(_.asObj).foreach(objectsWithClassUses += _)
            case _ => ()
          applyPath(qual)
          note(sel.symbol)
        case _ => super.applyPath(p)
      override def applyBlock(b: Block): Unit = b match
        case assign @ AssignField(lhs, _, rhs, rest) =>
          applyPath(lhs)
          applyResult(rhs)
          note(assign.symbol)
          applyBlock(rest)
        case _ => super.applyBlock(b)
      override def applyClsLikeDefn(cls: ClsLikeDefn): Unit =
        cls.methodKeys.valuesIterator.foreach(applyPath)
        cls.companion.foreach(_.methodKeys.valuesIterator.foreach(applyPath))
        withClass(cls.isym):
          cls.parentPath.foreach(applyPath)
          applyBlock(cls.preCtor)
          applyBlock(cls.ctor)
          cls.methods.foreach(applyDefn)
          cls.companion.foreach: body =>
            applyBlock(body.ctor)
            body.methods.foreach(applyDefn)
  
  private def modulePrivateExportName(sym: BlockMemberSymbol)(using Raise): Str =
    sym.getState.compilationUnitPrivateName(sym).getOrElse:
      raise:
        InternalError(
          msg"No private export name was allocated for '${sym.nme}'" -> sym.toLoc :: Nil,
          extraInfo = Some(sym),
          source = Diagnostic.Source.Compilation,
        )
      "‹MISSING_PRIVATE_EXPORT_NAME›"
  
  /** Emit a module specifier as a JavaScript string. Compiled files use paths relative to
    * their output directory, while worksheets load absolute paths. */
  private def importLiteral(path: Str, wd: Opt[io.Path]): Str =
    if !path.startsWith("/") then
      // Host specifiers already have their own meaning, including any query or fragment.
      // So, we do not use `encodeFilePath`, here.
      makeStringLiteral(path)
    else
      val file = wd.flatMap(base => io.Path(path).relativeTo(base)) match
        case S(relative) => "./" + relative.toString
        case N => path
      makeStringLiteral(encodeFilePath(file))
  
  private case class Imports(
    bindings: Ls[ImportSpec],
    privates: Ls[BlockMemberSymbol -> Str],
  ):
    def symbols: Ls[ImportSymbol] = bindings.map(_.local) ::: privates.map(_._1)
  end Imports
  
  
  /** Recovers imports that are not necessarily recorded in `p.imports`.
    *
    * Optimization may copy IR from one compilation unit into another. The copied references keep
    * their original symbols, whose elaboration states retain the module provenance that is absent
    * from the receiving program's direct import table. This pass follows that provenance after all
    * such transformations have run and adds the imports needed by the emitted JavaScript.
    */
  private def externalImports: Imports =
    
    // Top-level scoped symbols are defined by this program, even when their states carry module
    // metadata. In particular, its own default export must not be recovered as an import.
    val localSymbols: collection.Set[ScopedSymbol] =
      p.main match
      case Scoped(syms, _) => syms
      case _ => Set.empty
    
    /** UIDs are unique only within one elaboration state. Module provenance must therefore come
      * first whenever symbols from independently elaborated compilation units are ordered. */
    def externalImportSortKey(sym: ImportSymbol, modulePath: Str): (Str, Int, Str) =
      val normalizedPath =
        if modulePath.startsWith("/") then io.Path(modulePath).toString
        else if modulePath.startsWith(".") then io.RelPath(modulePath).toString
        else modulePath // Bare JavaScript module specifiers such as "fs" or "binaryen" are not paths.
      (normalizedPath, sym.uid.asInt, sym.nme)
    
    def orderedExternalImports[S <: ImportSymbol](symbols: collection.Map[S, Str]): Ls[S -> Str] =
      symbols.iterator.toList
        .sortBy:
          case (sym, path) => externalImportSortKey(sym, path)
    
    val bindings = collection.mutable.Map.empty[ImportSymbol, ImportSpec]
    val privateImports = collection.mutable.Map.empty[BlockMemberSymbol, Str]
    
    /** State identity, rather than equal path strings, is the compilation-unit ownership
      * invariant: all symbols belonging to the current artifact were created by this builder's
      * `State`. The symbol's owner encapsulates whether it denotes an imported default, the
      * defining unit's default export, or one of that unit's private exports. */
    def note(sym: ImportSymbol): Unit =
      if !localSymbols(sym) then
        val originState = sym.getState
        originState.externalModuleImport(sym, State) match
        case S(ExternalModuleImport.Public(sym, path, kind)) => bindings(sym) = ImportSpec(sym, path, kind)
        case S(ExternalModuleImport.Private(sym, path)) => privateImports(sym) = path
        case N =>
    
    /** Only value references require JavaScript bindings. In particular, symbols occurring solely
      * in definitions, assignments, or metadata must not become imports. `VarSymbol` and
      * `TempSymbol` references can be transitive default imports left in copied IR, while member
      * references can denote either the default export or a private member of a foreign unit. */
    new BlockTraverser:
      applyBlock(p.main)
      override def applyValue(value: Value): Unit = value match
        case Value.SimpleRef(sym: VarSymbol) => note(sym)
        case Value.MemberRef(sym, _) => note(sym)
        case _ =>
    
    // Maps deduplicate repeated references; sorting makes output deterministic across independently
    // elaborated states, where symbol UIDs alone are not globally unique.
    Imports(
      bindings.valuesIterator.toList.sortBy(imp => externalImportSortKey(imp.local, imp.specifier)),
      orderedExternalImports(privateImports),
    )
  end externalImports
  
  
  private def bindImports()(using Raise, Scope): Imports =
    def bind(imp: ImportSpec): Bool = scope.bindImport(imp.local, imp.specifier, imp.kind)
    val direct = p.imports.filter(bind)
    val external = externalImports
    val recovered = external.bindings.filter(bind)
    val privates = external.privates.filter: (sym, _) =>
      scope.lookup(sym).isEmpty
    privates.foreach: (sym, _) =>
      scope.allocateName(sym)
    Imports(direct ::: recovered, privates)

  private def ownCompilationUnitSymbols: Ls[BlockMemberSymbol] =
    p.main match
    case Scoped(syms, body) =>
      val freeVars = body.freeVars
      syms.iterator.collect:
        case sym: BlockMemberSymbol if freeVars(sym) && (sym.getState is State) =>
          sym
      .toList
      .sortBy(_.uid)
    case _ => Nil
  
  def runtimeVar(using Raise, Scope): Document = scope.lookup_!(State.runtimeSymbol, N)
  private def unitValue(using Raise, Scope): Document = doc"$runtimeVar.Unit"
  
  def argument(a: Arg)(using Raise, Scope): Document =
    val spd = a.spread match
      case S(SpreadKind.Eager) => doc"..."
      case S(SpreadKind.Lazy) => doc"$runtimeVar.Tuple.split, "
      case N => doc""
    doc"${spd}${result(a.value)}"
  
  def operand(a: Arg)(using Raise, Scope): Document =
    if a.spread.nonEmpty then die else subexpression(a.value)
  
  private def curriedFunctionBody(paramLists: Ls[LoweredParamList], body: Block, generator: Bool): Block =
    paramLists match
    case Nil => body
    case params :: Nil =>
      Return(Lambda(params, body)(N, if generator then Annot.Generator()(N) :: Nil else Nil, N))
    case params :: rest =>
      Return(Lambda(params, curriedFunctionBody(rest, body, generator))(S(ErasedType.Function(S(false))), Nil, N))

  /** Looks through the casts that a JS program does not materialize. */
  @tailrec
  private def throughCasts(r: Result): Result = r match
    case Cast(value, _, _) => throughCasts(value)
    case _ => r
  
  def subexpression(r: Result)(using Raise, Scope): Document = throughCasts(r) match
    case _: Lambda => doc"(${result(r)})"
    case _ => result(r)
  
  def fieldSelect(s: Str): Document = escapeField(s, ".")
  def escapeField(s: Str, defaultPrefix: Str): Document =
    if JSBuilder.isValidFieldName(s) then doc"$defaultPrefix$s"
    else MemberKey.index(s) match
      case S(index) => doc"[$index]"
      case N => doc"[${JSBuilder.makeStringLiteral(s)}]"
  
  // For use as the qualifier of a field selection
  def resultQual(r: Result)(using Raise, Scope): Document =
    val res = result(r)
    if throughCasts(r).isInstanceOf[Value.Lit] then doc"(${res})" else res
  
  def resultInst(r: Result)(using Raise, Scope): Document = 
    val res = result(r)
    throughCasts(r) match
    case s: Select if s.sanitize => doc"(${res})"
    case _ => res
  
  /** The JS expression of literal `lit`. */
  private def literal(lit: syntax.Literal): Str = lit match
    case Tree.MachineNumLit(num) => machineNumLiteral(num)
    case _ => lit.idStr
  
  @tailrec
  private def isWasmIntrinsic(path: Path): Bool = path match
    case Select(qual, _) => isWasmIntrinsic(qual)
    case Value.MemberRef(_, Elaborator.ctx.builtins.wasm.module) => true
    case _ => false

  private def wrapCall(call: Call, calls: Document)(using Scope): Document =
    if call.metadata.annotations.exists(_.isInstanceOf[Annot.InternalCall]) then calls
    else if !call.metadata.isMlsFun then doc"$runtimeVar.safeCall($calls)"
    else if checkMLsCalls then doc"$runtimeVar.checkCall($calls)"
    else calls

  def result(r: Result)(using Raise, Scope): Document = r match
    case Value.This(ts: semantics.ModuleOrObjectSymbol) if ts.asMod.isDefined =>
      // * Module self-references use the module name itself instead of `this`
      scope.lookup_!(ts, r.toLoc)
    case Value.This(sym) => scope.findThis_!(sym)
    case Value.Lit(Tree.StrLit(value)) => makeStringLiteral(value)
    case Value.MemberRef(_, Elaborator.ctx.builtins.Unit) => unitValue
    case Value.Lit(lit) => literal(lit)
    case Value.MemberRef(bms, disamb) =>
      if disamb.shouldBeLifted then doc"${scope.lookup_!(bms, bms.toLoc)}.class"
      else scope.lookup_!(bms, r.toLoc)
    case Value.SimpleRef(l: BuiltinSymbol) =>
      errExpr(msg"Illegal reference to builtin symbol '${l.nme}'")
    case Value.SimpleRef(l) => scope.lookupBinding_!(l, r.toLoc) match
      case name: Str => name
      case Scope.DefaultOrNamespace(name) =>
        // Read the export at the use site. A module in a cycle may not have initialized
        // it when its importer starts, and an explicit null or undefined is a valid default.
        doc"""("default" in $name ? $name.default : $name)"""
    case Cast(value, target, check) =>
      val valueDoc = result(value)
      config.target match
        case CompilationTarget.JS(true) =>
          // Escaped source identifiers can contain line breaks and comment terminators. Keep the annotation
          // on one line and inside its comment, without adding expression wrappers that affect JS syntax.
          val name = escapeStringCharacters(target.describe).replace("*/", "* /")
          doc"${valueDoc} /* as${if check then "!" else "!!"} $name */"
        case _ => valueDoc
    case Call(Value.SimpleRef(op: BuiltinSymbol.StringPattern), args :: Nil) =>
      StringPatterns.emit(op, args.map(argument).mkDocument(", "), r.toLoc)
    case Call(Value.SimpleRef(l: BuiltinSymbol), (lhs :: rhs :: Nil) :: Nil) if !l.functionLike =>
      if l.binary then
        val res = doc"${operand(lhs)} ${l.nme} ${operand(rhs)}"
        if needsParens(l.nme) then doc"(${res})" else res
      else errExpr(msg"Cannot call non-binary builtin symbol '${l.nme}'")
    case Call(Value.SimpleRef(l: BuiltinSymbol), (rhs :: Nil) :: Nil) if !l.functionLike =>
      if l.unary then
        val res = doc"${l.nme} ${operand(rhs)}"
        if needsParens(l.nme) then doc"(${res})" else res
      else errExpr(msg"Cannot call non-unary builtin symbol '${l.nme}'")
    case Call(Value.SimpleRef(l: BuiltinSymbol), args :: Nil) =>
      if l.functionLike then
        val argsDoc = args.map(argument).mkDocument(", ")
        doc"${l.nme}(${argsDoc})"
      else errExpr(msg"Illegal arity for builtin symbol '${l.nme}'")
    
    case Call(s @ Select(_, Elaborator.ctx.builtins.BuiltInOpIdent(jsOp)), (lhs :: rhs :: Nil) :: Nil) =>
      val res = doc"${operand(lhs)} ${jsOp} ${operand(rhs)}"
      if needsParens(jsOp) then doc"(${res})" else res
    case c @ Call(fun: SuperSelect, argss) =>
      val first = argss.head.map(argument)
      val base = doc"${result(fun)}.call(${(result(fun.qual) :: first).mkDocument(", ")})"
      val calls = argss.tail.foldLeft(base): (acc, args) =>
        doc"${acc}(${args.map(argument).mkDocument(", ")})"
      wrapCall(c, calls)
    case c @ Call(fun, _) if isWasmIntrinsic(fun) =>
      locatedErrExpr(msg"WebAssembly intrinsics are not available when targeting JavaScript", c.toLoc)
    case c @ Call(fun, argss) =>
      val base = subexpression(fun)
      val calls = argss.foldLeft(base): (acc, args) =>
        val argsDoc = args.map(argument).mkDocument(", ")
        doc"${acc}(${argsDoc})"
      wrapCall(c, calls)
    case lam @ Lambda(ps, bod) => scope.nest givenIn:
      val (params, bodyDoc) = setupFunction(none, ps, bod, FunctionKind.Lambda)
      if lam.annot.exists(_.isInstanceOf[Annot.Generator])
      then
        // JavaScript has no generator arrows, so bind `this` to preserve the
        // lexical-`this` behavior of the Lambda IR.
        doc"(function* ($params) ${ braced(bodyDoc) }).bind(this)"
      else doc"($params) => ${ braced(bodyDoc) }"
    case s @ SuperSelect(qual, base, key) =>
      doc"Reflect.get(${resultQual(base)}.prototype, ${result(key)}, ${result(qual)})"
    // * JS represents the `Int64` values as `BigInt`s, and the values of the other fixed-size number types as numbers.
    case MachineNumValueRead(tpe, qual) => tpe match
      case syntax.MachineNumType.Int64 => doc"globalThis.Number(${result(qual)})"
      // Erasing `.value` can expose a literal as the receiver of another selection.
      // `1.toString()` is invalid JS and `-1.5.toString()` negates the result of the call.
      case _ => resultQual(qual)
    case s @ Select(qual, id) => 
      val checkCurrentSelection = checkSelections && s.sanitize
      val dotClass = s.symbol match
        case S(ds) if ds.shouldBeLifted => doc".class"
        case _ => doc""
      val field = s.symbol.flatMap(selectPrivateField(_, s.toLoc))
      val name = symbolicSuffixBase(id.name).getOrElse(id.name)
      val fieldDoc = field.getOrElse(fieldSelect(name))
      val qualJS = resultQual(qual)
      val sel = doc"${qualJS}${fieldDoc}${dotClass}"
      if checkCurrentSelection then
        // * We are careful to access `x.f` before `x.f$__checkNotMethod` in case `x` is, eg, `undefined` and
        // * the access should throw an error like `TypeError: Cannot read property 'f' of undefined`.
        doc"$runtimeVar.checkSelect($sel, ${makeStringLiteral(id.name)}, $qualJS)"
      else sel
    case DynSelect(qual, fld, kind) => kind match
      case DynSelectKind.ArrayIdx => doc"${resultQual(qual)}.at(${result(fld)})"
      // * `resultQual` parenthesizes a literal receiver, notably a negative number such as `-1`,
      // * which would otherwise bind more loosely than the following bracket.
      case DynSelectKind.Member(_) | DynSelectKind.Unknown => doc"${resultQual(qual)}[${result(fld)}]"
    case Instantiate(mut, cls, argss) =>
      val calls = argss.foldLeft(resultInst(cls)): (acc, args) =>
        doc"${acc}(${args.map(argument).mkDocument(", ")})"
      val inner = doc"new $calls"
      if mut then inner else doc"$freeze(${inner})"
    case Tuple(mut, es) if es.isEmpty => if mut then "[]" else doc"$freeze([])"
    case tuple @ Tuple(mut, es) =>
      val inner =
        if tuple.hasLazySpread
        then doc"$runtimeVar.Tuple.lazyConcat(${es.map(argument).mkDocument(doc", ")})"
        else bracketed("[", "]", insertBreak = true):
          es.map(argument).mkDocument(doc", # ")
      if mut then inner else doc"$freeze(${inner})"
    case Record(mut, Nil) =>
      if mut then "{}" else doc"$freeze({})"
    case Record(mut, flds) =>
      val inner = bracketed(pre = "{", post = "}", insertBreak = true):
        flds.map:
          case RcdArg(S(Value.Lit(IntLit(idx))), v) =>
            doc"${idx.toString}: ${result(v)}"
          case RcdArg(S(Value.Lit(StrLit(idx))), v) =>
            doc"${if isValidIdentifier(idx) then idx else s"\"$idx\""}: ${result(v)}"
          case RcdArg(S(idx), v) =>
            doc"[${result(idx)}]: ${result(v)}"
          case RcdArg(N, v) => doc"...${result(v)}"
        .mkDocument(doc", # ")
      if mut then inner else doc"$freeze(${inner})"
  
  /**
    * Matches the following kind of if statement, where ai are ints:
    * 
    * ```
    * if scrut is a1 do
    *   body1
    *   set scrut = a2
    * if scrut is a2 do
    *   body2
    *   set scrut = a3
    * if scrut is an do
    *   bodyn
    * ```
    * 
    * The intention is that this can be compiled efficiently into a switch statement:
    * 
    * ```js
    * switch (scrut) {
    *   case a1:
    *     body1
    *     scrut = a2;
    *   case a2:
    *     body2
    *     scrut = a3;
    *   ...
    *   case an:
    *     bodyn
    * }
    * ```
    * Note that `scrut` is guaranteed to not change between `set scrut = ai` and `if scrut is ai`,
    * because the JS event loop waits until the entire call stack is cleared before running any other
    * code. Hence, this transformation is safe.
    */
  object IfIntChain:
    @tailrec
    private def lastBlkAssign(b: Block): Opt[Assign] = b match
      case a @ Assign(lhs, rhs, End(_)) => S(a)
      case b: NonBlockTail => lastBlkAssign(b.rest)
      case _: BlockTail => N
    
    @tailrec
    private def unapplyImpl(
      b: Block,
      acc: List[(BigInt, Block)],
      scrut: Opt[Value.SimpleRef],
      curVal: Opt[BigInt]
    ): Opt[(Value.SimpleRef, List[(BigInt, Block)], Block)] =
      val scrutSym = scrut.map(_.sym)
      b match
      case Match(
        scrut_ @ Value.SimpleRef(scrutSym_),                // The scrutinee is a ref.
        (Case.Lit(Tree.IntLit(curVal_)), b) :: Nil,         // There is only one case matching an int literal.
        S(End(_)) | N, rest                                 // Default case exists and does nothing.
      )
        if scrutSym.map(_ === scrutSym_).getOrElse(true)    // The scrutinee is the same as the one before.
        && curVal.map(_ === curVal_).getOrElse(true)        // The matched int literal is one previously set.
        =>
          lastBlkAssign(b) match
          // the one branch ends by assigning `nextInt` to `scrutSym`
          case S(Assign(`scrutSym_`, Value.Lit(Tree.IntLit(nextInt)), _)) =>
            unapplyImpl(rest, (curVal_, b) :: acc, S(scrut_), S(nextInt))
          case _ =>
            S((scrut_, (curVal_, b) :: acc, rest))
      case _ => scrut match
        case Some(value) => S((value, acc, b))
        case None => N
    
    def unapply(b: Block): Opt[(scrut: Value.SimpleRef, cases: List[(BigInt, Block)], rest: Block)] =
      unapplyImpl(b, Nil, N, N) match
        case Some(value) if value._2.length > 1 => S(value)
        case _ => N
  
  def returningTerm(t: Block, endSemi: Bool)(using Raise, Scope): Document =
    def mkSemi = if endSemi then ";" else ""
    t match
    case Assign(NoSymbol, r, rst) =>
      doc" # ${result(r)};${returningTerm(rst, endSemi)}"
    case assign @ Assign(l: (LocalVarSymbol | TermSymbol), r, rst) =>
      doc" # ${
          result(l.asPath.withLoc(N)) // TODO: improve location
        } = ${result(r)};${returningTerm(SpecializedSwitch.followingAssignment(assign), endSemi)}"
    case assign @ AssignField(p, n, r, rst) =>
      val field = assign.symbol match
        case S(member: DefinitionSymbol[?]) => selectPrivateField(member, n.toLoc)
        case _ => N
      val name = symbolicSuffixBase(n.name).getOrElse(n.name)
      doc" # ${result(p)}${field.getOrElse(fieldSelect(name))} = ${result(r)};${returningTerm(rst, endSemi)}"
    case AssignDynField(p, f, _, r, rst) =>
      doc" # ${result(p)}[${result(f)}] = ${result(r)};${returningTerm(rst, endSemi)}"
    case Define(defn, rst) =>
      inline def mkThis(sym: InnerSymbol): Document =
        result(sym.asThis)
      val resJS = defn match
      case ValDefn(tsym, sym, p) =>
        // * Currently we allow `val` outside of object/module scopes,
        // * in which case it has no owner and is just a glorified local variable rather than a field.
        tsym.owner match
        case N =>
          doc"${scope.lookup_!(sym, sym.toLoc)} = ${result(p)};${returningTerm(rst, endSemi)}"
        case S(owner) if hasBackingField(tsym) =>
          // A virtual setter could reach a subclass whose private fields JavaScript installs only after super().
          doc"${backingField(owner, tsym)} = ${result(p)};${returningTerm(rst, endSemi)}"
        case S(owner) =>
          val thisDoc = mkThis(owner)
          val nme = sym.nme
          owner match 
          case mod: ModuleOrObjectSymbol if (mod.tree.k is syntax.Mod) && (nme == "name" || nme == "length") =>
            // * JavaScript class constructors have built-in non-writable `name` and `length` properties.
            // * Use Object.defineProperty to override them in module/class static contexts.
            doc"Object.defineProperty(${thisDoc}, ${nme.escaped}, { configurable: true, enumerable: true, writable: true, value: ${result(p)} });${returningTerm(rst, endSemi)}"
          case _ =>
            val field = selectPrivateField(tsym, tsym.toLoc).getOrElse(fieldSelect(nme))
            doc"${thisDoc}${field} = ${result(p)};${returningTerm(rst, endSemi)}"
      case defn: (FunDefn | ClsLikeDefn) =>
        
        val outerScope = scope
        val (thisProxy, res) = scope.nestRebindThis(
            // * Either this is an InnerSymbol or this is a Fun,
            // * and we need to rebind `this` to None to shadow it.
            defn.defnSym.collectFirst{ case s: InnerSymbol => s }):
          defn match
            
          case FunDefn(params = Nil) =>
            lastWords("cannot generate function with no parameter list")
          case defn @ FunDefn(own, sym, dSym, ps :: pss, bod) =>
            val result = curriedFunctionBody(pss, bod, defn.generator)
            val displayName = if sym.nameIsMeaningful then S(dSym.name) else N
            val functionKeyword = if defn.generator && pss.isEmpty then doc"function*" else doc"function"
            
            // * We may need to set up the function in a nested scope in one case below, so this is marked as lazy.
            lazy val (params, bodyDoc) = setupFunction(displayName, ps, result, FunctionKind.Normal)
            
            val symName = sym.nme
            
            // * If the name is a valid JavaScript identifier, try to use it as the generated inner function name.
            // * This is only a convenience for users, as this name will be printed in logs and stack traces.
            if sym.nameIsMeaningful && isValidIdentifier(symName)
            then
              val varName = scope.lookup_!(sym, dSym.toLoc)
              scope.reverseLookup(sym.nme) match
              // * Maybe the function's internal name was already bound in scope;
              // * in that case, we can't really use it as an inner name, as this would result in unintended capture.
              // A packed call refers to the runner only after JS emission,
              // so its name cannot appear among the IR free variables.
              case S(otherSym: FreeSymbol) if (otherSym isnt sym) &&
                  (bod.freeVars.contains(otherSym) || otherSym.isInstanceOf[StringPatterns.Runner]) =>
                doc"${varName} = $functionKeyword ($params) ${ braced(bodyDoc) };"
              case _ =>
                doc"${varName} = $functionKeyword ${sym.nme}($params) ${ braced(bodyDoc) };"
            else
              // * In JS, `let x = (0, function (args) {...})` makes the function anonymous;
              // * otherwise, using `let x = function (args) {...}` would name the function `x`,
              // * which is not meaningful, here.
              doc"${scope.lookup_!(sym, dSym.toLoc)} = (undefined, $functionKeyword ($params) ${ braced(bodyDoc) });"
            
          case clsDef @ ClsLikeDefn(ownr, isym, sym, ctorSym, kind, paramsOpt, auxParams, par, mtds,
              privFlds, pubFlds, preCtor, ctor, modo, bufferable, termCompanion, clsMethodKeys)
          =>
            // After ClassParamFlattener, all classes have paramsOpt = N and exactly one auxParams entry.
            assert(paramsOpt.isEmpty,
              s"JSBuilder: expected paramsOpt to be None after flattening for class ${sym.nme}")
            assert(auxParams.sizeCompare(1) == 0,
              s"JSBuilder: expected exactly one auxParams entry after flattening for class ${sym.nme}")
            val backendParamList = auxParams.head
            val ctorParams = backendParamList.paramSyms.map(p => scope.allocateName(p))
            val sourceParamsOpt = isym.defn.flatMap(_.paramsOpt)
            
            // Parameterized classes have a generated constructor function; bare classes can
            // instead have an explicit function companion. Both own their `.class` property.
            // Invalid parameterized objects can still reach this point without a constructor.
            softTODO(sourceParamsOpt.isEmpty || isym.shouldBeLifted,
              s"Missing constructor function for parameterized class ${isym.nme}")

            // A private nested class is a field of its enclosing receiver, just like a private val.
            // Its generated constructor and module companion must initialize the same binding.
            def binding(using Scope): Document = ownr match
              case S(owner) => doc"${result(owner.asThis)}${selectPrivateField(isym, isym.toLoc).getOrElse(fieldSelect(sym.nme))}"
              case N => scope.lookup_!(sym, sym.toLoc)
            
            def mkMethodName(td: FunDefn, keys: Map[TermSymbol, Path]): Document =
              if td.dSym.isPrivate
              then doc"#${isym.privatesScope.allocateOrGetName(td.dSym)}"
              else keys.get(td.dSym).fold(doc"${td.sym.nme}")(
                key => outerScope.givenIn { doc"[${result(key)}]" })

            def mkMethods(mtds: Ls[FunDefn], mtdPrefix: Str, keys: Map[TermSymbol, Path])(using Scope): Document =
              mtds.map:
                case td @ FunDefn(params = ps :: pss, body = bod) =>
                  val result = curriedFunctionBody(pss, bod, td.generator)
                  val (params, bodyDoc) = scope.nest.givenIn:
                    // Only the compiler's Callable subclass takes its receiver as an extra
                    // argument. A source method named call has an ordinary signature.
                    val kind = if config.funcToCls && par.exists(_.targetSymbol.contains(State.callableSymbol))
                      then FunctionKind.Converted
                      else FunctionKind.Normal
                    setupFunction(S(td.sym.nme), ps, result, kind)
                  val generatorPrefix = if td.generator && pss.isEmpty then "*" else ""
                  doc" # $mtdPrefix$generatorPrefix${mkMethodName(td, keys)}($params) ${ braced(bodyDoc) }"
                case td @ FunDefn(params = Nil, body = bod) =>
                  doc" # ${mtdPrefix}get ${mkMethodName(td, keys)}() ${ braced(body(bod, endSemi = true)) }"
              .mkDocument(doc"")
            
            def mkPrivs(pubFlds: Ls[BlockMemberSymbol -> TermSymbol], privFlds: Ls[TermSymbol],
                  methods: Ls[FunDefn], ctor: Block,
                  mtdPrefix: Str, owner: InnerSymbol)(using Scope): Document =
              // * Note: the other parts of `pubFlds` are not used because in JS, fields are not declared
              val accessorFields = pubFlds.collect { case (_, sym) if hasBackingField(sym) => sym }
              // Explicit function companions already declare their private method slots.
              // Other nested class bindings need fields declared in this receiver's class.
              val classFields = collection.mutable.ListBuffer.empty[DefinitionSymbol[?]]
              new BlockTraverserShallow:
                applyBlock(ctor)
                override def applyDefn(defn: Defn): Unit = defn match
                  case cls: ClsLikeDefn =>
                    val stored = MemberStorage.symbol(cls.isym)
                    if (stored is cls.isym) && MemberStorage.privateOwner(stored).contains(owner) then
                      // softAssert(!classFields.contains(stored), s"Duplicate private class field '${stored.nme}'")
                      classFields += stored
                  case _ => super.applyDefn(defn)
              val allPrivFlds = privFlds.iterator.++(accessorFields).++(classFields).toArray
              val privDecls = allPrivFlds.iterator.map: fld =>
                doc" # $mtdPrefix#${isym.privatesScope.allocateOrGetName(fld)};"
              def privateOwnerQual(sym: DefinitionSymbol[?]) =
                val owner = MemberStorage.privateOwner(sym).getOrElse(lastWords(s"Expected private member $sym"))
                result(owner.asThis)
              val accessors = accessorFields.iterator.flatMap: field =>
                val name = escapeField(field.name, "")
                val storage = backingField(owner, field)
                doc" # ${mtdPrefix}get $name() { return $storage; }"
                :: doc" # ${mtdPrefix}set $name(value) { $storage = value; }"
                :: Nil
              val privateAccessors = allPrivFlds.iterator.filter(privateAccessorSymbols.contains).flatMap: fld =>
                doc" # ${mtdPrefix}get [${scope.lookup_!(getPrivateAccessorSymbol(fld), fld.toLoc)}]() { return ${
                    privateOwnerQual(fld)
                  }${
                    selectPrivateField(fld, fld.toLoc).get
                  }; }"
                :: doc" # ${mtdPrefix}set [${scope.lookup_!(getPrivateAccessorSymbol(fld), fld.toLoc)}](value) { ${
                    privateOwnerQual(fld)
                  }${
                    selectPrivateField(fld, fld.toLoc).get
                  } = value; }"
                :: Nil
              val privateMethodAccessors = methods.iterator.filter(td =>
                td.dSym.isPrivate && privateAccessorSymbols.contains(td.dSym)
              ).flatMap: td =>
                doc" # ${mtdPrefix}get [${scope.lookup_!(getPrivateAccessorSymbol(td.dSym), td.dSym.toLoc)}]() { return ${
                    privateOwnerQual(td.dSym)
                  }${
                    selectPrivateField(td.dSym, td.dSym.toLoc).get
                  }; }" :: Nil
              (privDecls ++ accessors ++ privateAccessors ++ privateMethodAccessors).mkDocument(doc"")
            
            val modDoc = modo match
              case N => doc""
              case S(mod) =>
                val (thisProxy, res) = outerScope.nestRebindThis(S(mod.isym)):
                  val mtdPrefix = "static "
                  val privs = mkPrivs(mod.publicFields, mod.privateFields, mod.methods, mod.ctor, mtdPrefix, mod.isym)
                  val ctorCode = if mod.ctor.isEmpty then doc"" else doc" # static " :: braced:
                    body(mod.ctor, endSemi = true)
                  privs :: ctorCode :: {
                    mkMethods(mod.methods, mtdPrefix, mod.methodKeys)
                  }
                // * Note that `thisProxy` might be defined at this point,
                // * if the module accesses the self-reference of an outer definition.
                // * But in that case, we'll already be creating a proxy through the `nestRebindThis` call above,
                // * and that proxy will return the same symbol, so we don't need to bind it here.
                res
            
            val mtdPrefix = ""
            
            val privs = mkPrivs(pubFlds, privFlds, mtds, preCtor ~ ctor, mtdPrefix, isym)
            
            val isSingleton = clsDef.isSingleton
            // The constructor of an object runs again for the instances of its subclasses and for those
            // that `new` creates from its class. Checked construction of a sealed object can only
            // come from a local subclass, whose parent reference reads the object's class.
            val reusable = (kind is syntax.Obj) &&
              (objectsWithClassUses.contains(isym) || Inheritance.hasModifier(clsDef.annotations, syntax.Keyword.`open`))
            val className = scope.lookup_!(isym, isym.toLoc)
            val ctorBod = scope.nest.givenIn:
              val preCtorCode = nonNestedScoped(preCtor)(bd => block(bd, true))
              val defaultSuperCall = if par.isDefined && preCtor.isEmpty then doc" # super();" else doc""
              val beforeFields = doc"${normalizeOptionalParams(backendParamList)}$defaultSuperCall$preCtorCode"
              val fields = nonNestedScoped(ctor)(bd => block(bd, endSemi = true))
              val v = result(isym.asThis)
              // The static block freezes the singleton that it creates. The constructor cannot freeze
              // `this`, as it also runs for the instances of subclasses, which then define their own fields.
              val staticInit = braced:
                if isSingleton then doc" # $freeze(new $v)"
                else
                  ownr match
                  case S(owner) =>
                    val target = owner.asThis.sel(isym).withLoc(isym.toLoc)
                    doc" # ${result(target)} = $v"
                  case N =>
                    doc" # ${result(sym.asMemberRef(isym))} = $v"
              // The `class` property follows the binding directly, as the object's fields can already
              // use it: a pattern that names the object tests `instanceof` against that property,
              // and a subclass declared in the object's body extends it.
              val bind =
                (if isSingleton then doc" # $binding = this;" else doc"") ::
                (if kind is syntax.Obj then doc" # ${defineProperty(doc"this", ObjectClass.propertyName, doc"$className")};" else doc"")
              val (flag, ctorCode) =
                if reusable then
                  // The static block makes the first instance, which is the singleton. Later instances and
                  // those of subclasses run the same constructor, which must not bind the name to them.
                  // The constructor reads the flag and clears it for the singleton before `super()`, as the
                  // constructor of a parent can create another instance, and binds the name after `super()`,
                  // which defines `this`.
                  val pending = isym.privatesScope.allocateOrGetName(isym, "pending$")
                  val singleton = scope.allocateName(TempSymbol(N, initErasedType = N, "singleton"))
                  val enter = doc" # const $singleton = $className.#$pending; # if ($singleton) $className.#$pending = false;"
                  (doc" # static #$pending = true;", doc"$enter$beforeFields # if ($singleton) ${braced(bind)}$fields")
                else
                  val check = if (kind is syntax.Obj) && config.sanityChecks.isDefined then
                    // A separately compiled `new!` can call this constructor again. Check at the write,
                    // after any user code in super(), so we cannot overwrite a published singleton.
                    val occupied = ownr match
                      // A public slot can shadow a property on the enclosing receiver's prototype.
                      case S(owner) if MemberStorage.privateOwner(isym).isEmpty =>
                        doc"globalThis.Object.hasOwn(${result(owner.asThis)}, ${sym.nme.escaped})"
                      case _ => doc"$binding !== void 0"
                    doc" # if ($occupied) ${mkErr(msg"Object '${sym.nme}' has already been initialized.")};"
                  else doc""
                  (doc"", doc"$beforeFields$check$bind$fields")
              val constructor =
                if ctorCode.isEmpty then doc""
                else doc" # constructor(${ctorParams.mkDocument(", ")}) " :: braced(ctorCode)
              doc"$flag # static $staticInit$constructor"
            
            val clsJS = doc"class $className${
                par.map(p => doc" extends ${
                  result(p)
                }").getOrElse("")
              } " :: braced:
                
                ctorBod :: modDoc :: privs :: {
                  // * Create "debound method" checkers as accessors
                  if checkSelections
                  then mtds
                    .flatMap:
                      case td @ FunDefn(params = ps :: pss, body = bod) =>
                        softAssert(td.dSym.isPrivate === (td.visibility is Visibility.Private),
                          s"Mismatched visibility for ${td.sym.nme}: ${td.dSym.isPrivate} vs ${td.visibility}")
                        if td.dSym.isPrivate then N else S:
                          doc" # get ${td.sym.nme}$$__checkNotMethod() { ${
                            runtimeVar
                          }.deboundMethod(${makeStringLiteral(td.sym.nme)}, ${
                            makeStringLiteral(sym.nme)
                          }); }"
                      case _ => N
                    .mkDocument(" ")
                  else doc""
                } :: {
                  mkMethods(mtds, mtdPrefix, clsMethodKeys)
                } :: {
                  // * If this class has a `toString` implementation, then delegate
                  // * `prettyPrint` to `toString`.
                  if mtds.exists(td => td.sym.nme == "toString" && !td.dSym.isPrivate) then doc""" # [${
                    scope.lookup_!(State.prettyPrintSymbol, N)
                  }]() { return this.toString(); }"""
                  // * Call the `render` function in the default `toString` method.
                  else doc" # ${mtdPrefix}toString() { return $runtimeVar.render(this); }"
                } :: {
                  doc""" # static [${scope.lookup_!(State.definitionMetadataSymbol, N)}] = [${
                    kind.desc.escaped}, ${sym.nme.escaped}${
                    if (kind is syntax.Cls) && sourceParamsOpt.isDefined then
                      doc", [${sourceParamsOpt.toList.flatMap(_.paramSyms).map { p => p.decl match
                        case S(Param(flags = FldFlags(isVal = true))) => doc"${p.name.escaped}"
                        case S(_) | N => doc"null"
                      }.mkDocument(", ")}]"
                    else doc""
                  }];"""
              }
            
            if isSingleton then
              ownr match
              case S(owner) =>
                doc"$freezeDefns(${clsJS});"
              case N =>
                doc"$freezeDefns(${clsJS});"
            else
              // Source params are used for the wrapper to preserve the curried calling convention.
              // All args are forwarded to the flat `new Class.class(...)` constructor.
              val sourceAuxParams = isym.defn.map(_.auxParams).getOrElse(Nil)
              val allSourceParams =
                sourceParamsOpt.iterator.++(sourceAuxParams).map(LoweredParamList.fixed).toList
              
              val fun = allSourceParams match
                case ps_ :: pss_ if sourceParamsOpt.isDefined => outerScope.nest.givenIn:
                  val (ps, _) = setupFunction(some(sym.nme), ps_, End(), FunctionKind.Normal)
                  val pss = pss_.map(setupFunction(N, _, End(), FunctionKind.Normal)._1)
                  val argsDoc = allSourceParams.iterator.flatMap(_.paramSyms)
                    .map(p => scope.lookup_!(p, p.toLoc)).mkDocument(", ")
                  val inner = doc"new ${sym.nme}.class($argsDoc)"
                  val bod = braced(doc" # return $freeze($inner);")
                  val funBod = pss.foldRight(bod):
                    case (psDoc, doc_) => doc"($psDoc) => $doc_"
                  val funBodRet = if pss.isEmpty then funBod else braced(doc" # return $funBod")
                  val nme = if isValidIdentifier(sym.nme) then sym.nme else ""
                  S(doc"function $nme($ps) ${ funBodRet }")
                case _ => N
              
              fun match
              case S(f) =>
                doc"$binding = ${f}; # $freezeDefns($clsJS);"
              case N =>
                doc"$freezeDefns(${clsJS});"
        
        thisProxy match
          case S(proxy) if !scope.thisProxyDefined =>
            scope.thisProxyDefined = true
            doc"const $proxy = this; # $res${returningTerm(rst, endSemi)}"
          case _ => doc"$res${returningTerm(rst, endSemi)}"
      
      doc" # $resJS"
      
    case Return(Value.Lit(UnitLit(false))) => doc" # return $unitValue$mkSemi"
    case Return(res) => doc" # return ${result(res)}${mkSemi}"
    
    case Match(scrut, Nil, els, rest) =>
      val e = els match
      case S(el) => nonBracedScoped(el)(bod => returningTerm(bod, endSemi = true))
      case N => doc""
      e :: returningTerm(rest, endSemi)
    case Match(scrut, (Case.Lit(lit), End(msg)) :: Nil, S(el), rest) =>
      val sd = result(scrut)
      val e = braced(nonBracedScoped(el)(res => returningTerm(res, endSemi = false)))
      doc" # if ($sd !== ${literal(lit)}) $e" :: returningTerm(rest, endSemi)
    case SpecializedSwitch(scrut, cases, dflt, rest) =>
      val switchBod = cases.foldLeft(doc""): (acc, arm) =>
        val needsBreak = arm.isInstanceOf[SwitchCase.ExplicitBreak]
        acc :: doc" # case ${result(Value.Lit(arm.litValue)(arm.litValue.toLoc))}: #{ ${
          // * Note: we use `block` here so that Scoped nodes will create proper brace sections,
          // * necessary since `case` clauses do not create a new scope,
          // * so something like `switch (x) { case 1: let y = 1; break; case 2: let y = 2 }` is ill-formed!
          block(arm.body, endSemi = true)
        }${if needsBreak then doc" # break;" else ""} #} "
      val bodWithDflt = doc"${switchBod}${dflt match
        case Some(bd) => doc" # default: #{ ${nonBracedScoped(bd)(bd => returningTerm(bd, endSemi = true))} #} "
        case None => doc""
      }"
      doc" # switch (${result(scrut)}) { #{ ${bodWithDflt} #}  # }" :: returningTerm(rest, endSemi)
    case Match(scrut, arms @ hd :: tl, els, rest) =>
      val sd = result(scrut)
      // * Parenthesize the scrutinee for property access when it's a numeric literal, since things like `12.length`
      // * are invalid JS (the `.` is parsed as a decimal point).
      def sdProp = throughCasts(scrut) match
        case Value.Lit(Tree.IntLit(_) | Tree.DecLit(_) | Tree.MachineNumLit(_)) => doc"($sd)"
        case _ => sd
      def cond(cse: Case) = cse match
        case Case.Lit(lit) => doc"$sd === ${literal(lit)}"
        case Case.Cls(cls, pth) => cls match
          // case _: semantics.ModuleSymbol => doc"=== ${result(pth)}"
          // [invariant:0] If the class represented by `cls` does not exist at
          // runtime, then `pth` is a dummy value and should be discarded.
          case Elaborator.ctx.builtins.Str => doc"typeof $sd === 'string'"
          case Elaborator.ctx.builtins.Num => doc"typeof $sd === 'number'"
          case Elaborator.ctx.builtins.Bool => doc"typeof $sd === 'boolean'"
          case Elaborator.ctx.builtins.Int => doc"globalThis.Number.isInteger($sd)"
          case Elaborator.ctx.builtins.BigInt => doc"typeof $sd === 'bigint'"
          case Elaborator.ctx.builtins.Symbol => doc"typeof $sd === 'symbol'"
          case Elaborator.ctx.builtins.TypedArray =>
            doc"globalThis.ArrayBuffer.isView($sd) && !($sd instanceof globalThis.DataView)"
          // * JS represents the values of these types as numbers and `BigInt`s, like those of other types.
          case cls: ClassSymbol if Elaborator.ctx.builtins.machineNumType(cls).isDefined =>
            locatedErrExpr(
              msg"Pattern matching against class '${cls.nme}' is not supported when targeting JavaScript",
              pth.toLoc)
          case modOrObj: ModuleOrObjectSymbol =>
            if modOrObj.tree.k is syntax.Mod then
              // * A module value is the module's singleton binding, so the test is identity rather than `instanceof`
              // * (`M.class` does not exist for modules).
              doc"$sd === ${result(pth)}"
            else
              doc"$sd instanceof ${result(pth)}.class"
          case _ => doc"$sd instanceof ${result(pth)}"
        case Case.Tup(len, inf) => doc"$runtimeVar.Tuple.isArrayLike($sd) && $sdProp.length ${if inf then ">=" else "==="} ${len}"
        case Case.Field(name = n, safe = false) =>
          doc"""typeof $sd === "object" && $sd !== null && "${n.name}" in $sd"""
        case Case.Field(name = n, safe = true) =>
          doc""""${n.name}" in $sd"""
      val h = doc" # if (${ cond(hd._1) }) ${ braced(nonBracedScoped(hd._2)(res => returningTerm(res, endSemi = false))) }"
      val t = tl.foldLeft(h)((acc, arm) =>
        acc :: doc" else if (${ cond(arm._1) }) ${ braced(nonBracedScoped(arm._2)(res => returningTerm(res, endSemi = false))) }")
      val e = els match
        case S(End(_)) => doc""
        case S(el) if arms.forall(_._2.isAbortive) =>
          // * We print the `else` branch outside, after the `if` when all arms are abortive.
          // * This typically results in slightly more concise code.
          // * Not sure it's necessarily a good idea, though. (Does it affect the performance of the generated code?)
          returningTerm(el, endSemi = true)
        case S(el) =>
          doc" else ${ braced(nonBracedScoped(el)(res => returningTerm(res, endSemi = false))) }"
        case N  => doc""
      t :: e :: returningTerm(rest, endSemi)
    
    case Begin(sub, thn) =>
      doc"${returningTerm(sub, endSemi = true)}${returningTerm(thn, endSemi)}"
      
    case End(msg) if config.commentGeneratedCode && msg.nonEmpty =>
      doc" # /* $msg */"
    case End(_) => doc""
    
    case Unreachable(msg) if config.sanityChecks.exists(_.checkUnreachable) =>
      doc" # throw new Error(${makeStringLiteral(s"Reached 'unreachable' code ($msg)")});"
    case Unreachable(msg) if config.commentGeneratedCode =>
      if msg.isEmpty then doc" # /* Unreachable */"
      else doc" # /* Unreachable: $msg */"
    case Unreachable(_) => doc""
    
    case Throw(res, _) =>
      doc" # throw ${result(res)}${mkSemi}"
    
    case Break(lbl) =>
      doc" # break ${scope.lookup_!(lbl, lbl.toLoc)}${mkSemi}"
      
    case Continue(lbl) =>
      doc" # continue ${scope.lookup_!(lbl, lbl.toLoc)}${mkSemi}"
      
    case Label(lbl, loop, bod, rst) =>
      scope.allocateName(lbl)
      
      // [fixme:0] TODO check scope and allocate local variables here (see: https://github.com/hkust-taco/mlscript/pull/293#issuecomment-2792229849)
      
      doc" # ${scope.lookup_!(lbl, lbl.toLoc)}:${if loop then doc" while (true)" else ""} " :: braced {
          nonBracedScoped(bod)(bd => returningTerm(bd, endSemi = true)) :: (if loop && !bod.isAbortive then doc" # break;" else doc"")
      } :: returningTerm(rst, endSemi)
      
    case TryBlock(sub, fin, rst) =>
      doc" # try ${ braced(returningTerm(sub, endSemi = false)) } finally ${
        braced(returningTerm(fin, endSemi = false))
      } # ${
        returningTerm(rst, endSemi).stripBreaks}"

    // Only nested scopes in unusual positions are handled here.
    case Scoped(syms, body) =>
      doc" # " :: braced:
        scope.nest.givenIn:
          blockPreamble(syms.view.filter(body.freeVars)) :: returningTerm(body, endSemi = endSemi)
    
    // case _ => ???
  
  /** We want to first reserve the names of all defined classes, object, and modules,
    * as these will be used as the internal names for these things, which may differ from the external name.
    * For instance, `class Foo() { ... Foo ... }` will essentially translate to
    *     `Foo1 = function Foo() { return new Foo1.class }; Foo1.class = class Foo { ... Foo1 ... }`.
    *   Here, we prefer the `class Foo` part to bear the original `Foo` name (and not, say, `Foo1` or `Foo2`),
    *   as it will be visible at JS runtime.
    *   Also note it is crucial here that the inner reference can access the outer definition `Foo1` and not `Foo`
    *   – Foo refers to the inner class in generated code and not to the parameterized Foo class of the source.
    * For modules, we do turn any `this` reference into a reference to the corresponding generated class,
    * since modules represent static members and since we want them to avoid the problem of JS method debinding.
    *   That means we must generate unique inner names, at least in the case of modules;
    *   for instance, consider that `module M with { val x = 1; module M with { val y = x } }`
    *   should generate something like `M2 = class M { static x = 1; static M1 = class M1 { static y = M.x } }`,
    *   where it is crucial that the inner module's inner name M1 not clash with the outer module's inner name M.
    * We do not reserve the names of functions, as we currently just use the source name as the inner name,
    * since any unintentional capture will have no consequence.
    *   For example, consider that `fun foo() = foo()` may generate something like
    *     `foo = function foo() { return foo(); }`
    *   or, if there was already a `foo` defined in some outer scope,
    *     `foo1 = function foo() { return foo1(); }`
    *   but the result has the same semantics.
    *  */
  private def reserveNames()(using Scope, Raise): Unit =
    def go(blk: Block): Unit = tl.trace(dbg"avoidNames ${blk.showAsPlain.take(100)}..."):
      blk match
      case Define(defn, rest) =>
        defn match
          case d: ClsLikeDefn =>
            val nme = scope.allocateName(d.isym)
            d.companion match
            case N => ()
            case S(comp) =>
              // * This is a bit messy.
              // * If there is a companion module, we need to map its inner symbol to the same name
              // * as the class' inner symbol, since in the end they are consolidated into a single definition.
              scope.addToBindings(comp.isym, nme, shadow = false)
          case _ => //scope.allocateName(defn.sym)
        defn.subBlocks.foreach(go)
        go(rest)
      case _ => blk.subBlocks.foreach(go)
    go(p.main)
  
  // * TODO: make JSBuilder never raise;
  // *    Currently, it may raise if the IR is invalid (symbol not defined).
  // *    Instead, run an IR well-formedness checking pass before the backend codegen.
  def program(exprt: Opt[BlockMemberSymbol], modulePath: io.Path,
      linked: collection.Map[ImportSymbol, Str])(using Raise, Scope): Document =
    // Only a worksheet has a caller to receive the final expression. A module
    // evaluates it for effects, leaving returns inside functions untouched.
    val main = p.main.mapReturn:
      case Return(res) => Assign(NoSymbol, res, End())
    scope.allocateName(State.definitionMetadataSymbol)
    scope.allocateName(State.prettyPrintSymbol)
    doc"""const ${scope.lookup_!(State.definitionMetadataSymbol, N)} = globalThis.Symbol.for("mlscript.definitionMetadata");"""
      :/: doc"""const ${scope.lookup_!(State.prettyPrintSymbol, N)} = globalThis.Symbol.for("mlscript.prettyPrint");"""
      :/: programBodyImpl(main, exprt, modulePath.up, linked, exportPrivates = true)
  
  def programBody(exprt: Opt[BlockMemberSymbol], wd: io.Path)(using Raise, Scope): Document =
    programBodyImpl(p.main, exprt, wd, Map.empty, exportPrivates = false)

  private def programBodyImpl(main: Block, exprt: Opt[BlockMemberSymbol], wd: io.Path,
      linked: collection.Map[ImportSymbol, Str], exportPrivates: Bool)
      (using Raise, Scope): Document =
    allocatePrivateAccessorNames()
    reserveNames()
    val imports = bindImports()
    // Generate import statements.
    val imps = imports.bindings.map: imp =>
      // An inlined body may refer to a dynamic binding from another unit.
      val path = importLiteral(linked.getOrElse(imp.local, imp.specifier), S(wd))
      val name = scope.lookup_!(imp.local, N)
      imp.kind match
      case ImportKind.Default => doc"import $name from $path;"
      case ImportKind.Namespace | ImportKind.DefaultOrNamespace => doc"import * as $name from $path;"
    val privateImps = imports.privates.map: (sym, path) =>
      doc"""import { ${modulePrivateExportName(sym)} as ${scope.lookup_!(sym, N)} } from ${importLiteral(path, S(wd))};"""
    val prelude = withModuleDecls((imps ::: privateImps).mkDocument(doc" # "))
    val bodyDoc = nonNestedScoped(main)(block(_, endSemi = false)).stripBreaks
    val privateExports = (if exportPrivates then ownCompilationUnitSymbols else Nil).map: sym =>
      doc"""export { ${scope.lookup_!(sym, sym.toLoc)} as ${modulePrivateExportName(sym)} };"""
    prelude
    :/: bodyDoc
    :: (if privateExports.isEmpty then doc"" else doc" # " :: privateExports.mkDocument(doc" # "))
    :: locally:
      exprt match
      case S(sym) =>
        doc"\nexport default ${scope.lookup_!(sym, sym.toLoc)};\n"
      case N => doc""
  
  def worksheet()(using Raise, Scope): (Document, Document) =
    allocatePrivateAccessorNames()
    reserveNames()
    val imports = bindImports()
    val importedScopedSymbols: Set[ScopedSymbol] =
      p.imports.iterator.map(_.local).toSet
    val importBindings: Ls[ImportSymbol -> Str] =
      imports.symbols.map(sym => sym -> scope.lookup_!(sym, N))
    val imps =
      imports.bindings.map: imp =>
        val name = scope.lookup_!(imp.local, N)
        val load = doc"await import(${importLiteral(imp.specifier, N)})"
        imp.kind match
        case ImportKind.Default => doc"$name = ($load).default;"
        case ImportKind.Namespace | ImportKind.DefaultOrNamespace => doc"$name = $load;"
      ::: imports.privates.map: (sym, path) =>
        doc"""${scope.lookup_!(sym, N)} = (await import(${importLiteral(path, N)})).${modulePrivateExportName(sym)};"""
    val prelude = withModuleDecls(imps.mkDocument(doc" # "))
    p.main match
    case Scoped(syms, body) =>
      val fvs = body.freeVars
      val localSymbols = syms.view.filter(s => !importedScopedSymbols(s) && (
          !s.isInstanceOf[TempSymbol]
          // ^ VarSymbols and TermSymbols should be kept as their value will be acessed and printed by the worksheet
          || fvs(s)))
      genLetDecls(importBindings.iterator ++ allocateScopedBindings(localSymbols)) ->
        (prelude :/: block(body, endSemi = false).stripBreaks)
    case body =>
      genLetDecls(importBindings.iterator) ->
        (prelude :/: returningTerm(body, endSemi = false).stripBreaks)
  
  def genLetDecls(vars: Iterator[(Symbol, Str)]): Document =
    if vars.isEmpty then doc"" else
      doc" # let " :: vars.map: (_, nme) =>
        nme
      .toList.mkDocument(", ")
      :: doc";"
  
  private def allocateScopedBindings(ss: Iterable[ScopedSymbol])(using Raise, Scope): Iterator[ScopedSymbol -> Str] =
    ss.toArray.sortBy(_.uid).iterator.map: l =>
      whenValidatingIR:
        if scope.lookup(l).isDefined then // * It is invalid to shadow symbols in the IR
          raise:
            WarningReport(msg"var ${l.toString()} in scoped is already allocated" -> N :: Nil)
      l -> scope.allocateName(l)

  def blockPreamble(ss: Iterable[ScopedSymbol])(using Raise, Scope): Document =
    genLetDecls(allocateScopedBindings(ss))

  /** Specially handle top-level Scoped node: output the bindings, but do not add another pair of braces */
  def nonBracedScoped(blk: Block)(k: Scope ?=> Block => Document)(using Raise, Scope): Document = blk match
    case Scoped(syms, body) =>
      scope.nest.givenIn:
        blockPreamble(syms.view.filter(body.freeVars)) :: k(body)
    case _ => k(blk)
  
  /** Like `nonBracedScoped`, but not not create a nested scope – useful in fringe JS scenarios */
  def nonNestedScoped(blk: Block)(k: Block => Document)(using Raise, Scope): Document = blk match
    case Scoped(syms, body) =>
      blockPreamble(syms.view.filter(body.freeVars)) :: k(body)
    case _ => k(blk)
  
  
  def block(t: Block, endSemi: Bool)(using Raise, Scope): Document =
    returningTerm(t, endSemi)
  
  def body(t: Block, endSemi: Bool)(using Raise, Scope): Document =
    nonBracedScoped(t)(bd => block(bd, endSemi))
  
  def defineProperty(target: Document, prop: Str, value: Document, enumerable: Bool = false): Document =
    doc"Object.defineProperty(${target}, ${prop.escaped}, ${
      bracketed("{", "}", insertBreak = true):
        (if enumerable then doc"enumerable: true, # " else doc"") :: doc"value: ${value}"
    })"
  
  private def normalizeOptionalParams(params: LoweredParamList)(using Raise, Scope): Document =
    params.params.filter(_.flags.opt).map: p =>
      val name = scope.lookup_!(p.sym, p.toLoc)
      doc" # $name ??= null;"
    .mkDocument("")
  
  def setupFunction(name: Option[Str], params: LoweredParamList, body: Block, kind: FunctionKind)
      (using Raise, Scope): (Document, Document) =
    val paramsList = params.params.map(p => scope.allocateName(p.sym))
      .++(params.restParam.map(p => "..." + scope.allocateName(p.sym)))
      .mkDocument(", ")
    (paramsList, normalizeOptionalParams(params) :: this.body(body, endSemi = false))



object JSBuilder:
  
  /** The calling convention determines which arguments appear in source arity errors. */
  enum FunctionKind:
    case Normal, Lambda, Converted

  val builtinOpsBase: Ls[Str] = Ls(
    "+", "-", "*", "/", "%",
    "==", "!=", "<", "<=", ">", ">=",
    "===",
    "&&", "||")
  val builtinOpsMap: Map[Str, Str] = (
    builtinOpsBase.iterator.map(op => op -> op).toMap
    + (";" -> ",")
  )
  val needsParens: Set[Str] = Set.single(",")

  def isValidIdentifier(s: Str): Bool = identifierPattern.matches(s) && !keywords.contains(s)
  
  // in this case, a keyword can be used as a field name
  // e.g. `something.class` is valid
  def isValidFieldName(s: Str): Bool = identifierPattern.matches(s)
  
  val keywords: Set[Str] = Set(
    // Module code reserves await even outside async functions.
    "await",
    "break",
    "case",
    "catch",
    "class",
    "const",
    "continue",
    "debugger",
    "default",
    "delete",
    "do",
    "else",
    "enum",
    "export",
    "extends",
    "false",
    "finally",
    "for",
    "function",
    "if",
    "import",
    "in",
    "instanceof",
    "new",
    "null",
    "return",
    "super",
    "switch",
    "this",
    "throw",
    "true",
    "try",
    "typeof",
    "var",
    "void",
    "while",
    "with",
    "yield",
    // Strict mode applies to all ES modules and forbids these binding names.
    "implements",
    "interface",
    "let",
    "package",
    "private",
    "protected",
    "public",
    "static",
    "arguments",
    "eval",
    // Keep escaping words reserved by earlier ECMAScript editions.
    "abstract",
    "boolean",
    "byte",
    "char",
    "double",
    "final",
    "float",
    "goto",
    "int",
    "long",
    "native",
    "short",
    "synchronized",
    "throws",
    "transient",
    "volatile",
  )
  
  /** The JS expression of the fixed-size number `num`: a `BigInt` for an `Int64`, and otherwise a number,
    * which is exact for a `Float32` since every `f32` value is a JS number. */
  def machineNumLiteral(num: syntax.MachineNum): Str = num match
    case syntax.MachineNum.Int31(value) => value.toString
    case syntax.MachineNum.Int32(value) => value.toString
    case syntax.MachineNum.Int64(value) => s"${value}n"
    case syntax.MachineNum.Float32(value) => value.toDouble.toString
    case syntax.MachineNum.Float64(value) => value.toString
  
  /** Encode a filesystem path as a URL path for an ES module import or a loader resource. */
  private[codegen] def encodeFilePath(path: Str): Str =
    // URL escaping is separate from JavaScript string escaping. In particular, # and % in
    // actual filenames must not turn into a fragment or an already-encoded URL component.
    def unreserved(n: Int): Bool =
      n >= 65 && n <= 90 || n >= 97 && n <= 122 || n >= 48 && n <= 57 || "-._~/".contains(n.toChar)
    if path.forall(c => unreserved(c.toInt)) then path
    else path.getBytes("UTF-8").iterator.map: byte =>
      val n = byte & 255
      if unreserved(n) then n.toChar.toString else f"%%$n%02X"
    .mkString

  def makeStringLiteral(s: Str): Str =
    s"\"${escapeStringCharacters(s)}\""
  
  def escapeStringCharacters(s: Str): Str =
    s.map[Str] {
      case '"'  => "\\\""
      case '\\' => "\\\\"
      case '\b' => "\\b"
      case '\f' => "\\f"
      case '\n' => "\\n"
      case '\r' => "\\r"
      case '\t' => "\\t"
      case c =>
        if 0 < c && c <= 255 && !c.isControl
        then c.toString
        else f"\\u${c.toInt}%04X"
    }.mkString
  
  extension (dsym: DefinitionSymbol[?])
    /** In JS, when a class is overloaded with a term (either explicitly, or because it has a primary parameter list),
      * then its class value is stored in a `.class` property of the term.
      * 
      * This helper is used at reference sites (MemberRef, Select) to decide whether to append `.class`
      * when accessing a class value. It returns true only for class/module/object symbols,
      * not for term symbols — so constructor calls like `Foo(args)` which resolve to the term
      * symbol are not affected. Elaboration rejects arbitrary values and parameterless
      * functions as companions: the class property belongs to a compiler-created function,
      * never to an existing value. Foreign declarations use their native binding instead. */
    def shouldBeLifted: Bool =
      dsym.asClsOrMod.exists(_.irTermCompanion.isDefined)
  
end JSBuilder


trait JSBuilderArgNumSanityChecks(using TL, Config, Elaborator.State)
    extends JSBuilder:
  
  import JSBuilder.FunctionKind

  private val doInstrument = config.sanityChecks.isDefined
  private val init = true
  def instrument: Bool =
    require(init, "trait body is not yet initialized")
    doInstrument
  
  override def checkMLsCalls: Bool = instrument
  override def checkSelections: Bool = instrument
  override def freezeDefinitions: Bool = instrument
  
  val functionParamVarargSymbol = semantics.TempSymbol(N, initErasedType = N, "args")
  
  override def setupFunction(name: Option[Str], params: LoweredParamList, body: Block, kind: FunctionKind)(using Raise, Scope): (Document, Document) =
    // * We used to instrument `fun f(x, y) = x + y` into something like
    // * `function f(...args) { runtime.checkArgs("f", 2, true, args.length); let x = args[0]; let y = args[1]; x + y }`
    // * which was very verbose, in addition to possibly making things quite inefficient.
    // * Now, we no longer instrument lambdas (which affects extra parameter lists),
    // * and we instead use the JS builtin `arguments` array to get the number of received arguments, as in
    // * `function f(x, y) { runtime.checkArgs("f", 2, arguments.length); x + y }`
    // * The idea is that later on, we'll add a runtime type sanity check as well anyway,
    // * which will check arguments against the erased parameter type,
    // * including checking they are not `undefined`, which should achieve most of the benefit.
    // * Following JavaScript, extra arguments are ignored, so we only check for missing arguments
    // * (optional parameters are not counted in `paramCountLB`; missing optional arguments become `null`).
    /*
    if instrument then
      val paramsList = params.params.map(p => scope.allocateName(p.sym))
      val paramRest = params.restParam.map(p => scope.allocateName(p.sym))
      val paramsStr = scope.allocateName(functionParamVarargSymbol, shadow = true)
      val functionName = JSBuilder.makeStringLiteral(name.fold("")(n => s"${JSBuilder.escapeStringCharacters(n)}"))
      val checkArgsNum = doc"\n$runtimeVar.checkArgs($functionName, ${params.paramCountLB}, ${params.paramCountUB.toString}, $paramsStr.length);"
      val paramsAssign = paramsList.zipWithIndex.map{(nme, i) =>
        doc"\nlet ${nme} = ${paramsStr}[$i];"}.mkDocument("")
      val restAssign = paramRest match
        case N => doc""
        case S(p) => doc"\nlet $p = $runtimeVar.Tuple.slice($paramsStr, ${params.paramCountLB}, 0);"
      (doc"...$paramsStr", doc"$checkArgsNum$paramsAssign$restAssign${this.body(body, endSemi = false)}")
    */
    val (paramsList, bodyDoc) = super.setupFunction(name, params, body, kind)
    if !instrument then return (paramsList, bodyDoc)
    val (sourceName, expected, actual) = kind match
      case FunctionKind.Lambda => return (paramsList, bodyDoc)
      case FunctionKind.Normal => (name.getOrElse(""), params.paramCountLB, doc"arguments.length")
      case FunctionKind.Converted =>
        assert(params.paramCountLB > 0)
        ("", params.paramCountLB - 1, doc"globalThis.Math.max(0, arguments.length - 1)")
    val functionName = JSBuilder.makeStringLiteral(sourceName)
    val checkArgsNum = doc"\n$runtimeVar.checkArgs($functionName, $expected, $actual);"
    (paramsList, doc"$checkArgsNum$bodyDoc")
