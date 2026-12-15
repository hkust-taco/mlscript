package hkmc2
package utils

import scala.collection.mutable.{Map => MutMap, Set => MutSet}
import sourcecode.{Name, Line, FileName}

import hkmc2.utils.*, shorthands.*
import utils.*

import hkmc2.Message.MessageContext
import Scope.*
import hkmc2.semantics.{ImportKind, InnerSymbol}
import hkmc2.semantics.ThisSymbol
import hkmc2.semantics.Symbol
import hkmc2.semantics.VarSymbol
import hkmc2.semantics.Elaborator
import hkmc2.semantics.TopLevelSymbol
import semantics.Elaborator.State
import hkmc2.codegen.js.JSBuilder


/** When `curThis` is N, it means this scope does not rebind `this`.
  * When `curThis` is Some(None), it means the scope rebinds `this`
  * to something unknown, following JavaScript's inane `this` handling in `function`s.
  * When `curThis` is Some(Some(sym)), it means the scope rebinds `this`
  * to a known receiver (e.g., class, module, or the global object).
  * Note: I made `Scope` a case class just so that it can benefit from `printAsTree`. */
case class Scope
    (val parentOrCfg: Cfg \/ Scope, val curThis: Opt[Opt[ThisSymbol]], private val bindings: MutMap[Symbol, Binding],
      private val importBindings: MutMap[(Str, ImportKind), Str])
    (using State):
  
  lazy val parent: Opt[Scope] = parentOrCfg.toOption
  lazy val cfg: Cfg = parentOrCfg.fold(identity, _.cfg)
  // * Instance and static receivers share the private names of their containing IR class.
  // * Keep that class in lexical scope even when a nested function rebinds `this`.
  lazy val inScopeClasses: Set[InnerSymbol] =
    parent.fold(Set.empty[InnerSymbol])(_.inScopeClasses) ++ curThis.iterator.flatten
      .collect { case sym: InnerSymbol => sym.irClassContainer }
  
  private val existingNames = MutMap.empty[Str, Symbol]
  
  private var thisProxyAccessed = false
  lazy val thisProxy =
    curThis match
    case N | S(N) => die
    case S(S(_: TopLevelSymbol)) => "globalThis"
    case S(S(thisSym: InnerSymbol)) =>
      thisProxyAccessed = true
      given Raise = throw _
      allocateName(thisSym.thisProxy)
  
  /** Whether the code generator has produced a binding for `thisProxy` yet. */
  var thisProxyDefined: Bool = false
  
  private def thisError(thisSym: InnerSymbol)(using Raise): Str =
    raise:
      InternalError(msg"Receiver for '${thisSym.nme}' is not in scope" -> thisSym.toLoc :: Nil,
        extraInfo = Some(this, thisSym),
        source = Diagnostic.Source.Compilation)
    "‹MISSING_THIS›"
  
  def addToBindings(symbol: Symbol, name: String, shadow: Bool)(using Raise, Line, Name, FileName) =
    val fullName =
      if !shadow && lookup(symbol).nonEmpty
      then
        raise:
          InternalError(msg"`${symbol.toString}` is already in scope" -> symbol.toLoc :: Nil, extraInfo = Some(this))
        name + "‹BAD_SHADOW›"
      else name
    bindings += symbol -> fullName
    existingNames += fullName -> symbol
    fullName
  
  def getBindings: Iterator[(Symbol, String)] =
    bindings.iterator.map((sym, binding) => sym -> bindingName(binding))
  
  def findThis_!(thisSym: ThisSymbol)(using Raise): Str =
    // println(s"findThis_! $thisSym")
    // Compilation-unit receivers denote the global object. The scope we reached
    // does not determine the requested receiver: an escaped class receiver must fail.
    thisSym match
    case _: TopLevelSymbol => "globalThis"
    case thisSym: InnerSymbol => curThis match
      case S(S(`thisSym`)) => "this" // no need to qualify `this`
      case S(_) => parent.fold(thisError(thisSym))(_.findThisProxy_!(thisSym))
      case N => parent.fold(thisError(thisSym))(_.findThis_!(thisSym))
  
  def findThisProxy_!(thisSym: InnerSymbol)(using Raise): Str =
    // println(s"findThisProxy_! $thisSym")
    curThis match
      case S(S(`thisSym`)) => thisProxy
      case _ => parent.fold(thisError(thisSym))(_.findThisProxy_!(thisSym))
  
  def nest: Scope = Scope(R(this), N, MutMap.empty, MutMap.empty)
  
  def getThisScope: Opt[Scope] = curThis.fold(parent.flatMap(_.getThisScope))(_ => S(this))
  
  def getOuterThisScope: Opt[Scope] = parent.flatMap(_.getThisScope)
  
  def nestRebindThis[R](thisSym: Opt[InnerSymbol])(k: Scope ?=> R): (Opt[Str], R) =
    val nested = Scope(R(this), S(thisSym), MutMap.empty, MutMap.empty)
    val res = k(using nested)
    // A proxy emitted here captures this scope's JavaScript `this`. Returning a
    // more distant receiver would rebind its proxy to an intervening class or function.
    // Ancestor proxies are emitted when their own receiver context is processed.
    getThisScope match
    case N => (N, res)
    case S(current) =>
      (if current.thisProxyAccessed then S(current.thisProxy) else N, res)
  
  
  def inScope(name: Str): Bool =
    existingNames.contains(name) || parent.exists(_.inScope(name))
  def reverseLookup(name: Str): Opt[Symbol] =
    existingNames.get(name).orElse(parent.flatMap(_.reverseLookup(name)))
  
  private def lookupBinding(l: Symbol): Opt[Binding] =
    // curThis.filter(_ is l).map(_ => thisProxy) orElse
    bindings.get(l).orElse(parent.flatMap(_.lookupBinding(l)))
  
  def lookup(l: Symbol): Opt[Str] =
    lookupBinding(l).map(bindingName)
  
  def lookup_!(l: Symbol, loc: Opt[Loc])(using Raise): Str =
    bindingName(lookupBinding_!(l, loc))
  
  /** Resolve a reference, preserving how to read the allocated JavaScript binding. */
  def lookupBinding_!(l: Symbol, loc: Opt[Loc])(using Raise): Binding =
    lookupBinding(l).getOrElse:
      // * Prevent long-winded error messages which quote the entire definition.
      val extraLoc = l match
        case sym: semantics.BlockMemberSymbol =>
          sym.trees.collectFirst:
            case t: syntax.Tree.TypeDef => t.head.toLoc
          .flatten.orElse(l.toLoc)
        case other => other.toLoc
      raise(ErrorReport(msg"No definition found in scope for member '${l.nme}'" -> loc ::
          (if extraLoc.isEmpty then Nil else msg"which references the symbol introduced here" -> extraLoc :: Nil),
        extraInfo = Some(l -> l.getClass -> this),
        source = Diagnostic.Source.Compilation))
      l.nme

  private def lookupImport(key: (Str, ImportKind)): Opt[Str] =
    importBindings.get(key).orElse(parent.flatMap(_.lookupImport(key)))

  /** Bind the import symbol `l` to the JS name holding the value of kind `kind` of the module at `path`,
    * and return whether the caller must emit the import statement that defines this name.
    * Symbols that denote the same export of the same module share one name, which the first of them defines.
    * This includes the symbols of references inlined from the cached IR of another compilation unit.
    * The default export and the namespace of a module have distinct names. */
  def bindImport(l: Symbol, path: Str, kind: ImportKind)(using Raise): Bool =
    // Both host forms bind the namespace. Each symbol retains its own read rule.
    val key = (path, if kind == ImportKind.DefaultOrNamespace then ImportKind.Namespace else kind)
    lookup(l) match
    case S(name) =>
      if lookupImport(key).isEmpty then importBindings(key) = name
      false
    case N =>
      val previous = lookupImport(key)
      val name = previous match
        case S(name) => addToBindings(l, name, shadow = true)
        case N =>
          val fresh = allocateName(l)
          importBindings(key) = fresh
          fresh
      if kind == ImportKind.DefaultOrNamespace then bindings(l) = DefaultOrNamespace(name)
      previous.isEmpty
  
  // * Note: it is sound for an existing name to have been allocated with a different prefix (which is only cosmetic)
  def allocateOrGetName(l: Symbol, prefix: Str = "")(using Raise): Str =
    lookup(l).getOrElse(allocateName(l, prefix = prefix))
  
  def allocateName(l: Symbol, prefix: Str = "", shadow: Bool = false)(using Raise, Line, Name, FileName): Str =
    
    val c = cfg
    
    // * May be useful later?
    /* 
    val base: Str = l match
      case tmp: semantics.TempSymbol if tmp.nameHints.sizeCompare(1) =/= 0 =>
        prefix + tmp.nameHints.head
      case _ => if l.nme.isEmpty && prefix.isEmpty then "tmp" else prefix + l.nme
    */
    val base = if l.nme.isEmpty && prefix.isEmpty then c.defaultName else prefix + l.nme
    
    val realBase = if cfg.escapeChars
      then Scope.replaceInvalidCharacters(base)
      else base
    
    val name =
      // Try just realBase.
      if !c.includeZero && !inScope(realBase) && !JSBuilder.keywords.contains(realBase) && realBase.nonEmpty
      then realBase
      else
        // Try realBase with an integer.
        ((if c.includeZero then 0 else 1) to Int.MaxValue).iterator
          .map: i =>
            val idx =
              if c.useSuperscripts
              then i.toString.map:
                case '0' => '⁰'
                case '1' => '¹'
                case '2' => '²'
                case '3' => '³'
                case '4' => '⁴'
                case '5' => '⁵'
                case '6' => '⁶'
                case '7' => '⁷'
                case '8' => '⁸'
                case '9' => '⁹'
                case _ => die
              else i.toString
            s"$realBase$idx"
          .filterNot(inScope).next()
    
    val fullName = addToBindings(l, name, shadow = shadow)
    
    fullName


object Scope:
  /** A plain name denotes its value directly. A host import may require selecting
    * the default export from the namespace that the name denotes. */
  type Binding = Str | DefaultOrNamespace
  final case class DefaultOrNamespace(name: Str)
  
  private def bindingName(binding: Binding): Str = binding match
    case name: Str => name
    case DefaultOrNamespace(name) => name
  
  case class Cfg(escapeChars: Bool, useSuperscripts: Bool, includeZero: Bool, defaultName: Str)
  object Cfg:
    val default = Cfg(escapeChars = true, useSuperscripts = false, includeZero = false, defaultName = "tmp")
  end Cfg
  
  def scope(using scp: Scope): Scope = scp
  
  def empty(cfg: Cfg)(using State): Scope =
    Scope(L(cfg), S(S(State.globalThisSymbol)), MutMap.empty, MutMap.empty)
  
  def replaceInvalidCharacters(str: Str): Str =
    val escaped = str.iterator.map:
        case c if c.isLetter || c.isDigit => c
        // case '\'' => "$tick"
        case '$' => "$"
        case '_' => "_"
        case _ => "$_"
      .mkString
    // Quoted source identifiers may start with digits, but generated JS bindings cannot.
    if escaped.headOption.exists(_.isDigit) then "$" + escaped else escaped
  
end Scope
