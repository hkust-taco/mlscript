package hkmc2.codegen

import scala.collection.mutable.{Map => MutMap}

import hkmc2.utils.*, shorthands.*

import hkmc2._
import hkmc2.Message.MessageContext
import hkmc2.document._
import hkmc2.semantics._
import hkmc2.syntax._
import hkmc2.semantics.Elaborator.{Ctx, State}
import hkmc2.utils.Scope
import hkmc2.utils.Scope.scope
import hkmc2.document.Document.{braced, bracedbk}


/** `SymbolPrinter` is used for printing symbols that are not locally bound, so that they are consistent
  * with the debug-printed names shown in other parts of the compiler, such as showAsTreee. */
class Printer(using Config, Ctx, Raise, ShowCfg, State, SymbolPrinter):
  
  val showPurity =
    false
    // true
  
  def print(l: Symbol)(using Scope): Document =
    // * Symbols that are not local symbols in scope should be printed using their dbgName
    // *  – these will appear like `x¹²` and will be globally unique.
    scope.lookup(l) match
      case S(str) => str
      case N => summon[SymbolPrinter].printSymbol(l)
  
  /** A module may share its name with a class or type alias (`asTpe` resolves it last), so qualify it. */
  def printTpe(tpeSym: TypeSymbol)(using Scope): Document =
    if tpeSym.asMod.isDefined then doc"module ${print(tpeSym)}" else print(tpeSym)

  def print(cet: CanonicalErasedValueType)(using Scope): Document = cet match
    case c: ErasedClosureType.CanonicalClosure => doc"(${print(c.signature)})"
    case ErasedType.Unknown => doc"Unknown"
    case ErasedType.Nothing => doc"Nothing"
    case ErasedType.Incompatible(lhs, rhs) => doc"‹incompatible(${print(lhs)}, ${print(rhs)})›"
    case ErasedType.AnyRef(rsc, tpeSym: TypeSymbol) => doc"${rsc.fold("rsc? ")(if _ then "rsc " else "")}${printTpe(tpeSym)}"
    case ErasedType.Primitive(prim) => doc"${prim.toString}"

  def print(et: ErasedValueType)(using Scope): Document = et match
    case cet: CanonicalErasedValueType => print(cet)
    case _ => print(et.canonicalize)

  def print(result: ErasedResult[ErasedValueType])(using Scope): Document =
    val payload = result.bodyType.fold(doc"?")(print)
    result match
      case ErasedResult.Direct(_) => payload
      case ErasedResult.Async(_) => doc"async $payload"
      case ErasedResult.Generator(_) => doc"generator $payload"

  def print(sig: ErasedCallableSignature)(using Scope): Document =
    def slot(tpe: Opt[ErasedValueType]): Document = tpe.fold(doc"?")(print)
    sig.canonicalize match
      // * Curried functions are rendered as `(A) => (B) => R`, one arrow per parameter list.
      case canon: ErasedFuncSignature =>
        canon.paramLists.foldRight(print(canon.result)): (ps, acc) =>
          val params = ps.params.map(slot) ::: ps.rest.map(rest => doc"...${slot(rest)}").toList
          doc"(${params.mkDocument(sep = doc", ")}) => $acc"
      // * A getter takes no parameter list, so it is rendered as a by-name result.
      case canon: ErasedGetterSignature => doc"=> ${print(canon.result)}"
  
  /** Renders the signature of a call, between its callee and its arguments. */
  def callSignatureAnnot(call: Call)(using Scope): Document =
    if !summon[ShowCfg].showCallSignatures then doc""
    else doc"‹${print(call.signature)}›"

  /** Renders the type annotation for a symbol of erased type `tpe`. */
  def erasedTypeAnnot(tpe: Opt[ErasedValueType])(using Scope): Document =
    if !summon[ShowCfg].showErasedTypes then doc""
    else doc": ${tpe.fold(doc"?")(print)}"

  /** Renders a function's return type, as declared by its definition symbol. */
  def returnTypeAnnot(dSym: TermSymbol)(using Scope): Document =
    if !summon[ShowCfg].showErasedTypes || !(dSym.k is syntax.Fun) then doc""
    else doc": ${print(dSym.erasedResult)}"
  
  def print(blk: Block)(using Scope): Document = blk match
    case Match(scrut, arms, dflt, rest) =>
      def case_doc(c: Case) = c match
        case Case.Lit(lit) => doc"${lit.idStr}"
        case Case.Cls(cls, path) => doc"${print(cls)}"
        case Case.Tup(len, inf) => doc"Array($len${if inf then "+" else ""})"
        case Case.Field(name, safe) => doc"${if safe then "" else "Object "}{ ${name.name} }"
      val docCases = arms
        .map{ case (c, b) => doc"${case_doc(c)} => #{  # ${print(b)} #} " }
        .mkDocument(sep = doc" # ")
      val docDefault = dflt.fold(doc"")(e => doc" # else #{  # ${print(e)} #} ")
      doc"match ${print(scrut)} #{  # ${docCases}$docDefault #}  # ${print(rest)}"
    case Return(res) => doc"return ${print(res)}"
    case Throw(exc, annotations) => doc"${printAnnotations(annotations, doc" ")}throw ${print(exc)}"
    case Label(label, loop, body, rest) =>
      val l2 = scope.allocateOrGetName(label)
      // * ^ if we print the same block with a top-level label more than once, using `scope.allocateName` will crash...
      doc"${if loop then "loop" else "block"} $l2: #{  # ${print(body)} #}  # ${print(rest)}"
    case Break(label) =>
      doc"break ${print(label)}"
    case Continue(label) =>
      doc"continue ${print(label)}"
    case Begin(sub, rest) =>
      doc"begin #{  # ${print(sub)}; #}  # ${print(rest)}"
    case TryBlock(sub, finallyDo, rest) =>
      doc"try #{  # ${print(sub)} #}  # finally #{  # ${print(finallyDo)}; #  #} ${print(rest)}"
    case Assign(NoSymbol, rhs, rest) =>
      doc"do ${print(rhs)}; # ${print(rest)}"
    case Assign(lhs: (LocalVarSymbol | TermSymbol), rhs, rest) =>
      doc"set ${print(lhs)} = ${print(rhs)}; # ${print(rest)}"
    case asf @ AssignField(lhs, nme, rhs, rest) =>
      doc"set ${print(lhs)}.${showRefSymbol(nme.name, asf.symbol)} = ${print(rhs)}; # ${print(rest)}"
    case AssignDynField(lhs, fld, kind, rhs, rest) =>
      doc"set ${printDynSelection(lhs, fld, kind)} = ${print(rhs)}; # ${print(rest)}"
    case Define(defn, rest) =>
      doc"${printDefinition(defn)}; # ${print(rest)}"
    case Scoped(syms, body) =>
      scope.nest.givenIn:
        import hkmc2.given_Ordering_Uid // Not sure why needed...
        val names = syms.toList.sortBy(_.uid).map:
          case sym: LocalVarSymbol => doc"${scope.allocateName(sym)}${erasedTypeAnnot(sym.erasedType)}"
          case bms: BlockMemberSymbol => doc"${scope.allocateName(bms)}"
        doc"let ${names.mkDocument(", ")}; # ${print(body)}"
    case End(msg) if msg.nonEmpty && config.commentGeneratedCode => doc"end /* ${msg} */"
    case End(_) => doc"end"
    case Unreachable(msg) => doc"unreachable /* ${msg} */"
  
  def printFlags(defn: Defn)(using Scope): Document =
    // val overrides = defn match
    // case fun: FunDefn =>
    //   fun.configOverride
    // case cls: ClsLikeDefn =>
    //   if cls.isStaged then doc"staged " else doc""
    // case _ => doc""
    // defn.configOverride.map: cfg =>
    //   if cfg.staged then doc"staged " else doc""
    printAnnotations(defn.annotations, doc" # ")

  def printDefinition(defn: Defn)(using Scope): Document =
    doc"${printFlags(defn)}define ${print(defn.sym)} as ${print(defn)}"

  def printAnnotations(annotations: Ls[Annot], trailing: Document)(using Scope): Document =
    if annotations.isEmpty then doc""
    else annotations.map(_.show).mkDocument(doc" ") :: trailing
  
  def print(
      privateFields: Ls[TermSymbol],
      publicFields: Ls[(BlockMemberSymbol, TermSymbol)],
      methods: Ls[FunDefn],
      auxParams: Ls[LoweredParamList],
      preCtor: Opt[Block],
      ctor: Block,
      ctorSym: Opt[TermSymbol],
  )(using Scope): Document =
    val privFields = privateFields.map(x => doc"private val ${print(x)}${erasedTypeAnnot(x.erasedType)};").mkDocument(sep = doc" # ")
    val pubFields = publicFields.map(x => doc"val ${print(x._1)}${erasedTypeAnnot(x._2.erasedType)};").mkDocument(sep = doc" # ")
    val docPrivFlds = if privateFields.isEmpty then doc"" else doc" # ${privFields}"
    val docPubFlds = if publicFields.isEmpty then doc"" else doc" # ${pubFields}"
    val docCtor = ctor match
      case End(_) =>
        ctorSym match
        case S(ctorSym) => doc" # constructor ${print(ctorSym)}"
        case N => doc""
      case _ =>
        // the preCtor's call to `super` refers to the ctor params, so print params first to put them in the local scope
        val docParams = printParamLists(auxParams)
        val docPreCtor = preCtor match
          case Some(End(_)) => doc""
          case Some(value) => print(value) :: doc"; # "
          case None => doc""
        doc" # constructor${ctorSym.fold(doc"")(doc" " :: print(_))}${docParams} ${
          bracedbk(docPreCtor :: print(ctor))}"
    val mtds = methods.map(m => doc"method ${print(m.sym)} = " :: print(m)).mkDocument(sep = doc" # ")
    val docMethods = if methods.isEmpty then doc"" else doc" # ${mtds}"
    if publicFields.isEmpty
    && privateFields.isEmpty
    && methods.isEmpty
    && preCtor.forall(_.isEmpty)
    && ctor.isEmpty
    && ctorSym.isEmpty
    then doc""
    else doc" " :: braced(doc"${docPrivFlds}${docPubFlds}${docCtor}${docMethods}")
  
  def printParamLists(paramss: Ls[LoweredParamList])(using Scope): Document =
    paramss
      .map: pl =>
        val allParams =
          pl.params.map(x => doc"${scope.allocateName(x.sym)}${if x.flags.opt then "?" else ""}${erasedTypeAnnot(x.sym.erasedType)}") ++
          pl.restParam.map(x => doc"...${scope.allocateName(x.sym)}${erasedTypeAnnot(x.sym.erasedType)}")
        allParams.mkDocument("(", ", ", ")")
      .mkDocument("")
  
  def print(defn: Defn)(using Scope): Document = defn match
    case fun @ FunDefn(own, sym, dSym, paramss, body) =>
      scope.nest.givenIn:
        val docParams = printParamLists(paramss)
        val docBody = print(body)
        val docStaged = if fun.isStaged then doc"staged " else doc""
        doc"${docStaged}fun ${print(dSym)}${docParams}${returnTypeAnnot(dSym)} ${bracedbk(docBody)}"
    case ValDefn(tsym, sym, rhs) =>
      doc"val ${print(tsym)}${erasedTypeAnnot(tsym.erasedType)} = ${print(rhs)}"
    case cls @ ClsLikeDefn(own, isym, sym, ctorSym, k, paramsOpt, auxParams, parentSym, methods,
        privateFields, publicFields, preCtor, ctor, mod, bufferable, termCompanion, _)
    => scope.nest.givenIn:
      val ctorParams = printParamLists(paramsOpt.toList)
      val docStaged = if cls.isStaged then doc"staged " else doc""
      val docBody = print(privateFields, publicFields, methods, auxParams, S(preCtor), ctor, ctorSym)
      val clsType = k.str
      val docCls = doc"${docStaged}${clsType} ${print(isym)}${parentSym.fold(doc"")(doc" extends " :: print(_))}${ctorParams}${docBody}"
      val docModule = mod match
        case Some(mod) =>
          val docStaged = if mod.isStaged then doc"staged " else doc""
          val docBody = print(mod.privateFields, mod.publicFields, mod.methods, Nil, N, mod.ctor, N)
          doc" # ${docStaged}module ${print(mod.isym)}${docBody}"
        case None => doc""
      doc"${docCls}${docModule}"
  
  private def showRefSymbol(name: Str, sym: Opt[Symbol]): Document =
    sym.fold(doc"${name}﹖")(sym =>
      if summon[ShowCfg].debug then doc"‹${sym.toString}›" else summon[SymbolPrinter].printSymbol(sym))
  
  def print(arg: Arg)(using Scope): Document =
    val doc = print(arg.value)
    if arg.spread.nonEmpty
      then doc"...${doc}"
      else doc
  
  def print(value: Value)(using Scope): Document = value match
    case Value.SimpleRef(l) => print(l)
    case Value.MemberRef(bms, disamb) => showRefSymbol(bms.nme, S(disamb))
    case Value.This(sym: TopLevelSymbol) => showRefSymbol(sym.nme, S(sym))
    case Value.This(sym) => doc"${print(sym)}.this"
    case Value.Lit(lit) => doc"${lit.idStr}"
  
  /** Prints `q.i` for an array index, `q.[k]` for a key resolved to a member, and `q!k` otherwise. */
  private def printDynSelection(qual: Path, fld: Path, kind: DynSelectKind)(using Scope): Document = kind match
    case DynSelectKind.ArrayIdx => doc"${print(qual)}.${print(fld)}"
    case DynSelectKind.Member(_) => doc"${print(qual)}.[${print(fld)}]"
    case DynSelectKind.Unknown => doc"${print(qual)}!${print(fld)}"
  
  def print(path: Path)(using Scope): Document = path match
    case sel @ SuperSelect(qual, base, key) =>
      doc"super[${print(base)}](${print(qual)}).[${print(key)}]"
    case FunctionObjectEntry(receiver) =>
      doc"${print(receiver)}.${FunctionObjectEntry.methodName}"
    case sel @ Select(qual, name) =>
      val docQual = print(qual)
      doc"${docQual}.${showRefSymbol(name.name, sel.symbol)}"
    case DynSelect(qual, fld, kind) => printDynSelection(qual, fld, kind)
    case x: Value => print(x)
    case cast: CastPath => printCast(cast)
    // case _ => TODO(path)
  
  // * `as!` and `as!!` mark a cast asserted with and without a runtime check respectively.
  private def printCast(cast: Cast)(using Scope): Document =
    doc"(${print(cast.value)} as${if cast.check then "!" else "!!"} ${print(cast.target)})"
  
  def print(result: Result)(using Scope): Document =
    (if !showPurity || result.isPure then "" else "!") ::
    result.match
    case call @ Call(fun, argss) =>
      val chainedArgs = argss.map(args => doc"(${args.map(print).mkDocument(", ")})").mkDocument("")
      doc"${printAnnotations(call.metadata.annotations, doc" ")}${print(fun)}${callSignatureAnnot(call)}${chainedArgs}"
    case inst @ Instantiate(mut, cls, argss) =>
      val chainedArgs = argss.map(args => doc"(${args.map(print).mkDocument(", ")})").mkDocument("")
      doc"${printAnnotations(inst.metadata.annotations, doc" ")}new ${if mut then "mut " else ""}${print(cls)}${chainedArgs}"
    case Lambda(params, body) =>
      scope.nest.givenIn:
        val docParams = printParamLists(params :: Nil)
        doc"$docParams => ${bracedbk(print(body))}"
    case Tuple(mut, elems) =>
      val docElems = elems.map(x => print(x)).mkDocument(", ")
      doc"${if mut then "mut " else ""}[${docElems}]"
    case cast: CastResult => printCast(cast)
    case Record(mut, args) =>
      doc"${if mut then "mut " else ""}{ ${
        args.map(x => x.idx.fold(doc"...")(p => print(p) :: ": ") :: print(x.value)).mkDocument(", ")
      } }"
    case x: Path => print(x)
  
  def print(imports: Ls[ImportSymbol -> Str])(using Scope): Document =
    imports.map: (local, path) =>
        // Source imports retain their definition's identity, including aliases and repeated worksheet imports,
        // so `scope.allocateName` could crash, here.
        val docLocal = scope.allocateOrGetName(local)
        doc"""import "..." as ${docLocal}; # """
      .mkDocument()
  
  def print(prog: Program)(using Scope): Document =
    doc"${print(prog.imports)}${print(prog.main)}"
  
  def worksheet(prog: Program)(using Scope): Document =
    print(prog)
  
