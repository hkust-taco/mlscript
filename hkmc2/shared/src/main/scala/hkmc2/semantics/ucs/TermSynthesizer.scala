package hkmc2
package semantics
package ucs

import hkmc2.utils.*, shorthands.*
import syntax.Tree, Tree.*, Elaborator.{Ctx, State, ctx}
import codegen.ErasedFuncSignature

/** Build matcher terms after resolution. Nominal references carry their known
  * targets; accesses to generated records and pattern protocols use structural
  * lookup. These terms are lowered directly, without another resolution pass. */
trait TermSynthesizer(using State):
  protected final def ref(target: DefinitionSymbol[?]): Term.MemberRef =
    val member = target.bms.getOrElse(lastWords("A generated member reference requires a block member"))
    val ref = new Term.MemberRef(member)(N, FlowSymbol.memSym(member))
    ref.resolvedTargets = target :: Nil
    ref
  
  /** These fields have runtime names but no nominal member declarations.
    * Their receivers are generated records/pattern objects, or strings guarded
    * by prefix matching before their length is read. */
  protected final def sel(p: Term, k: Ident): Term.NewSel =
    val sel = new Term.NewSel(p, k, N)(FlowSymbol.synthSel(k.name))
    sel.hasDynamicTarget = true
    sel
  protected final def sel(p: Term, k: Str): Term.NewSel = sel(p, Ident(k): Ident)
  protected final def sel(p: Term, target: DefinitionSymbol[?]): Term.NewSel =
    val member = target.bms.getOrElse(lastWords("A generated member selection requires a block member"))
    val sel = new Term.NewSel(p, Ident(member.nme), N)(FlowSymbol.synthSel(member.nme))
    sel.resolvedTargets = target :: Nil
    sel.resolvedMembers = member :: Nil
    sel
  /** The selection of the generated method `method` of a pattern definition on `p`, a reference to that
    * pattern. A call of the selection takes the signature that erasure assigned to the method. */
  protected final def sel(p: Term, method: PatternSymbol#Method): Term.NewSel =
    val sel = new Term.NewSel(p, Ident(method.member.nme), N)(FlowSymbol.synthSel(method.member.nme))
    sel.resolvedTargets = method.term :: Nil
    sel.resolvedMembers = method.member :: Nil
    sel
  /** Read a value field of a generated matcher record. Function-to-class
    * conversion needs to distinguish stored functions from methods.
    */
  protected final def entry(record: Term, name: Str): Term.NewSel =
    val id: Ident = Ident(name)
    val selection = new Term.NewSel(record, id, N)(FlowSymbol.synthSel(name))
    selection.resolvedTargets = TermSymbol(syntax.RecordField, N, id, N) :: Nil
    selection

  protected final def int(i: Int) = Term.Lit(IntLit(BigInt(i)))
  protected final def str(s: Str) = Term.Lit(StrLit(s))
  protected final def `null` = Term.Lit(UnitLit(true))
  protected final def fld(t: Term) = Fld(FldFlags.empty, t, N)
  protected final def tup(xs: IterableOnce[Term]): Term.Tup =
    Term.Tup(xs.iterator.map(fld).toList)(DummyTup)
  /** Rebuild a tuple whose component at `spreadIndex` supplies the middle elements.
    * The middle pattern has one input and one output. Only the enclosing tuple
    * construction iterates that output, which may change the length of the tuple.
    */
  protected final def spreadTupleOutput(
      values: Iterator[Term], spreadIndex: Int, kind: syntax.SpreadKind
  ): Term.Tup =
    val fields = values.zipWithIndex.map:
      case (value, index) if index === spreadIndex => Spd(kind, value, false)
      case (value, _) => fld(value)
    Term.Tup(fields.toList)(DummyTup)

  /** Rebuild a record from the outputs of its field patterns. The matcher
    * supplies one value per field in the same order as the names.
    */
  protected final def recordOutput(names: Iterator[Ident], values: Iterator[Term])(using Raise): Term.Rcd =
    val fields = names.zip(values).map((name, value) => RcdField(str(name.name), value)).toList
    softAssert(!names.hasNext && !values.hasNext, "Record field and output counts must agree")
    Term.Rcd(false, fields)
  protected final def tup(xs: Fld*): Term.Tup = Term.Tup(xs.toList)(DummyTup)
  protected final def app(l: Term, r: Term, label: Str): Term.App = app(l, r, FlowSymbol(label))
  protected final def app(l: Term, r: Term, s: FlowSymbol): Term.App =
    Term.App(l, r)(App(Dummy, Dummy), N, s)

  /** Call a generated helper or a primitive whose result needs no JS conversion.
    * Calls inside a user transformation retain their own boundary checks.
    */
  protected final def internalCall(l: Term, r: Term, label: Str): Term =
    internalCall(l, r, FlowSymbol(label))
  protected final def internalCall(l: Term, r: Term, s: FlowSymbol): Term =
    Term.Annotated(Annot.Internal, app(l, r, s))

  /** Test whether a matcher may reuse a result for the same input or keep
    * an unchanged field. Objects must be identical and the signs of zero
    * must agree, since a guard can observe the sign through division.
    */
  protected final def sameMatchValue(left: Term, right: Term)(using Ctx, Config): Term =
    val args = tup(fld(left), fld(right))
    config.target match
      case CompilationTarget.JS(_) =>
        internalCall(sel(ref(ctx.builtins.Object), "is"), args, "same match value")
      // Wasm compares boxed values by reference and i31 integers by value.
      case CompilationTarget.Wasm =>
        app(State.builtinOpsMap("===").safeRef, args, "reference equality")

  protected final def `new`(cls: Term, args: Ls[Term], label: Str): Term.New = 
    Term.New(cls, args, N)(FlowSymbol.neww(), N)
  protected final def rcd(fields: RcdField*): Term.Rcd = Term.Rcd(false, fields.toList)
  
  protected final def splitLet(sym: LocalVarSymbol, term: Term)(inner: Split): Split =
    Split.Let(sym, term, inner)
  
  protected final def param = Param.simple
  protected final def paramList(params: Param*) = PlainParamList(params.toList)(N)

  /** A nullary function that evaluates `body` at most once per match, even
    * when several alternatives or aliases request the same result.
    */
  protected final def delayed(body: Term): Term =
    memoize(thunk(body))

  protected final def memoize(computation: Term): Term =
    internalCall(State.patternHelpers.memoize.safeRef, tup(fld(computation)), "memoize pattern result")

  /** Suspend a computation that needs no cache, such as reading a matched input. */
  protected final def thunk(value: Term): Term = Term.erasedLambda(paramList(), value, N)

  protected final def force(value: Term): Term = internalCall(value, tup(), "delayed pattern result")
    
  private lazy val runtimeRef: Term.SimpleRef = Term.SimpleRef(State.runtimeSymbol)(N)

  /** Make a term that looks like `runtime.MatchSuccess` with its symbol. */
  protected lazy val matchSuccessClass =
    sel(runtimeRef, State.matchSuccessClsSymbol)

  /** Make a pattern that looks like `runtime.MatchSuccess.class`. */
  protected def matchSuccessPattern(parametersOpt: Opt[Ls[LocalVarSymbol]]): FlatPattern.ClassLike =
    val parameters = parametersOpt.map(_.map(_ -> N))
    FlatPattern.ClassLike(matchSuccessClass, State.matchSuccessClsSymbol, parameters, false)(Tree.Dummy)

  /** Make a term that looks like `runtime.MatchFailure` with its symbol. */
  protected lazy val matchFailureClass =
    sel(runtimeRef, State.matchFailureClsSymbol)

  /** Make a pattern that looks like `runtime.MatchFailure.class`. */
  protected def matchFailurePattern(parametersOpt: Opt[Ls[LocalVarSymbol]]): FlatPattern.ClassLike =
    val parameters = parametersOpt.map(_.map(_ -> N))
    FlatPattern.ClassLike(matchFailureClass, State.matchFailureClsSymbol, parameters, false)(Tree.Dummy)

  /** The definition of a method of the class `owner`, for a class that is built along with its methods
    * (see `newSubclass`): `fun name(params) = body`. `signature` is the erased signature of the method,
    * which `Erasure` computes for the methods of the source: the representations of the parameters and of
    * the result of `body`. As in any term that this trait builds, the references of `body` carry their
    * targets and its binders their representations. `loc` locates the definition in diagnostics. */
  protected final def methodDefinition(owner: ClassSymbol, name: Str, params: ParamList, body: Term,
      signature: ErasedFuncSignature, annotations: Ls[Annot], loc: Opt[Loc]): TermDefinition =
    val member = BlockMemberSymbol(name, Nil)
    val symbol = new TermSymbol(syntax.Fun, S(owner), Ident(name), S(signature))
    val definition = TermDefinition(syntax.Fun, member, symbol, params :: Nil, Nil, N, N, S(body),
      TermDefFlags.empty.copy(isMethod = true), Modulefulness.none, annotations, N)(loc, loc, N)
    member.tsym = S(symbol)
    symbol.defn = S(definition)
    member.complete()
    definition

  /** An instance of an anonymous class that extends `parent` with methods, as the source term
    * `new parent { methods }` denotes one. `parent` is a reference to a class whose constructor takes no
    * arguments, with its target. `methods` builds the definitions of the methods from the symbol of the
    * anonymous class, which owns them (see `methodDefinition`). The term defines the class where it is
    * evaluated, so the methods can refer to the bindings in scope there. `loc` locates the term and the
    * class in diagnostics. */
  protected final def newSubclass(parent: Term, methods: ClassSymbol => Ls[TermDefinition], loc: Opt[Loc]): Term.New =
    val symbol = new ClassSymbol(Tree.DummyTypeDef(syntax.Cls), Ident("$anon"))
    val body = ObjBody(Term.Blk(methods(symbol), Term.OmittedResult()))
    // The declaration of the class is the one that the elaborator builds for a written refinement, which
    // lowering reads to define the class and the cloner reads to copy the term (see `Elaborator.mkNew`).
    val extension = new Term.New(parent, Nil, N)(FlowSymbol.neww(), N)
    val definition = ClassDef.Plain(N, syntax.Cls, symbol, BlockMemberSymbol(symbol.nme, Nil), Nil,
      S(extension), body, N, Nil, Nil, N, ctorAnnotations = Nil, selfType = N)(loc, loc, N)
    symbol.defn = S(definition)
    definition.bsym.complete()
    new Term.New(parent, Nil, S(symbol -> body))(FlowSymbol.neww(), N).withLoc(loc)

  /** Make a term that looks like `runtime.Pattern` with its symbol. */
  protected final def patternClass = sel(runtimeRef, State.patternClsSymbol)

  protected lazy val tupleSlice = sel(sel(runtimeRef, State.tupleSymbol), State.tupleSliceSymbol)
  protected lazy val tupleLazySlice = sel(sel(runtimeRef, State.tupleSymbol), State.tupleLazySliceSymbol)
  protected lazy val tupleGet = sel(sel(runtimeRef, State.tupleSymbol), State.tupleGetSymbol)
  protected lazy val stringStartsWith = sel(sel(runtimeRef, State.strSymbol), State.strStartsWithSymbol)
  protected lazy val stringGet = sel(sel(runtimeRef, State.strSymbol), State.strGetSymbol)
  protected lazy val stringTake = sel(sel(runtimeRef, State.strSymbol), State.strTakeSymbol)
  protected lazy val stringLeaveOut = sel(sel(runtimeRef, State.strSymbol), State.strLeaveOutSymbol)
  private lazy val strPatMatchWhole = sel(sel(runtimeRef, State.strPatSymbol), State.strPatMatchWholeSymbol)
  private lazy val strPatParseWhole = sel(sel(runtimeRef, State.strPatSymbol), State.strPatParseWholeSymbol)
  private lazy val strPatParsePrefix = sel(sel(runtimeRef, State.strPatSymbol), State.strPatParsePrefixSymbol)

  /** Run the minimized scanner on a scrutinee guarded by a string test. */
  protected final def matchString(program: ups.StringCompiler.Matcher, input: Term)(using Config): Term =
    config.target match
      case CompilationTarget.JS(_) =>
        app(Term.SimpleRef(BuiltinSymbol.StringPattern(program))(N), tup(fld(input)), "whole string match")
      case CompilationTarget.Wasm =>
        app(strPatMatchWhole, tup(fld(str(program.table)), fld(input)), "whole string match")

  /** Parse a string, returning suspended output and bindings plus the strict
    * remainder for prefix matches. Actions stay ordinary MLscript functions.
    */
  protected final def parseString(compiled: ups.StringCompiler.Compiled, input: Term, loc: Opt[Loc])
      (using Config): Term =
    val program = compiled.parser
    val actions = actionsTuple(compiled.actions, loc)
    config.target match
      case CompilationTarget.JS(_) =>
        // Only the parser reads this array. Transforms receive their
        // arguments, never the array itself, so JS can skip Object.freeze.
        app(Term.SimpleRef(BuiltinSymbol.StringPattern(program))(N), tup(fld(Term.Mut(actions)), fld(input)), "string parse")
      case CompilationTarget.Wasm =>
        val parse = if program.mode == ups.StringCompiler.Mode.Whole then strPatParseWhole else strPatParsePrefix
        app(parse, tup(fld(str(program.table)), fld(actions), fld(input)), "string parse")

  /** Make a term that looks like `runtime.Tuple.get(t, i)`. */
  protected final def callTupleGet(t: Term, i: Int, label: Str): Term =
    callTupleGet(t, i, FlowSymbol(label))

  /** Make a term that looks like `runtime.Tuple.get(t, i)`. */
  protected final def callTupleGet(t: Term, i: Int, s: FlowSymbol): Term =
    internalCall(tupleGet, tup(fld(t), fld(int(i))), s)
  
  /** Pass the middle of a tuple to a spread pattern, dropping `i` leading
    * and `j` trailing elements. A lazy spread snapshots the middle at match time.
    */
  protected final def callTupleSlice(t: Term, kind: syntax.SpreadKind, i: Int, j: Int): Term =
    val slice = if kind.isEager then tupleSlice else tupleLazySlice
    internalCall(slice, tup(fld(t), fld(int(i)), fld(int(j))), "the middle part of the tuple")

  /** Make a term that looks like `runtime.StrOps.startsWith(t, p)`. */
  protected final def callStringStartsWith(t: Term.SimpleRef, p: Term, label: Str) =
    internalCall(stringStartsWith, tup(fld(t), fld(p)), label)

  /** Make a term that looks like `runtime.StrOps.get(t, i)`. */
  protected final def callStringGet(t: Term.SimpleRef, i: Int, label: Str) =
    internalCall(stringGet, tup(fld(t), fld(int(i))), label)

  /** Make a term that looks like `runtime.StrOps.take(t, n)`. */
  protected final def callStringTake(t: Term.SimpleRef, n: Int, label: Str) =
    internalCall(stringTake, tup(fld(t), fld(int(n))), label)
  
  /** Make a term that looks like `runtime.StrOps.leaveOut(t, n)`. */
  protected final def callStringDrop(t: Term.SimpleRef, n: Int, label: Str) =
    internalCall(stringLeaveOut, tup(fld(t), fld(int(n))), label)

  /** Aggregate the transform closures of a compiled string pattern into a
    * tuple for the matching engine. The closures may originate from different
    * source blocks, so the tuple's location must be pinned explicitly:
    * deriving it from the children would mix origins and trip the location
    * distinctness assertion in `AutoLocated`. */
  protected final def actionsTuple(actions: Ls[Term], siteLoc: Opt[Loc]): Term.Tup =
    val tuple = tup(actions)
    siteLoc.orElse(actions.iterator.flatMap(_.toLoc.iterator).nextOption()) match
      case loc @ S(_) => tuple.withLoc(loc)
      case N => tuple // No sub-locations at all: nothing to mix.

  protected final def tempLet(dbgName: Str, term: Term)(inner: TempSymbol => Split): Split =
    val s = TempSymbol(N, initErasedType = N, dbgName)
    Split.Let(s, term, inner(s))

  protected final def plainTest(cond: Term, dbgName: Str = "cond")(inner: => Split): Split =
    val s = TempSymbol(N, initErasedType = S(codegen.ErasedType.Bool), dbgName)
    Split.Let(s, cond, Branch(s.safeRef, inner) ~: Split.End)

  /** Check both bounds after the caller has established that the input is
    * in the range's domain. Fall through on either failed comparison.
    */
  protected final def makeRangeTest(
      input: => Term.SimpleRef, lo: syntax.Literal, hi: syntax.Literal, rightInclusive: Bool, innerSplit: Split
  ): Split =
    val lteq = State.builtinOpsMap("<=")
    val test1 = app(lteq.safeRef, tup(fld(Term.Lit(lo)), fld(input)), "isGreaterThanLower")
    val upperOp = if rightInclusive then lteq else State.builtinOpsMap("<")
    val test2 = app(upperOp.safeRef, tup(fld(input), fld(Term.Lit(hi))), "isLessThanUpper")
    plainTest(test1, "isGreaterThanLower")(plainTest(test2, "isLessThanUpper")(innerSplit))

  /** Make a split that runs `innerSplit` if `input` is in the range from `lo` to `hi`, and falls through
    * otherwise. The caller has established that `input` is in the domain of the range (see `rangeDomain`).
    * A string is in a range of characters if it is a single character between the bounds.
    */
  protected final def makeRangeMembershipTest(
      input: => Term.SimpleRef, lo: syntax.Literal, hi: syntax.Literal, rightInclusive: Bool, innerSplit: Split
  ): Split =
    val bounds = makeRangeTest(input, lo, hi, rightInclusive, innerSplit)
    lo match
      // The relational operators order whole strings, so "ab" lies between "a" and "z".
      case _: Tree.StrLit => tempLet("length", sel(input, "length")): length =>
        Branch(length.safeRef, FlatPattern.Lit(Tree.IntLit(1)), bounds) ~: Split.End
      case _ => bounds

  /** The class of the values that a range with the bound `bound` can contain: `Int`, `Num` or `Str`.
    * The relational operators coerce their operands, so a range tests this class before it compares
    * its input with its bounds. `N` if `bound` is not a literal that a range accepts.
    */
  protected final def rangeDomain(bound: syntax.Literal)(using ctx: Elaborator.Ctx): Opt[ClassSymbol] =
    semantics.Pattern.rangeDomain(bound, ctx.builtins)

  /** Branch on a private compiled matcher result. Failure is false, leaving
    * null available for uncomputed spread slots. Success is the output thunk
    * itself unless the caller also needs bindings. Even null, false and
    * functions are unambiguous outputs since they travel inside the thunk.
    */
  protected final def onMatch(result: LocalVarSymbol, output: LocalVarSymbol, bindings: Opt[LocalVarSymbol],
      success: Split, failure: Split)(using Raise): Split =
    val accepted = app(State.builtinOpsMap("!==").safeRef,
      tup(fld(result.safeRef), fld(Term.Lit(BoolLit(false)))), "matcher succeeded")
    val body = bindings match
      case N => Split.Let(output, result.safeRef, success)
      case S(fields) => Split.Let(output, entry(result.safeRef, "output"),
        Split.Let(fields, entry(result.safeRef, "bindings"), success))
    plainTest(accepted, "matched")(body) ~~: failure

  /** Branch on an eager matcher's private failure marker. Every user value,
    * including false, null and a function, is a valid success.
    */
  protected final def onEagerMatch(result: LocalVarSymbol, success: Split, failure: Split)(using Raise): Split =
    val accepted = app(State.builtinOpsMap("!==").safeRef,
      tup(fld(result.safeRef), fld(State.patternHelpers.noStep.safeRef)), "matcher succeeded")
    plainTest(accepted, "matched")(success) ~~: failure

  protected final def makeMatchSuccess(output: Term) =
    `new`(matchSuccessClass, tup(fld(output), fld(`null`)) :: Nil, "result of `MatchSuccess`")
  
  protected final def makeMatchFailure(errors: Term = Term.Lit(UnitLit(true))) =
    `new`(matchFailureClass, tup(fld(errors)) :: Nil, "result of `MatchFailure`")

  /** Make a `Branch` that calls `Pattern` symbols' `unapply` functions. */
  def makeLocalPatternBranch(
      scrut: => Term.SimpleRef,
      localPatternSymbol: LocalVarSymbol,
      inner: => Split,
  )(fallback: Split): Split =
    val call = internalCall(localPatternSymbol.safeRef, tup(fld(scrut)), s"result of ${localPatternSymbol.nme}")
    tempLet("matchSuccess", call): resultSymbol =>
      Branch(resultSymbol.safeRef, matchSuccessPattern(N), inner) ~: fallback
  
  /** Makes a branch matching `scrut` against a tuple of the size of `subScrutinees`, which it binds to the elements.
    * The tuple pattern is located at `loc`, which is the location of the source pattern it is compiled from, if any.
    */
  protected final def makeTupleBranch(
    scrut: => Term.SimpleRef,
    subScrutinees: Ls[LocalVarSymbol],
    consequent: => Split,
    alternative: Split,
    loc: Opt[Loc],
  ): Split =
    Branch(scrut, FlatPattern.Tuple(subScrutinees.size, false).withLoc(loc),
      subScrutinees.iterator.zipWithIndex.foldRight(consequent):
        case ((arg, index), innerSplit) =>
          val label = s"the $index-th element of the match result"
          Split.Let(arg, callTupleGet(scrut, index, label), innerSplit)
    ) ~: alternative
  
  /** Makes a branch matching `scrut` against a tuple with at least as many elements as `leading` and `trailing`
    * together, which it binds to the leading and trailing elements. `bindMiddle` wraps the split that follows
    * the leading elements in a binding of the elements in between, given the slice that computes them; it can
    * omit that binding when the split never reads it.
    * The tuple pattern is located at `loc`, which is the location of the source pattern it is compiled from, if any.
    */
  protected final def makeTupleBranch(
    scrut: => Term.SimpleRef,
    leading: Ls[LocalVarSymbol],
    kind: syntax.SpreadKind,
    bindMiddle: (=> Term, Split) => Split,
    trailing: Ls[LocalVarSymbol],
    consequent: => Split,
    alternative: Split,
    loc: Opt[Loc],
  ): Split =
    val split0 = trailing.iterator.zipWithIndex.foldRight(consequent):
      case ((arg, index), innerSplit) =>
        val reverseIndex = trailing.size - index
        val label = s"the last $reverseIndex-th element of the tuple"
        Split.Let(arg, callTupleGet(scrut, -reverseIndex, label), innerSplit)
    val split1 = bindMiddle(callTupleSlice(scrut, kind, leading.size, trailing.size), split0)
    val split2 = leading.iterator.zipWithIndex.foldRight(split1):
      case ((arg, index), innerSplit) =>
        val label = s"the first ${index + 1}-th element of the tuple"
        Split.Let(arg, callTupleGet(scrut, index, label), innerSplit)
    Branch(scrut, FlatPattern.Tuple(leading.size + trailing.size, true).withLoc(loc), split2) ~: alternative
