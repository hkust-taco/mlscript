package hkmc2
package semantics
package ucs

import hkmc2.utils.*, shorthands.*
import syntax.{Literal, Tree, Keyword}, utils.*
import Message.MessageContext
import Elaborator.{Ctx, State, ctx}
import codegen.{Lowering, Erasure}


class Normalization(lowering: Lowering)(using tl: TL)(using Raise, Ctx, State, Config, Erasure) extends TermSynthesizer:

  import Normalization.*, Mode.*
  import tl.*

  def reportUnreachableCase[T <: Located](unreachable: Located, subsumedBy: T, when: Bool = true): T =
    if when then warn(
      msg"this case is unreachable" -> unreachable.toLoc,
      msg"because it is subsumed by the branch" -> subsumedBy.toLoc)
    subsumedBy

  extension (these: Split)
    def ++(those: => Split): Split =
      if these.isFull then
        log("tail is discarded")
        these
      else (these match
        case Split.Cons(head, tail) => Split.Cons(head, tail ++ those)
        case Split.Let(name, term, tail) => Split.Let(name, term, tail ++ those)
        case Split.Else(_) => softAssert(false); those
        case Split.End => those
        case Split.LetSplit(sym, tail) => Split.LetSplit(sym, tail ++ those)
        case Split.UseSplit(sym) =>
          // We always append a default else branch to splits, and normalization
          // propagates that default into inner splits, so every LetSplit body
          // ends up full. The dropped `those` here would have been dropped anyway.
          softAssert(sym.body.isFull, "UseSplit body should be full")
          these)
  
  extension (lhs: FlatPattern)
    /** Whether a successful test of `lhs` supplies the test and all field bindings required by `rhs`. */
    def canReuseFor(rhs: FlatPattern): Bool = (lhs, rhs) match
      case (lhs: FlatPattern.ClassLike, rhs: FlatPattern.ClassLike) =>
        // Constructor terms may carry the same preliminary overload-set symbol
        // while resolution selected different class-like definitions.
        // Merging also reuses positional field reads. A bare constructor test
        // has no bindings for a later destructuring pattern on the same value.
        (lhs.symbol is rhs.symbol) && sameReceiver(lhs, rhs) && lhs.arguments.getOrElse(Nil).length >= rhs.arguments.getOrElse(Nil).length
      case (FlatPattern.Lit(l1), FlatPattern.Lit(l2)) => Literal.sameValue(l1, l2).contains(true)
      case (FlatPattern.Tuple(n1, b1), FlatPattern.Tuple(n2, b2)) => n1 === n2 && b1 === b2
      case (FlatPattern.Record(ls1), FlatPattern.Record(ls2)) =>
        ls1 === ls2
      case (_: FlatPattern.ClassLike, _) | (_: FlatPattern.Lit, _) |
        (_: FlatPattern.Tuple, _) | (_: FlatPattern.Record, _) => false
    /** Checks if `lhs` can be subsumed under `rhs`. */
    def <:<(rhs: FlatPattern): Bool = compareCasePattern(lhs, rhs)
    /** If the pattern is a class-like pattern, override its `refined` flag. */
    def markAsRefined: Unit = lhs match
      case lhs: FlatPattern.ClassLike => lhs.refined = true
      case _ => ()
  
  inline def apply(split: Split): Split = normalize(split)(using VarSet())

  /**
    * Normalize a split by specializing branches that test the same scrutinee
    * and introducing join points (`LetSplit`/`UseSplit`) to share duplicated
    * alternatives. Whether a candidate join point survives is decided by
    * inspecting the result's `freeSplitSyms`.
    */
  private def normalize(split: Split)(using vs: VarSet): Split = trace(
    pre = s"normalize <<< ${split.prettyPrint}",
    post = (res: Split) => "normalize >>> " + res.prettyPrint,
  ):
    normalizeImpl(split)
  
  extension (split: Split)
    /** Check if any branch in the split tests the given scrutinee. */
    private def referencesScrutinee(scrutinee: Term.SimpleRef): Bool = split match
      case Split.Cons(Branch(thatScrutinee, _, continuation), tail) =>
        (scrutinee.sym is thatScrutinee.sym) || continuation.referencesScrutinee(scrutinee) || tail.referencesScrutinee(scrutinee)
      case Split.Let(_, _, tail) => tail.referencesScrutinee(scrutinee)
      case Split.Else(_) | Split.End => false
      case Split.LetSplit(_, tail) => tail.referencesScrutinee(scrutinee)
      case Split.UseSplit(_) => false

    /** Check if a split is trivial (not worth creating a join point for). */
    private def isTrivial: Bool = split match
      case Split.End => true
      case Split.UseSplit(_) => true
      case _ => false

    /** Specialize this split under the given assumption, falling back to the
      * unchanged split when specialization is a no-op. */
    private def specialized(mode: Mode, scrutinee: Term.SimpleRef, pattern: FlatPattern)(using VarSet): Split =
      specialize(split, mode, scrutinee, pattern).getOrElse(split)

  /** Replace all `UseSplit(sym)` references in `split` with a duplicate of `body`. */
  private def inlineUseSplit(split: Split, sym: SplitSymbol, body: Split): Split = split match
    case Split.Cons(Branch(scrut, pat, cons), tail) =>
      Split.Cons(Branch(scrut, pat, inlineUseSplit(cons, sym, body)), inlineUseSplit(tail, sym, body))
    case Split.Let(v, rhs, tail) => Split.Let(v, rhs, inlineUseSplit(tail, sym, body))
    case Split.Else(_) | Split.End => split
    case Split.LetSplit(s, tail) => Split.LetSplit(s, inlineUseSplit(tail, sym, body))
    case Split.UseSplit(s) => if s eq sym then body.duplicate else split

  /** Workhorse of `normalize`. Returns the normalized split. Whether a
    * candidate join point survives normalization is decided by inspecting
    * `freeSplitSyms` of the recursive result. */
  private def normalizeImpl(split: Split)(using vs: VarSet): Split = split match
    case Split.Cons(Branch(scrutinee, pattern, consequent), alternative) =>
      log(dbg"MATCH: ${scrutinee.showDbg} is ${pattern.showDbg}")
      val specializedConsequent = consequent.specialized(+, scrutinee, pattern)
      if specializedConsequent.isFull then
        // The positive specialization of the consequent ends with `Else` or
        // `UseSplit`. By the definition of `++`, any tail appended to it is
        // dropped, so no fallback is needed on the positive side.
        log("FULL: positive consequent is full, no fallback needed")
        val negativeAlternative = alternative.specialized(-, scrutinee, pattern)
        Branch(scrutinee, pattern, normalize(specializedConsequent)) ~: normalize(negativeAlternative)
      else (specialize(alternative, +, scrutinee, pattern), specialize(alternative, -, scrutinee, pattern)) match
        case (N, N) =>
          // Both ± specializations leave the alternative unchanged, so the
          // positive fallback and the negative branch normalize to the same
          // split. Bind that split as a join point and let `freeSplitSyms`
          // decide whether the `UseSplit` survives.
          log("SHARE?: alternative unchanged by ± specialization")
          val normalizedAlternative = normalize(alternative)
          val splitSymbol = new SplitSymbol(normalizedAlternative, "σ")
          val useSplit = Split.UseSplit(splitSymbol)
          val whenTrue = normalize(specializedConsequent ++ useSplit)
          if whenTrue.freeSplitSyms.contains(splitSymbol) then
            val shouldShare = config.patMatConsequentSharingThreshold match
              case S(threshold) => normalizedAlternative.size * 2 > threshold
              case N => false
            if shouldShare then
              log(dbg"SHARE: let-split ${splitSymbol.nme}, body size ${normalizedAlternative.size}")
              Split.LetSplit(splitSymbol, Branch(scrutinee, pattern, whenTrue) ~: useSplit)
            else
              log(dbg"INLINE: body size ${normalizedAlternative.size} below threshold")
              Branch(scrutinee, pattern, inlineUseSplit(whenTrue, splitSymbol, normalizedAlternative)) ~: normalizedAlternative
          else
            log(dbg"ABSORB: positive consequent absorbed $$${splitSymbol.nme}, no sharing")
            Branch(scrutinee, pattern, whenTrue) ~: normalizedAlternative
        case (S(positiveAlternative), S(negativeAlternative)) =>
          log("DUP: pos≠, neg≠")
          Branch(scrutinee, pattern, normalize(specializedConsequent ++ positiveAlternative)) ~: normalize(negativeAlternative)
        case (S(positiveAlternative), N) =>
          log("DUP: pos≠, neg=")
          Branch(scrutinee, pattern, normalize(specializedConsequent ++ positiveAlternative)) ~: normalize(alternative)
        case (N, S(negativeAlternative)) =>
          log("DUP: pos=, neg≠")
          Branch(scrutinee, pattern, normalize(specializedConsequent ++ alternative.duplicate)) ~: normalize(negativeAlternative)
    case Split.Let(v, _, tail) if vs has v =>
      log(dbg"LET: SKIP already declared scrutinee $v")
      normalizeImpl(tail)
    case Split.Let(v, rhs, tail) =>
      log(dbg"LET: $v")
      Split.Let(v, rhs, normalizeImpl(tail)(using vs + v))
    case split @ Split.Else(default) =>
      log(dbg"DFLT: ${default.showDbg}")
      split
    case Split.End => Split.End
    case Split.LetSplit(sym, tail) => Split.LetSplit(sym, normalizeImpl(tail))
    case split @ Split.UseSplit(_) => split
  
  /**
    * Specialize `split` with the assumption that `scrutinee` matches `pattern`.
    *
    * Returns `N` when specialization made no change to the split (the result
    * is structurally identical to the input), or `S(result)` when at least
    * one branch was modified, merged, or removed. Callers use this to detect
    * whether a `UseSplit` body was affected by specialization — if not, the
    * `UseSplit` reference is preserved to maintain join-point sharing.
    *
    * In mode `+` (positive), keeps branches consistent with the assumption:
    *   - Case 1.1.1: Same test with the required bindings → merge continuation and tail via alias bindings.
    *   - Case 1.1.2: Branch pattern is more specific (`thatPattern <:< pattern`) → keep as-is,
    *     mark the specializing pattern as refined, and recurse into the tail so remaining
    *     branches on the same scrutinee are simplified with the known assumption.
    *   - Case 1.1.4: Both patterns are records → reuse field reads with the same bindings.
    *   - Case 1.1.5: Specializing pattern is more specific (`pattern <:< thatPattern`) → keep as-is
    *     (the branch always matches when the assumption holds).
    *   - Case 1.1.6: Patterns are unrelated — if provably disjoint (e.g., different literals,
    *     sibling classes under single inheritance), skip; otherwise keep the branch to support
    *     conjunction patterns like `A & B`.
    *
    * In mode `-` (negative), removes branches that the assumption makes unreachable:
    *   - Case 1.2.1: Branch pattern equals or is subsumed by the assumption → remove.
    *   - Case 1.2.2: Unrelated → keep, recurse into tail.
    *
    * Case 2: Different scrutinee → recurse into both continuation and tail.
    */
  private def specialize(
      split: Split,
      mode: Mode,
      scrutinee: Term.SimpleRef,
      pattern: FlatPattern
  )(using VarSet): Opt[Split] = trace(
    pre = s"S$mode <<< ${scrutinee.showDbg} is ${pattern.showDbg} : ${split.prettyPrint}",
    post = (r: Opt[Split]) => s"S$mode >>> ${r.fold("(unchanged)")(_.prettyPrint)}"
  ):
    def rec(split: Split)(using mode: Mode, vs: VarSet): Opt[Split] = split match
      case Split.End => log("CASE Nil"); N
      case Split.Else(_) => log("CASE Else"); N
      case split @ Split.Let(sym, _, tail) =>
        log(dbg"CASE Let ${sym}")
        rec(tail).map(newTail => split.copy(tail = newTail))
      case split @ Split.Cons(head @ Branch(thatScrutinee, thatPattern, continuation), tail) =>
        log(dbg"CASE Cons ${head.showDbg}")
        if scrutinee.sym is thatScrutinee.sym then mode match
          case + =>
            log(dbg"Case 1.1: $scrutinee === $thatScrutinee")
            if pattern.canReuseFor(thatPattern) then
              log(dbg"Case 1.1.1: $pattern =:= $thatPattern")
              S(aliasBindings(pattern, thatPattern)(rec(continuation).getOrElse(continuation) ++ rec(tail).getOrElse(tail)))
            else if thatPattern <:< pattern then
              log(dbg"Case 1.1.2: $pattern <:< $thatPattern")
              pattern.markAsRefined
              rec(tail).map(newTail => split.copy(tail = newTail))
            else (thatPattern, pattern) match
            case (record: FlatPattern.Record, known: FlatPattern.Record) =>
              // A successful record test also binds its field values. Reuse a read only
              // when the earlier test initialized the same symbol for that field.
              val pending = record.entries.filterNot(known.entries.contains)
              if pending.isEmpty then
                S(rec(continuation).getOrElse(continuation) ++ rec(tail).getOrElse(tail))
              else if pending.length == record.entries.length then N
              else S(Branch(thatScrutinee, FlatPattern.Record(pending), continuation) ~: tail)
            case _ =>
              if pattern <:< thatPattern then
                // TODO: the warning will be useful when we have inheritance information
                // raiseDesugaringWarning(
                //   msg"the pattern always matches" -> thatPattern.toLoc,
                //   msg"the scrutinee was matched against ${pattern.toString}" -> pattern.toLoc,
                //   msg"which is a subtype of ${thatPattern.toString}" -> (pattern match {
                //     case Pattern.Class(cls, _, _) => cls.toLoc
                //     case _ => thatPattern.toLoc
                //   }))
                log(dbg"case 1.1.5: $pattern <:< $thatPattern")
                N
              else
                if areProvablyDisjoint(pattern, thatPattern) then
                  log(dbg"Case 1.1.6: $pattern and $thatPattern are provably disjoint")
                  S(rec(tail).getOrElse(tail))
                else
                  // When patterns are not provably disjoint, we cannot assume
                  // the scrutinee can't match both (e.g., conjunction patterns
                  // like `A & B`). Keep the branch.
                  log(dbg"Case 1.1.6: $pattern and $thatPattern are not provably disjoint")
                  (rec(continuation), rec(tail)) match
                    case (N, N) => N
                    case (optCont, optTail) =>
                      S(head.copy(continuation = optCont.getOrElse(continuation)) ~: optTail.getOrElse(tail))
          case - =>
            log(dbg"Case 1.2: $scrutinee === $thatScrutinee")
            if pattern.canReuseFor(thatPattern) || thatPattern <:< pattern then
              log(dbg"Case 1.2.1: $pattern =:= (or <:<) $thatPattern")
              S(rec(tail).getOrElse(tail))
            else
              log(dbg"Case 1.2.2: $pattern are unrelated to $thatPattern")
              rec(tail).map(newTail => split.copy(tail = newTail))
        else
          log(dbg"Case 2: $scrutinee =/= $thatScrutinee")
          (rec(continuation), rec(tail)) match
            case (N, N) => N
            case (optCont, optTail) =>
              S(head.copy(continuation = optCont.getOrElse(continuation)) ~: optTail.getOrElse(tail))
      case split @ Split.LetSplit(sym, tail) =>
        log(dbg"CASE LetSplit ${sym.nme}")
        rec(tail).map(newTail => split.copy(tail = newTail))
      case split @ Split.UseSplit(sym) =>
        log(dbg"CASE UseSplit ${sym.nme}")
        // UseSplit references a shared body. If the body mentions the current
        // scrutinee, inline it and specialize; otherwise keep the reference.
        // When rec returns N (body unchanged), the UseSplit is preserved to
        // maintain sharing via the join point.
        if sym.body.referencesScrutinee(scrutinee) then
          rec(sym.body)
        else N
    end rec
    rec(split)(using mode, summon)
  
  private def aliasBindings(p: FlatPattern, q: FlatPattern): Split => Split = (p, q) match
    case (FlatPattern.ClassLike(_, _, S(ss1), _), FlatPattern.ClassLike(_, _, S(ss2), _)) =>
      // canReuseFor ensures ss1 provides every position of ss2; the branch needs only that prefix.
      ss1.iterator.zip(ss2.iterator).foldLeft(identity[Split]):
        case (acc, (l, r)) if l._1 === r._1 => acc
        case (acc, (l, r)) => innermost => Split.Let(r._1, l._1.safeRef, acc(innermost))
    case (_, _) => identity
  
  import codegen.*, lowering.{term_nonTail, subTerm_nonTail, unreachableFn}
  
  /** The terms that the lowering of one normalized split has reached, which tells the occurrences of a term
    * apart.
    *
    * Normalization specializes the branches that follow a test for each outcome of the test, and inlines the
    * small splits that several branches share. Both place one `Term` under several branches of the
    * normalized split, so `lowerSplit` reaches that term once per branch. Lowering a term emits the
    * definitions that it contains under the symbols that the term holds: its classes, its functions, the
    * parameters of its lambdas. A symbol has one IR definition (see the design notes in `Block.scala`), and
    * code generation rejects a class or a function that is defined twice in one scope. Every occurrence
    * after the first is therefore lowered from a copy of the term, whose definitions have their own symbols
    * and whose references to the bindings in scope around the term are unchanged.
    *
    * Normalization does not copy the terms itself: it creates these occurrences in several places, and it
    * compares the symbols of the splits that it specializes, which a copy of a whole split would replace.
    */
  private final class Occurrences:
    private val reached = collection.mutable.Set.empty[Identity[Term]]
    /** The term to lower for an occurrence of `term`: `term` itself the first time, then a copy each time. */
    def next(term: Term): Term = if reached.add(Identity(term)) then term else term.mkClone
  
  private def lowerSplit
      (split: Split, cont: Result => Block)
      (using form: IfLikeForm)
      (using occurrences: Occurrences)
      (using Config, LoweringCtx)
      : Block =
    split match
    case Split.Let(sym, source, tl) =>
      LoweringCtx.loweringCtx.collectScopedSym(sym)
      val trm = occurrences.next(source)
      term_nonTail(trm): r =>
        def bind(bound: Result): Block = Assign(sym, bound, lowerSplit(tl, cont))
        sym match
          // Pattern compilation declares the types of its temporaries, such as a string's head
          // or a matcher's Boolean result, and binds them to calls of untyped runtime helpers.
          // Such values have the declared representation by construction.
          case sym: TempSymbol => bind(r.coerceToKnown(sym.erasedType.getOrElse(ErasedType.Unknown), trm.toLoc))
          case _ => lowering.castTo(r, sym.erasedType, trm.toLoc)(bind)
    case Split.Cons(Branch(scrut, pat, tail), restSplit) =>
      subTerm_nonTail(scrut): sr =>
        tl.log(dbg"Binding scrut $scrut to $sr (${summon[LoweringCtx].localVals})")
        def mkMatch(cse: Case -> Block) = Match(sr, cse :: Nil,
            S(lowerSplit(restSplit, cont)),
            End()
          )
        /** Binds the arguments of a class pattern of `ctorSym` to the `fields` they destructure, then lowers `tail`. */
        def bindArgs(ctorSym: ClassLikeSymbol, fields: Ls[TermSymbol], args: Ls[LocalVarSymbol -> Opt[Loc]]): Block =
          (fields, args) match
          case (_, Nil) => lowerSplit(tail, cont)
          case (param :: ps, (arg, loc) :: rest) =>
            // Positional patterns do not spell the field name. Locate the extraction at the sub-pattern.
            Assign(arg, Select(sr, Tree.Ident(param.id.name))(S(param), loc)(false), bindArgs(ctorSym, ps, rest))
          case (Nil, _ :: _) => lastWords(s"Missing positional field for pattern of ${ctorSym.nme}")
        decideByRepresentation(sr, pat) match
        case S(true) => pat match
          // A class pattern that always matches still binds the fields it destructures.
          case FlatPattern.ClassLike(symbol = cls: ClassSymbol, arguments = S(args)) =>
            for (arg, _) <- args do LoweringCtx.loweringCtx.collectScopedSym(arg)
            bindArgs(cls, cls.destructuredFields.getOrElse(Nil), args)
          case _ => lowerSplit(tail, cont)
        case S(false) => lowerSplit(restSplit, cont)
        case N => pat match
          case FlatPattern.Lit(lit) => mkMatch(Case.Lit(lit) -> lowerSplit(tail, cont))
          case FlatPattern.ClassLike(ctor, symbol, argsOpt, _refined) =>
            for args <- argsOpt; (arg, _) <- args do LoweringCtx.loweringCtx.collectScopedSym(arg)
            /** Make a continuation that creates the match. */
            def k(ctorSym: ClassLikeSymbol, clsParams: Opt[Ls[TermSymbol]])(st: Path): Block =
              val scoped = perInstance(symbol) || symbol.defn.exists(d => LoweringCtx.loweringCtx.localClasses(d.bsym))
              mkMatch(Case.Cls(ctorSym, st, scoped) -> bindArgs(ctorSym, clsParams.getOrElse(Nil), argsOpt.getOrElse(Nil)))
            symbol match
              case cls: ClassSymbol if ctx.builtins.virtualClasses contains cls =>
                // [invariant:0] Some classes (e.g., `Int`) from `Prelude` do
                // not exist at runtime. If we do lowering on `trm`, backends
                // (e.g., `JSBuilder`) will not be able to handle the corresponding selections.
                // In this case the second parameter of `Case.Cls` will not be used.
                // So we do not elaborate `ctor` when the `cls` is virtual
                // and use it `Predef.unreachable` here,
                // located at `ctor` for the diagnostics of backends that cannot test `cls`.
                k(cls, cls.destructuredFields)(unreachableFn.withLoc(ctor.toLoc))
              case cls: ClassSymbol =>
                subTerm_nonTail(ctor)(k(cls, cls.destructuredFields))
              case mod: ModuleOrObjectSymbol if mod.asObj.isDefined =>
                if LoweringCtx.loweringCtx.localVals.contains(mod) then k(mod, N)(mod.bms.get.asMemberRef(mod))
                else subTerm_nonTail(ctor)(p => k(mod, N)(ClassOf(p)(ctor.toLoc)))
              case mod: ModuleOrObjectSymbol =>
                subTerm_nonTail(ctor)(k(mod, N))
          case FlatPattern.Tuple(len, inf) => mkMatch(Case.Tup(len, inf) -> lowerSplit(tail, cont))
          case FlatPattern.Record(entries) =>
            for (_, s) <- entries do LoweringCtx.loweringCtx.collectScopedSym(s)
            val objectSym = ctx.builtins.Object
            mkMatch( // checking that we have an object
              Case.Cls(objectSym, State.globalThisSymbol.asThis.sel(objectSym), scoped = false),
              entries.foldRight(lowerSplit(tail, cont)):
                case ((fieldName, fieldSymbol), blk) =>
                  mkMatch(
                    Case.Field(fieldName, safe = true), // we know we have an object, no need to check again
                    Assign(fieldSymbol, Select(sr, fieldName)(N, N)(false), blk)
                  )
            )
    case Split.Else(els) =>
      term_nonTail(occurrences.next(els), inStmtPos = form.isImperative)(cont)
    case Split.End =>
      // * See comment [comment:1] above
      if form is IfLikeForm.While then End()
      else throwMatchErrorBlock
    case Split.LetSplit(sym, tail) =>
      // Lower the join point: the body goes into the Label's `rest`, and UseSplit generates
      // Break(joinLabel) to reach it.
      val joinLabel = new LabelSymbol(N, sym.nme)
      sym.label = S(joinLabel)
      val transfersControl = cont match
        case tailOp: TailOp => tailOp.transfersControl
        case _ => false
      if transfersControl then
        // Ret/Thrw emit `return`/`throw`, which transfer control out of the block
        // unconditionally; passing them through preserves tail-call position.
        val bodyBlock = lowerSplit(sym.body, cont)
        Label(joinLabel, false, lowerSplit(tail, cont), bodyBlock)
      else
        // Other continuations (including ImplctRet, which generates `expr;` without `return`) can fall through
        // the Label body into the rest. Wrap with an exit label and temp variable so every path stores its
        // result, breaks to exitLabel, then the original cont runs once.
        val exitLabel = new LabelSymbol(N, sym.nme + "$x")
        val tmp = new TempSymbol(N, initErasedType = N)
        LoweringCtx.loweringCtx.collectScopedSym(tmp)
        // The representations of the results stored into `tmp`, recorded as each path is lowered. As with the
        // `if`-result temp below, `tmp` is named before those paths are lowered, so the join can only be
        // applied once both have been seen - here, before `cont` reads it.
        var pathTypes: Ls[Opt[codegen.ErasedValueType]] = Nil
        val exitCont: Result => Block = r =>
          pathTypes ::= r.erasedType
          Assign(tmp, r, Break(exitLabel))
        val bodyBlock = lowerSplit(sym.body, exitCont)
        val tailBlock = lowerSplit(tail, exitCont)
        joinTempType(tmp, pathTypes)
        Label(exitLabel, false, Label(joinLabel, false, tailBlock, bodyBlock), cont(tmp.asSimpleRef))
    case Split.UseSplit(sym) =>
      sym.label match
        case S(label) => Break(label)
        case N => lowerSplit(sym.body, cont) // fallback: inline if no label
  
  /** The patterns for which [[decideByRepresentation]] has reported a warning.
    *
    * Normalization can duplicate a split, and the copies share the patterns of their branches, so a pattern can be
    * lowered several times. Recording the patterns by identity keeps the warning about a pattern from being repeated
    * for each copy. As each `if`-like term is lowered by its own `Normalization` instance, this only holds the
    * patterns of that term.
    */
  private val reportedDecisions =
    java.util.Collections.newSetFromMap(new java.util.IdentityHashMap[FlatPattern, java.lang.Boolean])
  
  /** Decides whether `pat` matches the value of the scrutinee `scrut` when their representations settle it, which is
    * the case when the values of either of them are unboxed.
    *
    * The values of the unboxed types (`Int32`, `Int64`, `Float32` and `Float64`) carry no runtime type information,
    * and lowering only lets them flow into slots of their own type, which hold no other values. So, a scrutinee of an
    * unboxed type matches the class pattern of that type and the patterns of no other type, and a pattern of an
    * unboxed type matches no scrutinee of another type. Only the literal patterns of the scrutinee's own unboxed type
    * need to test the scrutinee's value at runtime.
    *
    * As a match decided this way is redundant, this reports a warning located at the pattern. A class pattern that
    * always matches is not redundant when it destructures the scrutinee, which is then the purpose of the pattern.
    *
    * @return whether `pat` matches, or `N` if this must be tested at runtime.
    */
  private def decideByRepresentation(scrut: Path, pat: FlatPattern): Opt[Bool] =
    def unboxed(tpe: CanonicalErasedValueType): Opt[PrimitiveType] = tpe match
      case ErasedType.Primitive(prim) => S(prim)
      case _ => N
    val patPrim = pat match
      case FlatPattern.ClassLike(symbol = cls: ClassSymbol) => unboxed(CanonicalErasedValueType(rsc = S(false), cls))
      case FlatPattern.Lit(lit) => unboxed(ErasedType.ofLiteral(lit).canonicalize)
      case _ => N
    val scrutType = scrut.erasedType_!.canonicalize
    // * The scrutinees of the lowered splits are synthesized references, which have no location of their own,
    // * so the message names the type of the scrutinee rather than pointing at it.
    def decided(matches: Bool, message: Message): Opt[Bool] =
      if reportedDecisions.add(pat) then
        raise(WarningReport(message -> pat.toLoc :: Nil, source = Diagnostic.Source.Compilation))
      S(matches)
    (patPrim, unboxed(scrutType)) match
    case (S(p), S(s)) if p == s => pat match
      case _: FlatPattern.Lit => N
      case FlatPattern.ClassLike(arguments = S(_)) => S(true)
      case _ => decided(true, msg"This pattern always matches, as its scrutinee has type '${scrutType.describe}'")
    case (S(p), _) => decided(false, scrutType match
      case ErasedType.Nothing => msg"This pattern never matches, as its scrutinee has type 'Nothing'"
      case _ => msg"This pattern never matches, as values of type '${ErasedType.Primitive(p).describe
        }' cannot be used at the type '${scrutType.describe}' of its scrutinee")
    case (N, S(_)) =>
      decided(false, msg"This pattern never matches, as its scrutinee has type '${scrutType.describe
        }', whose values only match patterns of that type")
    case (N, N) => N
  
  /**
    * Make a block that throws the match error. We might add the information of
    * match failure in the future.
    */
  private def throwMatchErrorBlock(using Config) =
    Throw(Instantiate(mut = false, State.globalThisSymbol.asThis.sel(ctx.builtins.Error),
        (Value.Lit(syntax.Tree.StrLit("match error"))(N).asArg :: Nil) :: Nil)(InstantiateMetadata.empty, N), // TODO add failed-match scrutinee info
      annotations = if config.aggressive then Annot.Pure()(N) :: Nil else Nil)

  /** Gives a lowering temp the join of the representations of the results stored into it.
    *
    * A temp holding the result of a branching term is named before its branches are lowered, so its own
    * representation is only known once every branch has been seen; this must therefore run after they are
    * lowered and before the continuation reads the temp.
    *
    * A branch of unknown representation, or a join with no common representation, leaves the temp untyped,
    * which is what it was before any join existed: the join can only add information.
    */
  private def joinTempType(sym: TempSymbol, branchTypes: Ls[Opt[codegen.ErasedValueType]]): Unit =
    if branchTypes.nonEmpty && branchTypes.forall(_.isDefined) then
      branchTypes.flatten.map(_.canonicalize).reduce(ErasedType.lub) match
      case _: ErasedType.Incompatible => ()
      case joined => sym.erasedType = S(joined)

  import syntax.Keyword.{`if`, `while`}
  
  def apply(t: Term.IfLike)(k: Result => Block)(using config: Config)(using LoweringCtx): Block =
    val newSplit = t.split.getExpandedSplit
    scoped("ucs:desugared"):
      log(dbg"Split with nested patterns:\n${t.split.prettyPrint(t.kw)}")
      log(dbg"Expanded split with flattened patterns:\n${newSplit.prettyPrint}")
    this(newSplit, t.form, S(t), k)
  
  def apply(t: Term.SynthIf)(k: Result => Block)(using Config, LoweringCtx): Block =
    this(t.split, IfLikeForm.ReturningIf, S(t), k)
  
  def apply(split: Split)(k: Result => Block)(using Config, LoweringCtx): Block =
    this(split, IfLikeForm.ReturningIf, N, k)

  /** Lower a synthesized `while` loop: branch consequents are evaluated for
    * their effects and the loop is re-entered; the loop exits when no branch
    * matches (i.e., when the split falls through to `Split.End`). Such terms
    * are created by `ups.FixedPointCompiler` to drive the generated matcher
    * machine. */
  def apply(t: Term.SynthWhile)(k: Result => Block)(using Config, LoweringCtx): Block =
    this(t.split, IfLikeForm.While, N, k)
  
  private def apply(inputSplit: Split, form: IfLikeForm, t: Opt[Term], k: Result => Block)(using cfg: Config, outerCtx: LoweringCtx) =
    // if it's `while`, we always make sure that loop bodies are proper nested scoped
    // see https://github.com/hkust-taco/mlscript/pull/356#discussion_r2588412258
    val useNestedScoped = form is IfLikeForm.While
    (if useNestedScoped then LoweringCtx.nestScoped else outerCtx).givenIn:
      var usesResTmp = false
      // The erased types of the branch results assigned to `l`, recorded as each branch is lowered.
      // `l` is named at the first such assignment, so its own representation can only be known once
      // every branch has been seen; the join happens after `mainBlock` is built.
      var branchTypes: Ls[Opt[codegen.ErasedValueType]] = Nil
      // The symbol of the temporary variable for the result of the `if`-like term.
      // It will be created in one of the following situations.
      // 1. The continuation `k` is not a tail operation.
      // 2. There are shared consequents in the `if`-like term.
      // 3. The term is a `while` and the result is used.
      lazy val l =
        usesResTmp = true
        val res = new TempSymbol(t, initErasedType = N)
        outerCtx.collectScopedSym(res)
        res
      // The symbol for the loop label if the term is a `while`.
      lazy val loopLabel = new LabelSymbol(t)
      lazy val f =
        val res = new BlockMemberSymbol("while", Nil, false)
        outerCtx.collectScopedSym(res)
        res
      // * The loop function takes one empty parameter list and returns either a body result or Runtime.LoopEnd.
      lazy val loopSignature = FunDefn.Signature.fromParams(codegen.LoweredParamList.plain(Nil)(N) :: Nil, codegen.ErasedResult.Direct(N))
      lazy val tSym = TermSymbol(syntax.Fun, N, Tree.Ident(f.nme), S(loopSignature.erasure))
      val normalized = tl.scoped("ucs:normalize"):
        normalize(inputSplit)(using VarSet())
      tl.scoped("ucs:normalized"):
        tl.log(dbg"Normalized:\n${normalized.prettyPrint}")
      lazy val assignResult = (r: Result) =>
        form match
        case IfLikeForm.ReturningIf =>
          if (k is Ret) || (k is Thrw) then k(r)
          else
            branchTypes ::= r.erasedType
            Assign(l, r, End())
        case IfLikeForm.ImperativeIf => Assign.discard(r, End())
        case IfLikeForm.While => Assign(NoSymbol, r, loopCont)
      // NOTE: `shouldRewriteWhile` is not the same as `config.rewriteWhileLoops`
      // as shouldRewriteWhile is always true when effect handler lowering is on
      lazy val loopCont = if config.shouldRewriteWhile
        then Return(Call(f.asMemberRef(tSym), Nil ne_:: Nil)(CallMetadata.mlsFunWithEffect, N))
        else Continue(loopLabel)
      val cont =
        form match
        case IfLikeForm.While =>
          // * Note that if the term is a `while`, the continuation `cont` corresponds to
          // * what happens after each specified branch terminates,
          // * ie, continuation to the next loop iteration.
          (r: Result) => Assign.discard(r, loopCont)
        case IfLikeForm.ImperativeIf =>
          (r: Result) => Assign.discard(r, End())
        case IfLikeForm.ReturningIf =>
          if k.isInstanceOf[TailOp] then k
          else assignResult
      val mainBlock =
        given IfLikeForm = form
        given Occurrences = new Occurrences
        lowerSplit(normalized, cont)
      val body =
        Scoped(
          if useNestedScoped then LoweringCtx.loweringCtx.getCollectedSym else Set.empty,
          mainBlock)
      // Give the result temp the join of its branches' representations, after `mainBlock` and before `rest`
      // reads `l`. This is what lets a conditional whose branches agree on a primitive representation keep
      // it, instead of forcing the branches through the top type and rejecting the read.
      if usesResTmp then joinTempType(l, branchTypes)
      // Embed the `body` into `Label` if the term is a `while`.
      lazy val rest =
        // The loop label is generated here and can only be continued, never
        // broken to by source code. An abortive body therefore cannot reach k.
        if form === IfLikeForm.While && body.isAbortive then End()
        else if usesResTmp then k(l.asSimpleRef) else k(lowering.unit)
      val block =
        if form === IfLikeForm.While then
          // NOTE: `shouldRewriteWhile` is not the same as `config.rewriteWhileLoops`
          // as shouldRewriteWhile is always true when effect handler lowering is on
          if config.shouldRewriteWhile then
            val loopResult = TempSymbol(N, initErasedType = N)
            val isReturned = TempSymbol(N, initErasedType = S(ErasedType.Bool))
            outerCtx.collectScopedSym(loopResult)
            outerCtx.collectScopedSym(isReturned)
            val loopEnd: Path =
              State.runtimeSymbol.asSimpleRef.sel(State.loopEndSymbol)
            val blk = blockBuilder
              .define(FunDefn(N, f, tSym, loopSignature, Begin(body, Return(loopEnd)))(configOverride = N, annotations = Nil))
              .assign(loopResult, Call(f.asMemberRef(tSym), Nil ne_:: Nil)(CallMetadata.mlsFunWithEffect, N))
            if summon[LoweringCtx].mayRet then
              blk
                .assign(isReturned, Call(State.builtinOpsMap("!==").asSimpleRef,
                  (loopResult.asPath.asArg :: loopEnd.asArg :: Nil) ne_:: Nil)(CallMetadata.defaultMlsFun, N))
                .ifthen(isReturned.asSimpleRef, Case.Lit(Tree.BoolLit(true)),
                  Return(loopResult.asSimpleRef),
                  N
                )
                .rest(rest)
            else
              blk.rest(rest)
          else
            Begin(Label(loopLabel, true, body, End()), rest)
        else if body.isAbortive then
          // Do not lower the continuation of an exhaustive returning split.
          // Its unreachable result need not inhabit the function's representation.
          body
        else if k.isInstanceOf[TailOp]
          && !form.isImperative
            // * ^ Generated imperative `if` branches do not always yield a value, so if we removed this,
            // * we would sometimes return `undefined`.
            // * (This could be improved; currently, we fail to preserve the tail call in `fun f() = if false do f()`.)
          then
            body
        else
          Begin(body, rest)
      scoped("ucs:lowered"):
        log(dbg"Lowered:\n${block.showAsTree}")
      block
end Normalization

object Normalization:
  private def perInstance(cls: BaseTypeSymbol): Bool =
    cls.defn.flatMap(_.owner).exists(_.asDefnSym.asMod.isEmpty)

  /** Tests of an instance member can share a result only when they select
    * from the same stable receiver. Different references can alias. */
  private def sameReceiver(lhs: FlatPattern.ClassLike, rhs: FlatPattern.ClassLike): Bool =
    def receiver(pat: FlatPattern.ClassLike): Opt[Symbol] = pat.constructor match
      case Term.NewSel(Term.SimpleRef(sym: LocalVarSymbol), _, _) if !sym.mut => S(sym)
      case Term.NewSel(Term.SelfRef(sym), _, _) => S(sym)
      case Term.MemberRef(_) => pat.symbol.defn.flatMap(_.owner)
      case _ => N
    !perInstance(rhs.symbol) || receiver(lhs).exists: sym =>
      receiver(rhs).contains(sym)

  /**
    * Subtyping relations used in normalization and coverage checking.
    */
  def compareCasePattern(lhs: FlatPattern, rhs: FlatPattern)(using ctx: Elaborator.Ctx)(using State): Bool =
    import codegen.ErasedType, FlatPattern.*, ctx.builtins as blt
    (lhs, rhs) match
    case (ClassLike(_, cs, _, _), ClassLike(symbol = blt.`Object`)) => ErasedType.isSubtypeOf(cs, blt.Object).contains(true)
    case (Tuple(n1, false), Tuple(n2, false)) if n1 === n2 => true
    case (Tuple(n1, _), Tuple(n2, true)) if n2 <= n1 => true
    // TODO(Derppening): Do we limit IntLit to (1 << 31) - 1 for `Int31`?
    case (Lit(Tree.IntLit(_)), ClassLike(symbol = blt.`Int` | blt.`Int31` | blt.`Num`)) => true
    case (Lit(Tree.StrLit(_)), ClassLike(symbol = blt.`Str`)) => true
    case (Lit(Tree.DecLit(_)), ClassLike(symbol = blt.`Num`)) => true
    case (Lit(Tree.BoolLit(_)), ClassLike(symbol = blt.`Bool`)) => true
    case (Lit(Tree.MachineNumLit(num)), ClassLike(symbol = cls)) => isSubclassOf(blt.machineNumClass(num.tpe), cls)
    case (Record(entries1), Record(entries2)) =>
      entries2.forall { (required, _) => entries1.exists { (field, _) => field === required } }
    // Check the class hierarchy via extends clauses. This includes virtual
    // classes such as `Int <: Num`, whose relationship is declared in Prelude.
    // `Int31` deliberately does not extend `Num`: converting it to a `Num`
    // needs to know how the value should be sign-extended.
    case (a: ClassLike, b: ClassLike) =>
      if perInstance(b.symbol) then (a.symbol is b.symbol) && sameReceiver(a, b)
      else isSubclassOf(a.symbol, b.symbol)
    case (_: FlatPattern, _: FlatPattern) => false
  
  /**
    * Check if two patterns are provably disjoint, i.e., no value can match both.
    * This is used to safely eliminate branches during specialization.
    * Returns `true` for clear-cut cases (e.g., different literals,
    * incompatible tuple sizes, sibling classes under single inheritance).
    */
  def areProvablyDisjoint(lhs: FlatPattern, rhs: FlatPattern)(using ctx: Elaborator.Ctx)(using State): Bool =
    import FlatPattern.*
    (lhs, rhs) match
    case (Lit(l1), Lit(l2)) => Literal.sameValue(l1, l2).contains(false)
    case (Tuple(n1, false), Tuple(n2, false)) => n1 =/= n2
    case (Tuple(n1, true), Tuple(n2, false)) => n2 < n1
    case (Tuple(n1, false), Tuple(n2, true)) => n1 < n2
    case (Lit(_), _: ClassLike) => !compareCasePattern(lhs, rhs)
    case (_: ClassLike, Lit(_)) => !compareCasePattern(rhs, lhs)
    case (Lit(_), Tuple(_, _)) | (Tuple(_, _), Lit(_)) => true
    case (Record(_), Lit(_)) | (Lit(_), Record(_)) => true
    // A collection can satisfy a tuple's length test and expose the fields of a record pattern.
    case (Record(_), Tuple(_, _)) | (Tuple(_, _), Record(_)) => false
    // Under the single-inheritance restriction, two classes where neither is a
    // subclass of the other are provably disjoint. When we add matchable
    // class-like things with multiple inheritance (e.g., interfaces), this check
    // will need to be refined. Use nominal subtyping here. Two receivers
    // whose equality we cannot prove may nevertheless be the same instance.
    case (ClassLike(_, lhsSym, _, _), ClassLike(_, rhsSym, _, _)) =>
      !isSubclassOf(lhsSym, rhsSym) && !isSubclassOf(rhsSym, lhsSym)
    case _ => false
  
  /** Check if `child` is a subclass of `parent` by traversing the class hierarchy.
    * Uses a visited set to avoid infinite loops in case of cyclic inheritance.
    * TODO: Cache the subclasses set!! */
  private def isSubclassOf(
      child: ClassSymbol | ModuleOrObjectSymbol,
      parent: ClassSymbol | ModuleOrObjectSymbol
  ): Bool =
    def go(sym: ClassSymbol | ModuleOrObjectSymbol,
        visited: Set[ClassSymbol | ModuleOrObjectSymbol]): Bool =
      !visited.contains(sym) && (sym.irClassHeader.flatMap(_.parent.knownSymbol).flatMap(_.asClsOrMod) match
        case S(parentSym) =>
          (parentSym is parent) || go(parentSym, visited + sym)
        case N => false)
    (child is parent) || go(child, Set.empty)

  final case class VarSet(declared: Set[LocalVarSymbol]):
    def +(nme: LocalVarSymbol): VarSet = copy(declared + nme)
    infix def has(nme: LocalVarSymbol): Bool = declared.contains(nme)
    def showDbg: Str = declared.iterator.mkString("{", ", ", "}")

  object VarSet:
    def apply(): VarSet = VarSet(Set())

  /** Specialization mode */
  enum Mode:
    case +
    case -

end Normalization
