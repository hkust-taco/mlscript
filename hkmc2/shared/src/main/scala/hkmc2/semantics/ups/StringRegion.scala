package hkmc2
package semantics
package ups

import hkmc2.utils.*, shorthands.*
import syntax.Tree.StrLit
import semantics.Pattern as SP // "SP" is short for "semantic patterns"

/** Source-level analyses that tell `SplitCompiler` how to match a pattern
  * that involves string sequences (`~`).
  *
  * `StringCompiler` compiles a whole sequence, together with the definitions
  * it references, to one automaton that chooses how to split the input among
  * the elements. Guards, chains, extraction arguments and recursive calls
  * with a pending suffix can require element-by-element matching. Each
  * prefix matcher commits to its first success. A later failure does not
  * revisit that choice.
  *
  * These analyses inspect semantic patterns and the definitions that they
  * reference. They keep no state and report no diagnostics.
  */
private[ups] object StringRegion:
  import SP.*

  /** Whether the current input participates in a string sequence, including
    * through a referenced definition. Fields and pattern arguments get their
    * own matchers. A sequence inside one of them says nothing about the type
    * of the enclosing input.
    */
  def containsStringSeq(pattern: SP)(using codegen.Erasure): Bool =
    val visited = collection.mutable.Set.empty[PatternSymbol]
    def loop(pattern: SP): Bool = pattern match
      case Concatenation(_, _) => true
      case Constructor(target, _) =>
        target.resolvedSym.flatMap(_.asPat).exists: patternSymbol =>
          visited.add(patternSymbol) &&
            patternSymbol.defn.exists(defn => loop(defn.pattern))
      case Composition(_, left, right) => loop(left) || loop(right)
      case Negation(pattern) => loop(pattern)
      case Wildcard() | Literal(_) | Range(_, _, _) => false
      case _: (Tuple | Record) => false
      case Chain(first, second) => loop(first) || loop(second)
      case Alias(pattern, _) => loop(pattern)
      case Transform(pattern, _, _) => loop(pattern)
      case Annotated(pattern, _) => loop(pattern)
      case Guarded(pattern, _) => loop(pattern)
    loop(pattern)

  /** Whether `StringCompiler` can compile a string sequence, as determined by
    * `regionSupport`. */
  enum RegionSupport:
    /** `StringCompiler` handles every construct of the sequence and of the
      * definitions that it references. */
    case Supported
    /** The sequence is matched element by element, each one committing
      * to the first prefix it accepts. `construct` is a plural noun phrase that names the
      * construct responsible and `loc` locates it. `SplitCompiler` puts both
      * in the warning that it reports for the sequence. `quiet` marks the
      * cases without such a warning: a reference to a pattern parameter
      * occurs in the body of a parametric definition, whose use sites compile
      * their own automata, and elaboration has already reported an unresolved
      * target. */
    case Unsupported(construct: Str, loc: Opt[Loc], quiet: Bool)
    /** A required prefix call could recur without consuming input. */
    case UnsafeRecursion(site: SP)

  /** Whether a definition needs only its string matcher. Mixed definitions
    * additionally retain their general matcher for non-string inputs.
    * Only alternative-position nodes are inspected: below a `~`,
    * everything is string-position by construction, and parametric
    * references are conservatively rejected (their arguments would need the
    * same analysis). */
  def stringOnlyAlternatives(pattern: SP)(using codegen.Erasure): Bool =
    val visited = collection.mutable.Set.empty[PatternSymbol]
    def loop(pattern: SP): Bool = pattern match
      case Concatenation(_, _) => true
      case Literal(_: StrLit) => true
      case Range(_: StrLit, _: StrLit, _) => true
      case Composition(true, left, right) => loop(left) && loop(right)
      case Constructor(target, N) => target.resolvedSym.flatMap(_.asPat) match
        case S(patternSymbol) => patternSymbol.defn match
          case S(defn) if defn.patternParams.isEmpty =>
            !visited.add(patternSymbol) || loop(defn.pattern)
          case _ => false
        case N => false
      case Alias(pattern, _) => loop(pattern)
      case Transform(pattern, _, _) => loop(pattern)
      case Annotated(pattern, _) => loop(pattern)
      case _ => false
    loop(pattern)

  /** Decide whether recursive references permit ordinary prefix calls.
    * A finite matcher handles tail calls. For other calls, the caller
    * must retain its suffix test until the callee returns. Avoid a cycle
    * which could re-enter a definition at the same input position.
    */
  private def recursionSupport(names: collection.Set[PatternSymbol], support: RegionSupport)
      (using codegen.Erasure): RegionSupport =
    import RegionSupport.*
    // Inspect each body once. A call in an argument, a conjunction or a
    // complement does not have the ordinary sequence continuation. Leave
    // these cases to the instantiated automaton's checks.
    case class Call(name: PatternSymbol, site: SP, tail: Bool, constrained: Bool)
    val ordinary = collection.mutable.LinkedHashSet.empty[PatternSymbol]
    def calls(name: PatternSymbol): Ls[Call] =
      val result = List.newBuilder[Call]
      def visit(p: SP, tail: Bool, constrained: Bool): Unit = p match
        case Constructor(target, args) =>
          target.resolvedSym.flatMap(_.asPat).foreach: callee =>
            if names.contains(callee) then
              result += Call(callee, p, tail, constrained)
              if callee.defn.exists(_.patternParams.length != args.fold(0)(_.length)) then ordinary += name
          args.foreach(_.foreach(visit(_, false, true)))
        case Concatenation(left, right) =>
          visit(left, false, constrained)
          visit(right, tail, constrained)
        case Composition(union, left, right) =>
          visit(left, tail && union, constrained || !union)
          visit(right, tail && union, constrained || !union)
        case Negation(inner) => visit(inner, false, true)
        case Guarded(inner, _) =>
          ordinary += name
          visit(inner, tail, constrained)
        case Chain(first, _) =>
          ordinary += name
          visit(first, tail, constrained)
        case Alias(inner, _) => visit(inner, tail, constrained)
        case Transform(inner, _, _) => visit(inner, tail, constrained)
        case Annotated(inner, _) => visit(inner, tail, constrained)
        case _ => ()
      name.defn.foreach(d => visit(d.pattern, true, false))
      result.result()
    val edges = names.iterator.map(n => n -> calls(n)).toMap
    val groups = SccAnalysis.sccsFrom[PatternSymbol](n => edges(n).iterator.map(_.name), names)
    var candidate: Opt[SP] = N
    var constrained = false
    val nonTail = collection.mutable.LinkedHashSet.empty[PatternSymbol]
    groups.foreach: members =>
      // Callees precede callers. A guard outside this group does not
      // prevent an independent tail-recursive matcher from handling its
      // own empty loop with a finite automaton.
      if members.exists(n => ordinary(n) || edges(n).exists(c => ordinary(c.name))) then
        ordinary ++= members
      val group = members.toSet
      var needsSuffix = false
      members.foreach: name =>
        edges(name).foreach: call =>
          if group.contains(call.name) && !call.tail then
            if call.constrained then constrained = true
            else
              needsSuffix = true
              if candidate.isEmpty then candidate = S(call.site)
      if needsSuffix then nonTail ++= members
    // Guards and chains already require ordinary calls, including for a
    // tail call. Check their progress before permitting that translation.
    val forced = support match
      case Unsupported(_, _, false) => true
      case _ => false
    val checked = if forced then ordinary else nonTail
    if checked.isEmpty || (!forced && constrained) then support
    else nonConsumingCycle(checked) match
      case S(site) if forced => UnsafeRecursion(site)
      // Let the finite matcher diagnose an unsupported recursive shape.
      case S(_) => support
      case N if forced => support
      case N => Unsupported("Non-tail recursive calls", candidate.flatMap(_.toLoc), false)

  /** Find a call that can return to the same definition without consuming
    * a UTF-16 unit. Follow only the calls before a required unit and memoize
    * whether each definition can match the empty prefix. A cycle outside
    * the groups being checked may run in an independent finite matcher.
    */
  private def nonConsumingCycle(checked: collection.Set[PatternSymbol])(using codegen.Erasure): Opt[SP] =
    // Inspect both arms of a choice even if the first is nullable.
    // A parameter, wildcard or Str may accept the empty prefix.
    val visiting = collection.mutable.Set.empty[PatternSymbol]
    val nullable = collection.mutable.Map.empty[PatternSymbol, Bool]
    var cycle: Opt[SP] = N
    def empty(p: SP): Bool = p match
      case Literal(StrLit(s)) => s.isEmpty
      case Range(_: StrLit, _: StrLit, _) => false
      case Concatenation(left, right) => empty(left) && empty(right)
      case Composition(union, left, right) =>
        val l = empty(left)
        val r = empty(right)
        if union then l || r else l && r
      case Alias(inner, _) => empty(inner)
      case Transform(inner, _, _) => empty(inner)
      case Annotated(inner, _) => empty(inner)
      case Guarded(inner, _) => empty(inner)
      // A chain passes a transformed value to its second test. Only the
      // first test is a prefix call on the current input.
      case Chain(first, _) => empty(first)
      case Constructor(target, _) => target.resolvedSym.flatMap(_.asPat).forall: name =>
        if visiting.contains(name) then
          if cycle.isEmpty && checked(name) then cycle = S(p)
          true
        else visit(name)
      case _ => true
    def visit(name: PatternSymbol): Bool = nullable.getOrElse(name, {
      visiting += name
      val result = name.defn.forall(d => empty(d.pattern))
      visiting -= name
      nullable(name) = result
      result
    })
    checked.foreach(visit)
    cycle

  /** Check that the pattern and every pattern definition that it references
    * use only constructs that `StringCompiler` handles, and identify the first
    * construct that it does not handle otherwise. These constructs are:
    *
    *  - recursive calls followed by a suffix, when each cycle consumes input;
    *  - guards and chained patterns, which can reject a match after its
    *    input was consumed, based on values that the automaton does not track;
    *  - references to pattern definitions with extraction arguments, including
    *    the output-matching shorthand, whose bindings an automaton cannot
    *    pass to the enclosing match;
    *  - references to pattern parameters outside `boundParams`. The body of a
    *    parametric definition is checked with its parameters in `boundParams`
    *    at a use site, where instantiation substitutes them. They are unbound
    *    when the definition itself is compiled ahead of its uses.
    */
  def regionSupport(pattern: SP, boundParams: Set[VarSymbol])(using codegen.Erasure): RegionSupport =
    import RegionSupport.*
    // Distinguish back edges from shared acyclic definitions. Only the
    // former need a check for recursive calls followed by a suffix.
    val active = collection.mutable.LinkedHashMap.empty[PatternSymbol, Bool]
    var recursive = false
    // Point to the first unsupported construct that warrants a warning.
    // A reference to a parameter must not hide a guard in the same sequence.
    def all(results: Ls[RegionSupport]): RegionSupport =
      results.foldLeft(Supported: RegionSupport):
        case (acc @ Unsupported(_, _, false), _) => acc
        case (acc, Supported) => acc
        case (_, next) => next
    def loop(pattern: SP, bound: Set[VarSymbol]): RegionSupport = pattern match
      case Guarded(inner, _) =>
        loop(inner, bound)
        Unsupported("Guards", pattern.toLoc, false)
      case Chain(first, _) =>
        loop(first, bound)
        Unsupported("Chained patterns", pattern.toLoc, false)
      case Constructor(target, arguments) => target.resolvedSym match
        case S(symbol: VarSymbol) =>
          if bound.contains(symbol) && arguments.isEmpty then Supported
          else Unsupported("References to pattern parameters", pattern.toLoc, true)
        case symbolOption => symbolOption.flatMap(_.asPat) match
          case S(patternSymbol) => patternSymbol.defn match
            case N => Unsupported("References to unresolved patterns", pattern.toLoc, true)
            case S(defn) =>
              val arity =
                if arguments.fold(0)(_.length) == defn.patternParams.length
                then Supported
                else Unsupported("Extraction arguments", pattern.toLoc, false)
              val body = active.get(patternSymbol) match
                case S(inProgress) =>
                  if inProgress then recursive = true
                  Supported
                case N =>
                  active(patternSymbol) = true
                  val result = loop(defn.pattern, defn.patternParams.iterator.map(_.sym).toSet)
                  active(patternSymbol) = false
                  result
              all(arity :: arguments.getOrElse(Nil).map(loop(_, bound)) ::: body :: Nil)
          // An unresolved target (elaboration has already reported the error
          // and left a `Term.Error` behind) carries no symbol for
          // `Instantiator` to instantiate, which would abort with `lastWords`.
          case N if target.resolvedSym.isEmpty =>
            Unsupported("Unresolved constructor patterns", pattern.toLoc, true)
          // Class and object patterns cannot match a string, so they are
          // harmless dead alternatives within a region; still check their
          // sub-patterns, whose transforms would otherwise be miscompiled.
          case N => all(arguments.getOrElse(Nil).map(loop(_, bound)))
      // `StringCompiler.build` compiles a conjunction to a product of its
      // constraints and a negation to a determinized complement, so neither
      // diverts the sequence to element-by-element matching. It also reports
      // the cases that an automaton cannot express (more than one impure
      // conjunct, an impure negation), since it knows their purity.
      case Composition(_, left, right) => all(loop(left, bound) :: loop(right, bound) :: Nil)
      case Negation(pattern) => loop(pattern, bound)
      case Wildcard() | Literal(_) | Range(_, _, _) => Supported
      case Concatenation(left, right) => all(loop(left, bound) :: loop(right, bound) :: Nil)
      case Tuple(leading, spread) =>
        val spreadResults = spread.fold(Nil: Ls[RegionSupport]):
          case (_, middle, trailing) => loop(middle, bound) :: trailing.map(loop(_, bound))
        all(leading.map(loop(_, bound)) ::: spreadResults)
      case Record(fields) => all(fields.map((_, pattern) => loop(pattern, bound)))
      case Alias(pattern, _) => loop(pattern, bound)
      case Transform(pattern, _, _) => loop(pattern, bound)
      case Annotated(pattern, _) => loop(pattern, bound)
    val support = loop(pattern, boundParams)
    if recursive then recursionSupport(active.keySet, support) else support

  /** Whether `regionSupport` finds no unsupported construct. */
  def regionSupported(pattern: SP, boundParams: Set[VarSymbol])(using codegen.Erasure): Bool =
    regionSupport(pattern, boundParams) == RegionSupport.Supported

  /** Whether a use of `patternSymbol` with these arguments compiles its own
    * automaton in place.
    *
    * A parametric definition cannot compile a matcher ahead of its uses, since
    * each use site supplies the pattern arguments. A use site compiles the
    * fully instantiated pattern when every argument is a pattern argument, the
    * definition matches its input with a string sequence, and `StringCompiler`
    * supports both the definition and the arguments. A definition without
    * pattern parameters has an `unapply` method backed by one automaton, which
    * every use calls.
    */
  def isParametricStringSite(patternSymbol: PatternSymbol, arguments: Opt[Ls[SP]])(using codegen.Erasure): Bool =
    patternSymbol.defn.exists: defn =>
      defn.patternParams.nonEmpty &&
      // A definition with extraction parameters must keep the `unapply`
      // route: providing exactly the pattern arguments means "all extraction
      // parameters omitted", and `unapply` then returns the extraction
      // bindings (see `MixedParameters.mls`) — the in-place automaton only
      // knows the region's own output, so it would return the whole match.
      defn.extractionParams.isEmpty &&
      arguments.fold(0)(_.length) == defn.patternParams.length &&
      containsStringSeq(defn.pattern) &&
      // The definition body is checked with its own parameters considered
      // bound (instantiation will substitute them); the arguments themselves
      // must be closed, which also rules out references like `Rep(S)` inside
      // the body of another parametric definition.
      regionSupported(defn.pattern, defn.patternParams.iterator.map(_.sym).toSet) &&
      arguments.getOrElse(Nil).forall(regionSupported(_, Set.empty))
