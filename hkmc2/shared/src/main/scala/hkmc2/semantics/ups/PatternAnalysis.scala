package hkmc2
package semantics
package ups

import hkmc2.utils.*, shorthands.*
import collection.mutable.{HashMap, HashSet}
import semantics.Pattern as SP
import Elaborator.{Ctx, State}
import Message.MessageContext, ucs.error

/** Analyze source patterns before specializing them or choosing a matcher.
  * A definition that always preserves its input needs no deferred matcher.
  * The caller can avoid rebuilding a structure with unchanged fields.
  */
private[hkmc2] object PatternAnalysis:
  private def children(pattern: SP): Ls[SP] = pattern match
    case SP.Record(fields) => fields.map(_._2)
    case SP.Guarded(inner, _) => inner :: Nil
    case _ => pattern.children.collect { case child: SP => child }.toList

  /** Find the named patterns that an explicit specialization of `root` has to
    * replace with their definitions because a string sequence uses them. A
    * sequence can occur in a field or use a parameter supplied by an enclosing
    * pattern. Follow the arguments supplied to each such parameter, including
    * through forwarding calls. Only the sequences that the specialization
    * contains count. The specialization calls the matcher of a definition
    * that `ordinaryCall` selects, and that matcher handles the sequences of
    * its own body.
    */
  private[ups] def sequenceCalls(root: SP)(using codegen.Erasure, Ctx, State): collection.Set[PatternSymbol] =
    val calls = HashSet.empty[PatternSymbol]
    // The definitions whose bodies the specialization contains.
    val expanded = HashSet.empty[PatternSymbol]
    // A parameter is in `required` once a sequence uses it. Until then, `arguments`
    // holds the patterns supplied to it. The two visits below can reach a use of a
    // parameter and an argument for it in either order.
    val arguments = HashMap.empty[VarSymbol, Ls[SP]]
    val required = HashSet.empty[VarSymbol]
    val visited = HashSet.empty[Identity[SP]]
    // Visit a pattern that the specialization contains.
    def include(p: SP): Unit =
      p match
        case _: SP.Concatenation => requireBody(p)
        case SP.Constructor(target, args) => target.resolvedSym.flatMap(_.asPat).foreach: name =>
          name.defn.foreach: d =>
            // Extraction arguments follow the pattern arguments and do not
            // supply a pattern for any parameter.
            args.getOrElse(Nil).lazyZip(d.patternParams).foreach: (arg, param) =>
              if required(param.sym) then requireBody(arg)
              else arguments(param.sym) = arg :: arguments.getOrElse(param.sym, Nil)
            // The specialization expands its root, whatever the root names. It does not
            // contain the body of a definition that it calls. Requiring the names used
            // by a sequence of that body would expand them at their other uses, where a
            // definition such as a chain has to be called.
            if ((p is root) || !ordinaryCall(name, args, explicit = true)) && expanded.add(name) then
              include(d.pattern)
        case _ => ()
      children(p).foreach(include)
    // Require the names used by a part of a sequence that the specialization contains.
    def requireBody(p: SP): Unit = if visited.add(Identity(p)) then p match
      case SP.Constructor(target, _) => target.resolvedSym match
        case S(param: VarSymbol) =>
          if required.add(param) then arguments.remove(param).foreach(_.foreach(requireBody))
        case sym => sym.flatMap(_.asPat).foreach: name =>
          if calls.add(name) then name.defn.foreach: d =>
            // The specialization contains the body of a required definition, whose
            // uses of parametric patterns supply arguments to their parameters.
            if expanded.add(name) then include(d.pattern)
            requireBody(d.pattern)
      case _ => children(p).foreach(requireBody)
    include(root)
    calls

  /** Check finite specialization before constructing any instantiated keys.
    * Ignore subtrees that the caller will discard before instantiation.
    * An edge records a parameter passed to another definition's parameter;
    * it grows when the actual argument wraps that parameter in a pattern.
    * A cycle containing a growing edge can create unbounded argument trees.
    * Copying, permutation, and replacement by a closed pattern do not grow a
    * cycle, and remain supported. This is a syntactic compilation restriction,
    * not a claim about the regularity of the pattern's language. With eager
    * substitution over a finite set of constructors that never erase wrappers,
    * a growing cycle is exactly what makes argument depth unbounded. Without
    * one, growth can only cross finitely many acyclic parameter dependencies.
    * The check is conservative for normalized arguments: appending an empty
    * disjunction stabilizes under `Pattern.or` despite wrapping the parameter
    * in the source syntax.
    */
  private[ups] def hasGrowingRecursion(root: SP, skip: SP => Bool)(using codegen.Erasure, Raise): Bool =
    case class Edge(from: VarSymbol, to: VarSymbol, grows: Bool, callee: PatternSymbol, site: SP)
    val edges = collection.mutable.ArrayBuffer.empty[Edge]
    val visited = collection.mutable.Set.empty[PatternSymbol]
    def dependencies(pattern: SP, wrapped: Bool): Ls[(VarSymbol, Bool)] =
      if skip(pattern) then Nil else pattern match
        case SP.Constructor(target, N) => target.resolvedSym match
          case S(symbol: VarSymbol) => (symbol, wrapped) :: Nil
          case _ => Nil
        // Annotations disappear during instantiation.
        case SP.Annotated(inner, _) => dependencies(inner, wrapped)
        case _ => children(pattern).flatMap(dependencies(_, true))
    def visit(pattern: SP, parameters: Set[VarSymbol]): Unit = if !skip(pattern) then
      pattern match
        case SP.Constructor(target, arguments) =>
          target.resolvedSym.flatMap(_.asPat).foreach: symbol =>
            symbol.defn.foreach: definition =>
              // Only supplied pattern arguments contribute edges. Extraction arguments follow them.
              arguments.getOrElse(Nil).lazyZip(definition.patternParams).foreach: (argument, formal) =>
                dependencies(argument, false).foreach: (parameter, grows) =>
                  if parameters.contains(parameter) then
                    edges += Edge(parameter, formal.sym, grows, symbol, pattern)
              if visited.add(symbol) then
                visit(definition.pattern, definition.patternParams.iterator.map(_.sym).toSet)
        case _ => ()
      children(pattern).foreach(visit(_, parameters))
    visit(root, Set.empty)
    val outgoing = edges.groupMap(_.from)(_.to)
    def reaches(start: VarSymbol, target: VarSymbol): Bool =
      val seen = collection.mutable.Set.empty[VarSymbol]
      val pending = collection.mutable.Stack(start)
      while pending.nonEmpty do
        val current = pending.pop()
        if current is target then return true
        if seen.add(current) then outgoing.get(current).foreach(_.foreach(pending.push(_)))
      false
    edges.find(edge => edge.grows && reaches(edge.to, edge.from)) match
      case S(edge) =>
        error(
          msg"Recursive specialization grows the arguments of pattern `${edge.callee.nme}`." -> edge.site.toLoc,
          msg"Wrapping a pattern parameter in additional patterns around a recursive cycle is not supported by pattern compilation." -> N,
          msg"Requested by this compiled pattern." -> root.toLoc)
        true
      case N => false

  /** Select a calling convention from the definition alone, independent
    * of its callers' arguments. A pattern parameter can supply a transformation
    * even if a particular match passes a literal. Traverse each reachable
    * definition once, including across mutually recursive definitions.
    */
  def deferredOutputs(using codegen.Erasure): PatternSymbol => Bool =
    reachable[PatternSymbol]: (symbol, visit) =>
      symbol.defn.exists(d => d.extractionParams.nonEmpty || !preservesInput(d.pattern, S(visit)))

  /** Definitions which a multi-matcher must call through unapply. The
    * prefix and chain splitters control backtracking, and an explicit
    * opt-out also applies when compiling callers. Cache across definitions
    * so mutual recursion and shared dependencies need one graph walk.
    */
  def requiresDirectMatch(using codegen.Erasure, Ctx, State): PatternSymbol => Bool =
    reachable[PatternSymbol]: (symbol, visit) =>
      symbol.defn.forall: d =>
        d.naiveMatching || needsDirect(d.pattern, visit, d.patternParams, allowRootCall = true)

  /** A named matcher returns one result even when it uses a chain or a
    * prefix internally. Call it through its original receiver, preserving
    * the scope of private names and the choice of matching strategy.
    */
  private[ups] def ordinaryCall(name: PatternSymbol, args: Opt[Ls[SP]], explicit: Bool)(using Ctx, State): Bool =
    // Both Step >> (Repeat | Last) and Step >> Repeat | Last can
    // run in their own loop. A chain in either alternative needs its
    // enclosing matcher to choose the next alternative on failure.
    def separate(p: SP, alternative: Bool): Bool = p match
      case _: SP.Chain => true
      case SP.Composition(true, left, right) => separate(left, true) || separate(right, true)
      case _: (SP.Concatenation | SP.Annotated | SP.Negation) => !alternative
      case SP.Transform(inner, _, _) => separate(inner, alternative)
      case SP.Guarded(inner, _) => separate(inner, alternative)
      case _ => false
    // No pattern arguments to close over and no extraction arguments
    // whose bindings would have to escape the ordinary matcher.
    args.isEmpty && name.defn.exists: d =>
      d.patternParams.isEmpty && (!localPattern(name) || (!explicit && d.naiveMatching) || separate(d.pattern, alternative = false))

  // The direct matcher calls a definition without a selected receiver.
  // Two receivers can give the same declaration different captured values.
  // An imported body can also use names private to its compilation unit.
  def localPattern(symbol: PatternSymbol)(using State): Bool =
    (symbol.getState is State) && !symbol.defn.exists(_.owner.exists(_.isInstanceOf[ClassSymbol]))

  /** The multi-matcher specializes each named reference it encounters.
    * Keep calls that need prefix, extraction or chaining semantics in
    * the ordinary splitter, which already handles these constructs.
    * A whole step or final alternative must itself qualify. Its arguments
    * and the bodies of named patterns can contain independent calls.
    */
  def needsDirect(pattern: SP, visit: PatternSymbol => Bool, parameters: Ls[Param],
      allowRootCall: Bool)(using codegen.Erasure, Ctx, State): Bool =
    import SP.*
    def argument(p: SP): Bool = p match
      // Forwarded parameters and fixed arguments such as Step(1 => 2)
      // give a finite set of instances. Wrapping a parameter in a new
      // pattern or capturing it in a transformation can grow that set
      // on every call. Once independent, nested arguments are independent too.
      case Constructor(_, N) => loop(p)
      case _ if parameters.isEmpty => loop(p)
      case _ =>
        val references = SplitCompiler.referencedSymbols(p.subTerms)
        parameters.exists(param => references.contains(param.sym)) || needsDirect(p, visit, Nil, allowRootCall = true)
    def loop(p: SP): Bool = p match
      case ctor @ Constructor(_, args) =>
        ctor.isErroneous || (ctor.classOperand.resolvedSym match
          case S(sym: VarSymbol) => args.isDefined
          case S(sym) => sym.asClsLike match
            case S(name: PatternSymbol) if (allowRootCall || (p isnt pattern)) && ordinaryCall(name, args, explicit = false) => false
            case S(name: PatternSymbol) =>
              !localPattern(name) || visit(name) || name.defn.forall: d =>
                d.useArguments(args) match
                  case PatternDef.UseArguments.Accepted(patterns, N) => patterns.exists(argument)
                  case _ => true
            case S(cls: ClassSymbol) => args.exists: fields =>
              fields.exists(loop) || cls.defn.flatMap(_.paramsOpt).forall: ps =>
                ps.params.size != fields.size || ps.params.exists(!_.flags.isVal)
            case S(_: ModuleOrObjectSymbol) => args.nonEmpty
            case N => true
          case N => true)
      case Composition(_, l, r) => loop(l) || loop(r)
      case Tuple(fields, spread) => fields.exists(loop) || spread.exists:
        case (_, mid, end) => loop(mid) || end.exists(loop)
      case Record(fields) => fields.exists((_, p) => loop(p))
      case Alias(p, _) => loop(p)
      case Transform(p, _, _) => loop(p)
      case Guarded(p, _) => loop(p)
      case _: (Chain | Concatenation | Negation | Annotated) => true
      case _: (Literal | Range | Wildcard) => false
    loop(pattern)


  /** Conservatively checks whether a source-level pattern preserves its own
    * scrutinee as the produced output.
    */
  private[ups] def preservesOriginalScrutinee(pattern: SP)(using codegen.Erasure): Bool =
    preservesInput(pattern, N)

  // When selecting a definition's calling convention, stop at named calls.
  // The graph walk handles their bodies, treating a free parameter as an
  // arbitrary transformation. Reconstruction at a use site can instead
  // follow parameters to their actual arguments.
  private def preservesInput(pattern: SP, callee: Opt[PatternSymbol => Bool])(using codegen.Erasure): Bool =
    import SP.*
    // The matcher cache does not cover this walk through source definitions.
    // Every contributing sub-pattern must preserve its input, so a single
    // reachable transformation settles the whole query. Visit each definition
    // once, even when siblings share it or recursion changes its arguments.
    lazy val seen = HashSet.empty[PatternSymbol | VarSymbol]
    // A parameter contributes only if its definition uses it in an output
    // position. Check all arguments supplied to that parameter, whether we
    // encounter the call site or the use first. Keep each argument's lexical
    // scope so a recursive call cannot bind a free parameter of the query.
    lazy val pending = HashMap.empty[VarSymbol, Ls[(SP, Set[VarSymbol])]]
    def loop(pattern: SP, parameters: Set[VarSymbol]): Bool = pattern match
      case ctor @ Constructor(_, arguments) => ctor.classOperand.resolvedSym match
        case S(symbol: VarSymbol) =>
          if arguments.nonEmpty || !parameters.contains(symbol) then false
          else if !seen.add(symbol) then true
          else pending.remove(symbol).exists(_.forall((arg, scope) => loop(arg, scope)))
        case symbolOption => symbolOption.flatMap(_.asClsLike) match
          case S(_: ClassSymbol | _: ModuleOrObjectSymbol) =>
            // Each constructor, tuple or record makes its own decision where
            // it is written. No caller can constrain its free parameters.
            arguments.forall(_.forall(loop(_, Set.empty)))
          case S(symbol: PatternSymbol) if callee.isDefined => !callee.get(symbol)
          case S(symbol: PatternSymbol) => symbol.defn match
            case N => false
            // A definition can project or reorder fields even without a transform.
            case S(defn) if defn.extractionParams.nonEmpty => false
            case S(defn) =>
              val args = arguments.getOrElse(Nil)
              val params = defn.patternParams
              if args.length < params.length then false
              else
                // Trailing extraction arguments match separate outputs.
                val argsPreserve = params.isEmpty || params.lazyZip(args).forall: (param, arg) =>
                  if seen.contains(param.sym) then loop(arg, parameters)
                  else
                    pending(param.sym) = (arg, parameters) :: pending.getOrElse(param.sym, Nil)
                    true
                if !argsPreserve then false
                else if !seen.add(symbol) then true
                else loop(defn.pattern, params.iterator.map(_.sym).toSet)
          case N => false
      // A conjunction returns both outputs, even when each equals the input.
      case Composition(false, _, _) => false
      case Composition(true, left, right) =>
        loop(left, parameters) && loop(right, parameters)
      case Negation(_) => true
      case Wildcard() | Literal(_) | Range(_, _, _) => true
      case Concatenation(left, right) =>
        loop(left, parameters) && loop(right, parameters)
      case Tuple(leading, spread) =>
        leading.forall(loop(_, Set.empty)) &&
          spread.forall: (_, middle, trailing) =>
            loop(middle, Set.empty) &&
              trailing.forall(loop(_, Set.empty))
      case Record(fields) =>
        fields.iterator.forall((_, pattern) => loop(pattern, Set.empty))
      case Chain(first, second) =>
        loop(first, parameters) && loop(second, parameters)
      case Alias(pattern, _) =>
        loop(pattern, parameters)
      case Transform(_, _, _) => false
      case Annotated(pattern, _) =>
        loop(pattern, parameters)
      case Guarded(pattern, _) =>
        loop(pattern, parameters)
    loop(pattern, Set.empty)

  /** Test whether a pattern or one of its callees satisfies a condition.
    * `inspect` tests a body and registers edges by calling its second argument
    * for any named subpatterns. A positive local answer needs no further edges.
    * Each compilation owns its cache of completed answers.
    */
  private[ups] def reachable[A](inspect: (A, A => Bool) => Bool): A => Bool =
    val answers = collection.mutable.Map.empty[A, Bool]
    root => answers.getOrElse(root, {
      // A back edge cannot settle a negative answer. Discover the reachable
      // graph first, then propagate positive answers back through all cycles.
      val callers = collection.mutable.Map(root -> Ls.empty[A])
      val scan = collection.mutable.Queue(root)
      val positive = collection.mutable.Queue.empty[A]
      while scan.nonEmpty do
        val name = scan.dequeue()
        val found = inspect(name, callee => answers.getOrElse(callee, {
          if !callers.contains(callee) then scan.enqueue(callee)
          callers(callee) = name :: callers.getOrElse(callee, Nil)
          false
        }))
        if found then positive.enqueue(name)
      callers.keysIterator.foreach(answers(_) = false)
      while positive.nonEmpty do
        val name = positive.dequeue()
        if !answers(name) then
          answers(name) = true
          callers(name).foreach(positive.enqueue(_))
      answers(root)
    })
