package hkmc2
package semantics
package ups

import hkmc2.utils.*, shorthands.*
import collection.mutable.{HashMap, HashSet}
import semantics.Pattern as SP
import Elaborator.{Ctx, State}

/** Determine when a pattern can return its input directly. The caller
  * can avoid rebuilding a structure with unchanged fields. A definition
  * that always preserves its input needs no deferred matcher.
  */
private[hkmc2] object PatternAnalysis:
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
  def requiresDirectMatch(call: SP.Constructor => Bool)(using codegen.Erasure, Ctx, State): PatternSymbol => Bool =
    reachable[PatternSymbol]: (symbol, visit) =>
      symbol.defn.forall: d =>
        d.naiveMatching || needsDirect(d.pattern, visit, d.patternParams, call)

  /** A named submatcher returns a single result, even when it uses a
    * chain or a prefix internally. Keep its receiver and call it normally.
    * The traversal itself must remain visible for the priority checks.
    */
  private[ups] def ordinaryCalls(roots: Iterator[SP], arguments: Iterator[SP])
      (using codegen.Erasure, Ctx, State): Opt[Set[Identity[SP]]] =
    val calls = Set.newBuilder[Identity[SP]]
    def separate(p: SP): Bool = p match
      case _: (SP.Chain | SP.Concatenation | SP.Annotated | SP.Negation) => true
      case SP.Transform(inner, _, _) => separate(inner)
      case SP.Guarded(inner, _) => separate(inner)
      case _ => false
    def call(ctor: SP.Constructor): Bool =
      // No pattern arguments to close over and no extraction arguments
      // whose bindings would have to escape the ordinary matcher.
      ctor.arguments.isEmpty && !ctor.isErroneous && ctor.target.resolvedSym.flatMap(_.asPat).exists: name =>
        name.defn.exists: d =>
          val use = d.patternParams.isEmpty &&
            (!localPattern(name) || d.naiveMatching || separate(d.pattern))
          if use then calls += Identity[SP](ctor)
          use
    val visit = requiresDirectMatch(call)
    // A whole step or final alternative must itself qualify. Its arguments
    // and the bodies of named patterns can contain independent calls.
    def check(p: SP) = needsDirect(p, visit, Nil, ctor => (ctor isnt p) && call(ctor))
    if roots.exists(check) || arguments.exists(p => needsDirect(p, visit, Nil, call)) then N
    else S(calls.result())

  // Specializations are keyed by a declaration and its pattern arguments.
  // Two receivers can give the same declaration different captured values.
  // An imported body can also use names private to its compilation unit.
  def localPattern(symbol: PatternSymbol)(using State): Bool =
    (symbol.getState is State) && !symbol.defn.exists(_.owner.exists(_.isInstanceOf[ClassSymbol]))

  /** The multi-matcher specializes each named reference it encounters.
    * Keep calls that need prefix, extraction or chaining semantics in
    * the ordinary splitter, which already handles these constructs.
    * Stop at any call that the caller will emit as a separate match.
    */
  def needsDirect(pattern: SP, visit: PatternSymbol => Bool, parameters: Ls[Param],
      call: SP.Constructor => Bool)(using codegen.Erasure, State): Bool =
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
        parameters.exists(param => references.contains(param.sym)) || needsDirect(p, visit, Nil, call)
    def loop(p: SP): Bool = p match
      case ctor: Constructor if call(ctor) => false
      case ctor @ Constructor(_, args) =>
        ctor.isErroneous || (ctor.classOperand.resolvedSym match
          case S(sym: VarSymbol) => args.isDefined
          case S(sym) => sym.asClsLike match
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
