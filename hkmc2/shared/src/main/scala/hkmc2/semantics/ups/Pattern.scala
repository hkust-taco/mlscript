package hkmc2
package semantics
package ups


import hkmc2.utils.*, shorthands.*
import semantics.Pattern as SP
import syntax.{Tree, SpreadKind}, Tree.{Ident, StrLit}
import Message.MessageContext
import Elaborator.{Ctx, State}
import ucs.{FlatPattern, error, warn}
import Context.*
import hkmc2.semantics.ups.Pattern.NonCompositional
import scala.collection.immutable.SeqMap

private[ups] object Kind:
  sealed trait Specialized extends Expanded
  sealed trait Expanded extends Complete
  sealed trait Complete

/** This class `Pattern` with its case classes are the internal representation
  * of patterns used in pattern compilation. The most important difference
  * between these and those in the `semantics` package are as follows.
  * 
  * 1. All symbols in this abstract data type are resolved, including bindings
  *    used in pattern transformations. Ill-formed bindings have been rejected
  *    during the elaboration stage.
  * 2. Higher-order patterns have been instantiated. Diverging patterns have
  *    been rejected during instantiation. Therefore, all symbols in this abstract
  *    data type are guaranteed to be first-order.
  */
sealed abstract class Pattern[+K <: Kind.Complete] extends AutoLocated:
  import Pattern.*
  
  // Each source conjunction produces a pair. Flattening loses the grouping
  // of nested pairs and drops the output of a wildcard operand (And(Nil)).
  infix def and[L >: K <: Kind.Complete](that: Pattern[L]): Pattern[L] =
    And(this :: that :: Nil)
  
  infix def or[L >: K <: Kind.Complete](that: Pattern[L]): Pattern[L] = this match
    case Or(patterns) => that match
      case Or(patterns2) => Or(patterns ++ patterns2)
      case _ => Or[L](patterns appended that)
    case _ => that match
      case Or(patterns) => Or[L](this :: patterns)
      case _ => Or[L](this :: that :: Nil)
  
  // TODO: Associate with locations.
  protected def children: Vector[Located] = this match
    case Literal(lit) => Vector.single(lit)
    case range: Range => Vector.double(range.lower, range.upper)
    case ClassLike(head, arguments, _) => head +: arguments.fold(Vector.empty):
      _.map((id, p) => p).toVector
    case MatchedClassLike(head, entries, _) => head +: entries.values.toVector
    case Record(entries = entries) => entries.values.toVector
    case Tuple(leading, spread, _) => leading.toVector ++ spread.fold(Vector.empty):
      case (_, middle, trailing) => middle +: trailing.toVector
    case Concat(patterns) => patterns.toVector
    case CharClass(_, _) => Vector.empty
    case And(patterns) => patterns.toVector
    case Or(patterns) => patterns.toVector
    case Not(pattern) => Vector.single(pattern)
    case Rename(pattern, name) => Vector.single(pattern)
    case Extract(pattern, _, term) => Vector.double(pattern, term)
    case Guarded(pattern, _, _, guard) => Vector.double(pattern, guard)
    case RuntimeCall(symbol) => Vector.single(symbol)
    case Test(pattern) => Vector.single(pattern)
    case Synonym(pattern) => pattern.symbol +: pattern.arguments.toVector
  
  /** A best-effort location for diagnostics on instantiated patterns. Their
    * nodes aggregate pieces of unrelated source blocks — a `Synonym`'s
    * children locate the referenced *definition*, and the compilation
    * pipeline's `map` rebuilds compositional nodes without their pinned
    * locations — so the inherited `toLoc`, which asserts a single-origin
    * span, cannot be used on arbitrary nodes. This merges the sub-locations
    * when they share an origin and otherwise pins the first piece. */
  def diagnosticLoc: Opt[Loc] =
    val locs = children.iterator.flatMap:
      case p: Pattern[?] => p.diagnosticLoc.iterator
      case located => located.toLoc.iterator
    .toList
    locs match
      case Nil => N
      case first :: rest =>
        if rest.forall(_.origin === first.origin)
        then S(rest.foldLeft(first)(_ ++ _))
        else S(first) // Mixed origins: pin the first piece.
  
  lazy val symbols: Ls[VarSymbol] = this match
    case Literal(_) | _: Range => Nil
    case ClassLike(arguments = arguments) =>
      arguments.fold(Nil)(_.values.flatMap(_.symbols).toList)
    case MatchedClassLike(entries = entries) => entries.values.flatMap(_.symbols).toList
    case Record(entries = entries) => entries.values.flatMap(_.symbols).toList
    case Tuple(leading, spread, _) => leading.flatMap(_.symbols) ::: spread.fold(Nil):
      case (_, middle, trailing) => middle.symbols ::: trailing.flatMap(_.symbols)
    case Concat(patterns) => patterns.flatMap(_.symbols)
    case CharClass(_, _) => Nil
    case RuntimeCall(_) | Synonym(_) => Nil
    case And(patterns) => patterns.flatMap(_.symbols)
    case Or(patterns) =>
      // Instantiation projects each alternative to the same join symbols
      // before specialization can flatten or discard alternatives.
      patterns.find(_ != Never).fold(Nil)(_.symbols)
    case Not(_) => Nil
    case Rename(pattern, name) => name :: pattern.symbols
    case Extract(_, _, _) => Nil
    case guarded: Guarded => guarded.exports.map(_._2)
    case _: Test => Nil

  /** Checks whether a successful match preserves the original scrutinee as the
    * produced output.
    *
    * This property is context-sensitive because `Synonym` nodes must look
    * through instantiated pattern definitions. Cycles are treated as
    * preserving so the traversal stays well-founded on recursive patterns.
    */
  def preservesOriginalScrutinee(budget: PatternCompilationWorkBudget)(using Context, Raise): Bool =
    // Each argument is part of the instantiation key. A transformation
    // anywhere in this graph fails the entire query, so siblings can share
    // visits even when they lead back to a recursive definition.
    lazy val seen = collection.mutable.HashSet.empty[Instantiation]
    def loop(pattern: Pat): Bool =
      budget.visit(pattern)
      pattern match
      case Literal(_) | _: Range | _: CharClass => true
      case Concat(ps) => ps.forall(loop)
      case structure: Structured[?] => !structure.rebuild
      case And(patterns) => patterns.isEmpty
      case Or(patterns) =>
        patterns.forall(loop)
      case Not(_) => true
      case Rename(pattern, _) => loop(pattern)
      case Extract(_, _, _) => false
      case guarded: Guarded => loop(guarded.pattern)
      case _: RuntimeCall => false
      case _: Test => true
      case Synonym(instantiation) =>
        !seen.add(instantiation) || loop(instantiation.body)
    loop(this)
  
  /** Whether this pattern matches every value. Only the plainly total shapes
    * are recognized — a wildcard, possibly reached through synonyms, renamings
    * or a transformation's input — since answering `false` is always safe.
    * The dual of `matchableHeads`: total patterns are exactly those it can say
    * the least about.
    */
  def isTotal(budget: PatternCompilationWorkBudget)(using Context, Raise): Bool =
    def loop(pattern: Pat, visiting: Set[Instantiation]): Bool =
      budget.visit(pattern)
      pattern match
      // The units need no case of their own: `Wildcard` is `And(Nil)`, which
      // requires nothing of a value, and `Never` is `Or(Nil)`, which offers it
      // no alternative. Spelling them out separately is how they came to be
      // read the wrong way round when the encoding was corrected.
      case Or(patterns) => patterns.exists(loop(_, visiting))
      case And(patterns) => patterns.forall(loop(_, visiting))
      case Rename(pattern, _) => loop(pattern, visiting)
      // A guard can reject even when the pattern it tests is total.
      case _: Guarded => false
      case Test(pattern) => loop(pattern, visiting)
      // A transformation matches whatever its input pattern matches.
      case Extract(pattern, _, _) => loop(pattern, visiting)
      case Synonym(instantiation) =>
        // A pattern that is total only through a cycle matches nothing.
        !visiting.contains(instantiation) &&
          loop(instantiation.body, visiting + instantiation)
      case _: (Concat | CharClass) => false
      case Literal(_) | _: Range | _: Structured[?] | Not(_) | RuntimeCall(_) => false
    loop(this, Set.empty)

  /** An over-approximation of the heads of the values this pattern can match:
    * `S(heads)` means the heads *cover* the pattern — every value matching it
    * is an instance of one of these classes, is one of these literals, or lies
    * in one of these ranges — whereas `N` means we know nothing and a value of
    * any shape may match.
    *
    * Note that covering is deliberately weaker than "the head is one of
    * these": a value matching `ClassLike(Parent)` may well have a subclass of
    * `Parent` as its head. Covering is what deciding overlap needs, because a
    * value matching two patterns is covered by a head of each, so two
    * pointwise-disjoint covers witness that no value matches both.
    *
    * Unlike `heads`, which collects the heads that are *tested* somewhere in
    * the pattern, this must account for every way a value can match, so it is
    * careful to answer `N` for the wildcard and for structural (record and
    * tuple) patterns, which values of unrelated classes match.
    *
    * Like `preservesOriginalScrutinee`, this is context-sensitive because
    * `Synonym` nodes must look through instantiated pattern definitions.
    * A cycle contributes no head: matching through it would take an infinite
    * derivation, so a value matching the pattern matches it some other way.
    */
  def matchableHeads(budget: PatternCompilationWorkBudget)(using Context, Raise): Opt[Set[Head | Range]] =
    def loop(pattern: Pat, visiting: Set[Instantiation]): Opt[Set[Head | Range]] =
      budget.visit(pattern)
      pattern match
      case Literal(lit) => S(Set(lit))
      // The range covers its values more precisely than its domain does.
      case range: Range => S(Set.single(range))
      case ClassLike(head = sym) => S(Set(sym))
      case MatchedClassLike(head = sym) => S(Set(sym))
      case _: (Concat | CharClass | Record) => N
      case _: Tuple => N
      case Synonym(instantiation) =>
        if visiting contains instantiation then S(Set.empty)
        else loop(instantiation.body, visiting + instantiation)
      // As in `isTotal`, the units fall out of the general cases: the empty
      // disjunction is `Never`, covered by no head at all, and the empty
      // conjunction is `Wildcard`, which no set of heads covers.
      // A disjunction needs every disjunct's cover, since a value may match
      // through any of them.
      case Or(patterns) => patterns.foldLeft(S(Set.empty): Opt[Set[Head | Range]]):
        (accumulated, pattern) => accumulated.flatMap: heads =>
          loop(pattern, visiting).map(heads ++ _)
      case And(patterns) =>
        // A conjunction, on the other hand, is covered by *any one* conjunct's
        // cover. Intersecting them would be unsound: `Parent & Sub` is covered
        // by `{Parent}` and by `{Sub}`, but by neither's intersection — covers
        // are closed downwards, and that does not commute with intersection.
        // The smallest cover is the most precise of the sound choices.
        patterns.iterator.flatMap(loop(_, visiting)).minByOption(_.size)
      case Not(_) | RuntimeCall(_) => N
      case Rename(pattern, _) => loop(pattern, visiting)
      // The condition can narrow this cover but cannot add any heads.
      case guarded: Guarded => loop(guarded.pattern, visiting)
      case Test(pattern) => loop(pattern, visiting)
      // A transformation matches exactly what its input pattern matches.
      case Extract(pattern, _, _) => loop(pattern, visiting)
    loop(this, Set.empty)

  /** Whether a single value can match both this pattern and `that`. Only `false` carries
    * information: the answer is `true` whenever no proof of disjointness is found.
    *
    * A proof is a place where the two patterns disagree: classes, literals or ranges that
    * share no value according to the UCS normalizer's `areProvablyDisjoint`, tuples of
    * different lengths, a tuple and a class whose instances are never arrays, or patterns
    * that disagree in turn for a field of the same class, an element of two tuples of the
    * same length or a field that two record patterns both name. Guards are ignored. A
    * `RuntimeCall` and a wildcard stand for any value.
    *
    * Like `matchableHeads`, the comparison looks through `Synonym` nodes and charges its
    * work to `budget`.
    */
  def mayOverlap(that: Pat, budget: PatternCompilationWorkBudget)(using Context, Raise, Ctx, State): Bool =
    // `areProvablyDisjoint` reads only the symbol or the literal of a flat pattern, and the
    // flat patterns built here are dropped after the comparison. They can therefore refer
    // to the constructor term of the head itself.
    def flatten(head: Head): FlatPattern = head match
      case lit: syntax.Literal => FlatPattern.Lit(lit)
      case head: ClassLikeHead => FlatPattern.ClassLike(head.constructor, head.symbol, N, false)(Tree.Dummy)
    def disjointHeads(left: Head, right: Head): Bool =
      ucs.Normalization.areProvablyDisjoint(flatten(left), flatten(right))
    // The bounds of a range can exclude a literal or another range of its own domain.
    // Its domain otherwise stands for the range.
    def disjoint(left: Head | Range, right: Head | Range): Bool = (left, right) match
      case (left: Range, right: Range) => left.excludes(right) || disjointHeads(left.domain, right.domain)
      case (range: Range, literal: syntax.Literal) => disjointFromLiteral(range, literal)
      case (literal: syntax.Literal, range: Range) => disjointFromLiteral(range, literal)
      case (range: Range, head: ClassLikeHead) => disjointHeads(range.domain, head)
      case (head: ClassLikeHead, range: Range) => disjointHeads(head, range.domain)
      case (left: Head, right: Head) => disjointHeads(left, right)
    def disjointFromLiteral(range: Range, literal: syntax.Literal): Bool =
      range.contains(literal).contains(false) || disjointHeads(range.domain, literal)
    // A shared or recursive synonym can revisit the same pair. Treat a
    // back edge as possible overlap. A proof of disjointness needs a
    // concrete mismatch along every alternative.
    val compared = collection.mutable.HashMap.empty[(Identity[Pat], Identity[Pat]), Bool]
    // The number of pairs grows with the product of the sizes of the two patterns: comparing
    // the rules of a recursive step with one of its recursive alternatives visits every rule,
    // and the fields of a rule through the same class next to every alternative of the step.
    // An evaluator with a dozen rules already compares several hundred pairs, so only the
    // work budget bounds that number.
    // The nesting of the comparisons has its own bound, which keeps the recursion within the
    // stack: along one path, two recursive patterns can reach as many distinct pairs as the
    // product of their cycle lengths before a back edge. Patterns written by hand nest far
    // less deeply. Reaching the bound counts as possible overlap.
    var depth = 0
    def loop(a: Pat, b: Pat): Bool =
      budget.spend(1)
      val key = Identity(a) -> Identity(b)
      compared.get(key) match
        case S(answer) => answer
        case N if depth >= 256 => true
        case N =>
          compared(key) = true
          depth += 1
          val answer = compare(a, b)
          depth -= 1
          compared(key) = answer
          answer
    // Many rules test the same constructor with different fields. If the
    // constructor alone rules out a choice (e.g. no step accepts a Lit),
    // share that proof across all those tests.
    lazy val constructors = collection.mutable.HashMap.empty[ClassLikeHead, ClassLike]
    def compare(a: Pat, b: Pat): Bool = (a, b) match
      case (Synonym(i), _) => loop(i.body, b)
      case (_, Synonym(i)) => loop(a, i.body)
      case (Extract(pattern = p), _) => loop(p, b)
      case (_, Extract(pattern = p)) => loop(a, p)
      case (Rename(p, _), _) => loop(p, b)
      case (_, Rename(p, _)) => loop(a, p)
      case (Guarded(pattern = p), _) => loop(p, b)
      case (_, Guarded(pattern = p)) => loop(a, p)
      case (Test(p), _) => loop(p, b)
      case (_, Test(p)) => loop(a, p)
      case (Or(ps), _) => ps.exists(loop(_, b))
      case (ClassLike(h, S(_), _), Or(ps)) =>
        val head = constructors.getOrElseUpdate(h, ClassLike(h, N, rebuild = false))
        loop(head, b) && ps.exists(loop(a, _))
      case (_, Or(ps)) => ps.exists(loop(a, _))
      case (And(ps), _) => ps.forall(loop(_, b))
      case (_, And(ps)) => ps.forall(loop(a, _))
      case (ClassLike(x, S(xs), _), ClassLike(y, S(ys), _)) if x == y =>
        xs.forall((id, p) => ys.get(id).forall(loop(p, _)))
      case (ClassLike(head = x), ClassLike(head = y)) => x == y || !disjointHeads(x, y)
      case (Record(xs, _), Record(ys, _)) =>
        xs.forall((id, p) => ys.get(id).forall(loop(p, _)))
      case (Tuple(xs, N, _), Tuple(ys, N, _)) =>
        xs.size == ys.size && xs.lazyZip(ys).forall(loop)
      case (_: Tuple, _: Literal | _: Range) | (_: Literal | _: Range, _: Tuple) => false
      case (c: ClassLike, _: Tuple) => loop(b, c)
      case (_: Tuple, ClassLike(head = h)) =>
        !h.excludesTuples
      case _ => (a.matchableHeads(budget), b.matchableHeads(budget)) match
        case (S(xs), S(ys)) => xs.exists: x =>
          ys.exists: y =>
            budget.spend(1)
            !disjoint(x, y)
        case _ => true
    loop(this, that)

  /** Apply a partial function to every node in the pattern tree. Replace each
   *  node with the result of the partial function. If the partial function is
   *  not defined at a node, the node is left unchanged.
   *  @param f The partial function to apply to each node.
   */
  def map[L <: Kind.Complete](f: NonCompositional[? <: K] => Pattern[L]): Pattern[L] = this match
    case p: NonCompositional[? <: K] => f(p)
    case And(patterns) => And[L](patterns.map(_.map(f)))
    case Or(patterns) => Or[L](patterns.map(_.map(f)))
    case Not(pattern) => Not[L](pattern.map(f))
    case Rename(pattern, name) => Rename[L](pattern.map(f), name)
    case Extract(pattern, correspondence, term) =>
      Extract[L](pattern.map(f), correspondence, term)
  
  /** Visit tests of the current scrutinee in source order. Constructor,
    * record and tuple children test other scrutinees; synonyms must be
    * expanded before their bodies can be traversed here.
    */
  private[ups] def components: Iterator[NonCompositional[? <: K]] = this match
    case p: NonCompositional[? <: K] => Iterator.single(p)
    case And(patterns) => patterns.iterator.flatMap(_.components)
    case Or(patterns) => patterns.iterator.flatMap(_.components)
    case Not(pattern) => pattern.components
    case Rename(pattern, _) => pattern.components
    case Extract(pattern, _, _) => pattern.components

  // Keep source traversal order here. The compiler deduplicates these iterators
  // before emitting branches; hash iteration order must not order generated code.
  def heads: Iterator[Head] = components.collect:
    case Literal(lit) => lit
    case range: Range => range.domain
    case ClassLike(head = head) => head

  /** Can every named field matcher return only success or failure?
    * A parent needs field outputs to rebuild itself or to supply bindings.
    */
  def testsFieldsOnly: Bool = components.forall:
    case p: (MatchedClassLike | Record) => !p.rebuild && p.symbols.isEmpty
    case _ => true

  def fields: Iterator[Ident] = components.flatMap:
    case MatchedClassLike(entries = entries) => entries.keysIterator
    case Record(entries = entries) => entries.keysIterator
    case _ => Iterator.empty

  def collectSubPatterns(id: Ident): Iterator[Pat] = components.flatMap:
    // TODO: raise a warning
    case ClassLike(arguments = arguments) => arguments.iterator.flatMap(_.get(id))
    case MatchedClassLike(entries = entries) => entries.get(id).iterator
    case Record(entries = entries) => entries.get(id).iterator
    case _ => Iterator.empty

  /** Tuples testing this scrutinee, including empty tuples and spread patterns. */
  def tuples: Iterator[Tuple] = components.collect:
    case tuple: Tuple => tuple

  /** Can deciding the match run a guard or descend into a spread? Both
    * operations require control to reach this pattern. The caller supplies
    * the answer for named patterns so recursive definitions need no unfolding.
    */
  private[ups] def needsControl(named: Instantiation => Bool): Bool =
    components.exists:
      case _: (Guarded | Test | RuntimeCall) => true
      case Synonym(instantiation) => named(instantiation)
      case ClassLike(arguments = args) => args.exists(_.valuesIterator.exists(_.needsControl(named)))
      case MatchedClassLike(entries = entries) => entries.valuesIterator.exists(_.needsControl(named))
      case Record(entries = entries) => entries.valuesIterator.exists(_.needsControl(named))
      case Tuple(leading, spread, _) => spread.nonEmpty || leading.exists(_.needsControl(named))
      case _: (Literal | Range | CharClass | Concat) => false
  
  /** Simplify the pattern by removing `Never` patterns. */
  def simplify: Pattern[K] = this match
    case _: (Literal | Range) => this
    case ClassLike(head, arguments, rebuild) =>
      ClassLike(head, arguments.map(_.map((id, p) => (id, p.simplify))), rebuild)
    case MatchedClassLike(head, entries, rebuild) =>
      val simplified = entries.map((id, p) => (id, p.simplify))
      if simplified.exists((_, p) => p === Never) then Never
      else MatchedClassLike(head, simplified, rebuild)
    case Record(entries, rebuild) =>
      val simplify = entries.map((id, p) => (id, p.simplify))
      if simplify.exists((_, p) => p === Never) then Never else Record(simplify, rebuild)
    // A tuple pattern's location spans its brackets, which none of its sub-patterns covers.
    case Tuple(leading, N, rebuild) =>
      val simplified = leading.map(_.simplify)
      if simplified contains Never then Never else Tuple(simplified, N, rebuild).withLocOf(this)
    case Tuple(leading, S((spreadKind, middle, trailing)), rebuild) =>
      val leading2 = leading.map(_.simplify)
      val middle2 = middle.simplify
      val trailing2 = trailing.map(_.simplify)
      if leading2.contains(Never) || middle2 === Never ||
        trailing2.contains(Never) then Never
      else Tuple(leading2, S((spreadKind, middle2, trailing2)), rebuild).withLocOf(this)
    case Concat(patterns) =>
      // Note that empty string literals must NOT be dropped, even though
      // they consume nothing: the output of a sequence is the left fold of
      // its elements' outputs under JS `+`, so a leading `""` coerces a
      // non-string element output to a string (`"" + 1` is `"1"`), and this
      // simplification only runs on the `@compile` path — dropping the
      // literal made `@compile` change the output's type.
      val simplified = patterns.map(_.simplify)
      if simplified contains Never then Never else Concat(simplified)
    case CharClass(_, _) => this
    case And(patterns) =>
      // `Wildcard` conjuncts cannot be dropped, even though
      // they impose no requirement: the output of a conjunction is the tuple
      // of its conjuncts' outputs, and an untransformed conjunct — including
      // one specialization reduced to `Wildcard` — contributes the scrutinee
      // to it (see `ups/SimpleConjunction.mls`).
      val simplified = patterns.map(_.simplify)
      if simplified contains Never then Never else simplified.foldSingleton(And.apply)(identity)
    case Or(patterns) =>
      // A `Never` alternative can never be chosen, so all of them are
      // dropped; when every alternative was dead, the resulting empty
      // disjunction *is* `Never`.
      patterns.foldRight(Nil: Ls[Pattern[K]]):
        case (p, acc) => p.simplify match
          case Never => acc
          // Should we discard the accumulated patterns?
          // case `Wildcard` => Wildcard :: Nil // Discard the following patterns.
          case `Wildcard` => acc match
            case `Wildcard` :: _ => acc // One consecutive wildcard is enough.
            case acc => Wildcard :: acc
          case pat => pat :: acc
      .foldSingleton(Or.apply)(identity)
    case Not(pattern) => Not(pattern.simplify)
    case Rename(pattern, name) => pattern.simplify match
      // A dead aliased alternative must not prevent later alternatives from matching.
      case `Never` => Never
      case simplified => Rename(simplified, name)
    case Extract(pattern, correspondence, term) => pattern.simplify match
      case `Never` => Never // Lift up `Never`. Let the caller reduce it.
      case simplified => Extract(simplified, correspondence, term)
    case _: (Guarded | Test | RuntimeCall) => this
    case Synonym(sym) => this
  
  /** Expand the pattern by replacing any top-level synonym with its body.
   *  @return the expanded pattern named "ExPat" in the paper. */
  def expand(alreadyExpanded: Set[Instantiation], budget: PatternCompilationWorkBudget)(using Context, Raise): ExPat =
    budget.visit(this)
    map:
      case Synonym(instantiation) =>
        if alreadyExpanded contains instantiation then
          error(msg"Expanding this pattern leads to an infinite loop." -> instantiation.toLoc)
          Never // Infinite recursive patterns are considered as never patterns.
        else
          // Otherwise, we expand the instantiated pattern definition's body.
          instantiation.body.expand(alreadyExpanded + instantiation, budget)
      // I don't know how to make the GADT type checking work here.
      // case pattern: NonCompositional[K] => pattern // Noop.
      // case pattern: ExPat => pattern // Noop.
      // A guard tests the same input. Keep the expansion path through it
      // so an unproductive cycle cannot become a call to the same matcher.
      case guarded: Guarded => guarded.copy(pattern = guarded.pattern.expand(alreadyExpanded, budget))
      case Test(pattern) => Test(pattern.expand(alreadyExpanded, budget))
      case pattern: ClassLike => pattern
      case pattern: Record => pattern
      case pattern: Tuple => pattern
      case pattern: (Literal | Range | RuntimeCall | Concat | CharClass) => pattern
      case _: MatchedClassLike => lastWords("MatchedClassLike encountered during expansion")
  
  /** Unwrap `Rename` patterns until we reach a non-`Rename` pattern. Collect
   *  the symbols on the way. Maybe we can make `Rename` a property of each
   *  pattern. */
  def aliases: Ls[VarSymbol] = this match
    case Rename(pattern, name) => name :: pattern.aliases
    case _: Pattern[K] => Nil
  
  def showDbg(using DebugPrinter): Str = this match
    case Literal(lit) => lit.idStr
    case range: Range =>
      val op = if range.rightInclusive then "..=" else "..<"
      s"${range.lower.idStr} $op ${range.upper.idStr}"
    case ClassLike(head, arguments, _) =>
      val argumentsText = arguments.fold(""):
        _.iterator.map((id, p) => s"${id.name}: ${p.showDbg}").mkString(" { ", ", ", " }")
      s"${head.symbol.nme}$argumentsText"
    case MatchedClassLike(head, entries, _) =>
      val argumentsText = entries.iterator.map:
        case (id, p) => s"${id.name}: ${p.showDbg}"
      .mkString(" { ", ", ", " }")
      s"${head.symbol.nme}$argumentsText"
    case Record(entries = entries) =>
      if entries.isEmpty then "{}" else entries.iterator.map:
        case (id, p) => s"${id.name}: ${p.showDbg}"
      .mkString("{ ", ", ", " }")
    case Tuple(leading, N, _) =>
      leading.iterator.map(_.showDbg).mkString("[", ", ", "]")
    case Tuple(leading, S(spreadKind, spread, trailing), _) =>
      val leadingItems = leading.iterator.map(_.showDbg)
      val spreadItem = Iterator.single(spreadKind.str + spread.showDbg)
      val trailingItems = trailing.iterator.map(_.showDbg)
      (leadingItems ++ spreadItem ++ trailingItems).mkString("[", ", ", "]")
    case Concat(patterns) =>
      patterns.iterator.map(_.showDbg).mkString("(", " ~ ", ")")
    case CharClass(lo, hi) =>
      s"[${StrLit(lo.toChar.toString).idStr}..${StrLit(hi.toChar.toString).idStr}]"
    case And(Nil) => "⊤"
    case And(pattern :: Nil) => pattern.showDbg
    case And(patterns) =>
      patterns.map(_.showDbg).mkString("(", " ∧ ", ")")
    case Or(Nil) => "⊥"
    case Or(pattern :: Nil) => pattern.showDbg
    case Or(patterns) =>
      patterns.map(_.showDbg).mkString("(", " ∨ ", ")")
    case Not(pattern) => s"!${pattern.showDbg}"
    case Rename(And(Nil), name) => name.name
    case Rename(pattern, name) => s"${pattern.showDbg} as $name"
    case Extract(pattern, _, term) => s"${pattern.showDbg} => ${term.showDbg}"
    case Guarded(pattern, _, _, guard) => s"${pattern.showDbg} where ${guard.showDbg}"
    case RuntimeCall(symbol: VarSymbol) => symbol.nme
    case RuntimeCall(pattern: SP.Constructor) => pattern.showDbg
    case Test(pattern) => s"test(${pattern.showDbg})"
    case Synonym(sym) => sym.showDbg

object Pattern:
  sealed trait NonCompositional[+K <: Kind.Complete] extends Pattern[K]
  
  final case class Literal(lit: syntax.Literal) extends NonCompositional[Kind.Expanded]

  /** An interval of integers, of numbers or of characters, according to the kind of literal of its
    * bounds. `domain` is the class of the values that the interval can contain: `Int`, `Num` or `Str`.
    * Dispatch tests `domain`, including in the branches of its subclasses and of the literals that the
    * interval may contain. The matcher then compares its input with both bounds in each of these
    * branches, so its size does not depend on the number of values in the interval.
    */
  final case class Range(
      domain: ClassLikeHead, lower: syntax.Literal, upper: syntax.Literal, rightInclusive: Bool
  ) extends NonCompositional[Kind.Specialized]:
    /** The first and the last of the integers that the interval contains, or of the code units of the
      * characters that it contains. The first is greater than the last if the interval is empty.
      * Return `N` for decimal numbers and integer bounds outside the safe range of binary64.
      * Rounding can make a literal equal to a neighbouring bound, or two intervals overlap.
      */
    private def discreteBounds: Opt[(BigInt, BigInt)] =
      def closed(first: BigInt, upper: BigInt) = S((first, if rightInclusive then upper else upper - 1))
      (lower, upper) match
        case (Tree.IntLit(lower), Tree.IntLit(upper))
            if syntax.Literal.isSafeInteger(lower) && syntax.Literal.isSafeInteger(upper) => closed(lower, upper)
        case (StrLit(lower), StrLit(upper)) if lower.length === 1 && upper.length === 1 =>
          closed(BigInt(lower.head.toInt), BigInt(upper.head.toInt))
        case _ => N
    /** Whether a value equal to `literal` is in the interval, if the bounds decide it (see
      * `discreteBounds`). A literal of another kind can match the same value. */
    def contains(literal: syntax.Literal): Opt[Bool] = discreteBounds.flatMap: (first, last) =>
      (lower, literal) match
        // No integer outside the safe range can round into an interval with safe bounds.
        case (_: Tree.IntLit, Tree.IntLit(value)) => S(first <= value && value <= last)
        case (_: StrLit, StrLit(value)) =>
          S(value.length === 1 && first <= value.head.toInt && value.head.toInt <= last)
        case _ => N
    /** Whether the bounds prove that no value is in both intervals. `false` if they do not decide it. */
    def excludes(that: Range): Bool = domain == that.domain &&
      discreteBounds.exists: (first, last) =>
        that.discreteBounds.exists: (thatFirst, thatLast) =>
          first > last || thatFirst > thatLast || last < thatFirst || thatLast < first

  /** A source-preserving constructor head. Equality is intentionally based on
    * the resolved symbol alone so specialization still groups different source
    * references to the same constructor into one matcher branch.
    */
  final class ClassLikeHead(
      val symbol: ClassSymbol | ModuleOrObjectSymbol,
      val constructor: Term
  ) extends Located:
    def toLoc: Opt[Loc] = constructor.toLoc
    override def equals(that: Any): Bool = that match
      case that: ClassLikeHead => that.symbol is symbol
      case _ => false
    override def hashCode: Int = symbol.hashCode
    /** Whether no instance of this class is an array, so that no value matches both a
      * pattern on this class and a tuple pattern. This is known of a data class that
      * extends no other class. The answer is `false` for the built-in classes and for
      * the classes that have a parent, whose instances can be arrays.
      */
    def excludesTuples: Bool =
      symbol.asCls.flatMap(_.defn).exists(d => d.isData.nonEmpty && d.ext.isEmpty)

  /** A pattern that can reconstruct its result from its matched fields.
    * The source pattern determines whether to rebuild before substitution.
    * Specializing a field parameter to a wildcard must not recover a subclass
    * or an extra record field that the generic matcher would discard.
    */
  sealed trait Structured[+K <: Kind.Complete] extends NonCompositional[K]:
    def rebuild: Bool

  /** Represents a constructor or a class, possibly with arguments.
    * @param head the source-level constructor term and its resolved symbol
    * @param arguments is None if no arguments were provided (as
    * in ``Foo``, and is Some if there were arguments provided, even if
    *  it is an empty argument list, e.g. ``Bar()``)
    *
    * the list contains the patterns in the order with which they were given
    * along with the corresponding identifier, even if it was not present before.
    * e.g. if we have a class defintion ``class L = Nil | Cons(hd: Int, tl: L)``
    * then the pattern ``Cons(foo, bar)`` is expected to be
    * ``ClassLike(head=Cons, arguments=Some(List((hd, foo), (tl, bar))), rebuild=false)``
    */
  final case class ClassLike(
      head: ClassLikeHead,
      arguments: Opt[SeqMap[Ident, Pat]],
      rebuild: Bool
  ) extends Structured[Kind.Expanded]

  /** Represents a constructor pattern after its head has already been matched
    * by specialization.
    *
    * We cannot reuse `ClassLike` here because that would still mean “a class
    * head that must participate in head-based specialization”, which is no
    * longer true at this stage. We also cannot collapse it to `Record`,
    * because matching the remaining fields may still need to rebuild an output
    * value of the original constructor, so the constructor symbol must be
    * preserved.
    *
    * In other words, this node denotes the intermediate state where the class
    * identity is already known, but the field subpatterns still need to be
    * matched and may determine whether the final output reuses the original
    * scrutinee or rebuilds a fresh instance of the same class.
    */
  final case class MatchedClassLike(
      head: ClassLikeHead,
      entries: SeqMap[Ident, Pat],
      rebuild: Bool
  ) extends Structured[Kind.Specialized]

  final case class Record(
      entries: SeqMap[Ident, Pat],
      rebuild: Bool
  ) extends Structured[Kind.Specialized]

  /** Match exactly the leading elements in order, or, with a spread, also
    * match the middle slice and the trailing elements after it.
    */
  final case class Tuple(
      leading: List[Pat],
      spread: Opt[(SpreadKind, Pat, List[Pat])],
      rebuild: Bool
  ) extends Structured[Kind.Specialized]
  
  /** Match the inner pattern once, then check its winning bindings.
    * `inputs` are the symbols read by the condition. Each pair in
    * `exports` links an inner binding to its enclosing binding, which
    * can be the join of several alternatives.
    * The inner matcher dispatches on its own heads after control reaches
    * the guard, so its alternatives cannot escape into the outer choice.
    */
  final case class Guarded(
      pattern: Pat,
      inputs: Ls[VarSymbol],
      exports: Ls[(VarSymbol, VarSymbol)],
      guard: Term
  ) extends NonCompositional[Kind.Specialized]

  /** Check a component without evaluating its output. A sibling can
    * supply a binding to a guard even when this component only has to
    * accept its input. On success it contributes no bindings.
    */
  final case class Test(pattern: Pat) extends NonCompositional[Kind.Specialized]

  /** An opaque call to a pattern parameter or a named matcher. The call
    * can execute user code, so only test it on the selected path.
    */
  final case class RuntimeCall(target: VarSymbol | SP.Constructor) extends NonCompositional[Kind.Specialized]

  /** A sequential composition of string patterns: the scrutinee is split into
    * consecutive segments, one per element. Unlike the other composite nodes,
    * how the scrutinee is split cannot be decided locally, so this node (and
    * everything nested in it, including recursive `Synonym` references) is
    * compiled as a whole to a finite automaton by `StringCompiler`. It is kept
    * opaque (non-compositional) during expansion and specialization: expanding
    * synonyms nested under it would diverge on recursive string patterns.
    */
  final case class Concat(patterns: Ls[Pat]) extends NonCompositional[Kind.Specialized]

  /** Compile a character range to a pattern over UTF-16 code units.
    * Two BMP bounds describe one code unit. A supplementary bound makes
    * the range match one Unicode scalar, excluding isolated surrogates.
    * A range of astral code points becomes high-surrogate/
    * low-surrogate pairs, split into at most three alternatives (a partial
    * first high surrogate, the full middle high surrogates, and a partial
    * last high surrogate) — the standard decomposition used by regular
    * expression engines. A range spanning both planes is the disjunction of
    * its two halves.
    */
  private[ups] def codePointRange(lo: Int, upper: Int, rightInclusive: Bool): Pat =
    val hi = if rightInclusive then upper else upper - 1
    def surrogates(cp: Int): (Int, Int) =
      (0xD800 + ((cp - 0x10000) >> 10), 0xDC00 + ((cp - 0x10000) & 0x3FF))
    def pairRange(highLo: Int, highHi: Int, lowLo: Int, lowHi: Int): Pat =
      Concat(CharClass(highLo, highHi) :: CharClass(lowLo, lowHi) :: Nil)
    // An empty range matches nothing. This must be a fresh node (not the
    // shared `Never` singleton) because the caller attaches a location to it.
    if hi < lo then Or(Nil)
    // Inspect the written bound even when excluding U+10000 leaves U+FFFF.
    else if upper <= 0xFFFF then CharClass(lo, hi)
    else if lo <= 0xFFFF then
      // A one-unit alternative containing a high surrogate could accept
      // half of a pair, even when the full code point exceeds the bound.
      val after = CharClass(lo.max(0xE000), 0xFFFF)
      val bmp = if lo < 0xD800 then CharClass(lo, 0xD7FF) or after else after
      if hi == 0xFFFF then bmp else bmp or codePointRange(0x10000, upper, rightInclusive)
    else
      val (loHigh, loLow) = surrogates(lo)
      val (hiHigh, hiLow) = surrogates(hi)
      if loHigh == hiHigh then pairRange(loHigh, loHigh, loLow, hiLow)
      else
        val first = pairRange(loHigh, loHigh, loLow, 0xDFFF)
        val middle =
          if hiHigh > loHigh + 1
          then pairRange(loHigh + 1, hiHigh - 1, 0xDC00, 0xDFFF) :: Nil
          else Nil
        val last = pairRange(hiHigh, hiHigh, 0xDC00, hiLow)
        Or(first :: middle ::: last :: Nil)

  /** Matches a single-character string whose sole UTF-16 code unit lies in the
    * inclusive range `lo` to `hi`. This is the compiled form of string range
    * patterns such as `"a" ..= "z"`; keeping the range symbolic (instead of
    * expanding it to a disjunction of character literals) lets the string
    * pattern compiler build compact character-class transitions.
    */
  final case class CharClass(lo: Int, hi: Int) extends NonCompositional[Kind.Specialized]
  
  /** Represents a pattern synonym.
    * @param sym the pattern symbol corresponding
    */
  final case class Synonym(pattern: Instantiation) extends NonCompositional[Kind.Complete]
  
  // * Pattern kinds propagate through the following cases.
  final case class And[+K <: Kind.Complete](patterns: List[Pattern[K]]) extends Pattern[K]
  final case class Or[+K <: Kind.Complete](patterns: List[Pattern[K]]) extends Pattern[K]
  final case class Not[+K <: Kind.Complete](pattern: Pattern[K]) extends Pattern[K]
  final case class Rename[+K <: Kind.Complete](pattern: Pattern[K], name: VarSymbol) extends Pattern[K]
  /**
    * Similar to `Pattern.Transform`.
    *
    * @param pattern The pattern to be matched against.
    * @param correspondence The correspondence between symbols in the pattern
    *        and symbols in the transformation term.
    * @param term The term to be applied to the extracted values.
    *        Its identity is part of the pattern's equality: distinct source
    *        transformations must not be conflated by comparing their syntax.
    *        Instantiation and specialization preserve this term, so recursive
    *        uses of the same transformation can still reuse a matcher.
    */
  final case class Extract[+K <: Kind.Complete](
      pattern: Pattern[K],
      correspondence: Ls[(VarSymbol, VarSymbol)],
      term: Term
  ) extends Pattern[K]
  
  /** The pattern that matches anything (⊤): the conjunction of no
    * requirements, i.e. the unit of `And`. Dually, `Never` is the pattern
    * that matches nothing (⊥): the disjunction of no alternatives, i.e. the
    * unit of `Or`.
    *
    * These identifications matter beyond taste: generic code builds and
    * shrinks junction lists without special-casing emptiness, so an empty
    * `Or` *must* mean "no alternative can match" and an empty `And` "no
    * requirement can fail" for that code to be correct. (They were originally
    * defined the other way around, which made `Or(range.map(...))` over an
    * empty range match everything, made `Wildcard or p` collapse to `p` in
    * the flattening combinators above, and forced `simplify` to keep dead
    * `Never` alternatives lest dropping the last one produce a wildcard.) */
  val Wildcard = And(Nil)
  
  val Never = Or(Nil)
  
  type Head = syntax.Literal | ClassLikeHead
  
  /** A specialization includes what its use tells about the class instance, object or module
    * that the pattern belongs to (see `Instantiator.Enclosing`). Two uses of the same
    * declaration can then close over different fields. Keep the source call for direct
    * matching and diagnostics outside the specialization key. An entry for a definition
    * compiled on its own has no call.
    */
  final case class Instantiation(
      symbol: PatternSymbol,
      arguments: Ls[Pat],
      enclosing: Instantiator.Enclosing
  )(val source: Opt[SP.Constructor]) extends Located:
    def toLoc: Opt[Loc] = source.fold(symbol.toLoc)(_.toLoc)
    def showDbg(using DebugPrinter): Str =
      val argumentsText = if arguments.isEmpty then "" else
        arguments.iterator.map(_.showDbg).mkString("[", ", ", "]")
      s"${symbol.nme}$argumentsText"

type Pat = Pattern[Kind.Complete]

type ExPat = Pattern[Kind.Expanded]

type SpPat = Pattern[Kind.Specialized]

import Pattern.*

extension (pattern: ExPat)
  /** Specialize to a dispatch branch and all the class tests it satisfies.
    * The default branch has no matching literal or class. Structural tests
    * can succeed independently of which head matched.
    */
  def specialize(head: Opt[Head], matchedClasses: Set[ClassLikeHead]): SpPat = pattern.map:
    case Literal(lit) => head match
      // Distinct spellings such as 1 and 1.0 can dispatch to the same branch.
      case S(other: syntax.Literal) if syntax.Literal.sameValue(lit, other).contains(true) => Wildcard
      case _ => Never
    case range: Range =>
      // The branch of a literal knows its input, which the bounds of the range may already place.
      val known = head match
        case S(literal: syntax.Literal) => range.contains(literal)
        case _ => N
      known match
        case S(true) => Wildcard
        case S(false) => Never
        case N => if matchedClasses.contains(range.domain) then range else Never
    // A class test with arguments must also match its fields. Keep the
    // source constructor for reconstruction even in a subclass branch.
    case ClassLike(cls, arguments, rebuild) if matchedClasses.contains(cls) =>
      arguments.fold(Wildcard)(MatchedClassLike(cls, _, rebuild))
    case _: ClassLike => Never
    case pattern: (Record | Tuple | Guarded | Test | RuntimeCall | Concat | CharClass) => pattern
    case _: (MatchedClassLike | Synonym) => lastWords("unexpected specialized/complete node in specialize")
