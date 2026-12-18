package hkmc2
package semantics

import hkmc2.utils.*, shorthands.*
import hkmc2.syntax.SpreadKind
import Term.{App, Capture, MemberRef, Tup}


/** Recognize a closed system of tuple equations for a direct recursive function.
  * Each result is a fixed tuple or adds a nonempty block on the same end of
  * another result. The least solution consists of finite runs ending at a base
  * case. Mixed directions, other callees, and changing type parameters use the
  * resolver's ordinary spread handling and recursive widening.
  */
private[semantics] object RecursiveTuples:
  type Layouts = Map[Term, TupleAutomaton.Paths]

  /** Return the layout of the enclosing literal only after a real recursive
    * operand has arrived. A pending call is no evidence of a productive path. */
  def result(literal: Term, operand: Term, marks: Marks, resolver: NewResolver)
      (using ResolutionContext): Opt[TupleShape] = marks match
    case EntryMark(entered, N, ExitMark(exited, S(site), NoMarks)) if entered == exited =>
      entered.symbol match
        case symbol: TermSymbol => symbol.defn.flatMap: td =>
          if callSite(operand, td).contains(site) then
            rctx.recursiveLayouts(symbol, literal)(compile(td, resolver)).get(literal).map: path =>
              TupleShape(literal, TupleShape.Regular(path) :: Nil)(resolver)
          else N
        case _ => N
    case _ => N

  private def callSite(term: Term, td: TermDefinition): Opt[FlowSymbol] = term match
    case App(Capture(ref @ MemberRef(sym), owner), _) if (owner is td.tsym) && (sym is td.sym) => S(ref.resSym)
    case _ => N

  private final case class Arm(literal: Tup, fields: Ls[Fld], call: Opt[FlowSymbol], reverse: Bool)

  private def arm(term: Term, td: TermDefinition): Opt[Arm] = term match
    case tuple: Tup =>
      val fields = tuple.fields.collect { case field @ Fld(_, _, N) => field }
      def recursive(elem: Elem, reverse: Bool): Opt[Arm] = elem match
        case Spd(SpreadKind.Eager, call, _) =>
          callSite(call, td).map(site => Arm(tuple, fields, S(site), reverse))
        case _ => N
      if fields.length == tuple.fields.length then S(Arm(tuple, fields, N, false))
      else if fields.nonEmpty && fields.length + 1 == tuple.fields.length then
        recursive(tuple.fields.last, false).orElse(recursive(tuple.fields.head, true))
      else N
    case _ => N

  private def compile(td: TermDefinition, resolver: NewResolver): Layouts =
    if td.params.sizeIs != 1 || td.typeParamSymbols.nonEmpty || td.sign.nonEmpty then return Map.empty
    val body = td.body match
      case S(body) if !resolver.hasEarlyReturn(body) => body
      case _ => return Map.empty
    def results(term: Term): Iterator[Term] = term match
      case Term.IfLike(_, IfLikeForm.ReturningIf, split) => split.results.iterator.flatMap(results)
      case Term.Blk(_, value) => results(value)
      case _: Term.Throw => Iterator.empty
      case _ => Iterator.single(term)
    val alternatives = results(body).distinct.toList
    val arms = alternatives.flatMap(arm(_, td))
    val (loops, bases) = arms.partition(_.call.nonEmpty)
    if arms.length != alternatives.length || loops.isEmpty || bases.isEmpty ||
        loops.exists(_.reverse != loops.head.reverse) then return Map.empty

    val reverse = loops.head.reverse
    val boundary = ResolutionBoundary(td.tsym)
    val builder = new TupleAutomaton.Builder
    val stop = builder.start
    val calls = loops.map(loop => loop -> builder.state())
    def block(arm: Arm, marks: Ls[Marks]): Iterator[TupleShape.Field] =
      val fields = if reverse then arm.fields.reverseIterator else arm.fields.iterator
      fields.map(TupleShape.Field(_, marks))

    // State i runs the callee whose result crosses call site i. Its fields
    // must leave through i, even when another arm made a different call.
    // Outer recursive steps cancel: the wildcard re-entry into this same
    // lexical scope matches the next exit. Thus only the nearest site labels
    // a field, regardless of the depth of the runtime stack.
    val entries = calls.map: (caller, state) =>
      val path = EntryMark(boundary, N, ExitMark(boundary, caller.call, NoMarks)) :: Nil
      bases.foreach(base => builder.connect(state, stop, block(base, path)))
      calls.foreach((callee, next) => builder.connect(state, next, block(callee, path)))
      val entry = builder.state()
      builder.connect(entry, state, block(caller, Nil))
      caller.literal -> entry
    val graph = builder.graph(reverse)
    entries.iterator.map: (literal, entry) =>
      literal -> (if reverse then graph.paths(stop, entry) else graph.paths(entry, stop))
    .toMap
