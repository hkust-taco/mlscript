package hkmc2
package syntax

import scala.util.boundary
import sourcecode.{Name, Line}
import hkmc2.utils.*, shorthands.*
import hkmc2.Message._
import BracketKind._

import Tree.*
import Parser.*
import scala.annotation.tailrec

import Keyword.`let`
import hkmc2.syntax.Keyword.Ellipsis

import semantics.Elaborator.State


val charPrecList: List[Str] = List(
    "", // `of` rhs
    ",",
    // ^ for keywords
    ";",
    // "=", // higher than || means `a == 1 || b` parses surprisingly
    "@",
    ":",
    "|",
    "&",
    "=",
    // "/ \\",
    "^",
    // "= !",
    "!",
    "< >",
    "+ -",
    "* / %",
    "~ ? #",
    "", // Precedence of application
    "", // Precedence of `new`
    // ".",
    ". \\",
  )


object Parser:
  
  type TokLoc = (Stroken, Loc)
  
  type LTL = Ls[TokLoc]
  
  private val MinPrec = 0
  private val NoElsePrec = MinPrec + 1
  
  def verbose =
    // true
    false
  
  private val precOf: Map[Char,Int] =
    charPrecList.zipWithIndex.flatMap {
      case (cs, i) => cs.filterNot(_ === ' ').map(_ -> (i + Keyword.maxPrec.get))
    }.toMap.withDefaultValue(Int.MaxValue)
  
  symbolicIdentifierChars.foreach: c =>
    assert(precOf.contains(c), s"Symbolic character has no precedence: $c")
  
  // * Note: keywords without a specified right precedence are now assumed to have right precedence `CommaPrecNext`
  
  // private val CommaPrec = prec(',')
  private val CommaPrec = 0
  private val CommaPrecNext = CommaPrec + 1
  private val CommaPrecNext2 = CommaPrecNext + 1
  private val SelPrec = precOf('.')
  private val AppPrec = SelPrec - 1
  // * Annotation body precedence: above all keyword infix ops (like `as`, `is`)
  // * but below character-based operators (like `+`, `;`).
  private val AnnotBodyPrec = Keyword.maxPrec.get + 1
  
  final def opCharPrec(opChar: Char): Int = precOf(opChar)
  final def opPrec(opStr: Str): (Int, Int) = opStr match
    case "+." | "-." | "*." =>
      (precOf(opStr.head), precOf(opStr.head))
    case _ if opStr.exists(_.isLetter) =>
      (Keyword.maxPrec.get, Keyword.maxPrec.get)
    case _ =>
      val r = opStr.last
      (precOf(opStr.head), precOf(r) - (if r === ',' || r === ':' then 1 else 0))
  
  type Indent_Curly = Curly.type | Indent.type
  
  type NEWLINE_COMMA = NEWLINE.type | COMMA.type
  
  object KEYWORD:
    def unapply(t: IDENT): Opt[Keyword] = t match
      case IDENT(nme, symb) => Keyword.all.get(nme)
      // case IDENT(nme, symb) => Keyword.all.get(nme).map(_.name)
      // case IDENT(nme, symb) if Keyword.all.contains(nme) => S(nme)
  
  object OP:
    def unapply(t: IDENT): Opt[Str] = t match
      case IDENT(nme, true) if !Keyword.all.contains(nme) => S(nme)
      case _ => N
  
  object ALPHA:
    def unapply(t: Token): Opt[Str] = t match
      case IDENT(nme, false) if !Keyword.all.contains(nme) => S(nme)
      case _ => N
  
  object NOISE:
    def get(ts: Ls[TokLoc]): Ls[TokLoc] = ts match
      case (SPACE, _) :: rest => get(rest)
      case (COMMENT(_), _) :: rest => get(rest)
      case (NEWLINE, _) :: (COMMENT(_), _) :: rest => get(rest)
      case (BRACKETS(Indent, NOISE(Nil)), _) :: rest => get(rest)
      case _ => ts
    def unapply(ts: Ls[TokLoc]): S[Ls[TokLoc]] =
      S(get(ts))
  
  /** Indentation enclosing an entire brace body is layout, including when comments surround it.
    * Nested indentation following an expression must remain: it can be an operand or continuation.
    * Normalize before grammar lookahead so `{\n  + 1\n}` continues its left operand just like `{ + 1 }`. */
  private def bracketContents(br: BRACKETS): LTL =
    def isPadding(t: TokLoc): Bool = t._1 match
      case SPACE | NEWLINE | COMMENT(_) => true
      case _ => false
    @tailrec
    def body(tokens: LTL): LTL = tokens.dropWhile(isPadding) match
      case (BRACKETS(Indent, inner), _) :: rest if rest.forall(isPadding) => body(inner)
      case rest => rest
    // Braces establish a block independently of indentation. Round, square, and angle brackets
    // instead rely on `blockMaybeIndented` seeing the enclosing Indent token to enable newline
    // separators, as in `f(\n  a\n  b\n)`. Removing it here would lose that distinction.
    if br.k is Curly then body(br.contents) else br.contents
  
  /** Grammar patterns inspect the same brace contents that their nested parser will consume. */
  private object Bracketed:
    def unapply(br: BRACKETS): S[BracketKind -> LTL] = S(br.k -> bracketContents(br))
  
  private def isKey(id: IDENT, rest: Ls[TokLoc]): Bool =
    !id.symbolic && rest.match
      case NOISE(IDENT(":", _) -> _ :: _) => true
      case _ => false

  private def startsElseClause(tokens: LTL): Bool = tokens match
    case (id @ KEYWORD(Keyword.`else`), _) :: rest => !isKey(id, rest)
    case _ => false
  
  extension (loc: Loc)
    def showStart: String =
      loc.origin.fph.getLineColAt(loc.spanStart) match
        case (ln, _, col) => s"Ln $ln Col $col"
    def showEnd: String =
      loc.origin.fph.getLineColAt(loc.spanStart) match
        case (ln, _, col) => s"Ln $ln Col $col"
  
  extension (trees: Ls[Tree])
    /** Note that the innermost annotation is the leftmost. */
    def annotate(tree: Tree): Tree = trees.foldLeft(tree):
      case (target, annotation) => Annotated(annotation, target)
  
end Parser
import Parser._

abstract class Parser(
  origin: Origin,
  tokens: Ls[TokLoc],
  rules: ParseRules,
  raiseFun: Diagnostic => Unit,
  val dbg: Bool,
  // fallbackLoc: Opt[Loc], description: Str = "input",
)(using State):
  outer =>
  
  import rules.*
  
  object PrefixRule:
    def unapply(t: IDENT): Opt[(Keyword, ParseRule[Tree])] = t match
      // * the Loc of this Keywrd is added at the call site
      case KEYWORD(kw) => prefixRules.getKwAlt(kw, N).map: subRule =>
        kw -> subRule
      case _ => N
  
  protected def doPrintDbg(msg: => Str): Unit
  protected def printDbg(msg: => Any): Unit =
    doPrintDbg("│ " * this.indent + msg)
  
  protected var indent = 0
  private var _cur: Ls[TokLoc] = preprocessTokens(tokens)

  // Prepending an indented continuation shares the original list as a suffix.
  // Remember its first significant token so skipping spaces and comments cannot
  // jump past the boundary. Further prepends within the continuation share it too.
  private var afterIndent: Opt[LTL] = N

  /** Returns the unconsumed tokens of an indented expression to the enclosing grammar.
    * Only that grammar knows where a clause ends. For example, `else if d then y` can
    * take a following line `else z`, and `else f of y, z` takes both arguments.
    * A comma can separate enclosing items, but a line break inside `rest` cannot. */
  private def prependContinuation(rest: LTL): Unit =
    if rest.nonEmpty then
      val following = cur
      if afterIndent.isEmpty then afterIndent = S(NOISE.get(following))
      cur = rest ::: following
  
  // * The location of the innermost keyword whose right operand this parser is in the middle of parsing,
  // * or `N` when it is not parsing such an operand.
  // * Only `rightOperandOf` sets it, for the time it takes to parse an operand, and only the case of
  // * `exprContImpl` for keywords that start a line reads it, to reject lines that continue that operand alone.
  // * It is part of the parser's state because the methods that parse an operand call each other
  // * from about 75 places (`expr`, `simpleExpr`, `exprCont`, `exprJux`, `parseRule`, `blockOf`),
  // * which would all have to pass it along as a parameter.
  // * A nested parser (see `rec`) starts with `N`: the lines of a bracketed or indented block continue
  // * the expressions of that block, whichever operand the block itself is part of.
  // * Two kinds of operands are not tracked. The right operand of a symbolic operator binds tighter than
  // * every keyword that can start a line, so it does not take such a line, unless the operator stands alone
  // * on its line, in which case its operands are the lines around it. The expression that follows the
  // * first keyword of a statement or one of its clause keywords other than `else` (see `keywordRule`),
  // * as in `return a` or `let x = a`, is the whole expression that the following lines continue:
  // * a line that starts with an infix keyword continues it without error.
  private var rightOperandKeywordLoc: Opt[Loc] = N
  
  /** Parses with `parse` the right operand of a keyword located at `keywordLoc`, such as the
    * consequent of a `then`, the alternative of an `else`, the body of a `=>`, or the arguments of an `of`.
    * A line that starts with an infix keyword at the indentation of the lines before it is expected to
    * continue the whole expression written on these lines. `parse` reports an error for such a line
    * when it continues the operand, which makes the line apply to the end of that expression only:
    * after `and q then x`, the line `and y` would make the consequent `x and y`.
    * Lines indented further than the operand are part of it and continue it without error. */
  private inline def rightOperandOf[A](keywordLoc: Opt[Loc])(inline parse: A): A =
    val enclosing = rightOperandKeywordLoc
    rightOperandKeywordLoc = keywordLoc
    val res = parse
    rightOperandKeywordLoc = enclosing
    res
  
  /** Parses `subRule`, the rule of what follows the keyword `kw` located at `kwLoc`, with precedence `prec`.
    * `kw` starts an expression or a statement, as `if`, `let` and `return` do, or a clause of one, as the
    * `else` of a conditional does. Returns `N` after reporting an error when `subRule` cannot parse the input.
    * What follows an `else` is the right operand of that keyword (see `rightOperandOf`), like the consequent
    * of the `then` before it: after `else if c`, a line `then 2` at the same indentation would continue
    * the alternative `if c` alone, which is an error. This holds for an `else` that starts a line as well. */
  private def keywordRule[A](kw: Keyword, kwLoc: Loc, prec: Int, subRule: ParseRule[A], allowNewlines: Bool)(using Line): Opt[A] =
    if kw is Keyword.`else`
    then rightOperandOf(S(kwLoc))(parseRule(prec, subRule, allowNewlines = allowNewlines))
    else parseRule(prec, subRule, allowNewlines = allowNewlines)
  
  private def preprocessTokens(tokens: Ls[TokLoc]): Ls[TokLoc] =
    // Flat token streams can exceed the JavaScript stack even without nested syntax.
    // Keep nonempty suffixes in reverse order so rebuilding can share unchanged tails.
    def rebuild(prefixes: Ls[Ls[TokLoc]], rest: Ls[TokLoc]): Ls[TokLoc] =
      prefixes.foldLeft(rest): (rest, original) =>
        if rest is original.tail then original
        else original.head :: rest
    @tailrec
    def loop(tokens: Ls[TokLoc], prefixes: Ls[Ls[TokLoc]]): Ls[TokLoc] = tokens match
      case (IDENT("new", false), l1) :: (IDENT("!", true), l2) :: rest =>
        loop(rest, (IDENT("new!", false) -> (l1 ++ l2) :: Nil) :: prefixes)
      case (IDENT("yield", false), l1) :: (IDENT("*", true), l2) :: rest =>
        loop(rest, (IDENT("yield*", false) -> (l1 ++ l2) :: Nil) :: prefixes)
      // * Remove empty indented sections
      case (BRACKETS(Indent, toks), _) :: rest
      if toks.forall:
        case (NEWLINE | SPACE, _) => true
        case _ => false
      =>
        loop(rest, prefixes)
      // * Expands end-of-line suspensions that introduce implied indentation,
      // * skipping NOISE tokens between `...` and NEWLINE (eg `... // hello\n body`)
      // * Note: using `NEWLINE_COMMA` instead of `NEWLINE` causes misparsing of things like `fun foo(..., ...)`
      case (SUSPENSION(true), l0) :: NOISE((NEWLINE, l1) :: rest) =>
        val outerLoc = l0.left ++ rest.lastOption.map(_._2.right)
        val innerLoc = l1.right ++ rest.lastOption.map(_._2.left)
        rebuild(prefixes, BRACKETS(Indent, preprocessTokens(rest))(innerLoc) -> outerLoc :: Nil)
      case _ :: rest =>
        loop(rest, tokens :: prefixes)
      case Nil => rebuild(prefixes, Nil)
    loop(tokens, Nil)
  
  private def wrap[R](args: => Any)(using l: Line, n: Name)(mkRes: => R): R =
    printDbg(s"@ ${n.value}${args match {
      case it: Iterable[_] => it.mkString("(", ",", ")")
      case _: Product => args
      case _ => s"($args)"
    }}    [at syntax/Parser.scala:${l.value}]")
    val res = try
      indent += 1
      mkRes
    finally indent -= 1
    printDbg(s"= $res")
    res
  
  final def rec(tokens: Ls[Stroken -> Loc], fallbackLoc: Opt[Loc], description: Str): Parser =
    new Parser(origin, tokens, rules, raiseFun, dbg
        // , fallbackLoc, description
    ):
      def doPrintDbg(msg: => Str): Unit = outer.printDbg("> " + msg)
  
  def resetCur(newCur: Ls[TokLoc]): Unit =
    _cur = newCur
    // * This reference comparison is the only place that detects the cursor leaving the tokens
    // * returned by `prependContinuation`, so the cursor must land on the list cell that
    // * `afterIndent` holds and must never step over it. Every cursor write goes through
    // * this method and does one of three things: `consume` drops one token; `yeetSpaces`
    // * drops leading noise with `NOISE.get`, which stops at that cell because
    // * `prependContinuation` computes the cell with `NOISE.get` too; and the assignments
    // * to `cur` that push tokens in front of the cursor keep the cell ahead of it.
    // * A cursor write of another kind breaks the check in one of two ways:
    // *  - Dropping several significant tokens at once can step over the cell and leave
    // *    `afterIndent` set. `itemSeparator` then reports a line that follows the boundary
    // *    and moves the cursor back to the boundary, which parses tokens a second time.
    // *  - Restoring an earlier cursor after the cursor reached the cell re-enters the
    // *    returned tokens with `afterIndent` cleared, so misplaced lines go unreported.
    afterIndent match
      case S(rest) if rest is newCur => afterIndent = N
      case _ =>
    // _modifiersCache = ModifierSet.empty
  
  private lazy val lastLoc =
    tokens.lastOption.map(_._2.right)//.orElse(fallbackLoc)
  
  private def summarizeCur =
    Lexer.printTokens(_cur.take(5)) + (if _cur.sizeIs > 5 then "..." else "")
  
  
  private def cur(implicit l: Line, n: Name) =
    if dbg then printDbg(s"? ${n.value}\t\tinspects ${summarizeCur}    [at syntax/Parser.scala:${l.value}]")
    while !_cur.isEmpty && (_cur.head._1 match {
      case COMMENT(_) => true
      case _ => false
    }) do consume
    _cur
  
  private def cur_=(using l: Line, n: Name)(newCur: Ls[TokLoc]) =
    if dbg then printDbg(s"! ${n.value}\t\tresets ${Lexer.printTokens(newCur)}    [at syntax/Parser.scala:${l.value}]")
    resetCur(newCur)
  
  final def consume(implicit l: Line, n: Name): Unit =
    if dbg then printDbg(s"! ${n.value}\t\tconsumes ${Lexer.printTokens(_cur.take(1))}    [at syntax/Parser.scala:${l.value}]")
    resetCur(_cur.tailOption.getOrElse(Nil)) // FIXME throw error if empty?
  
  private def yeetSpaces(using Line, Name): Ls[TokLoc] =
    resetCur(NOISE.get(_cur))
    _cur

  /** Checks the separator after a complete statement or split item. A line returned
    * from a deeper indentation may continue a split with an `else` clause, but cannot
    * start a sibling item here. Skip misplaced lines up to the original block boundary
    * so that error recovery cannot move bindings or control flow into an outer scope.
    * `item` is the statement or split item that the caller parsed last, when there is one:
    * the error for a misplaced line also shows where that item ends. */
  private def itemSeparator(item: Opt[Tree])(using Line, Name): LTL =
    val rest = yeetSpaces
    afterIndent match
      case S(outerTokens) => rest match
        case (NEWLINE, _) :: (line @ ((_, loc) :: _)) if !startsElseClause(line) =>
          // * The location of an item that ends with an error placeholder includes the token that
          // * follows the error, which can be the line break before this line. Such an item ends
          // * where this line starts, so its end would point at the line that the error shows.
          val ending = item.flatMap(_.toLoc) match
            case S(itemLoc) if itemLoc.spanEnd < loc.spanStart =>
              msg"the expression ends here" -> S(itemLoc.right) :: Nil
            case _ => Nil
          err(msg"This line is indented inside an expression that has already ended" -> S(loc) :: ending)
          resetCur(outerTokens)
          outerTokens
        case _ => rest
      case N => rest
  
  
  // final def raise(mkDiag: => Diagnostic)(implicit fe: FoundErr = false): Unit =
  //   if (!foundErr) raiseFun(mkDiag)
  final def raise(mkDiag: => Diagnostic): Unit =
    raiseFun(mkDiag)
  
  private def errExpr =
    Tree.Error().withLoc(cur.headOption.fold(lastLoc)(_._2 |> some))
  private def empty =
    Tree.Empty().withLoc(cur.headOption.fold(lastLoc)(_._2.left |> some))
  
  final def err(msgs: Ls[Message -> Opt[Loc]])(implicit l: Line, n: Name): Unit =
    printDbg(s"Error    [at syntax/Parser.scala:${l.value}]")
    raise(ErrorReport(msgs, source = Diagnostic.Source.Parsing))
  
  
  final def parseAll[R](parser: => R): R =
    val res = parser
    cur match
      case c @ (tk, tkl) :: _ =>
        val (relevantToken, rl) = c.dropWhile(_._1 === SPACE).headOption.getOrElse(tk, tkl)
        err(msg"Expected end of input; found ${relevantToken.describe} instead" -> S(rl) :: Nil)
      case Nil => ()
    res
  
  
  final def concludeWith[R](using l: Line)(f: this.type => R): R =
    wrap(())(concludeWithImpl(f))
  
  final def concludeWithImpl[R](f: this.type => R): R =
    val res = f(this)
    cur.dropWhile(tk => (tk._1 === SPACE || tk._1 === NEWLINE) && { consume; true }) match
      case c @ (tk, tkl) :: _ =>
        val (relevantToken, rl) = c.dropWhile(_._1 === SPACE).headOption.getOrElse(tk, tkl)
        err(msg"Unexpected ${relevantToken.describe} here" -> S(rl) :: Nil)
      case Nil => ()
    printDbg(s"Concluded with $res")
    res
  
  /** Runs `f`, skips the spaces and line breaks that follow what `f` consumed,
    * and returns the result of `f` along with the remaining tokens.
    * Callers put these tokens back in front of their own tokens, so that an enclosing rule parses them.
    * The returned tokens start with a `NEWLINE` when a line break was skipped:
    * the enclosing rule then sees them on a line of their own, as they were written.
    * For instance, an `else` that ends the last line of an indented block continues that line,
    * while an `else` written on the next line starts a line of the enclosing block. */
  final def continueWith[R](f: this.type => R): (R, Ls[TokLoc]) =
    val res = f(this)
    var brokeLine = false
    val rest = cur.dropWhile: tk =>
      (tk._1 === SPACE || tk._1 === NEWLINE) && { if tk._1 === NEWLINE then brokeLine = true; consume; true }
    printDbg(s"Continued with $res, $rest")
    (res, rest match
      case (_, loc) :: _ if brokeLine => (NEWLINE, loc.left) :: rest
      case _ => rest)
  
  /** Parses the statements of a block `br` that a rule accepts in place of an expression,
    * such as the indented consequent of a conditional.
    * The last statement of an indented block may be followed on its line by the `else` of the enclosing
    * conditional, as in the line `x else y` below `if c then`: the tokens from that `else` to the end
    * of the block are left to the enclosing rule.
    * Any other token that the block cannot parse is reported as an error in the block.
    * A curly-brace block always ends at its closing brace. */
  private def expressionBlock(br: BRACKETS): Ls[Tree] =
    val nested = rec(bracketContents(br), S(br.innerLoc), br.describe)
    if br.k is Curly then nested.concludeWith(_.block(allowNewlines = true)) else
      val (body, rest) = nested.continueWith(_.block(allowNewlines = true))
      if startsElseClause(rest) then prependContinuation(rest)
      else nested.concludeWith(_ => ())
      body
  
  
  final def maybeIndented[R](f: (Parser, Bool) => R): R =
    yeetSpaces match
      case (_: NEWLINE_COMMA, l0) :: _ =>
        consume
        while yeetSpaces.headOption.exists(_._1 === NEWLINE) do consume
        cur match
        case Nil =>
        case (tok, loc) :: _ =>
          raise(WarningReport(
            msg"This ${tok.describe} should be indented" -> S(loc) :: 
            msg"since it is a continuation of the new line here" -> S(l0) :: 
            Nil))
        maybeIndented(f)
      // case (br @ BRACKETS(Indent | Curly, toks), _) :: _ =>
      // * Note: not accepting Curly braces here, so as to allow things like `foo({X}, Y)` to parse
      case (br @ Bracketed(Indent, toks), _) :: _ =>
        consume
        rec(toks, S(br.innerLoc), br.describe).concludeWith(f(_, true))
      case _ => f(this, false)
  
  final def blockMaybeIndented: Ls[Tree] =
    maybeIndented((p, i) => p.block(allowNewlines = i))
  
  /** Braces and indentation delimit statements; other brackets contain lists whose
    * newline separators require indentation. Local imports and ordinary brace expressions share this rule. */
  private def bracketedBlock(br: BRACKETS): Ls[Tree] =
    rec(bracketContents(br), S(br.innerLoc), br.describe).concludeWith: p =>
      br.k match
      case _: Indent_Curly => p.block(allowNewlines = true)
      case _ => p.blockMaybeIndented
  
  /** Construct a block whose span includes its explicit braces, even when it is empty.
    * Indentation tokens cover only leading whitespace, so indented blocks use their statements' span. */
  private def locatedBlock(br: BRACKETS, loc: Loc, stmts: Ls[Tree]): Block =
    val block = Block(stmts)
    if br.k is Curly then block.withLoc(S(loc)) else block
  
  
  /* Note on annotation parsing:
      There is currently an inconsistency when parsing annotations that start blocks,
      where the annotatee is parsed with no precedence (because this is done by `block`),
      so that `@Test 2 as Int` at the top level parses as `@Test (2 as Int)`;
      but within a subexpression, it is parsed with precendence AnnotBodyPrec,
      so that, eg, `x is @compile P() as y` parses correctly...
  */
  def annot(id: Ident): Tree =
    val pre = exprCont(id, SelPrec, allowNewlines = false, gobbleSpaces = false)
    cur match
    case (br @ Bracketed(Round, _), loc) :: _ =>
      consume
      val as = bracketedBlock(br)
      App(pre, Tup(as).withLoc(S(loc)))
    case _ => pre
  
  
  def block(allowNewlines: Bool)(using Line): Ls[Tree] = blockOf(prefixRules, Nil, allowNewlines)
  
  def blockOf(rule: ParseRule[Tree], annotations: Ls[Tree], allowNewlines: Bool)(using Line): Ls[Tree] =
    wrap(rule.name, s"allowNewlines = $allowNewlines")(blockOfImpl(rule, annotations, allowNewlines))
  def blockOfImpl(rule: ParseRule[Tree], annotations: Ls[Tree], allowNewlines: Bool): Ls[Tree] =
    // * `last` is the statement that precedes the separator in this block. It is `N` when
    // * no statement precedes it or when an error placeholder stands for that statement.
    def blockContOf(rule: ParseRule[Tree], last: Opt[Tree], annotations: Ls[Tree] = Nil): Ls[Tree] =
      (if allowNewlines then itemSeparator(last) else yeetSpaces) match
        case (COMMA, _) :: _ => consume; blockOf(rule, annotations, allowNewlines)
        case (NEWLINE, _) :: _ if allowNewlines => consume; blockOf(rule, annotations, allowNewlines)
        case _ => Nil
    // Definitions can start with keywords or parentheses as well as identifiers
    // (for example, `this.x = v` and `(obj).x = v` in a `set` block).
    def blockEntry(lhs: Tree): Ls[Tree] =
      val entry = cur match
        case (KEYWORD(Keyword.`=`), _) :: _ =>
          consume
          Def(lhs, expr(CommaPrecNext, allowNewlines = allowNewlines))
        case _ => lhs
      annotations.annotate(entry) :: blockContOf(rule, S(entry))
    cur match
    case Nil => Nil
    case (NEWLINE, _) :: _ if allowNewlines => consume; blockOf(rule, annotations, allowNewlines)
    case (COMMA, _) :: _ => consume; blockOf(rule, annotations, allowNewlines)
    case (SPACE, _) :: _ => consume; blockOf(rule, annotations, allowNewlines)
    case (br @ Bracketed(Indent, toks), _) :: _ =>
      // * Handle indented blocks appearing after comma continuations
      // * (e.g., in multi-line function calls like `tuple(1,\n  2)`)
      consume
      val stmts = rec(toks, S(br.innerLoc), br.describe).concludeWith(_.blockOf(rule, annotations, true))
      stmts ++ blockContOf(rule, stmts.lastOption)
    case (IDENT("@", _), l0) :: (IDENT(id, false), l1) :: _ =>
      consume
      consume
      val a = annot(new Ident(id).withLoc(S(l0 ++ l1)))
      yeetSpaces match
      case Nil =>
        err(
          msg"Expected ${rule.whatComesAfter} ${rule.mkAfterStr}" -> a.toLoc.map(_.right)
          :: msg"found a lone annotation instead" -> a.toLoc
          :: Nil
        )
        errExpr :: Nil
      case _ =>
        blockOf(rule, a :: annotations, allowNewlines = allowNewlines)
    case (tok @ (id: IDENT), loc) :: rest if id.name =/= ":" && id.name =/= "=" && !isKey(id, rest) =>
      Keyword.all.get(id.name) match
      case S(kw) =>
        consume
        rule.getKwAlt(kw, S(loc)) match
        case S(subRule) =>
          yeetSpaces match
          case (tok @ Bracketed(_: Indent_Curly, toks), loc) :: _ if subRule.blkAlt.isEmpty =>
            consume
            val blk = rec(toks, S(tok.innerLoc), tok.describe).concludeWith(_.blockOf(subRule, Nil, allowNewlines)) // FIXME allowNewlines?
            if blk.isEmpty then
              err(msg"Expected ${subRule.whatComesAfter} ${subRule.mkAfterStr}; found end of block instead" -> S(loc) :: Nil)
              errExpr
            blk.map(annotations.annotate) ::: blockContOf(rule, blk.lastOption)
          case _ =>
            val p = kw.rightPrec.getOrElse(CommaPrecNext)
            val res = keywordRule(kw, loc, p, subRule, allowNewlines = allowNewlines).getOrElse(errExpr)
            blockEntry(exprCont(res, CommaPrecNext, allowNewlines = allowNewlines))
        case N =>
          
          // TODO dedup this common-looking logic:
          
          rule.exprAlt match
          case S(exprAlt) =>
            yeetSpaces match
            case (br @ Bracketed(_: Indent_Curly, toks), _) :: _ =>
              consume
              prefixRules.getKwAlt(kw, S(loc)) match
              case S(subRule) if subRule.blkAlt.isEmpty =>
                val stmts = rec(toks, S(br.innerLoc), br.describe).concludeWith { p =>
                  p.blockOf(subRule.map(e => parseRule(CommaPrecNext, exprAlt.rest, allowNewlines = allowNewlines).map(res => exprAlt.k(e, res)).getOrElse(errExpr)), annotations, allowNewlines)
                }
                stmts ++ blockContOf(rule, stmts.lastOption)
              case _ =>
                // * The keyword cannot start an expression, as in `\{ ... }` (`\` being an infix-only keyword)
                err(msg"Expected ${rule.whatComesAfter} ${rule.mkAfterStr}; found '${kw.name}' keyword instead" -> S(loc) :: Nil)
                annotations.annotate(errExpr) :: blockContOf(rule, N)
            case _ =>
              prefixRules.getKwAlt(kw, S(loc)) match
              case S(subRule) =>
                val e = exprCont(keywordRule(kw, loc, CommaPrecNext, subRule, allowNewlines = allowNewlines)
                  .getOrElse(errExpr), CommaPrecNext, allowNewlines = allowNewlines)
                blockEntry(parseRule(CommaPrecNext, exprAlt.rest, allowNewlines = allowNewlines).map(res => exprAlt.k(e, res)).getOrElse(errExpr))
              case N =>
                // TODO dedup?
                err(msg"Expected ${rule.whatComesAfter} ${rule.mkAfterStr}; found ${tok.describe} instead" -> S(loc) :: Nil)
                annotations.annotate(errExpr) :: blockContOf(rule, N)
          case N =>
            err(msg"Expected ${rule.whatComesAfter} ${rule.mkAfterStr}; found ${tok.describe} instead" -> S(loc) :: Nil)
            annotations.annotate(errExpr) :: blockContOf(rule, N)
      case N =>
        blockEntry(tryParseExp(CommaPrecNext, tok, loc, rule, allowNewlines = allowNewlines).getOrElse(errExpr))
    case (tok, loc) :: _ =>
      blockEntry(tryParseExp(CommaPrecNext, tok, loc, rule, allowNewlines = allowNewlines).getOrElse(errExpr))
  
  
  private def tryParseExp[A](prec: Int, tok: Token, loc: Loc, rule: ParseRule[A], allowNewlines: Bool): Opt[A] =
    rule.exprAlt match
      case S(exprAlt) =>
        val e = simpleExpr(prec, allowNewlines = allowNewlines)
        if verbose then printDbg("$ proceed with rule: " + exprAlt)
        parseRule(prec, exprAlt.rest, allowNewlines = allowNewlines).map(res => exprAlt.k(e, res))
      case N =>
        rule.emptyAlt match
        case S(res) =>
          S(res())
        case N =>
          err(msg"Expected ${rule.whatComesAfter} ${rule.mkAfterStr}; found ${tok.describe} instead" -> S(loc) :: Nil)
          N
  
  
  /** A block closes its expression unless the grammar admits the next infix keyword.
   *  Once admitted, use normal infix parsing for operand precedence and indentation: an
   *  indented clause can finish before the enclosing rule consumes a dedented `else`.
   *  Explicit braces around clauses instead enclose both the infix and the rest of the rule. */
  private def blockContinuation[A](block: Tree, prec: Int, infixes: Set[Keyword], rest: ParseRule[A]): Opt[(Tree, A)] =
    def startsInfix(toks: Ls[TokLoc]): Bool = toks match
      case (KEYWORD(kw), _) :: _ => infixes.contains(kw)
      case _ => false
    yeetSpaces match
      case (br @ BRACKETS(Curly, toks), _) :: _ if startsInfix(toks) =>
        consume
        rec(toks, S(br.innerLoc), br.describe)
          .concludeWith(_.blockContinuation(block, prec, infixes, rest))
      case _ =>
        val continued = yeetSpaces match
          // Leave the separator for exprCont so that a clause following a block condition
          // gets the same right-operand check as one following an ordinary condition.
          case (_: NEWLINE_COMMA, _) :: (KEYWORD(kw), _) :: _
          if infixes.contains(kw) && kw.canStartInfixOnNewLine =>
            exprCont(block, prec, allowNewlines = true)
          case (br @ BRACKETS(Indent, toks), _) :: _ if startsInfix(toks) =>
            consume
            indentedExprCont(br, block, prec, allowNewlines = true)
          case toks if startsInfix(toks) => exprCont(block, prec, allowNewlines = true)
          case _ => block
        parseRule(prec, rest, allowNewlines = true).map(continued -> _)
  
  
  /** A result of None means there was an error (already reported) and nothing could be parsed. */
  def parseRule[A](prec: Int, rule: ParseRule[A], allowNewlines: Bool)(using Line): Opt[A] =
    wrap(prec, rule, s"allowNewlines = $allowNewlines")(parseRuleImpl(prec, rule, allowNewlines = allowNewlines))
  def parseRuleImpl[A](prec: Int, rule: ParseRule[A], allowNewlines: Bool): Opt[A] =
    def tryEmpty(tok: Token, loc: Loc) = rule.emptyAlt match
      case S(res) => S(res())
      case N =>
        consume
        err(msg"Expected ${rule.whatComesAfter} ${rule.mkAfterStr}; found ${tok.describe} instead" -> S(loc) :: Nil)
        N
    yeetSpaces match
    // case (tok @ (id: IDENT), loc) :: _ if Keyword.all.get(id.name).exists(_.leftPrecOrMin < prec) =>
    //   printDbg(s"Precedence of $id < $prec")
    //   // TODO dedup with "nil" case below?
    //   rule.emptyAlt match
    //     case S(res) =>
    //       S(res)
    //     case N =>
    //      err((msg"Expected ${rule.whatComesAfter} ${rule.mkAfterStr}; found end of phrase instead" -> S(loc.left) :: Nil)
    //       N
    case (tok @ (id: IDENT), loc) :: rest if isKey(id, rest) =>
      tryParseExp(prec, tok, loc, rule, allowNewlines = allowNewlines)
    case (tok @ (id: IDENT), loc) :: _ =>
      Keyword.all.get(id.name) match
      case S(Keyword.`:`) | N =>
        // encountering `:` should lead to parsing an expr (likely a pun)
        tryParseExp(prec, tok, loc, rule, allowNewlines = allowNewlines)
      case S(Keyword.`=`) if rule.exprAlt.isDefined && !rule.kwAlts.contains("=") =>
        // A leading `=x` is a pun; an expected `=` still separates a binding's head and RHS.
        tryParseExp(prec, tok, loc, rule, allowNewlines = allowNewlines)
      case S(kw) =>
        rule.getKwAlt(kw, S(loc)) match
        case S(subRule) =>
          if verbose then printDbg(s"$$ proceed with rule: ${subRule.name}")
          consume
          yeetSpaces match
          case (tok @ Bracketed(_: Indent_Curly, toks), loc) :: _ if subRule.blkAlt.isEmpty =>
            consume
            rec(toks, S(tok.innerLoc), tok.describe)
              .concludeWith(_.parseRule(kw.rightPrec.getOrElse(CommaPrecNext), subRule, allowNewlines = true))
          case _ =>
            keywordRule(kw, loc, kw.rightPrec.getOrElse(CommaPrecNext), subRule, allowNewlines = allowNewlines)
        case N =>
          if verbose then printDbg(s"$$ cannot find a rule starting with: ${id.name}")
          rule.exprAlt match
          case S(exprAlt) =>
            consume
            prefixRules.getKwAlt(kw, S(loc)) match
            case S(subRule) =>
              val e = yeetSpaces match
                case (br @ Bracketed(_: Indent_Curly, toks), _brLoc) :: _
                if subRule.blkAlt.isEmpty && (subRule.kwAlts.nonEmpty || subRule.exprAlt.isDefined) =>
                  // * Enter this indented block to parse the continuation of a prefix keyword,
                  // * but only when the subrule doesn't already have its own block handler (`blkAlt.isEmpty`)
                  // * and has keyword or expression alternatives to parse (`kwAlts.nonEmpty || exprAlt.isDefined`).
                  // * This skips block entry for keywords registered via `singleKw` (e.g., `true`, `false`,
                  // * `undefined`, `null`, `this`) whose continuation rule is end-only — they produce a
                  // * `ParseRule(end(v))` with no `kwAlts`, no `exprAlt`, and no `blkAlt`.
                  // * Without this guard, `if true` followed by an indented `then`/`else` would consume the
                  // * block trying to parse `true`'s empty continuation, losing the `then`/`else` tokens.
                  consume
                  val blk = rec(toks, S(br.innerLoc), br.describe)
                    .concludeWith(_.blockOf(subRule, Nil, allowNewlines = true))
                  val tree = blk match
                    case Nil =>
                      err(msg"Expected ${subRule.whatComesAfter} ${subRule.mkAfterStr}; found empty block instead"
                        -> S(_brLoc) :: Nil)
                      errExpr
                    case single :: Nil => single
                    case multiple => Block(multiple)
                  exprCont(tree, prec, allowNewlines = allowNewlines)
                case _ =>
                  exprCont(
                    keywordRule(kw, loc, kw.rightPrecOrMin, subRule, allowNewlines = allowNewlines)
                      .getOrElse(errExpr), prec, allowNewlines = allowNewlines)
              parseRule(prec, exprAlt.rest, allowNewlines = allowNewlines).map(res => exprAlt.k(e, res))
            case N =>
              tryEmpty(tok, loc)
          case N =>
            tryEmpty(tok, loc)
    // Expected clause keywords continue this rule even when newline-separated list items
    // are disabled, as for an indented `else` inside parentheses.
    case (tok @ (_: NEWLINE_COMMA), l0) :: (id: IDENT, l1) :: _ if rule.kwAlts.contains(id.name) =>
      consume
      parseRule(prec, rule, allowNewlines = allowNewlines)
    case (tok @ (_: NEWLINE_COMMA), l0) :: _ =>
      // TODO(cur)
      rule.emptyAlt match
        case S(res) => S(res())
        case N =>
          //err((msg"Expected ${rule.whatComesAfter} ${rule.mkAfterStr}; found ${tok.describe} instead" -> lastLoc :: Nil)
          err(msg"Expected ${rule.whatComesAfter} ${rule.mkAfterStr}; found ${tok.describe} instead" -> S(l0) :: Nil)
          N
    case (br @ Bracketed(_: Indent_Curly, toks), loc) :: _ =>
      // rule.blkAlt match
      //   case S(res) => S(res)
      //   case N =>
      //    err((msg"Expected ${rule.whatComesAfter} ${rule.mkAfterStr}; found ${tok.describe} instead" -> lastLoc :: Nil)
      //     N
      
      if verbose then printDbg("$ found an indented" + (toks match
        case (_, loc) :: tail =>
          val lastLoc = tail.lastOption.map(_._2).getOrElse(loc)
          s" block from ${loc.showStart} to ${lastLoc.showEnd}"
        case Nil => "empty block"))
      rule.blkAlt match
        case S(exprAlt) =>
          consume
          if verbose then printDbg("$ found blockAlt; proceed with block")
          val stmts = expressionBlock(br)
          val e = locatedBlock(br, loc, stmts)
          blockContinuation(e, prec, exprAlt.infixes, exprAlt.rest).map(exprAlt.k.tupled)
        case N =>
          
          if verbose then printDbg("$ no blockAlt; proceed with rule")
          
          val continue = toks.headOption match
            case S(LITVAL(_) -> _) => true
            case S(IDENT(nme, symb) -> _) =>
              Keyword.all.contains(nme) && (
                  rule.kwAlts.contains(nme)
                  || prefixRules.kwAlts.contains(nme) && rule.exprAlt.nonEmpty
              ) || rule.exprAlt.nonEmpty
            case _ => false
            
          if continue then
            consume
            // The block delimits the continuation, whose clauses may span multiple lines.
            rec(toks, S(br.innerLoc), br.describe).concludeWith(_.parseRule(prec, rule, allowNewlines = true))
          else tryEmpty(br, loc)
          
    case (tok, loc) :: _ =>
      if verbose then printDbg("$ treat as an expression: " + tok.describe)
      tryParseExp(prec, tok, loc, rule, allowNewlines = false)
    case Nil =>
      rule.emptyAlt match
        case S(res) =>
          S(res())
        case N =>
          err(msg"Expected ${rule.whatComesAfter} ${rule.mkAfterStr}; found end of input instead" -> lastLoc :: Nil)
          N
  
  
  // TODO refactor? This is only used for quotes, which should parse like normal code
  final def bindings(acc: Ls[Tree -> Tree]): Ls[Tree -> Tree] = 
    cur match
      case (SPACE, _) :: _ =>
        consume
        bindings(acc)
      case (_: NEWLINE_COMMA, _) :: _ => // TODO: | ...
        acc.reverse
      case (IDENT(nme, symb), l0) :: _ =>
        consume
        yeetSpaces match
          case (IDENT("=", _), l1) :: _ => consume
          case (tk, l1) :: _ =>
            err(msg"Expected `=` after ${nme}; found ${tk.toString} instead" -> S(l1) :: Nil)
          case _ => die
        val rhs = simpleExprImpl(0, allowNewlines = true)
        val v = Tree.Ident(nme).withLoc(S(l0))
        cur match
          case (COMMA, l1) :: _ =>
            consume
            bindings((v -> rhs) :: acc)
          case _ =>
            ((v -> rhs) :: acc).reverse
      case _ =>
        Nil
  
  
  def expr(prec: Int, allowNewlines: Bool)(using Line): Tree =
    val res = parseRule(prec,
        prefixRulesAllowIndentedBlock,
        allowNewlines = allowNewlines
      ).getOrElse(errExpr) // * a `None` result means an alread-reported error
    exprCont(res, prec, allowNewlines = allowNewlines)
  
  def simpleExpr(prec: Int, allowNewlines: Bool)(using Line): Tree =
    wrap(prec)(simpleExprImpl(prec, allowNewlines = allowNewlines))
  
  /** A complete parenthesized RHS with multiple expressions supplies an infix operator's arguments.
    * Inspect it after parsing at the operator's right precedence: in `a + (b) * c`,
    * the parentheses still group part of the operand, and multiplication stays inside the RHS.
    * Single-expression parentheses retain their grouping, including legacy implicit-lambda boundaries.
    * Curly blocks, nested parentheses, and the unit literal `()` remain single arguments. */
  private def operatorArgs(rhs: Tree): Ls[Tree] = rhs match
    case Bra(Round, Block(args)) => args
    case _ => rhs :: Nil
  
  def simpleExprImpl(prec: Int, allowNewlines: Bool): Tree =
    yeetSpaces match
    case (IDENT("=", _), l0) :: (IDENT(nme, false), l1) :: rest =>
      consume
      consume
      Pun(true, new Ident(nme).withLoc(S(l1)))
    case (IDENT(":", _), l0) :: (IDENT(nme, false), l1) :: rest =>
      consume
      consume
      Pun(false, new Ident(nme).withLoc(S(l1)))
    case (IDENT("@", _), l0) :: (IDENT(id, false), l1) :: _ =>
      consume
      consume
      val a = annot(new Ident(id).withLoc(S(l0 ++ l1)))
      exprCont(
        Annotated(a, expr(AnnotBodyPrec, allowNewlines = allowNewlines)),
        prec, allowNewlines = allowNewlines)
    case (ESC_IDENT(name), loc) :: _ =>
      consume
      val id = Tree.Ident(name).withLoc(S(loc))
      exprCont(id, prec, allowNewlines = true)
    case (tok @ IDENT(nme, _), loc) :: rest if isKey(tok, rest) =>
      consume
      exprCont(Tree.Ident(nme).withLoc(S(loc)), prec, allowNewlines = allowNewlines)
    case (IDENT(nme, symb), loc) :: _ =>
      Keyword.all.get(nme) match
      case S(kw) => // * Expressions starting with keywords should be handled in parseRule
        // * I guess this case is not really supposed to ever be reached (?)
        err(msg"Unexpected ${kw.toString} in this position" -> S(loc) :: Nil)
        errExpr
      case N =>
        consume
        val id = new Tree.Ident(nme).withLoc(S(loc))
        if symb &&
          // * An operator identifier behaves like a normal identifier
          // * when followed by argument lists, selections, and expression delimiters.
          // * In particular, `op(args)`, `op[T](args)`, and `op \ arg` are normal applications.
          // * Curly and indented blocks instead supply a single prefix operand, including when they
          // * start with an operator that would otherwise continue the operator value as an infix split. */
          yeetSpaces.match
          case (KEYWORD(Keyword.`else` | Keyword.`in` | Keyword.`finally`), _) :: _ => false
          case (KEYWORD(kw), _) :: _ => prefixRules.kwAlts.contains(kw.name)
          case (IDENT(_, _) | ESC_IDENT(_) | LITVAL(_) | QUOTE | SUSPENSION(_), _) :: _ => true
          case (Bracketed(_: Indent_Curly, _), _) :: _ => true
          case _ => false
        then
          val rhs = expr(opPrec(nme)._2, allowNewlines = allowNewlines)
          exprCont(PrefixOpApp(id, rhs), prec, allowNewlines = allowNewlines)
        else exprCont(id, prec, allowNewlines = allowNewlines)
    case (LITVAL(lit), loc) :: _ =>
      consume
      exprCont(lit.asTree.withLoc(S(loc)), prec, allowNewlines = allowNewlines)
    case (br @ Bracketed(bk @ (Round | Curly | Square), _), loc) :: _ =>
      consume
      val ps = bracketedBlock(br)
      yeetSpaces match
        case (QUOTE, l) :: (KEYWORD(kw @ (Keyword.`=>` | Keyword.`->`)), l0) :: _ =>
            consume
            consume
            val arrow = new Keywrd(kw).withLoc(S(l0))
            val rhs = effectfulRhs(arrow, allowNewlines = allowNewlines)
            val lhs = bk match
              case Round => Tup(ps)
              case Curly => Bra(Curly, Block(ps))
              case Square => TyTup(ps)
            exprCont(
              Quoted(InfixApp(lhs, arrow, Unquoted(rhs)).withLoc(S(loc))).withLoc(S(l ++ loc)),
              prec, allowNewlines = allowNewlines)
        case (KEYWORD(kw @ (Keyword.`=>` | Keyword.`->`)), l0) :: _
        if kw.leftPrecOrMin > prec =>
          consume
          val arrow = new Keywrd(kw).withLoc(S(l0))
          val rhs = effectfulRhs(arrow, allowNewlines = allowNewlines)
          val lhs = bk match
            case Round => Tup(ps)
            case Curly => ???
            case Square => TyTup(ps)
          val res = InfixApp(lhs.withLoc(S(loc)), arrow, rhs)
          exprCont(res, prec, allowNewlines = allowNewlines)
        case _ =>
          val sts = ps
          val res = bk match
            case Square => Tup(sts).withLoc(S(loc))
            case Round => sts match
              case Nil => Unt().withLoc(S(loc))
              case e :: Nil => Bra(Round, e).withLoc(S(loc))
              case es => Bra(Round, Block(es).withLoc(S(loc)))
            case Curly => Bra(Curly, Block(ps))
          exprCont(res, prec, allowNewlines = allowNewlines)
    case (QUOTE, loc) :: _ =>
      consume
      cur match
        case (IDENT("let", _), l0) :: _ =>
          consume
          val bs = bindings(Nil)
          val body = yeetSpaces match
            case (QUOTE, l1) :: (IDENT("in", _), l2) :: _ =>
              consume
              consume
              simpleExpr(0, allowNewlines = false)
            case (tk, loc) :: _ =>
              err(msg"Expected an expression; found ${tk.toString} instead" -> S(loc) :: Nil)
              errExpr
            case Nil =>
              err(msg"Expected '`in'; found end of input instead" -> lastLoc :: Nil)
              errExpr
          bs.foldRight(body):
            case ((v, r), acc) => Quoted(LetLike(new Keywrd(`let`).withLoc(S(l0)), v, S(Unquoted(r)), S(Unquoted(acc))))
        case (IDENT("if", _), l0) :: _ =>
          consume
          // A quoted conditional is parsed as a complete conditional expression, independently
          // of the precedence of the context in which the quote occurs. In particular, a quoted
          // conditional used as a lambda RHS must still consume its `then` branch.
          val term = simpleExprImpl(Keyword.`if`.rightPrecOrMin, allowNewlines = false)
          yeetSpaces match
            case (IDENT("else", _), l1) :: _ =>
              consume
              val ele = rightOperandOf(S(l1))(simpleExprImpl(prec, allowNewlines = false))
              term match
                case InfixApp(lhs, kw @ Keywrd(Keyword.`then`), rhs) =>
                  Quoted(IfLike(new Keywrd(Keyword.`if`).withLoc(S(l0)), Block(
                    InfixApp(Unquoted(lhs), kw, Unquoted(rhs)) ::
                      PrefixApp(new Keywrd(Keyword.`else`).withLoc(S(l1)), Unquoted(ele)) :: Nil
                  )))
                case tk =>
                  err(msg"Expected '`in'; found ${tk.toString} instead" -> tk.toLoc :: Nil)
                  errExpr
            case (tk, loc) :: _ =>
              err(msg"Expected 'else'; found ${tk.toString} instead" -> S(loc) :: Nil)
              errExpr
            case Nil =>
              err(msg"Expected 'else'; found end of input instead" -> lastLoc :: Nil)
              errExpr
        case (IDENT(nme, symb), loc) :: _ =>
          consume
          val res =
            if nme === "true" then Tree.BoolLit(true) else if nme === "false" then Tree.BoolLit(false) else Tree.Ident(nme)
          exprCont(Tree.Quoted(res.withLoc(S(loc))), prec, allowNewlines = false)
        case (LITVAL(lit), l0) :: _ =>
          consume
          exprCont(Tree.Quoted(lit.asTree.withLoc(S(l0))), prec, allowNewlines = false)
        case _ => unsupportedQuote(S(loc))
    case (Bracketed(_: Indent_Curly, _), loc) :: _ =>
      err(msg"Expected an expression; found block instead" -> lastLoc :: Nil)
      errExpr
    case (SUSPENSION(dotDotDot), loc) :: _ =>
      consume
      val bod = yeetSpaces match
        case Nil | (COMMA, _) :: _ => N
        case _ => S(expr(prec, allowNewlines = allowNewlines))
      val kw = if dotDotDot 
        then new Keywrd(Keyword.`...`) 
        else new Keywrd(Keyword.`..`)
      Spread(kw.withLoc(S(loc)), bod)
    // case (NEWLINE, loc) :: _ => // this seems to never be reached
    //   raise(WarningReport(msg"???" -> S(loc) :: Nil))
    //   consume
    //   simpleExprImpl(prec)
    case (SELECT(name = nme, dynamic = false), loc) :: _ =>
      consume
      exprCont(Tree.Sel(Tree.Empty(), new Ident(nme).withLoc(S(loc))), prec, allowNewlines = false) // TODO: use a new tree ctor
    case (tok, loc) :: _ =>
      err(msg"Expected an expression; found ${tok.describe} instead" -> S(loc) :: Nil)
      errExpr
    case Nil =>
      err(msg"Expected an expression; found end of input instead" -> lastLoc :: Nil)
      errExpr
  
  
  private def unsupportedQuote(loc: Opt[Loc]) =
    err(msg"This quote syntax is not supported yet" -> loc :: Nil)
    errExpr
  
  
  // Parentheses around the parameters delimit only the left side of the arrow.
  // Both forms of the parameter list leave the body in the enclosing layout.
  private def effectfulRhs(arrow: Keywrd[Keyword.`=>`.type | Keyword.`->`.type], allowNewlines: Bool)(using Line): Tree =
    rightOperandOf(arrow.toLoc):
      val prec = arrow.kw.rightPrecOrMin
      yeetSpaces match
        case (br @ Bracketed(Curly, toks), loc) :: _ =>
          consume
          val eff = rec(toks, S(loc), "effect type").concludeWith(_.expr(0, allowNewlines = allowNewlines))
          Effectful(eff, expr(prec, allowNewlines = allowNewlines))
        case _ => expr(prec, allowNewlines = allowNewlines)
        // case _ => Block.mk(blockMaybeIndented)
  
  
  def split(using Line): Ls[Tree] = wrap("")(splitItem(Nil).reverse)
  
  @tailrec final private def splitItem(acc: Ls[Tree]): Ls[Tree] =
    val item = wrap(s"index = ${acc.size + 1}"):
      cur match // `true | false | Tree`
      case Nil => false
      case (_: NEWLINE_COMMA | SPACE, _) :: _ => consume; true
      // * Items are parsed with `CommaPrecNext` so that commas separate them (see below),
      // * as in `x \ { key: "A", value: 1 }`, instead of being reported as unexpected.
      case _ => expr(CommaPrecNext, allowNewlines = false)
    item match
      case true => splitItem(acc) // continue
      case false => printDbg(s"! end of split"); acc // break
      case e: Tree => // needs further inspection
        itemSeparator(S(e)) match
        case (_: NEWLINE_COMMA, _) :: _ =>
          consume; splitItem(e :: acc)
        case _ => printDbg(s"! end of split"); e :: acc
  
  
  /** Parse an operator split (block of lines starting by an operator).
   *  TODO: parse let bindings
   */
  def opSplit(lhs: Tree, splittingOpLoc: Loc, prec: Int)(using Line): Tree =
    wrap((lhs, splittingOpLoc, prec))(opSplitImpl(lhs, splittingOpLoc, prec, Nil))
  def opSplitImpl(lhs: Tree, splittingOpLoc: Loc, prec: Int, acc: Ls[Tree]): Tree =
    def finishBranch(e: Tree): Tree =
      // * `prec` is the precedence that the left-hand side of the split was parsed with. It also bounds
      // * the branch `e`, which therefore stops before an infix keyword that binds more loosely:
      // * in `x is Box(v) and v` followed by the indented line `> 0 and ok then a`, the branch `> 0`
      // * is parsed as part of the right operand of the first `and` and stops before the second one.
      // * Continue the branch like an item of an operand split (see `splitItem`), including when
      // * the keyword starts the next line. Keep the original precedence for symbolic operators
      // * and for chains of `\`, whose newline precedence differs from their inline precedence.
      val continues = yeetSpaces match
        case (KEYWORD(kw), _) :: _ => infixRules.kwAlts.contains(kw.name)
        case (NEWLINE, _) :: (KEYWORD(kw), _) :: _ =>
          kw.leftPrecOrMin <= prec && kw.canStartInfixOnNewLine && infixRules.kwAlts.contains(kw.name)
        case (Bracketed(_: Indent_Curly, (KEYWORD(kw), _) :: _), _) :: _ => infixRules.kwAlts.contains(kw.name)
        case _ => false
      if continues then exprCont(e, CommaPrecNext, allowNewlines = false) else e
    val newAcc = yeetSpaces match
      case (PrefixRule(kw, rule), loc) :: _ =>
        consume
        val e = keywordRule(kw, loc, kw.rightPrecOrMin, rule.map(_.withLoc(S(loc))), allowNewlines = true).getOrElse(errExpr)
        finishBranch(e) :: acc
      case _ => exprCont(SplitPoint(), prec, allowNewlines = false) match
        case SplitPoint() => acc // * Note: nothing was parsed!
        case e => finishBranch(e) :: acc
    itemSeparator(newAcc.headOption) match
    case Nil => OpSplit(lhs, newAcc.reverse)
    case (_: NEWLINE_COMMA, l0) :: _ =>
      consume
      opSplitImpl(lhs, splittingOpLoc, prec, newAcc)
    case (SELECT(nme, dyn), l0) :: rest =>
      assert(SelPrec <= prec)
      ??? // TODO?
    // Symbolic keywords such as `|` have keyword precedence and go through the
    // branch continuation above. Only ordinary operators obey opPrec here.
    case (OP(op), l0) :: rest =>
      assert(opPrec(op)._1 <= prec)
      if rest.collectFirst{ case (_: NEWLINE_COMMA | IDENT("then", false), _) => }.isEmpty // TODO dedup
      then
        // * The operator ends the split and is left for the caller to parse;
        // * note that the item parsed on this line must be kept (hence `newAcc`, not `acc`)
        OpSplit(lhs, newAcc.reverse)
      else
        err(
          msg"Operator cannot be used inside this operator split" -> S(l0) ::
          msg"as it has lower precedence than the splitting operator here" -> S(splittingOpLoc) ::
          Nil)
        val rhs = expr(opPrec(op)._2, allowNewlines = false)
        opSplitImpl(OpApp(lhs, Ident(op).withLoc(S(l0)), rhs :: Nil), splittingOpLoc, prec, newAcc)
    case (tok, loc) :: _ => // TODO indented op block
      err(msg"Unexpected ${tok.describe} in this operator split inner position" -> S(loc)::
          msg"Note: the operator split starts here" -> S(splittingOpLoc)
          :: Nil)
      OpSplit(lhs, newAcc reverse_::: errExpr :: Nil)
  
  
  /** If a block starting with token `tok` is an operator split continuing the preceding expression
   *  (as in `foo { + 1 }`, `foo { .bar }`, or `foo { as T }`, or their indented equivalents),
   *  returns the left precedence of that operator, which determines what the block applies to.
   * To avoid `Some` wrapper allocations, we return `Int.MinValue` when this is not applicable,
   * which is also what `Keyword.leftPrecOrMin` returns for keywords that cannot continue an expression.
   * Note that the sentinel must not be greater than any precedence `prec` that callers compare it with
   * using `opSplitLeftPrec(tok) > prec`, and `prec` itself can be `Int.MinValue`:
   * for instance, the head of `declare class A { fun f: Int }` is parsed with the right precedence of `class`,
   * which is `Int.MinValue` (see `Keyword.rightPrecOrMin`). A sentinel like -1 would then make the body
   * `{ fun f: Int }` be parsed as an operator split instead of as a refinement of `A`. */
  private def opSplitLeftPrec(tok: Stroken): Int = tok match
    // An annotation may be the first member of a class/record body.
    case IDENT("@", _) => Int.MinValue
    case SELECT(_, _) => SelPrec
    case id @ (IDENT(_, true) | KEYWORD(_: Keyword.InfixSplittable)) => id match
      case KEYWORD(Keyword.`of`) => AppPrec
      case KEYWORD(kw) => kw.leftPrecOrMin
      case _ => opPrec(id.name)._1
    case _ => Int.MinValue
  
  /** The left precedence of keyword `kw` when it starts a new line continuing the preceding expression.
   *  Like symbolic operators starting new lines (see `exprContImpl`), `\` only continues expressions
   *  parsed at the top level (`prec <= NoElsePrec`), so that `f` followed by lines `\ a` and `\ b`
   *  means `(f \ a) \ b`, rather than `f \ (a \ b)`: the argument `a` does not extend to the next line,
   *  even when it ends with an operand parsed with a lower precedence, as in `\ key: a`.
   *  (Indented chains of `\` are parsed as operator splits, as `\` is `InfixSplittable`.) */
  private def newlineLeftPrec(kw: Keyword): Int =
    if kw is Keyword.backslash then NoElsePrec + 1 else kw.leftPrecOrMin
  
  // The lexer leaves a space between the colon and the operand of
  // `{ : T }`. An adjacent identifier starts a field pun, as in the
  // prefix expression `{:field}`, even after a constructor pattern.
  private def startsFieldPun(toks: Ls[TokLoc]): Bool = toks match
    case (IDENT(":", _), _) :: (IDENT(_, false), _) :: _ => true
    case _ => false

  /** Whether a block starting with `toks` continues the preceding expression with an infix operator,
   *  as in `foo { + 1 }`, `foo { .bar }`, `foo { as T }`, or `foo { and bar }`.
   *  Such blocks are handled by the corresponding cases of `exprContImpl`
   *  and should never be parsed as refinements. */
  private def startsInfixCont(toks: Ls[TokLoc]): Bool = toks match
    case _ if startsFieldPun(toks) => false
    case (tok, _) :: _ => opSplitLeftPrec(tok) > Int.MinValue || tok.match
      case KEYWORD(kw) => infixRules.kwAlts.contains(kw.name)
      case _ => false
    case Nil => false
  
  /** Parses a curly-brace block `br` that continues the preceding expression with an infix operator,
   *  as in `acc { + 1 }`, `acc { as T }`, or `acc { == 0 then a, == 1 then b }`.
   *  Unlike an indented block, which merely continues the current line,
   *  curly braces explicitly delimit the continuation: `acc { op ... }` is understood as `(acc op ...)`.
   *  So the block's contents must be parsed entirely within the braces
   *  and must never be spliced back into the enclosing token stream
   *  (doing so used to make `42 { + 1 } * 2` parse as `42 + 1 * 2`).
   *  `start` parses the beginning of the block (e.g., an operator split, or nothing),
   *  and whatever remains in the block is then parsed as a continuation of that, with minimal precedence. */
  private def closedCurlyCont(br: BRACKETS, prec: Int, allowNewlines: Bool)(start: Parser => Tree)(using Line): Tree =
    val res = rec(bracketContents(br), S(br.innerLoc), "operator block").concludeWith: r =>
      r.exprCont(start(r), MinPrec, allowNewlines = true)
    exprCont(res, prec, allowNewlines = allowNewlines)
  
  
  /** Indentation continues the current expression; unconsumed clauses belong to the enclosing rule. */
  private def indentedExprCont(br: BRACKETS, acc: Tree, prec: Int, allowNewlines: Bool): Tree =
    val (res, rest) = rec(br.contents, S(br.innerLoc), br.describe).continueWith:
      _.exprCont(acc, prec, allowNewlines = true)
    prependContinuation(rest)
    exprCont(res, prec, allowNewlines = allowNewlines)
  
  
  /** `gobbleSpaces` is currently only used to prevent `@foo (2 + 2)` from parsing as `@foo(2 + 2) ...` */
  final def exprCont(acc: Tree, prec: Int, allowNewlines: Bool, gobbleSpaces: Bool = true)(using Line): Tree =
    wrap(prec, s"`$acc`", allowNewlines)(exprContImpl(acc, prec, allowNewlines, gobbleSpaces))
  
  final def exprContImpl(acc: Tree, prec: Int, allowNewlines: Bool, gobbleSpaces: Bool): Tree =
    // Qualified annotation names must retain the space separating them from their target.
    def continueWith(tree: Tree): Tree =
      exprCont(tree, prec, allowNewlines = allowNewlines, gobbleSpaces = gobbleSpaces)
    cur match
      
      case (SPACE, l0) :: _ if gobbleSpaces =>
        consume
        acc match // TODO: [CY] looks fishy. a better way? [LP] indeed; ref should be a prefix keyword!
        case Sel(reg, Ident("ref")) => RegRef(reg, simpleExprImpl(0, allowNewlines = false))
        case _ => continueWith(acc)
        
      case (QUOTE, l) :: _ => cur match
        case _ :: (KEYWORD(kw @ (Keyword.`=>` | Keyword.`->`)), l0) :: _ if kw.leftPrecOrMin > prec =>
          consume
          consume
          val arrow = new Keywrd(kw).withLoc(S(l0))
          val rhs = effectfulRhs(arrow, allowNewlines = allowNewlines)
          continueWith(Quoted(InfixApp(PlainTup(acc), arrow, Unquoted(rhs))))
        case _ :: (br @ Bracketed(Round, _), loc) :: _ =>
          consume
          consume
          val as = bracketedBlock(br).map(t => Unquoted(t))
          val res = App(Unquoted(acc), Tup(as).withLoc(S(loc)))
          continueWith(Quoted(res))
        case _ :: (OP(opStr), l0) :: _ =>
          if opPrec(opStr)._1 > prec then
            consume
            consume
            val v = Ident(opStr).withLoc(S(l0))
            yeetSpaces match
              case (_: NEWLINE_COMMA, l0) :: _ => consume
              case _ =>
            val rhs = expr(opPrec(opStr)._2, allowNewlines = allowNewlines)
            continueWith(opStr match {
                case "with" => unsupportedQuote(S(l0))
                case _ => Quoted(App(v, Tup(Unquoted(acc) :: operatorArgs(rhs).map(Unquoted(_)))))
              })
          else acc
        case _ :: (KEYWORD(Keyword("in")), _) :: _ =>
          acc
        case _ =>
          consume
          unsupportedQuote(acc.toLoc)
          acc
      case (COMMA, l0) :: _ if prec === 0 =>
        consume
        err(msg"Unexpected comma in this position" -> S(l0) :: Nil)
        acc
        /* 
      case (KEYWORD(opStr @ "=>"), l0) :: (_: NEWLINE_COMMA, l1) :: _ if opPrec(opStr)._1 > prec =>
        consume
        val rhs = Blk(typingUnit.entities)
        R(Lam(PlainTup(acc), rhs))
        */
      // case (KEYWORD(kw @ (Keyword.`=`)), l0) :: _ if kw.leftPrecOrMin > prec =>
      //   consume
      //   ???
      case (KEYWORD(kw @ (Keyword.`=>` | Keyword.`->`)), l0) :: _
      if kw.leftPrecOrMin > prec =>
        consume
        val arrow = new Keywrd(kw).withLoc(S(l0))
        val rhs = effectfulRhs(arrow, allowNewlines = allowNewlines)
        val res = acc match
          case _ => InfixApp(PlainTup(acc), arrow, rhs)
        continueWith(res)
        
      case (IDENT("!", _), l0) :: (br @ Bracketed(bk, toks), l1) :: _ =>
        consume
        consume
        val inner = rec(toks, S(br.innerLoc), br.describe).concludeWith(_.expr(0, allowNewlines = true))
        continueWith(DynAccess(acc, Bra(bk, inner), true))
      // Keep computed dot access distinct from the unchecked ! operator.
      case (PERIOD, l0) :: (br @ Bracketed(bk @ (Round | Square), toks), l1) :: _ =>
        consume
        consume
        val inner = rec(toks, S(br.innerLoc), br.describe).concludeWith(_.expr(0, allowNewlines = true))
        continueWith(DynAccess(acc, Bra(bk, inner), false).withLoc(S(l0 ++ l1)))
      
      case (PERIOD, l0) :: (br @ Bracketed(_: Indent_Curly, _), l1) :: _ =>
        consume
        consume
        val inner = bracketedBlock(br)
        continueWith(ImportIn(acc, locatedBlock(br, l1, inner)))
        
      case (PERIOD, l0) :: (LITVAL(lit: (Tree & Literal)), l1) :: _ =>
        consume
        consume
        continueWith(DynAccess(acc, lit.withLoc(S(l1)), false).withLoc(S(l0 ++ l1)))
        
        /* 
      case (PERIOD, l0) :: (br @ BRACKETS(Square, toks), l1) :: _ =>
        consume
        consume
        val idx = rec(toks, S(br.innerLoc), br.describe)
          .concludeWith(_.simpleExpr(0, allowSpace = true))
        val newAcc = Subs(acc, idx).withLoc(S(l0 ++ l1 ++ idx.toLoc))
        exprCont(newAcc, prec, allowNewlines)
        */
      
      // * Parse operator splits
      case (br @ Bracketed(bk: Indent_Curly, toks @ ((tok, l0) :: _)), loc) :: _
      if opSplitLeftPrec(tok) > prec && !(bk == Curly && startsFieldPun(toks))
      =>
        consume
        val isSplit = toks.collectFirst{ case (_: NEWLINE_COMMA, _) => }.isDefined
        if bk is Curly then
          closedCurlyCont(br, prec, allowNewlines): r =>
            if isSplit then r.opSplit(acc, l0, prec) else acc
        else if !isSplit then
          // * If the indented block doesn't have any newlines or commas,
          // * this is not truly a split, and we can parse it as a normal expression continuation.
          prependContinuation(toks)
          continueWith(acc)
        else
          val r = rec(toks, S(loc), "operator block")
          val res = r.opSplit(acc, l0, prec)
          r.yeetSpaces match
          case Nil =>
            continueWith(res)
          case toks =>
            prependContinuation(toks)
            continueWith(res)
      
      // TODO
      // case (NEWLINE, _) :: (SELECT(nme), _) :: _
      // =>
      
      // * Parse newline-operators, eg `2 + 2\n*\n2 + 2` <=> `(2 + 2) * (2 + 2)`
      // * An operator followed without space by an operand starts a new expression, as in `2\n+2` <=> `{2, +2}`.
      // * while an operator followed by spaces, line breaks, commas, and blocks allow infix continuation,
      // * as in `2\n+ 2` <=> `2 + 2`.
      // * Indented operator splits, as in `2\n  +2` <=> `2 + 2`, are handled above and do not need separation space.
      // TODO also allow uses of SELECT
      case (_: NEWLINE_COMMA, _) :: (OP(opStr), l0) :: rest
      if allowNewlines
      && prec <= NoElsePrec // (Q: why doesn't MinPrec work?)
      && NOISE.get(rest).nonEmpty // * Don't treat as infix if there are no tokens for the RHS (eg `()\n???`)
      && rest.match
        case (_: NEWLINE_COMMA, _) :: _ | (SPACE, _) :: _ | (Bracketed(_: Indent_Curly, _), _) :: _ | Nil => true
        case _ => false
      =>
        consume
        consume
        val v = Ident(opStr).withLoc(S(l0))
        val rhsPrec = yeetSpaces match
        case (_: NEWLINE_COMMA, l0) :: _ =>
          consume
          CommaPrecNext2 // for chained nl ops: left assoc
        case _ =>
          opPrec(opStr)._2
        val rhs = expr(rhsPrec, allowNewlines = allowNewlines)
        continueWith(OpApp(acc, v, operatorArgs(rhs)))
        
      case (OP("::"), l0) :: (IDENT(id, false), l1) :: _ =>
        consume
        consume
        continueWith(MemberProj(acc, new Ident(id).withLoc(S(l1))).withLoc(S(l0 ++ l1)))
      
      // * Postfix `?` marks an optional parameter, as in `fun f(x, y?)` or `(Int, Int?) -> Int`.
      // * The marker applies to the whole parameter (so `Int | Str?` means `(Int | Str)?`),
      // * so it is only recognized below the precedence of `=` (i.e., not within operator operands),
      // * and only when it ends the element. In `y?: Int`, the lexer merges `?` and `:` into a single
      // * `?:` operator token, which we split back into the marker followed by the `:` keyword.
      // * Other operators starting with `?`, such as `??` and `?>`, are distinct operator tokens.
      // * The marker must be attached to the parameter, without intervening whitespace: otherwise,
      // * `?` and `?:` are ordinary operators, so that `a ?: b` applies a user-defined `?:` operator,
      // * while `y ?` and `y ?: Int` are not optional parameters.
      case (OP("?"), l0) :: rest
      if prec < Keyword.eqPrec.get && acc.toLoc.exists(_.spanEnd === l0.spanStart)
      && NOISE.get(rest).match
        case Nil | (_: NEWLINE_COMMA, _) :: _ => true
        case _ => false
      =>
        consume
        continueWith(Optional(acc).withLoc(acc.toLoc.fold(S(l0))(l => S(l ++ l0))))
      case (OP("?:"), l0) :: _ if prec < Keyword.eqPrec.get && acc.toLoc.exists(_.spanEnd === l0.spanStart) =>
        consume
        val markerLoc = Loc(l0.spanStart, l0.spanStart + 1, l0.origin)
        cur = (IDENT(":", true), Loc(l0.spanStart + 1, l0.spanEnd, l0.origin)) :: cur
        continueWith(Optional(acc).withLoc(acc.toLoc.fold(S(markerLoc))(l => S(l ++ markerLoc))))
      
      case (OP(opStr), l0) :: _ if /* isInfix(opStr) && */ opPrec(opStr)._1 > prec =>
        consume
        val v = Ident(opStr).withLoc(S(l0))
        yeetSpaces match
          case (_: NEWLINE_COMMA, l0) :: _ => consume
          case _ =>
        printDbg(s"! found operator `$opStr` with prec ${opPrec(opStr)}")
        yeetSpaces match
          case (Bracketed(_: Indent_Curly, toks), l0) :: _ =>
            consume
            // rec(toks, S(br.innerLoc), br.describe).concludeWith(f(_, true))
            val rhs = rec(toks, S(l0), "operator split").concludeWith(_.split)
            continueWith(OpApp(acc, v, Block(rhs).withLoc(S(l0)) :: Nil))
          case _ => 
            // val rhs = simpleExpr(opPrec(opStr)._2)
            val rhs = expr(opPrec(opStr)._2, allowNewlines = allowNewlines)
            continueWith(opStr match {
              case "with" =>
                rhs match {
                  // TODO?
                  // case rhs: Rcd =>
                  //   With(acc, rhs)//.withLocOf(term)
                  // case Bra(true, rhs: Rcd) =>
                  //   With(acc, rhs)//.withLocOf(term)
                  case _ =>
                    err(msg"record literal expected here; found ${rhs.describe}" -> rhs.toLoc :: Nil)
                    acc
                }
              case _ => OpApp(acc, v, operatorArgs(rhs))
            })
        
      case (SELECT(name, dyn), l0) :: _ if SelPrec >= prec =>
        consume
        val tree = if dyn then
          DynAccess(acc, new Ident(name).withLoc(S(l0)), true)
        else
          Sel(acc, new Ident(name).withLoc(S(l0)))
        continueWith(tree)
        
      case (br @ Bracketed(Angle | Square, _), loc) :: _ =>
        consume
        val as = bracketedBlock(br)
        // val res = TyApp(acc, as.map(_.mapSecond.to))
        val res = TyApp(acc, as).withLoc(acc.toLoc.fold(some(loc))(_ ++ loc |> some))
        continueWith(res)
        /*
      /*case (br @ BRACKETS(Square, toks), loc) :: _ => // * Currently unreachable because we match Square brackets as tparams
        consume
        val idx = rec(toks, S(br.innerLoc), "subscript").concludeWith(_.simpleExpr(0))
        val res = Subs(acc, idx.withLoc(S(loc)))
        exprCont(res, prec, allowNewlines)*/
      */
      case (br @ Bracketed(Round, _), loc) :: _ if prec <= AppPrec =>
        consume
        val as = bracketedBlock(br)
        val res = App(acc, Tup(as).withLoc(S(loc)))
        continueWith(res)
      case (KEYWORD(Keyword.`of`), l0) :: _ if prec <= AppPrec =>
        consume
        val as = rightOperandOf(S(l0))(blockMaybeIndented)
        val res = App(acc, Tup(as))
        continueWith(res)
      
      case (sep: NEWLINE_COMMA, _) :: (KEYWORD(kw), kwLoc) :: _
      if kw.canStartInfixOnNewLine && newlineLeftPrec(kw) > prec
      && infixRules.kwAlts.contains(kw.name)
      =>
        // * This case applies to the innermost expression that the keyword can continue by precedence.
        // * While a right operand is parsed, that expression is the operand or a part of it (see `rightOperandOf`).
        // * Parsing goes on after the error with the grouping that precedence gives.
        if rightOperandKeywordLoc.isDefined then err(
          msg"This ${kw.toString} ${if sep is NEWLINE then "starts a line" else "follows a comma"} but does not continue the whole expression before it" -> S(kwLoc) ::
          msg"as it is parsed as part of the expression after the keyword here" -> rightOperandKeywordLoc ::
          Nil)
        consume
        continueWith(acc)
        
      case (br @ Bracketed(bk @ (_: Indent_Curly), toks @ ((KEYWORD(kw), _) :: _)), loc) :: _
      if kw.leftPrecOrMin > prec
      && infixRules.kwAlts.contains(kw.name)
      && !(bk == Curly && startsFieldPun(toks))
      =>
        consume
        if bk is Curly then closedCurlyCont(br, prec, allowNewlines)(_ => acc)
        else indentedExprCont(br, acc, prec, allowNewlines)
        
      
      case (KEYWORD(kw), l0) :: _ if kw.leftPrecOrMin > prec =>
        if verbose then printDbg(s"$$ found keyword: ${kw.name} (${kw.leftPrecOrMin})")
        val kwLoc = S(l0)
        infixRules.getKwAlt(kw, kwLoc) match
          case S(subRule) =>
            consume
            /* // * Disabled for the sake of consistency
            // These operators used to follow the symbolic-operator path, which accepts an RHS
            // on the next line. Preserve that behavior now that they are parsed as keywords.
            // Example:
            //    foo |
            //    bar
            if (kw is Keyword.`|`) || (kw is Keyword.`&`) then
              yeetSpaces match
                case (_: NEWLINE_COMMA, _) :: _ => consume
                case _ =>
            */
            if verbose then printDbg(s"$$ proceed with rule: ${subRule.name}")
            subRule.exprAlt match
              case S(exprAlt) =>
                if verbose then printDbg("$ parsing the right-hand side")
                val rhs = rightOperandOf(kwLoc)(expr(kw.rightPrecOrMin, allowNewlines = allowNewlines))
                parseRule(kw.rightPrecOrMin, exprAlt.rest, allowNewlines = allowNewlines).map: rest =>
                  continueWith(exprAlt.k(rhs, rest)(acc)) // FIXME prec??
                .getOrElse(errExpr)
              case N =>
                // TODO other alts...?
                err(msg"Expected ${subRule.whatComesAfter} ${subRule.mkAfterStr}; found ${kw.name} instead" -> S(l0) :: Nil)
                acc
          case _ => acc
      case _ =>
        exprJux(acc, prec, allowNewlines = false)
  
  
  final def exprJux(acc: Tree, prec: Int, allowNewlines: Bool)(using Line): Tree =
    wrap(prec, s"`$acc`", allowNewlines)(exprJuxImpl(acc, prec, allowNewlines))
  
  final def exprJuxImpl(acc: Tree, prec: Int, allowNewlines: Bool): Tree =
    cur match
    case (_: NEWLINE_COMMA, _) :: _ if allowNewlines =>
      consume
      exprJux(acc, prec, allowNewlines = allowNewlines)
    case (IDENT(id, false), _) :: _
    if prec < AppPrec && !Keyword.all.contains(id) =>
      val res = exprCont(Jux(acc, expr(AppPrec, allowNewlines = allowNewlines)), prec, allowNewlines = allowNewlines)
      exprJux(res, prec, allowNewlines = allowNewlines)
    // case (br @ BRACKETS(_: Indent_Curly, toks), l0) :: _
    case (br @ Bracketed(Curly, toks), l0) :: _
    if prec <= AppPrec && !startsInfixCont(toks) =>
      consume
      val res = rec(toks, S(br.innerLoc), br.describe).concludeWith(_.block(allowNewlines = true))
      exprCont(Reft(acc, Block(res).withLoc(S(l0))), prec, allowNewlines = allowNewlines)
    case (br @ Bracketed(Indent, toks), l0) :: _
    if prec < AppPrec && (toks.headOption match
      case S((IDENT(nme, symb), _)) => !symb && !Keyword.all.contains(nme)
      case _ => true
    ) =>
      consume
      val res = rec(toks, S(br.innerLoc), br.describe).concludeWith:
        _.block(allowNewlines = true)
      exprCont(Jux(acc, Block(res).withLoc(S(l0))), prec, allowNewlines = true)
    
    case (tok, _) :: _ =>
      printDbg(s"stops at ${tok.toString}")
      acc
    case Nil =>
      printDbg(s"stops at the end of input")
      acc  
