package hkmc2
package syntax

import scala.annotation.tailrec
import hkmc2.utils._, shorthands._

import Message.MessageContext
import Diagnostic.Source.{Lexing, Parsing}

import Lexer._
import Tree.{IntLit, DecLit, StrLit}

class Lexer(origin: Origin, dbg: Bool)(using raise: Raise):

  protected def doPrintDbg(msg: Str): Unit = println(msg)
  
  val bytes: Array[Char] = origin.fph.blockStr.toArray
  private val length = bytes.length
  type State = Int
  
  private val isOpChar = symbolicIdentifierChars + '.'
  def isIdentFirstChar(c: Char): Bool =
    c.isLetter || c === '_' || c === '\''
  def isIdentChar(c: Char): Bool =
    isIdentFirstChar(c) || isDigit(c) || c === '\''
  def isHexDigit(c: Char): Bool =
    isDigit(c) || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')
  def isOctDigit(c: Char): Bool =
    c >= '0' && c <= '7'
  def isBinDigit(c: Char): Bool =
    c === '0' || c === '1'
  def isDigit(c: Char): Bool =
    c >= '0' && c <= '9'
  def matches(i: Int, syntax: Str, start: Int): Bool =
    if start < syntax.length && i + start < length && bytes(i + start) === syntax(start) then matches(i, syntax, start + 1)
    else start >= syntax.length
  
  /* // TODO remove (unused)
  private val isNonStickyKeywordChar = Set(
    ',',
    ':',
    ';',
  )
  */
  
  private val isSymKeyword = Set(
    // "->",
    "=>",
    "=",
    ":",
    ";",
    // ",",
    "#",
    "`"
    // ".",
    // "<",
    // ">",
  )
  
  @tailrec final
  def takeWhile(i: Int, cur: Ls[Char] = Nil)(pred: Char => Bool): (Str, Int) =
    if i < length && pred(bytes(i)) then takeWhile(i + 1, bytes(i) :: cur)(pred)
    else (cur.reverseIterator.mkString, i)

  /** Reads a nested block comment and returns its contents and the offset after its closing delimiter.
    * At end of input, reports the innermost unclosed comment and returns the remaining contents. */
  private def blockComment(start: Int): (Str, Int) =
    val src = origin.fph.blockStr
    val bodyStart = start + 2
    // Consume both characters of each delimiter so the opening and closing delimiters cannot overlap in `/*/`.
    @tailrec def scan(pos: Int, opening: Int, parents: Ls[Int]): (Str, Int) =
      if pos >= length - 1 then
        raise(ErrorReport(msg"This comment is never closed: `*/` is missing." -> S(loc(opening, opening + 2)) :: Nil,
          source = Lexing))
        (src.substring(bodyStart), length)
      else bytes(pos) match
        case '/' if bytes(pos + 1) === '*' => scan(pos + 2, pos, opening :: parents)
        case '*' if bytes(pos + 1) === '/' => parents match
          case parent :: rest => scan(pos + 2, parent, rest)
          case Nil => (src.substring(bodyStart, pos), pos + 2)
        case _ => scan(pos + 1, opening, parents)
    scan(bodyStart, start, Nil)

  /** Take an alphanumeric identifier, including a Scala-style symbolic suffix after `_`.
    * Dots are excluded from suffixes so that, for example, `foo_.bar` remains a selection.
    */
  final def takeIdent(i: Int): (Str, Int) =
    val (name, j) = takeWhile(i)(isIdentChar)
    if name.endsWith("_") && name.exists(c => c.isLetter || isDigit(c)) then
      val (suffix, k) = takeWhile(j)(symbolicIdentifierChars)
      (name + suffix, k)
    else (name, j)

  final def num(i: Int): (Literal, Int) =
    def test(i: Int, p: Char => Bool): Bool = i < length && p(bytes(i))
    def zero: IntLit = IntLit(BigInt(0))
    /** Take a sequence of digits interleaved with underscores. */
    def takeDigits(i: Int, pred: Char => Bool): (Opt[Str], Int) =
      @tailrec def rec(i: Int, acc: Ls[Char], firstSep: Bool, lastSep: Bool): (Str, Bool, Bool, Int) =
        if i < length then
          val c = bytes(i)
          if pred(c) then rec(i + 1, c :: acc, firstSep, false)
          else if c === '_' then rec(i + 1, acc, acc.isEmpty, true)
          else (acc.reverseIterator.mkString, firstSep, lastSep, i)
        else (acc.reverseIterator.mkString, firstSep, lastSep, i)
      val (str, firstSep, lastSep, j) = rec(i, Nil, false, false)
      if firstSep then
        raise(WarningReport(
          msg"Leading separator is not allowed" -> S(loc(i - 1, i)) :: Nil,
          source = Lexing))
      if lastSep then
        raise(WarningReport(
          msg"Trailing separator is not allowed" -> S(loc(j - 1, j)) :: Nil,
          source = Lexing))
      (if str.isEmpty then N else S(str), j)
    /** Take an integer and coverts to `BigInt`. Also checks if it is empty. */
    def integer(i: Int, radix: Int, desc: Str, pred: Char => Bool): (IntLit, Int) =
      takeDigits(i, pred) match
        case (N, j) =>
          raise(ErrorReport(msg"Expected at least one $desc digit" -> S(loc(i, i + 2)) :: Nil,
            source = Lexing))
          (zero, j)
        case (S(str), j) => (IntLit(BigInt(str, radix)), j)
    /** A period only starts a fraction if a digit follows it. Otherwise, the literal
      * ends before the period, which can then start a selection, as in `1.toString()`. */
    def isDecimalStart(i: Int) =
      test(i, ch => ch === 'e' || ch === 'E') || test(i, _ === '.') && test(i + 1, isDigit)
    /** Take a fraction part with an optional exponent part. Call where `isDecimalStart` holds. */
    def decimal(i: Int, integral: Str): (DecLit, Int) =
      lazy val msgPrefix = "Expected at least one digit after the "
      val (fraction, j) =
        if test(i, _ === '.')
        then takeDigits(i + 1, isDigit) match
        // Unreachable: both callers of `decimal` check `isDecimalStart(i)`, which only holds
        // for a period if a digit follows it, and `takeDigits` always takes that first digit.
        // A period without a following digit instead ends the literal and is lexed separately.
        case (N, j) => lastWords("A decimal point must be followed by a digit")
        case (S(digits), j) => ("." + digits, j)
        else ("", i)
      val (exponent, k) =
        if test(j, ch => ch === 'e' || ch === 'E')
        then
          val (sign, k) = if test(j + 1, ch => ch === '+' || ch === '-')
            then (bytes(j + 1), j + 2)
            else ('+', j + 1)
          takeDigits(k, isDigit) match
          case (N, l) =>
            raise(ErrorReport(msg"$msgPrefix exponent sign" -> S(loc(l - 1, l)) :: Nil,
              source = Lexing))
            ("", l)
          case (S(digits), l) => ("E" + sign + digits, l)
        else ("", j)
      (DecLit(BigDecimal(integral + fraction + exponent)), k)
    if i < length then
      bytes(i) match
        case '0' if i + 1 < length => bytes(i + 1) match
          case 'x' => integer(i + 2, 16, "hexadecimal", isHexDigit)
          case 'o' => integer(i + 2, 8, "octal", isOctDigit)
          case 'b' => integer(i + 2, 2, "binary", isBinDigit)
          case _ if isDecimalStart(i + 1) => decimal(i + 1, "0")
          case _ => integer(i, 10, "decimal", isDigit)
        case '0' => (zero, i + 1)
        case _ => takeDigits(i, isDigit) match
          case (N, j) =>
            raise(ErrorReport(msg"Expected a numeric literal" -> S(loc(i, i + 1)) :: Nil,
              source = Lexing))
            (zero, i)
          case (S(integral), j) =>
            if isDecimalStart(j) then decimal(j, integral)
            else (IntLit(BigInt(integral)), j)
    else
      raise(ErrorReport(msg"Expected a numeric literal instead of end of input" -> S(loc(i, i + 1)) :: Nil,
        source = Lexing))
      (zero, i)

  // * Check the end of a string (either single quotation or triple quotation)
  final def closeStr(i: Int, isTriple: Bool): Int =
    if !isTriple && bytes.lift(i) === Some('"') then i + 1
    else if isTriple && matches(i, "\"\"\"", 0) then i + 3
    else
      raise(ErrorReport(msg"unclosed quotation mark" -> S(loc(i, i + 1)) :: Nil, source = Lexing))
      i

  @tailrec final
  def str(i: Int, escapeMode: Bool, cur: Ls[Char] = Nil)(using triple: Bool): (Str, Int) =
    if escapeMode then
      if i < length then
        bytes(i) match
          case '\\' => str(i + 1, false, '\\' :: cur)
          case '"' => str(i + 1, false, '"' :: cur)
          case 'n' => str(i + 1, false, '\n' :: cur)
          case 't' => str(i + 1, false, '\t' :: cur)
          case 'r' => str(i + 1, false, '\r' :: cur)
          case 'b' => str(i + 1, false, '\b' :: cur)
          case 'f' => str(i + 1, false, '\f' :: cur)
          case 'u' => 
            /**
              * This code handles two types of Unicode escape sequences:
              *
              * + Traditional Unicode escape: "\uXXXX"
              *   - Consists of the characters '\' and 'u' followed by exactly
              *     four hexadecimal digits.
              *   - Example: "\u0041" represents the character 'A'.
              * + Unicode code point escape: "\u{XXXXXX}"
              *   - Starts with "\u{" and ends with "}", allowing between 1 and
              *     6 hexadecimal digits in between.
              *   - Example: "\u{1F600}" represents the grinning face emoji.
              *
              * In both cases, the scanned code point is validated to ensure
              * that it falls within the allowed Unicode range (0x0 to 0x10FFFF).
              * If any errors occur during scanning or conversion, such as
              * invalid characters, missing digits, or code points out of range,
              * a warning is raised with a precise location.
              */
            @tailrec
            def scanHexDigits(idx: Int, maxDigits: Int, value: Int, count: Int): (Int, Int, Int) =
              if idx < length && isHexDigit(bytes(idx)) then
                if count < maxDigits then
                  scanHexDigits(idx + 1, maxDigits, (value << 4) + Character.digit(bytes(idx), 16), count + 1)
                else
                  scanHexDigits(idx + 1, maxDigits, value, count + 1)
              else
                (idx, value, count)
            
            if i + 1 < length && bytes(i + 1) == '{' then
              // Scan up to 6 hex digits after the opening brace.
              val (nextIdx, acc, count) = scanHexDigits(i + 2, 6, 0, 0)
              val result = if count == 0 then
                raise(WarningReport(msg"Expected at least one hexadecimal digit in Unicode escape sequence" -> S(loc(i + 1, nextIdx)) :: Nil,
                  source = Lexing))
                cur
              else if count > 6 then
                raise(WarningReport(msg"Too many hexadecimal digits in Unicode escape sequence" -> S(loc(nextIdx - (count - 6), nextIdx)) :: Nil,
                  source = Lexing))
                cur
              else if acc > 0x10FFFF then
                raise(WarningReport(msg"Unicode code point out of range: 0x${acc.toHexString}" -> S(loc(i + 2, nextIdx)) :: Nil,
                  source = Lexing))
                cur
              else
                Character.toChars(acc).reverseIterator.toList ::: cur
              // Close the brace.
              val finalIdx = if nextIdx >= length || bytes(nextIdx) != '}' then
                raise(WarningReport(msg"Unterminated Unicode escape sequence: missing '}'" -> S(loc(nextIdx, nextIdx)) :: Nil,
                  source = Lexing))
                nextIdx
              else
                nextIdx + 1
              str(finalIdx, false, result)
            else
              // Process the traditional 4-digit Unicode escape (\uXXXX).
              val (nextIdx, acc, count) = scanHexDigits(i + 1, 4, 0, 0)
              if count =/= 4 then
                raise(WarningReport(msg"Invalid Unicode escape sequence: expected 4 hexadecimal digits but got ${count.toString}" -> S(loc(i + 1, nextIdx)) :: Nil,
                  source = Lexing))
                str(nextIdx, false, cur)
              else
                str(nextIdx, false, acc.toChar :: cur)
          case ch =>
            raise(WarningReport(msg"Found invalid escape character" -> S(loc(i, i + 1)) :: Nil,
              source = Lexing))
            str(i + 1, false, ch :: cur)
      else
        raise(ErrorReport(msg"Expected an escape character" -> S(loc(i, i + 1)) :: Nil,
          source = Lexing))
        (cur.reverseIterator.mkString, i)
    else if triple then
      if i < length then
        bytes(i) match
          case '"' =>
            if matches(i, "\"\"\"", 0) && !matches(i + 1, "\"\"\"", 0) then // Find the last """
              (cur.reverseIterator.mkString, i)
            else str(i + 1, false, '"' :: cur)
          case ch => str(i + 1, false, ch :: cur)
      else (cur.reverseIterator.mkString, i)
    else
      if i < length then
        bytes(i) match
          case '\\' => str(i + 1, true, cur)
          case '"' | '\n' => (cur.reverseIterator.mkString, i)
          case ch => str(i + 1, false, ch :: cur)
      else
        (cur.reverseIterator.mkString, i)
  
  def loc(start: Int, end: Int): Loc = Loc(start, end, origin)
  
  def mkSymIdent(nme: Str) = nme match
    case ".." => SUSPENSION(false)
    case "..." => SUSPENSION(true)
    case _ => IDENT(nme, true)
  
  @tailrec final
  def lex(i: Int, ind: Ls[Int], acc: Ls[TokLoc])
        (using qqList: Ls[BracketKind]): Ls[TokLoc] = if i >= length then acc.reverse else
    
    val c = bytes(i)
    
    def pe(msg: Message): Unit =
      raise(ErrorReport(msg -> S(loc(i, i + 1)) :: Nil, source = Lexing))
    
    def isQuasiquoteOpening(i: Int): Bool = matches(i, BracketKind.Quasiquote.beg, 0)
    def isQuasiquoteTripleOpening(i: Int): Bool =  matches(i, BracketKind.QuasiquoteTriple.beg, 0)
    def isUnquoteOpening(i: Int): Bool = matches(i, BracketKind.Unquote.beg, 0)
    def isQuasiquoteTripleClosing(i: Int): Bool = matches(i, BracketKind.QuasiquoteTriple.end, 0)
    
    inline def go(j: Int, tok: Token)(using qqList: Ls[BracketKind]) = lex(j, ind, (tok, loc(i, j)) :: acc)
    
    def isEscapedIdentStart(j: Int): Bool =
      j + 2 < length && bytes(j) === 'i' && bytes(j + 1) === 'd' && bytes(j + 2) === '"'
    
    /** Scans the escaped identifier `id"..."` that starts at `j`, returning the token that `mk` makes of its name,
      * along with the index after the identifier. */
    def escapedIdent(j: Int)(mk: Str => Token): (Token, Int) =
      // Escaped identifiers accept string contents, including spaces and escape sequences.
      // Reuse string scanning so unterminated names stop safely at a newline or end of input.
      val (n, k) = str(j + 3, false)(using false)
      val l = closeStr(k, false)
      val tok =
        if l === k then ERROR
        else if n.nonEmpty then mk(n)
        else
          raise(ErrorReport(msg"unexpected identifier escape" -> S(loc(j, j + 1)) :: Nil, source = Lexing))
          ERROR
      (tok, l)
    
    c match
      case ' ' =>
        val (_, j) = takeWhile(i)(_ === ' ')
        go(j, SPACE)
      case ',' =>
        val j = i + 1
        go(j, COMMA)
      case '`' =>
        go(i + 1, QUOTE)
      case 'c' if isQuasiquoteOpening(i) || isQuasiquoteTripleOpening(i) =>
        val isTripleQuoteQQ = isQuasiquoteTripleOpening(i)
        val bracket_kind = if isTripleQuoteQQ then
          BracketKind.QuasiquoteTriple
        else
          BracketKind.Quasiquote
        val len = bracket_kind.beg.length
        go(i + len, OPEN_BRACKET(bracket_kind))(using bracket_kind :: qqList)
      case '$' if isUnquoteOpening(i) =>
        go(i + 2, OPEN_BRACKET(BracketKind.Unquote))
      case '$' if i + 1 < length && isIdentFirstChar(bytes(i + 1)) =>
        val (n, j) = takeIdent(i + 1)
        go(j, BRACKETS(BracketKind.Unquote, (
            IDENT(n, false),
            loc(i + 1, j)
          ) :: Nil)(loc(i, j)))
      case 'i' if isEscapedIdentStart(i) =>
        val (tok, j) = escapedIdent(i)(ESC_IDENT(_))
        go(j, tok)
      case ';' =>
        val j = i + 1
        // lex(j, ind, next(j, SEMI))
        go(j, IDENT(";", true))
      case '"' =>
        val (isTripleQQ, cons) = qqList match
          case h :: t => (h === BracketKind.QuasiquoteTriple, t)
          case Nil => (false, Nil)
        if isTripleQQ && isQuasiquoteTripleClosing(i) then
          val length = BracketKind.QuasiquoteTriple.end.length
          go(i + length, CLOSE_BRACKET(BracketKind.QuasiquoteTriple))(using cons)
        else if !isTripleQQ && qqList.nonEmpty then
          go(i + 1, CLOSE_BRACKET(BracketKind.Quasiquote))(using cons)
        else
          val isTriple = matches(i, "\"\"\"", 0)
          val j = i + (if isTriple then 3 else 1)
          val (chars, k) = str(j, false)(using isTriple)
          val k2 = closeStr(k, isTriple)
          go(k2, LITVAL(StrLit(chars)))
      case '/' if bytes.lift(i + 1).contains('/') =>
        val j = i + 2
        val (txt, k) =
          takeWhile(j)(c => c =/= '\n')
        go(k, COMMENT(txt))
      case '/' if bytes.lift(i + 1).contains('*') => // multiple-line comment
        val (txt, k) = blockComment(i)
        go(k, COMMENT(txt))
      case BracketKind(Left(k)) => go(i + 1, OPEN_BRACKET(k))
      case BracketKind(Right(k)) => go(i + 1, CLOSE_BRACKET(k))
      case '\n' =>
        val j = i + 1
        val (space, k) =
          takeWhile(j)(c => c === ' ' || c === '\n')
        val nextInd = space.reverseIterator.takeWhile(_ =/= '\n').size
        if ind.headOption.forall(_ < nextInd) && nextInd > 0 then
          lex(k, nextInd :: ind, (INDENT, loc(j, k)) :: acc)
        else
          val newIndBase = ind.dropWhile(_ > nextInd)
          val droppedNum = ind.size - newIndBase.size
          val hasNewIndent = newIndBase.headOption.forall(_ < nextInd) && nextInd > 0
          val newInd = if hasNewIndent then nextInd :: newIndBase else newIndBase
          if dbg then
            doPrintDbg("dbg: " + bytes.drop(i).take(10).map(escapeChar).mkString+"...")
            doPrintDbg((ind, nextInd, newIndBase, droppedNum, hasNewIndent, newInd).toString)
          lex(k, newInd,
            if droppedNum > 0 then {
              if hasNewIndent then (INDENT, loc(j, k))
              else (NEWLINE, loc(i, k))
            } :: List.fill(droppedNum)((DEINDENT, loc(j-1, k))) ::: acc
            else (NEWLINE, loc(i, k)) :: acc
          )
      case _ if isIdentFirstChar(c) =>
        val (n, j) = takeIdent(i)
        go(j, IDENT(n, false))
      case _ if isOpChar(c) =>
        val (n, j) = takeWhile(i)(isOpChar)
        if n === "." && j >= length then go(j, PERIOD) // * There is no other character to parse after `.`
        else if (n === "." || n === "!") && j < length
        then
          inline def mkSelect(str: Str) = SELECT(str, n === "!")
          val nc = bytes(j)
          // An escaped name can be selected, as in `xs.id"with"(...)`, which calls the JS method `with`.
          if isEscapedIdentStart(j) then
            val (tok, k) = escapedIdent(j)(mkSelect(_))
            go(k, tok)
          else if isIdentFirstChar(nc) then
            val (name, k) = takeIdent(j)
            go(k, mkSelect(name))
          else if
            // The first character is '0' and the next character is not a digit
            (nc === '0' && !(j + 1 < length && isDigit(bytes(j + 1)))) ||
            ('0' < nc && nc <= '9') // The first character is a digit other than '0'
          then
            val (name, k) = takeWhile(j)(isDigit)
            go(k, mkSelect(name))
          else
            go(j,
              if n === "." then PERIOD else
                // * Eventually we should also forbid `!` as an identifier, but it's currently used by BbML/InvalML
                mkSymIdent(n)
            )
        else go(j, mkSymIdent(n))
      case _ if isDigit(c) =>
        val (lit, j) = num(i)
        go(j, LITVAL(lit))
      case _ =>
        pe(msg"unexpected character '${escapeChar(c)}'")
        go(i + 1, ERROR)
  
  def escapeChar(ch: Char): String = ch match
    case '\b' => "\\b"
    case '\t' => "\\t"
    case '\n' => "\\n"
    case '\f' => "\\f"
    case '\r' => "\\r"
    case '"'  => "\\\""
    case '\'' => "\\\'"
    case '\\' => "\\\\"
    case _    => if ch.isControl
      then "\\0" + Integer.toOctalString(ch.toInt) 
      else String.valueOf(ch)
  
  
  
  lazy val tokens: Ls[Token -> Loc] = lex(0, Nil, Nil)(using Nil)
  
  
  /** Converts the lexed tokens into structured tokens. */
  lazy val bracketedTokens: Ls[Stroken -> Loc] =
    import BracketKind._
    def go(
        toks: Ls[Token -> Loc],
        canStartAngles: Bool,
        stack: Ls[BracketKind -> Loc -> Ls[Stroken -> Loc]],
        swallowedInd: Int, // * Number of previous indentations that were not closed by deindents but by closing other brackets
        acc: Ls[Stroken -> Loc],
    ): Ls[Stroken -> Loc] =
      toks match
        case (SUSPENSION(true), l0) :: Nil =>
          // * This is an ugly special-case to handle things like `module M with ...`
          // * where there is no actual body after the `...`.
          // * It can't be handled in the parser because this is only valid at the top-level,
          // * not within brackets, as in `(arg0, ...) => blah`.
          go(OPEN_BRACKET(Indent) -> l0 :: LITVAL(Tree.UnitLit(false)) -> l0 :: Nil, false, stack, swallowedInd, acc)
        case (QUOTE, l0) :: (IDENT("<", true), l1) :: rest =>
          go(rest, false, stack, swallowedInd, (IDENT("<", true), l1) :: (QUOTE, l0) :: acc)
        case (QUOTE, l0) :: (IDENT(">", true), l1) :: rest =>
          go(rest, false, stack, swallowedInd, (IDENT(">", true), l1) :: (QUOTE, l0) :: acc)
        case (OPEN_BRACKET(k), l0) :: rest =>
          go(rest, false, k -> l0 -> acc :: stack, swallowedInd, Nil)
        case (NEWLINE, l1) :: rest if swallowedInd > 0 =>
          go((OPEN_BRACKET(Indent), l1) :: rest, false, stack, swallowedInd - 1, acc)
        case (CLOSE_BRACKET(Indent), l1) :: rest if swallowedInd > 0 => go(rest, false, stack, swallowedInd - 1, acc)
        case (CLOSE_BRACKET(k1), l1) :: rest =>
          stack match
            case ((k0 @ Indent, l0), oldAcc) :: oldStack if k1 =/= Indent =>
              // * Sometimes, open/close parentheses are interleaved with indent/deindent; eg in
              // *   module P with
              // *     (
              // *       2)
              // *     1
              // * which results in token stream `|module| |P| |with|→|(|→|2|)|←|↵|1|`.
              // * So we temporarily swallow indentations until we reach a NL or deindent.
              go(toks, false, oldStack, swallowedInd + 1,
                BRACKETS(k0, acc.reverse)(l0.right ++ l1.left) -> (l0 ++ l1) :: oldAcc)
            case ((Indent, loc), oldAcc) :: stack
            if k1 === Indent && acc.forall { case (SPACE | NEWLINE, _) => true; case _ => false } =>
              // * Ignore empty indented blocks:
              go(rest, false, stack, swallowedInd, oldAcc)
            case ((k0, l0), oldAcc) :: stack =>
              if k0 =/= k1 && !(k0 === Unquote && k1 === Curly) then
                raise(ErrorReport(msg"Mismatched closing ${k1.name}" -> S(l1) ::
                  msg"does not correspond to opening ${k0.name}" -> S(l0) :: Nil,
                  source = Parsing))
              val contents = acc.reverse.dropWhile(_._1 === SPACE)
              go(rest, true, stack, swallowedInd, BRACKETS(k0, contents)(l0.right ++ l1.left) -> (l0 ++ l1) :: oldAcc)
            case Nil =>
              raise(ErrorReport(msg"Unexpected closing ${k1.name}" -> S(l1) :: Nil,
                source = Parsing))
              go(rest, false, stack, swallowedInd, acc)
        case (INDENT, loc) :: rest =>
          go(OPEN_BRACKET(Indent) -> loc :: rest, false, stack, swallowedInd, acc)
        case (DEINDENT, loc) :: rest =>
          go(CLOSE_BRACKET(Indent) -> loc :: rest, false, stack, swallowedInd, acc)
        case (IDENT("<", true), loc) :: rest if canStartAngles =>
          go(OPEN_BRACKET(Angle) -> loc :: rest, false, stack, swallowedInd, acc)
        case (IDENT(">", true), loc) :: rest if canStartAngles && (stack match {
          case ((Angle, _), _) :: _ => true
          case _ => false
        }) =>
          go(CLOSE_BRACKET(Angle) -> loc :: rest, false, stack, swallowedInd, acc)
        case (IDENT(id, true), loc) :: rest
        if (canStartAngles && id.forall(_ == '>') && id.length > 1 && (stack match {
          case ((Angle, _), _) :: _ => true
          case _ => false
        })) => // split  `>>` to `>` and `>` so that code like `A<B<C>>` can be parsed correctly
          go((CLOSE_BRACKET(Angle) -> loc.left) :: (IDENT(id.drop(1), true) -> loc) :: rest, false, stack, swallowedInd, acc)
        case ((tk @ IDENT(">", true), loc)) :: rest if canStartAngles =>
          raise(WarningReport(
            msg"This looks like an angle bracket, but it does not close any angle bracket section" -> S(loc) ::
            msg"Add spaces around it if you intended to use `<` as an operator" -> N :: Nil,
            source = Parsing))
          go(rest, false, stack,swallowedInd, tk -> loc :: acc)
        case (tk: Stroken, loc) :: rest =>
          go(rest, tk match {
            case SPACE | NEWLINE => false
            case _ => true
          }, stack, swallowedInd, tk -> loc :: acc)
        case Nil =>
          stack match
            case ((Indent, loc), oldAcc) :: _ =>
              go(CLOSE_BRACKET(Indent) -> loc/*FIXME not proper loc...*/ :: Nil, false, stack, swallowedInd, acc)
            case ((k, l0), oldAcc) :: stack =>
              raise(ErrorReport(msg"Unmatched opening ${k.name}" -> S(l0) :: (
                if k === Angle then
                  msg"Note that `<` without spaces around it is considered as an angle bracket and not as an operator" -> N :: Nil
                else Nil
              ), source = Parsing))
              (oldAcc ::: acc).reverse
            case Nil => acc.reverse
    
    go(tokens, false, Nil, 0, Nil)
    
  

object Lexer:
  
  type TokLoc = (Token, Loc)
  
  val keywords: Set[Str] = Set(
    "if",
    "then",
    "else",
    "case",
    "fun",
    "val",
    "var",
    // "is",
    // "as",
    "of",
    // "and",
    // "or",
    "let",
    "rec",
    "in",
    // "any",
    // "all",
    "mut",
    "set",
    "do",
    "while",
    "declare",
    "class",
    "trait",
    "mixin",
    "interface",
    "extends",
    "override",
    "super",
    "new",
    "namespace",
    "module",
    "type",
    "where",
    "forall",
    "exists",
    "in",
    "out",
    "null",
    "undefined",
    "abstract",
    "constructor",
    "virtual",
    "sync",
    "staged"
  )
  
  private val SEP = "┊"
  
  def printToken(tl: TokLoc): Str = tl match
    case (SPACE, _) => " "
    case (COMMA, _) => "`,`"
    case (PERIOD, _) => "`.`"
    case (NEWLINE, _) => "↵"
    case (INDENT, _) => "→"
    case (DEINDENT, _) => "←"
    case (ERROR, _) => "<error>"
    case (QUOTE, _) => "`"
    case (LITVAL(lv), _) => lv.idStr
    // case (KEYWRD(name: String), _) => "#" + name
    case (IDENT(name, symbolic), _) => name
    case (SELECT(name, false), _) => "." + name
    case (SELECT(name, true), _) => "!" + name
    case (OPEN_BRACKET(k), _) => k.beg
    case (CLOSE_BRACKET(k), _) => k.end
    case (BRACKETS(k, contents), _) =>
      k.beg + "⟨" + printTokens(contents) + "⟩" + k.end
    case (COMMENT(text), _) => "/*" + text + "*/"
    case (SUSPENSION(true), _) => "..."
    case (SUSPENSION(false), _) => ".."
    case (ESC_IDENT(name), _) => name
  
  def printTokens(ts: Ls[TokLoc]): Str =
    ts.iterator.map(printToken).mkString(SEP, SEP, SEP)
  
  
