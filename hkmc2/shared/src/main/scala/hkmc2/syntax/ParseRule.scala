package hkmc2
package syntax

import sourcecode.{Name, Line}

import hkmc2.utils.*, shorthands.*
import hkmc2.Message._

import BracketKind._
import syntax.Tree.Keywrd
import semantics.Elaborator.State


// * TODO: add lookahead to Expr as a PartialFunction[Ls[Token], Bool]

enum Alt[+A]:
  /** `rest` is parsed at `restPrec`, or by default at `kw.rightPrec` (see `ParseRule.kwAltPrec`). */
  case Kw[Rest, +Res](kw: Keyword, restPrec: Opt[Int])(val rest: ParseRule[Rest])(val k: (Keywrd[kw.type], Rest) => Res)
    extends Alt[Res]
  case Expr[Rest, +Res](rest: ParseRule[Rest])(val k: (Tree, Rest) => Res) extends Alt[Res]
  // A closed block can admit selected infix continuations before parsing the rest of its rule.
  case Blk[Rest, +Res](rest: ParseRule[Rest], infixes: Set[Keyword])(val k: (Tree, Rest) => Res) extends Alt[Res]
  case End()(val a: () => A)
  
  def map[B](f: A => B): Alt[B] = 
    this match
    case k: Kw[rest, A] => Kw(k.kw, k.restPrec)(k.rest)((kw, rest) => f(k.k(kw, rest)))
    case e: Expr[rest, A] => Expr(e.rest)((tree, rest) => f(e.k(tree, rest)))
    case e: End[?] => End()(() => f(e.a()))
    case b: Blk[rest, A] => Blk(b.rest, b.infixes)((tree, rest) => f(b.k(tree, rest)))

def end[A](a: => A): Alt[A] = Alt.End()(() => a)

def discard[A]: (A, Unit) => A = { case (a, _) => a }

def extendLoc[T <: Tree]: (Keywrd[?], T) => T = { case (k, a) => a.mkLocWith(k) }

def discardKw[Rest](kw: Keyword)(rest: ParseRule[Rest]): Alt[Rest] =
  Alt.Kw(kw, N)(rest)((_, rest) => rest)
def keepKw[Rest](kw: Keyword)(rest: ParseRule[Rest]): Alt[Keywrd[kw.type] -> Rest] = 
  Alt.Kw(kw, N)(rest)((k, rest) => k -> rest)

class ParseRule[+A](val name: Str, val omitAltsStr: Bool = false)(val alts: Alt[A]*):
  def map[B](f: A => B): ParseRule[B] =
    ParseRule(name)(alts.map(_.map(f))*)
  
  override def toString: Str = s"$name ::= " + alts.mkString(" | ")
  
  lazy val emptyAlt = alts.collectFirst { case e: Alt.End[?] => e.a }
  
  lazy val kwAlts = alts.collect { case alt: Alt.Kw[rst, A] => alt.kw.name -> alt }.toMap

  def getKwAlt(k: Keyword, loc: Opt[Loc]) =
    kwAlts.get(k.name).map: kwAlt => 
      kwAlt.rest.map(a => kwAlt.k(new Keywrd(k.asInstanceOf[kwAlt.kw.type]).withLoc(loc), a))
  
  /** The precedence at which the rest of the alternative of keyword `k` is parsed. */
  def kwAltPrec(k: Keyword): Opt[Int] =
    kwAlts.get(k.name).flatMap(_.restPrec).orElse(k.rightPrec)
  
  lazy val exprAlt = alts.collectFirst { case alt: Alt.Expr[rst, A] => alt }
  lazy val blkAlt = alts.collectFirst { case alt: Alt.Blk[rst, A] => alt }
  
  def mkAfterStr: Str = if omitAltsStr then "in this position" else s"after $name"
  
  def whatComesAfter: Str = if omitAltsStr then name else
    alts.map:
      case Alt.Kw(kw, _) => s"'${kw.name}' keyword"
      case Alt.Expr(rest) => "expression"
      case Alt.Blk(rest, _) => "block"
      case Alt.End() => "end of input"
    .toList
    match
      case Nil => "nothing at all"
      case str :: Nil => str
      case str1 :: str2 :: Nil => s"$str1 or $str2"
      case strs => strs.init.mkString(", ") + ", or " + strs.last

end ParseRule


class ParseRules(using State):
  import Keyword.*
  import Alt.*
  import Tree.*
  
  val standaloneExpr =
    Expr(ParseRule("expression")(end(())))((l, _: Unit) => l)
  
  def prefixed(kw: Keyword.Prefix): Alt[Tree] = prefixed(kw, standaloneExpr)
  def prefixed(kw: Keyword.Prefix, body: Alt[Tree]*) =
    Kw(kw, N)(ParseRule(s"prefix keyword '${kw.name}'")(body*))((k, r) => Tree.PrefixApp(k, r))
  
  def modified(kw: Keyword.Modifier): Alt[Tree] = modified(kw, standaloneExpr)
  def modified(kw: Keyword.Modifier, body: Alt[Tree]*) =
    Kw(kw, N)(ParseRule(s"modifier keyword '${kw.name}'")(body*)):
      case (k: Keywrd[Keyword.Modifier], r) => Tree.Modified(k, r)
  
  def exprOrBlk[Rest, Res](body: ParseRule[Rest])(k: (Tree, Rest) => Res): List[Alt[Res]] =
    Expr(body)(k) ::
    Blk(body, Set.empty)(k) ::
    Nil
  
  /** The alternatives of the modifiers `[mut] [rsc | rsc?]` of an instantiation by `newKw`, followed by one of `cls`.
    *
    * Modifiers that do not adhere to the `new`-modifier syntax, such as `mut` in `new rsc mut C()`, are parsed as if
    * they modify the class (`new rsc (mut C)()`) and are rejected by the elaborator.
    */
  def newModifiers[A, R](newKw: Keyword)(cls: List[Alt[A]])
      (k: (Opt[Keywrd[`mut`.type]], Opt[Keywrd[RscLike]], A) => R): List[Alt[R]] =
    val afterRsc = ParseRule(s"resource modifier of '${newKw.name}'")(cls*)
    def rscAlt(kw: RscLike): Alt[Opt[Keywrd[RscLike]] -> A] =
      Kw(kw, newRightPrec)(afterRsc)((rsc, a) => S(rsc) -> a)
    val rscThenCls = rscAlt(`rsc`) :: rscAlt(`rsc?`) :: cls.map(_.map(a => N -> a))
    Kw(`mut`, N)(ParseRule(s"'mut' modifier of '${newKw.name}'")(rscThenCls*)) { case (mut, (rsc, a)) =>
      k(S(mut), rsc, a)
    } ::
      rscThenCls.map(_.map((rsc, a) => k(N, rsc, a)))
  
  def standaloneExprOrBlk[Rest, Res]: List[Alt[Tree]] =
    standaloneExpr ::
    Blk(ParseRule("block")(end(())), Set.empty)((l, _: Unit) => l) ::
    Nil
  
  val typeDeclTemplate: Alt[Opt[Tree]] = end(N)
  
  /* // * What we had before we allowed parsing juxtapositions
  def termDefBody(k: TermDefKind): ParseRule[Tree] = 
      ParseRule(s"'${k.str}' binding keyword")(
        Expr(
          ParseRule(s"'${k.str}' binding head")(
            Expr(
              ParseRule(s"'${k.str}' binding name part")(
                funBody(k).map(b => (b, N)),
                funSign(k),
              )
            ) { case (sym, (sign, rhs)) => (S(sym), sign, rhs) },
            funBody(k).map(b => (N, N, b)),
            funSign(k).map(sb => (N, sb._1, sb._2)),
          )
        ) {
          case (lhs, (N, sign, rhs)) => TermDef(k, N, S(lhs), sign, rhs)
          case (lhs, (sym, sign, rhs)) => TermDef(k, S(lhs), sym, sign, rhs)
        }
      )
  */
  def termDefBody(k: TermDefKind): ParseRule[Tree] = 
      ParseRule(s"'${k.str}' binding keyword")(
        Expr(
          ParseRule(s"'${k.str}' binding head")(
            funBody(k),
            end(N),
          )
        ) {
          case (lhs, rhs) => TermDef(k, lhs, rhs)
        }
      )
  
  def typeDeclBody(k: TypeDefKind): ParseRule[TypeDef] =
    ParseRule("type declaration keyword"):
      Expr(
        ParseRule("type declaration head"):
          end(())
      ):
        case (head, ()) =>
          TypeDef(k, head, N)
  
  def letLike(kw: Keyword.LetLike) = 
    keepKw(kw)(
      ParseRule(s"'${kw.name}' binding keyword")(
        exprOrBlk(
          ParseRule(s"'${kw.name}' binding head")(
            discardKw(`=`):
              ParseRule(s"'${kw.name}' binding equals sign")(
                exprOrBlk(
                  ParseRule(s"'${kw.name}' binding right-hand side")(
                    discardKw(`in`):
                      ParseRule(s"'${kw.name}' binding `in` clause")(
                        exprOrBlk(
                          ParseRule(s"'${kw.name}' binding body"){end{()}}
                        ){ (body, _: Unit) => S(body) }*
                      ),
                    end(N)
                  )
                ) { (rhs, body) => (S(rhs), body) }*
              ),
            discardKw(`in`):
              ParseRule(s"'${kw.name}' binding `in` clause")(
                exprOrBlk(
                  ParseRule(s"'${kw.name}' binding body")(end(()))
                ){ (body, _: Unit) => N -> S(body) }*
              )
            ,
            end(N -> N)
          )
        ) {
          case (lhs, (rhs, body)) => (lhs, rhs, body)
        }*
      )
    ).map:
      case (kw, (lhs, rhs, body)) => LetLike(kw, lhs, rhs, body)
  
  def ifLike(kw: Keyword.IfLike): Alt[Tree] =
    val elseClause = Kw(`else`, N)(
      ParseRule("`else` keyword")(
        exprOrBlk(ParseRule("`else` expression")(end(())))(discard)*
      )
    ) { case (elsKw, default) => (elsKw, default) }
    val optionalElse = ParseRule(s"'${kw.name}' expression")(
      end(N), elseClause.map(S(_)))
    def withDefault(split: Tree, default: Opt[Keywrd[`else`.type] -> Tree]): Tree = default match
      case S((elsKw, body)) =>
        val clause = PrefixApp(elsKw, body)
        val items = split match
          case Block(stmts) => stmts.appended(clause)
          case _ => split :: clause :: Nil
        Block(items)
      case N => split
    Kw(kw, N)(
      ParseRule(s"'${kw.name}' keyword")(
        Expr(optionalElse)(withDefault),
        Blk(optionalElse, Set(`then`, `do`))(withDefault),
      )
    ) { case (kw, body) => IfLike(kw, body) }
  
  def typeAliasLike(kw: Keyword, kind: TypeDefKind): Alt[TypeDef] =
    keepKw(kw):
      ParseRule(s"${kind.desc} declaration"):
        Expr(
          ParseRule(s"${kind.desc} head")(
            discardKw(`=`):
              ParseRule(s"${kind.desc} declaration equals sign")(
                exprOrBlk(
                  ParseRule(s"${kind.desc} declaration right-hand side")(
                    end(())
                  )
                ) { case (rhs, ()) => S(rhs) }*),
            end(N),
          )
        ) { (lhs, rhs) => TypeDef(kind, lhs, rhs) }
    .map:
      case (kw, t) => t.mkLocWith(kw)
  
  val prefixRules: ParseRule[Tree] = ParseRule("start of expression", omitAltsStr = true)(
    letLike(`let`),
    letLike(`set`),
    
    keepKw(`handle`):
      val body: ParseRule[Opt[Tree]] = ParseRule("'handle' definitions")(
        discardKw(`in`):
          ParseRule("'handle' binding `in` clause")(
            exprOrBlk(ParseRule("'handle' binding body")(end(())))((body, _: Unit) => S(body))*
          ),
        end(N))
      ParseRule("'handle' binding keyword"):
        Expr(
          ParseRule("'handle' binding head"):
            discardKw(`=`):
              ParseRule("'handle' binding equals sign"):
                Expr(
                  ParseRule("'handle' binding class name")(
                    (discardKw(`with`)(ParseRule("'handle' body")(
                      Blk(body, Set.empty) { case (defs, body) => (defs, body) }
                    )) :: body.alts.iterator.map(_.map(body => (Empty(), body))).toList)*
                  )
                ) {
                  case (Reft(rhs, defs), (_: Empty, body)) => (rhs, defs, body)
                  case (rhs, (defs, body)) => (rhs, defs, body)
                }
        ) { case (lhs, (rhs, defs, body)) => Hndl(lhs, rhs, defs, body) }
    .map { case (kw, h) => h.mkLocWith(kw) }
    ,
    keepKw(`new`):
      val withRefinement = discardKw(`with`)(
          ParseRule("'new' body")(
            Blk(ParseRule("'new' expression")(end(())), Set.empty) {
              case (res: Block, ()) => S(res) // FIXME: can it be something else?
              case (res, ()) => lastWords(s"expected a Block from the block parse rule; got ${res.describe}")
            }
          )
        )
      ParseRule("`new` keyword")(
        (
          withRefinement.map(rfto => LexicalNew(N, rfto, N, N)) ::
          newModifiers(`new`)(exprOrBlk(ParseRule("`new` expression")(
            withRefinement,
            end(N),
          ))((body, rfto) => body -> rfto)):
            case (mut, rsc, (body, rfto)) => LexicalNew(S(body), rfto, mut, rsc)
        )*
      )
    .map { case (kw, nu) => nu.mkLocWith(kw) }
    ,
    keepKw(`new!`):
      ParseRule("`new!` keyword")(
        newModifiers(`new!`)(standaloneExpr :: Nil)((mut, rsc, cls) => LexicalDynamicNew(cls, mut, rsc))*
      )
    .map { case (kw, nu) => nu.mkLocWith(kw) }
    ,
    Kw(`in`, N)(
      ParseRule("modifier keyword `in`"):
        Expr(
          ParseRule("`in` expression")(
            keepKw(`out`)(ParseRule("modifier keyword `out`")(standaloneExpr)).map(S(_)),
            end(N),
          )
        )((input, output) => (input, output))
    ) {
      case (in, (input, S((out, output)))) => InOut(input, output).mkLocWith(in, out)
      case (in, (input, N)) => Modified(in, input)
    },
    ifLike(`if`),
    ifLike(`while`),
    ifLike(`when`),
    Kw(`assert`, N)(
      ParseRule(s"'assert' keyword")(
        exprOrBlk(
          ParseRule(s"'assert' expression")(
            end(N),
            Kw(`else`, N)(
              ParseRule(s"`else` keyword")(
                exprOrBlk(ParseRule(s"`else` expression")(end(()))):
                  discard
                *
              )
            ) {  case (elsKw, default) => S((elsKw, default)) }
          )
        )(_ -> _)*
      )
    ):
      case (kw, (rhs, els)) => Assert(kw, rhs, N, els)
    ,
    Kw(`else`, N)(
      ParseRule("`else` clause")(
        Expr(ParseRule("`else` expression")(end(())))(discard),
        Blk(ParseRule("`else` expression")(end(())), Set.empty)(discard)
      )
    ) { case (kwrd, tree) => PrefixApp(kwrd, tree) },
    keepKw(`case`):
      ParseRule("`case` keyword")(
        exprOrBlk(ParseRule("`case` branches")(end(())))((body, _: Unit) => body)*
      )
    .map { case (kw, body) => Case(kw, body) }
    ,
    keepKw(`region`):
      ParseRule("`region` keyword"):
        Expr(
          ParseRule("`region` declaration"):
            discardKw(`in`):
              ParseRule("`in` keyword")(
                Expr(ParseRule("'region' expression")(end(())))((body, _: Unit) => body),
                Blk(ParseRule("'region' block")(end(())), Set.empty)((body, _: Unit) => body)
              )
        ) { case (name, body) => Region(name, body) }
    .map { case (kw, r) => r.mkLocWith(kw) }
    ,
    keepKw(`try`):
      ParseRule("`try` keyword")(
        exprOrBlk(
          ParseRule("`try` body"):
            discardKw(`finally`):
              ParseRule("`finally` keyword")(
                Expr(ParseRule("`finally` body")(end(())))((body, _: Unit) => body),
                Blk(ParseRule("`finally` block")(end(())), Set.empty)((body, _: Unit) => body)
              )
        ) { case (name, body) => TryFinally(name, body) }*)
    .map { case (kw, r) => r.mkLocWith(kw) }
    ,
    keepKw(`outer`):
      ParseRule("outer binding operator")(
        Expr(
          ParseRule("`outer` binding name")(end(()))
        ){ (body, _: Unit) => Outer(S(body)) },
        end(Outer(N))
      )
    .map { case (kw, o) => o.mkLocWith(kw) }
    ,
    keepKw(`constructor`):
      ParseRule("constructor keyword")(
        (exprOrBlk(
          ParseRule(s"constructor block")(end(()))
        ) { case (body, _) => Constructor(body) } :+
          // * A bare `constructor` declaration adds no parameter list, as in `private constructor`.
          end(Constructor(Empty())))*
      )
    .map { case (kw, c) => c.mkLocWith(kw) }
    ,
    Kw(`fun`, N)(termDefBody(Fun))(extendLoc),
    Kw(`val`, N)(termDefBody(ImmutVal))(extendLoc),
    Kw(`using`, N)(termDefBody(Ins))(extendLoc),
    typeAliasLike(`type`, Als),
    typeAliasLike(`pattern`, Pat),
    Kw(`class`, N)(typeDeclBody(Cls))(extendLoc),
    Kw(`trait`, N)(typeDeclBody(Trt))(extendLoc),
    Kw(`module`, N)(typeDeclBody(Mod))(extendLoc),
    Kw(`object`, N)(typeDeclBody(Obj))(extendLoc),
    keepKw(`open`):
      ParseRule("'open' keyword")(
        exprOrBlk(ParseRule("'open' declaration")(end(()))){
          case (body, _) => Open(body)}*)
    .map { case (kw, o) => o.mkLocWith(kw) }
    ,
    modified(`abstract`, keepKw(`class`)(typeDeclBody(Cls)).map { case (kw, c) => c.mkLocWith(kw) }),
    Kw(`mut`, N)(ParseRule(s"'mut' keyword")(standaloneExprOrBlk*)) {
      case (kw, body) => Tree.Modified(kw, body)
    },
    Kw(`do`, N)(
      ParseRule(s"'do' keyword")(
        exprOrBlk(ParseRule(s"'do' body")(end(()))):
          discard
        *)
    ) { case (kw, body) => Tree.PrefixApp(kw, body) },
    Kw(`return`, N)(
      ParseRule(s"'return' keyword")(
        // * The Block alternative is important, otherwise
        // *   > return
        // *   >   print("returning...")
        // *   >   x
        // * is terated as a keyword stutter: { return print("returning..."); return x }
        end(Unt()) :: exprOrBlk(ParseRule(s"'return' body")(end(()))):
          discard
        *)
    ) { case (kw, body) => Tree.PrefixApp(kw, body) },
    prefixed(`|`),
    prefixed(`&`),
    prefixed(`drop`),
    prefixed(`not`),
    prefixed(`throw`),
    prefixed(`yield`),
    prefixed(`yield*`),
    // * `import` has no block alternative, so the parser distributes the keyword over the lines of an
    // * indented block (see the handling of prefix keywords followed by blocks in `Parser.parseRuleImpl`)
    // * and each line imports its own selector. With a block alternative, the elaborator would receive
    // * the whole block as a single selector, which it rejects.
    prefixed(`import`),
    // * A prefix `=>` followed by an indented or curly-brace block takes the whole block as its body,
    // * so that `=> { x: _, y: _ }` means `(a, b) => { x: a, y: b }`.
    // * Without the block alternative, the parser would distribute the keyword over the block's elements
    // * (see the handling of prefix keywords followed by blocks in `Parser.parseRuleImpl`),
    // * so the above would mean `{ (=> x: _), (=> y: _) }`, where each lambda is a separate block statement.
    prefixed(`=>`, standaloneExprOrBlk*),
    modified(`virtual`),
    modified(`override`),
    modified(`declare`),
    modified(`data`),
    modified(`public`),
    modified(`private`),
    modified(`out`),
    modified(`staged`),
    // A modifier on a record type applies to the entire braced record.
    modified(`rsc`, standaloneExprOrBlk*),
    modified(`rsc?`, standaloneExprOrBlk*),
    singleKw(`true`)(BoolLit(true)),
    singleKw(`false`)(BoolLit(false)),
    singleKw(`dyn`)(Keywrd(`dyn`)),
    singleKw(`undefined`)(Keywrd(`undefined`)),
    singleKw(`null`)(UnitLit(true)),
    singleKw(`this`)(Keywrd(Keyword.`this`)),
    singleKw(`super`)(Keywrd(Keyword.`super`)),
    singleKw(Keyword.__)(Under()),
    Kw(`#`, N)(
      ParseRule(s"'#' directive keyword")(
        Expr(ParseRule(s"'#' directive body")(end(()))){ case (body, ()) => body }
      )
    ) { case (kw, body) =>
      body match
        case App(prefix, args) => Directive(prefix, args).mkLocWith(kw)
        case _ => Directive(body, Tup(Nil)).mkLocWith(kw)
    },
    standaloneExpr,
  )
  
  def singleKw[T <: Tree](kw: Keyword)(v: => T): Alt[T] =
    Kw(kw, N)(ParseRule(s"'${kw.name}' keyword")(end(v)))((kwrd, v) => v.withLocOf(kwrd))
  
  
  val prefixRulesAllowIndentedBlock: ParseRule[Tree] =
    ParseRule(prefixRules.name, prefixRules.omitAltsStr)(prefixRules.alts :+ 
        (Blk(
          ParseRule("block")(end(())), Set.empty
        ) { case (res, ()) => res })*)
  
  /* 
  def funSign(k: TermDefKind): Alt[(S[Tree], Opt[Tree])] =
    Kw(`:`):
      ParseRule(s"'${k.str}' binding colon"):
        Expr(
          ParseRule(s"'${k.str}' binding signature")(
            funBody(k),
            end(N),
          )
        ) { case (sign, rhs) => (S(sign), rhs) }
  */
  
  def funBody(k: TermDefKind): Alt[S[Tree]] =
    discardKw(`=`):
      ParseRule(s"'${k.str}' binding equals sign")(
        Expr(
          ParseRule(s"'${k.str}' binding right-hand side")(end(()))
        ) { case (rhs, ()) => S(rhs) }
        ,
        Blk(
          ParseRule(s"'${k.str}' binding block")(end(())), Set.empty
        ) { case (rhs, _) => S(rhs) }
      )
  
  def keywordThenTree[A, K <: Keyword](kw: K)(k: (Keywrd[kw.type], Tree) => A): Alt[A] =
    keepKw(kw):
      ParseRule(s"'${kw}' operator")(
        Expr(ParseRule(s"'${kw}' operator right-hand side")(end(()))):
          case (tree, ()) => tree
        // * Interestingly, this does not seem to change anything:
        // exprOrBlk(ParseRule(s"'${kw}' operator right-hand side")(End(())))(k)*
      )
    .map(k.tupled)
  
  def makeInfixRule[K <: Infix](kw: K): Alt[Tree => Tree] =
    keywordThenTree(kw):
      case (kw, rhs) => lhs => InfixApp(lhs, kw, rhs)
  
  val infixRules: ParseRule[Tree => Tree] = ParseRule("continuation of expression")(
    makeInfixRule(`and`),
    makeInfixRule(`or`),
    makeInfixRule(`is`),
    makeInfixRule(`as`),
    makeInfixRule(`|`),
    makeInfixRule(`&`),
    makeInfixRule(`then`),
    makeInfixRule(`:`),
    makeInfixRule(`extends`),
    makeInfixRule(`restricts`),
    makeInfixRule(`do`),
    makeInfixRule(`where`),
    makeInfixRule(`with`),
    makeInfixRule(`#`),
    makeInfixRule(backslash),
  )

end ParseRules

