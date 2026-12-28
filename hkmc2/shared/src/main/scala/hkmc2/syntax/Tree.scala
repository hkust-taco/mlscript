package hkmc2
package syntax

import scala.annotation.tailrec
import scala.collection.mutable
import sourcecode.Line

import hkmc2.utils.*, shorthands.*
import hkmc2.utils.*

import hkmc2.Message.MessageContext
import semantics.{FldFlags, TermDefFlags, Modulefulness}
import semantics.Elaborator.State
import Tree._


sealed trait Literal extends AutoLocated:
  this: Tree =>
  
  def asTree: Tree = this
  
  val idStr: Str = this match
    case IntLit(value) => value.toString
    case DecLit(value) => value.toString
    case StrLit(value) => value.iterator.map: // TODO dedup logic with `JSBuilder.makeStringLiteral`?
        case '\b' => "\\b" case '\t' => "\\t" case '\n' => "\\n" case '\r' => "\\r"
        case '\f' => "\\f" case '"' => "\\\"" case '\\' => "\\\\"
        case c if c.isControl => f"\\u${c.toInt}%04x"
        case c => c.toString
      .mkString("\"", "", "\"")
    case UnitLit(value) => if value then "null" else "undefined"
    case BoolLit(value) => value.toString
    case MachineNumLit(num) => num.show
  
  def describeLit: Str =
    this.match
      case _: IntLit => "integer"
      case _: DecLit => "decimal"
      case _: StrLit => "string"
      case UnitLit(isNull) => if isNull then "null" else "undefined"
      case _: BoolLit => "boolean"
      case MachineNumLit(num) => num.tpe.name
    + " literal"
  
  /** Whether structural equality suffices to compare this literal with others that pass this test.
    * A decimal can equal an integer, and distinct large integers can round to the same number.
    * Fixed-size numbers can also overlap other kinds. For example, `Int31(5)` and `5` are the
    * same `i31ref` in Wasm and the same number in JS.
    */
  def comparesStructurally: Bool = this match
    case IntLit(value) => Literal.isSafeInteger(value)
    case _: DecLit | _: MachineNumLit => false
    case _ => true
  
  // def children: List[Located] = Nil

object Literal:
  /** Whether binary64 represents this integer exactly and no other integer rounds to it.
    * JavaScript represents ordinary integer literals as numbers, so proofs about exact
    * integer comparisons apply directly only within this range.
    */
  def isSafeInteger(value: BigInt): Bool = value.abs.bitLength <= 53

  /** Whether the literals `l1` and `l2` denote the same value, or `N` when comparing them does not decide it, which is
    * the case when only one of them, or both but of different types, are literals of fixed-size number types
    * (see [[Literal.comparesStructurally]]). Ordinary numeric literals compare by their
    * binary64 values on JS. All ordinary integers supported by Wasm fit exactly in binary64.
    */
  def sameValue(l1: Literal, l2: Literal): Opt[Bool] = (l1, l2) match
    // Numeric comparisons equate the two signs of zero, even though substitution must preserve the sign.
    case (Tree.MachineNumLit(MachineNum.Float32(x)), Tree.MachineNumLit(MachineNum.Float32(y))) => S(x == y)
    case (Tree.MachineNumLit(MachineNum.Float64(x)), Tree.MachineNumLit(MachineNum.Float64(y))) => S(x == y)
    case (Tree.MachineNumLit(n1), Tree.MachineNumLit(n2)) => Option.when(n1.tpe == n2.tpe)(n1 == n2)
    case (_: Tree.MachineNumLit, _) | (_, _: Tree.MachineNumLit) => N
    case (Tree.IntLit(x), Tree.IntLit(y)) => S(x == y || !isSafeInteger(x) && x.toDouble == y.toDouble)
    case (Tree.IntLit(x), Tree.DecLit(y)) => S(x.toDouble == y.toDouble)
    case (Tree.DecLit(x), Tree.IntLit(y)) => S(x.toDouble == y.toDouble)
    case (Tree.DecLit(x), Tree.DecLit(y)) => S(x.toDouble == y.toDouble)
    case _ => S(l1 == l2)

enum SpreadKind:
  case Eager, Lazy
  def isEager: Bool = this match
    case Eager => true
    case Lazy => false
  def str: Str = this match
    case Eager => "..."
    case Lazy => ".."
object SpreadKind:
  def fromKw(kw: Keywrd[Keyword.Ellipsis]) = kw.kw match
    case Keyword.`..` => SpreadKind.Lazy
    case Keyword.`...` => SpreadKind.Eager

enum Tree extends AutoLocated:
  case Empty()
  case Error()
  case Dummy // TODO change the places where this is used
  case Under()
  case Unt()
  case Ident(name: Str)
  case Pun(eql: Bool, id: Ident) // `=ident` (eql) or `:ident` (!eql)
  case Keywrd[+K <: Keyword & Singleton](kw: K)
  case IntLit(value: BigInt)             extends Tree with Literal
  case DecLit(value: BigDecimal)         extends Tree with Literal
  case StrLit(value: Str)                extends Tree with Literal
  case UnitLit(isNullNotUndefined: Bool) extends Tree with Literal
  case BoolLit(value: Bool)              extends Tree with Literal
  /** A literal of a fixed-size number type, written as an application of the type's class, as in `Int32(42)`.
    * The parser never produces this tree: the elaborator creates it for an application of the builtin class to
    * a numeric literal after checking its kind and range (see [[MachineNumType.fromLiteral]]). */
  case MachineNumLit(num: MachineNum)    extends Tree with Literal
  case Bra(k: BracketKind, inner: Tree)
  case Block(stmts: Ls[Tree])(using State) extends Tree with semantics.BlockImpl
  case LetLike(kw: Keywrd[Keyword.LetLike], lhs: Tree, rhs: Opt[Tree], body: Opt[Tree])
  case Hndl(lhs: Tree, cls: Tree, defs: Tree, body: Opt[Tree])
  case Def(lhs: Tree, rhs: Tree)
  case TermDef(k: TermDefKind, head: Tree, rhs: Opt[Tree]) extends Tree with TermDefImpl
  case TypeDef(k: TypeDefKind, head: Tree, rhs: Opt[Tree])(using State)
    extends Tree with TypeDefImpl
  case Open(opened: Tree)
  case ImportIn(imported: Tree, body: Tree)
  /** `dynamic` is false only for `obj.[idx]`, an array index checked during resolution. */
  case DynAccess(obj: Tree, fld: Tree, dynamic: Bool)
  case Modified(modifier: Keywrd[Keyword.Modifier], body: Tree)
  case InOut(input: Tree, output: Tree)
  case Quoted(body: Tree)
  case Unquoted(body: Tree)
  case Tup(fields: Ls[Tree])
  case TyTup(tys: Ls[Tree])
  case App(lhs: Tree, rhs: Tree)
  /** Retain prefix syntax to allow operators ending in `>` (except `>` itself) to delimit implicit lambdas during elaboration,
    * similarly to how it works with OpApp.
    * Do note that `>> _ + 1` is a prefix op app but `>>(_ + 1)` is a normal app that does not delimit the `_`. */
  case PrefixOpApp(op: Ident, rhs: Tree)
  case OpApp(lhs: Tree, op: Tree, rhss: Ls[Tree])
  case Jux(lhs: Tree, rhs: Tree)
  case Reft(base: Tree, body: Block)
  case Sel(prefix: Tree, name: Ident)
  case MemberProj(cls: Tree, name: Ident)
  case PrefixApp(kw: Keywrd[Keyword.Prefix], rhs: Tree)
  case InfixApp(lhs: Tree, kw: Keywrd[Keyword.Infix], rhs: Tree)
  case TryFinally(tryBody: Tree, finallyBody: Tree)
  // * New as it is parsed, with its weird precedence – eg (new C)(123). In all versions of New, `mut` and `rsc` are
  // * its modifiers, as in `new mut rsc C(123)`.
  case LexicalNew(
    body: Opt[Tree], rft: Opt[Block], mut: Opt[Keywrd[Keyword.`mut`.type]], rsc: Opt[Keywrd[Keyword.RscLike]])
  case LexicalDynamicNew(cls: Tree, mut: Opt[Keywrd[Keyword.`mut`.type]], rsc: Opt[Keywrd[Keyword.RscLike]])
  // * A desugared version of New that sets it right – eg new(C(123)).
  case ProperNew(
    body: Opt[Tree], rft: Opt[Block], mut: Opt[Keywrd[Keyword.`mut`.type]], rsc: Opt[Keywrd[Keyword.RscLike]])
  // * Dynamic version – eg new! C(123)
  case DynamicNew(cls: Tree, mut: Opt[Keywrd[Keyword.`mut`.type]], rsc: Opt[Keywrd[Keyword.RscLike]])
  case IfLike(kw: Keywrd[Keyword.IfLike], split: Tree)
  case Assert(kw: Keywrd[Keyword.`assert`], cond: Tree, thn: Opt[Tree], els: Opt[Keywrd[Keyword.`else`] -> Tree])
  case SplitPoint()
  case OpSplit(lhs: Tree, ops_rhss: Ls[Tree]) // * the rhss trees are expressions rooted in `SplitPoint`s
  case Case(kw: Keywrd[Keyword.`case`.type], branches: Tree)
  case Region(name: Tree, body: Tree)
  case RegRef(reg: Tree, value: Tree)
  case Effectful(eff: Tree, body: Tree)
  case Outer(name: Opt[Tree])
  case Spread(kw: Keywrd[Keyword.Ellipsis], body: Opt[Tree])
  /** A parameter or function type parameter marked optional with a postfix `?`, as in `fun f(x, y?)`. */
  case Optional(body: Tree)
  case Annotated(annotation: Tree, target: Tree)
  case Directive(prefix: Tree, body: Tree)
  case Constructor(decl: Tree)
  /** Represents a term that has already been elaborated. When desugaring
   *  operator splits in the UCS, the `lhs` of `OpSplit` has already been elaborated
   *  into a `Term`, so we need to embed `Term` into `Tree` using `Trm`. */
  case Trm(term: semantics.Term)
  
  /** Substitute the shared prefix into an operator continuation. Conditional branches
   *  such as `else` can also occur in an `OpSplit`, but only UCS elaboration handles
   *  them: using that split as an ordinary term must report invalid source syntax. */
  def splitOn(acc: Tree)(using Raise): Tree = this match
    case SplitPoint() => acc
    case Sel(pre, id) => Sel(pre.splitOn(acc), id)
    case App(lhs, rhs) => App(lhs.splitOn(acc), rhs)
    case OpApp(lhs, op, rhss) => OpApp(lhs.splitOn(acc), op, rhss)
    case OpSplit(lhs, rhss) => OpSplit(lhs.splitOn(acc), rhss)
    case InfixApp(lhs, kw, rhs) => InfixApp(lhs.splitOn(acc), kw, rhs)
    case _: (Ident | Literal | Error) => acc
    case _ =>
      raise(ErrorReport(msg"Unexpected ${describe} in an operator continuation." -> toLoc :: Nil))
      Error().withLocOf(this)
  
  def children: Vector[Located] = this match
    case _: Empty | _: Error | _: Ident | _: Literal | _: Under | _: Unt => Vector.empty
    case Pun(_, e) => Vector.single(e)
    case Bra(_, e) => Vector.single(e)
    case Block(stmts) => stmts.toVector
    case LetLike(kw, lhs, rhs, body) => lhs +: (rhs.toVector ++ body.toVector)
    case Hndl(lhs, rhs, defs, body) => body match
      case Some(value) => lhs +: rhs +: defs +: value +: Vector.empty
      case None => lhs +: rhs +: defs +: Vector.empty
    case TypeDef(k, head, rhs) => head +: rhs.toVector
    case Modified(_, body) => Vector.single(body)
    case InOut(input, output) => Vector.double(input, output)
    case Quoted(body) => Vector.single(body)
    case Unquoted(body) => Vector.single(body)
    case Tup(fields) => fields.toVector
    case App(lhs, rhs) => Vector.double(lhs, rhs)
    case PrefixOpApp(op, rhs) => Vector.double(op, rhs)
    case OpApp(lhs, op, rhss) => lhs +: op +: rhss.toVector
    case Jux(lhs, rhs) => Vector.double(lhs, rhs)
    case Reft(base, reft) => Vector.double(base, reft)
    case PrefixApp(kw, rhs) => Vector.double(kw, rhs)
    case InfixApp(lhs, kw, rhs) => Vector.triple(lhs, kw, rhs)
    case TermDef(k, head, rhs) => head +: rhs.toVector
    case LexicalNew(body, rft, _, _) => body.toVector ++ rft.toVector
    case LexicalDynamicNew(cls, _, _) => Vector.single(cls)
    case ProperNew(body, rft, _, _) => body.toVector ++ rft.toVector
    case DynamicNew(body, _, _) => Vector.single(body)
    case IfLike(_, split) => Vector.single(split)
    case Assert(_, cond, thn, els) => cond +: (thn.toVector ++ els.toList.map(_._2))
    case Case(_, bs) => Vector.single(bs)
    case Region(name, body) => Vector.double(name, body)
    case RegRef(reg, value) => Vector.double(reg, value)
    case Effectful(eff, body) => Vector.double(eff, body)
    case Outer(name) => name.toVector
    case TyTup(tys) => tys.toVector
    case Sel(prefix, name) => Vector.double(prefix, name)
    case DynAccess(prefix, fld, _) => Vector.double(prefix, fld)
    case Open(bod) => Vector.single(bod)
    case ImportIn(imported, body) => Vector.double(imported, body)
    case Def(lhs, rhs) => Vector.double(lhs, rhs)
    case Spread(kw, body) => Vector.single(kw) ++ body.toVector
    case Optional(body) => Vector.single(body)
    case Annotated(annotation, target) => Vector.double(annotation, target)
    case Directive(prefix, body) => Vector.double(prefix, body)
    case Constructor(decl) => Vector.single(decl)
    case MemberProj(cls, name) => Vector.single(cls)
    case Keywrd(kw) => Vector.empty
    case Dummy => Vector.empty
    case OpSplit(lhs, ops_rhss) => lhs +: ops_rhss.toVector
    case SplitPoint() => Vector.empty
    case TryFinally(tryBody, finallyBody) => Vector.double(tryBody, finallyBody)
    case Trm(trm) => Vector.single(trm)
  
  def describe: Str = this match
    case Empty() => "empty"
    case Error() => "‹erroneous syntax›"
    case Under() => "underscore"
    case Ident(name) => "identifier"
    case IntLit(value) => "integer literal"
    case DecLit(value) => "decimal literal"
    case StrLit(value) => "string literal"
    case BoolLit(value) => s"$value literal"
    case UnitLit(value) => if value then "null" else "undefined"
    case MachineNumLit(num) => s"${num.tpe.name} literal"
    case Unt() => "unit"
    case Bra(k, _) => k.name + " section"
    case Block(stmts) => "block"
    case LetLike(kw, lhs, rhs, body) => kw.name
    case TermDef(k, alphaName, rhs) => "term definition"
    case TypeDef(k, head, rhs) => "type definition"
    case Modified(kw, body) => s"'${kw.name}'-modified ${body.describe}"
    case _: InOut => "input and output bounds"
    case Quoted(body) => "quoted"
    case Unquoted(body) => "unquoted"
    case Tup(fields) => "tuple"
    case TyTup(tys) => "type tuple"
    case App(lhs, rhs) => "application"
    case PrefixOpApp(op, rhs) => "prefix operator application"
    case OpApp(lhs, op, rhss) => "operator application"
    case Jux(lhs, rhs) => "juxtaposition"
    case Reft(base, reft) => "refinement"
    case Sel(prefix, name) => "selection"
    case DynAccess(prefix, name, _) => "dynamic field access"
    case PrefixApp(kw, body) => s"prefix operator '${kw.name}'"
    case InfixApp(lhs, kw, rhs) => s"infix operator '${kw.name}'"
    case LexicalNew(body, _, _, _) => "new"
    case LexicalDynamicNew(cls, _, _) => "dynamic new"
    case ProperNew(body, _, _, _) => "new"
    case DynamicNew(body, _, _) => "dynamic new"
    case IfLike(Keywrd(Keyword.`if`), split) => "if expression"
    case IfLike(Keywrd(Keyword.`while`), split) => "while expression"
    case IfLike(Keywrd(Keyword.`when`), split) => "when expression"
    case Case(_, branches) => "case"
    case Region(name, body) => "region"
    case RegRef(reg, value) => "region reference"
    case Effectful(eff, body) => "effectful"
    case Outer(_) => "outer binding"
    case Hndl(_, _, _, _) => "handle"
    case Def(lhs, rhs) => "defining assignment"
    case Spread(_, _) => "spread"
    case Optional(_) => "optional parameter"
    case Annotated(_, _) => "annotated"
    case Directive(_, _) => "directive"
    case Open(_) => "open"
    case Constructor(_) => "constructor"
    case MemberProj(_, _) => "member projection"
    case Keywrd(kw) => s"'${kw.name}' keyword"
    case Dummy => "‹dummy›"
    case Pun(eql, id) => "pun"
    case SplitPoint() => "split point"
    case OpSplit(lhs, ops_rhss) => "operator split"
    case ImportIn(imported, body) => "local import"
    case Assert(_, _, _, _) => "assertion"
    case TryFinally(_, _) => "try-finally"
    case Trm(t) => t.describe + " term"
  def deparenthesized: Tree = this match
    case Bra(BracketKind.Round, inner) => inner.deparenthesized
    case _ => this
  
  def showDbg(using DebugPrinter): Str =
    this.showAsPlain
  
  // Binding groups use ordinary block syntax: assignments supply initializers,
  // while other entries are binding heads (including declarations and `+=` forms).
  def asLetLike(kw: Keywrd[Keyword.LetLike], body: Opt[Tree]): Tree = this match
    case Annotated(ann, entry) =>
      Annotated(ann, entry.asLetLike(kw, body)).withLocOf(this)
    case entry =>
      val binding = entry match
        case Def(lhs, rhs) => LetLike(kw, lhs, S(rhs), body)
        case lhs => LetLike(kw, lhs, N, body)
      binding.withLocOf(entry)
  
  lazy val desugared: Tree =
    
    object LabelClause:
      def unapply(tree: Tree): Opt[(Ident, Tree)] = tree match
        case InfixApp(labelId: Ident, Keywrd(Keyword.`:`), body) => S(labelId -> body)
        case _ => N
    
    def rewriteImplicitSplitLabels(tree: Tree): Tree = tree match
      case stmt @ InfixApp(lhs, kw @ Keywrd(Keyword.`do`), rhs) =>
        def mkImplicitDoLabel(tree: Tree): Tree =
          PrefixApp(new Keywrd(Keyword.`do`).withLocOf(kw), tree)
        val rhs2 = rhs match
          case LabelClause(_, _) =>
            mkImplicitDoLabel(rhs)
          case block @ Block(stmts) =>
            block.withStmts(stmts.mapConserve:
              case labelClause @ LabelClause(_, _) => mkImplicitDoLabel(labelClause)
              case stmt => stmt
            )
          case _ => return stmt
        InfixApp(lhs, kw, rhs2).withLocOf(stmt)
      case block @ Block(stmts) =>
        block.withStmts(stmts.mapConserve:
          case stmt @ InfixApp(_, kw, _) => rewriteImplicitSplitLabels(stmt)
          case stmt => stmt
        )
      case _ => tree
    
    this match
    case Ident(name) if name.startsWith("'") =>
      StrLit(name.drop(1)).withLocOf(this)
    case IfLike(kw @ Keywrd(Keyword.`when`), split) =>
      // `when { ... }` -> `if this is { ... }`
      val ifKw = new Keywrd(Keyword.`if`).withLocOf(kw)
      val isKw = new Keywrd(Keyword.`is`).withLocOf(kw)
      val thisKw = new Keywrd(Keyword.`this`).withLocOf(kw)
      IfLike(ifKw, InfixApp(thisKw, isKw, split).withLocOf(split)).withLocOf(this)
    case IfLike(kw, split) =>
      val split2 = rewriteImplicitSplitLabels(split)
      if split2 is split then this else IfLike(kw, split2).withLocOf(this)
    case InfixApp(lhs, Keywrd(Keyword.`:`), rhs) =>
      InfixApp(lhs.desugared, Keywrd(Keyword.`:`), rhs.desugared)
    case PrefixApp(kw @ Keywrd(Keyword.`do`), Block(sts))
    if sts.nonEmpty
    =>
      def collectAll[A](opts: Ls[Opt[A]]): Opt[Ls[A]] =
        if opts.forall(_.nonEmpty) then S(opts.map(_.get)) else N
      val labelClauseOpts = sts.map:
        case LabelClause(labelId, body) => S(labelId -> body)
        case _ => N
      collectAll(labelClauseOpts) match
      case S(clauses) =>
        // Only prefix clauses need to host an additional nested `do`; the last clause is the innermost.
        val prefixClauseOpts = clauses.dropRight(1).map:
          case (labelId, labelBody: Block) => S(labelId -> labelBody)
          case _ => N
        collectAll(prefixClauseOpts) match
        case S(prefix) =>
          val (lastId, lastBody) = clauses.last
          // Build `label1: ...; label2: ...; label3: ...` into nested implicit form where
          // each prefix label body appends `do labelNext: ...` as its final statement.
          val nestedClause = prefix.foldRight[Tree](InfixApp(lastId, Keywrd(Keyword.`:`), lastBody)):
            case ((labelId, labelBody), innerClause) =>
              val nestedDo = PrefixApp(new Keywrd(Keyword.`do`).withLocOf(kw), innerClause)
              val newLabelBody = labelBody :+ nestedDo
              InfixApp(labelId, Keywrd(Keyword.`:`), newLabelBody)
          PrefixApp(kw, nestedClause).withLocOf(this)
        case N => this
      case N => this
    case Sel(pre, nme) if nme.name.startsWith("'") =>
      DynAccess(pre.desugared, StrLit(nme.name.drop(1)).withLocOf(nme), true).withLocOf(this)
    
    case Pun(false, id) =>
      InfixApp(id, Keywrd(Keyword.`:`), id)
    
    case LetLike(kw @ Keywrd(Keyword.`let`), Pun(true, id), N, body) =>
      LetLike(kw, id, S(id), body)
    
    case LetLike(kw, group: Block, N, S(body)) =>
      // Nest scoped bindings so `set` restores every assigned value after the body.
      group.stmts.foldRight(body): (binding, body) =>
        binding.asLetLike(kw, S(body)).desugared
    case LetLike(kw, group: Block, N, N) =>
      // An empty binding/assignment group performs no statements and returns
      // Unit, even when used as an expression such as `else set {}`.
      if group.stmts.isEmpty then Unt().withLocOf(group)
      else group.withStmts(group.stmts.map(_.asLetLike(kw, N)))
    
    // TODO generalize to pattern-let and rm this special case
    case LetLike(kw, und @ Under(), r, b) =>
      LetLike(kw, Ident("_").withLocOf(und), r, b)
    
    // `open` keeps its existing expression grammar; a declaration operand makes it a modifier.
    case PossiblyAnnotated(anns, opened @ Open(body: (TypeOrTermDef | Modified | Annotated))) =>
      PossiblyAnnotated(anns, Annotated(Keywrd(Keyword.`open`).withLocOf(opened), body.desugared))
    case PossiblyAnnotated(anns, m: Modified) =>
      PossiblyAnnotated(anns,
        m match
        case Modified(kw @ Keywrd(Keyword.`declare`), s) =>
          Annotated(kw, s.desugared)
        case Modified(kw @ Keywrd(Keyword.`data`), s) =>
          Annotated(kw, s.desugared)
        case Modified(kw @ Keywrd(Keyword.`abstract`), s) =>
          Annotated(kw, s.desugared)
        case Modified(kw @ Keywrd(Keyword.`staged`), s) =>
          Annotated(kw, s.desugared)
        case Modified(kw @ Keywrd(Keyword.`virtual`), s) =>
          Annotated(kw, s.desugared)
        case Modified(kw @ Keywrd(Keyword.`override`), s) =>
          Annotated(kw, s.desugared)
        case Modified(kw @ Keywrd(Keyword.`public`), s) =>
          Annotated(kw, s.desugared)
        case Modified(kw @ Keywrd(Keyword.`private`), s) =>
          Annotated(kw, s.desugared)
        // * A resource modifier applies to a type. One written on a definition is lifted here, so that the definition
        // * is still found under it, allowing the modifier to be rejected there.
        case Modified(kw @ Keywrd(_: Keyword.RscLike), Desugared(d @ PossiblyAnnotated(_, _: TypeOrTermDef))) =>
          Annotated(kw, d)
        case Modified(kw @ Keywrd(Keyword.`mut`), TermDef(ImmutVal, anme, rhs)) =>
          TermDef(MutVal, anme, rhs).withLocOf(this).desugared
        case _ => m
      )
    
    case PossiblyAnnotated(anns, LetLike(letLike, OpApp(lhs, f @ Ident(nme), rhss), N, bodo))
    if nme.endsWith("=") =>
      // TODO only do this if the lhs is non-expansive/a valid assignment receiver?
      PossiblyAnnotated(anns, LetLike(letLike, lhs, S(OpApp(lhs, Ident(nme.init), rhss)), bodo).withLocOf(this).desugared)
    
    case Apps(LexicalDynamicNew(cls, mut, rsc), argss) =>
      DynamicNew(Apps(cls, argss), mut, rsc).withLocOf(this)
    case Apps(LexicalNew(S(body), N, mut, rsc), argss) =>
      ProperNew(S(Apps(body, argss)), N, mut, rsc).withLocOf(this)
    case LexicalNew(bodo, rfto, mut, rsc) =>
      ProperNew(bodo, rfto, mut, rsc).withLocOf(this)
    case InfixApp(Desugared(ProperNew(bodo, N, mut, rsc)), Keywrd(Keyword.`with`), rhs: Block) =>
      ProperNew(bodo, S(rhs), mut, rsc).withLocOf(this)
    
    case _ => this
  
  /**
   * Parse a tree as a parameter.
   * @param inUsing whether the parameter is in a `using` parameter list
   */
  def asParam(inUsing: Bool): Diagnostic \/ ParamTree =
    // * Whether a modifier wrapping `t` modifies the parameter rather than its type. Outside a contextual
    // * parameter list it always does; inside one, only a named parameter is unambiguous - anything else is
    // * written as a bare type, so the modifier belongs to that type instead.
    def modifiesParam(t: Tree): Bool = !inUsing || (t match
      case InfixApp(_: Ident | Optional(_: Ident), Keywrd(Keyword.`:`), _) | SpreadParam(_, _) => true
      case _ => false)
    @tailrec
    def go(t: Tree, flags: FldFlags, modifiers: Set[DeclKind], annotations: Ls[Tree],
        rscMods: Vector[Keywrd[Keyword.RscLike]]): Diagnostic \/ ParamTree = t match
      // * Base Cases.
      // fun f(_)
      case und: Under => 
        R(ParamTree(flags, new Ident("_").withLocOf(und), N, N, modifiers, annotations, rscMods))
      // fun f(a)
      case id: Ident if !inUsing =>
        R(ParamTree(flags, id, N, N, modifiers, annotations, rscMods))
      // fun f(a: A)
      case InfixApp(id: Ident, Keywrd(Keyword.`:`), sign) =>
        R(ParamTree(flags, id, S(sign), N, modifiers, annotations, rscMods))
      // The annotation describes the rest tuple, just as for an ordinary parameter.
      case InfixApp(SpreadParam(id, spd), Keywrd(Keyword.`:`), sign) =>
        R(ParamTree(flags, id, S(sign), S(spd), modifiers, annotations, rscMods))
      case Spread(kw, S(InfixApp(id: Ident, Keywrd(Keyword.`:`), sign))) =>
        R(ParamTree(flags, id, S(sign), S(SpreadKind.fromKw(kw)), modifiers, annotations, rscMods))
      // fun f(..a) | fun f(...a)
      case SpreadParam(id, spd) =>
        R(ParamTree(flags, id, N, S(spd), modifiers, annotations, rscMods))
      
      // * Unwrapping Cases
      // class C(rsc val <...>)
      // * As for `rsc <...>` below, for a `val` parameter, off which `desugared` lifts the modifier to an annotation.
      // * This arm must precede the general annotation arm, which would otherwise record the modifier as an annotation.
      case Annotated(RscModifier(kw), inner) =>
        go(inner, flags, modifiers, annotations, rscMods :+ kw)
      case Annotated(annotation, inner) =>
        go(inner.desugared, flags, modifiers, annotations :+ annotation, rscMods)
      // fun f(module <...>)
      case TypeDef(Mod, inner, N) =>
        go(inner, flags, modifiers + Mod, annotations, rscMods)
      // fun f(pattern <...>)
      case TypeDef(Pat, inner, N) =>
        go(inner, flags.copy(pat = true), modifiers + Pat, annotations, rscMods)
      // class C(val <...>)
      case TermDef(ImmutVal, inner, _) =>
        go(inner, flags.copy(isVal = true), modifiers + ImmutVal, annotations, rscMods)
      // class C(mut val <...>)
      case TermDef(MutVal, inner, _) =>
        go(inner, flags.copy(isVal = true, mut = true), modifiers + MutVal, annotations, rscMods)
      // fun f(using <...>)
      case TermDef(Ins, inner, N) =>
        go(inner, flags, modifiers + Ins, annotations, rscMods)
      // fun f(rsc <...>)
      case Modified(RscModifier(kw), inner) if modifiesParam(inner) =>
        go(inner, flags, modifiers, annotations, rscMods :+ kw)
      // fun f(a?)
      case Optional(inner) =>
        go(inner, flags.copy(opt = true), modifiers, annotations, rscMods)
      // fun f(a?: A)
      case InfixApp(Optional(inner), kw @ Keywrd(Keyword.`:`), sign) =>
        go(InfixApp(inner, kw, sign), flags.copy(opt = true), modifiers, annotations, rscMods)
      // fun f(...a?), which is reported during elaboration
      case Spread(kw, S(Optional(inner))) =>
        go(Spread(kw, S(inner)), flags.copy(opt = true), modifiers, annotations, rscMods)
      // fun f(drop a)
      case PrefixApp(Keywrd(Keyword.`drop`), inner) =>
        go(inner, flags.copy(droppable = true), modifiers, annotations, rscMods)
      
      // * Base Case (for `using` clause)
      // fun f(using A)
      case ty: Tree if inUsing =>
        // In contextual parameter lists, a single Tree as parameter is
        // understood as a type for unnamed contextual parameters, as
        // opposed to that an identifier is understood as the identifier
        // for a regular parameter list.
        R(ParamTree(flags, Ident(""), S(ty), N, modifiers, annotations, rscMods))
      
      // * Default Case
      case _ => L:
        ErrorReport:
          msg"Expected a valid parameter, found ${this.describe}" -> this.toLoc :: Nil
    
    go(this, flags = FldFlags.empty, modifiers = Set.empty, annotations = Nil, rscMods = Vector.empty)

  def isModified(modifier: Keyword | DeclKind): Bool = this match
    case td @ Tree.TypeDef(m, head, N) =>
      (td.extension.isEmpty && td.withPart.isEmpty && m == modifier) || head.isModified(modifier)
    case td @ Tree.TermDef(m, head, N) =>
      (td.extension.isEmpty && td.withPart.isEmpty && m == modifier) || head.isModified(modifier)
    case Modified(Keywrd(m), body) =>
      (modifier is m) || body.isModified(modifier)
    case _ =>
      false

object Tree:
  val DummyApp: App = App(Dummy, Dummy) // TODO change the places where this is used
  val DummyTup: Tup = Tup(Dummy :: Nil)
  def DummyTypeDef(k: TypeDefKind)(using State): TypeDef =
    Tree.TypeDef(k, Tree.Dummy, N)
  object Block:
    def mk(stmts: Ls[Tree])(using State): Tree = stmts match
      case Nil => UnitLit(false)
      case e :: Nil => e
      case es => Block(es)
  object TyApp:
    def apply(lhs: Tree, targs: Ls[Tree]): App =
      App(lhs, TyTup(targs))
    def unapply(t: App): Opt[(Tree, Ls[Tree])] = t match
      case App(lhs, TyTup(targs)) => S(lhs, targs)
      case _ => N
  
  /** Matches a resource modifier keyword, typed as one. */
  object RscModifier:
    def unapply(t: Tree): Opt[Keywrd[Keyword.RscLike]] = t match
      case kw @ Keywrd(rsc: Keyword.RscLike) => S(new Keywrd[Keyword.RscLike](rsc).withLocOf(kw))
      case _ => N
  
  extension (kw: Tree.Keywrd[?])
    def name = kw.kw.name
  
  extension (prefix: PrefixOpApp)
    def toApp: App = new App(prefix.op, PlainTup(prefix.rhs)).withLocOf(prefix)

/**
 * A parameter yet to be elaborated, which is different from
 * semantics.Param. It merely contains the information directly
 * extracted from the syntax tree.
 *
 * @param rscModifiers resource modifiers preceding the parameter name, in source order
 */
case class ParamTree(
  flags: FldFlags, ident: Ident, sign: Opt[Tree], 
  spd: Opt[SpreadKind], modifiers: Set[DeclKind], annotations: Ls[Tree],
  rscModifiers: Vector[Keywrd[Keyword.RscLike]],
)

object SpreadParam:
  def unapply(t: Tree): Opt[(Ident, SpreadKind)] = t match
    // fun f(..a)
    // fun f(...a)
    case Spread(kw, S(id: Ident)) =>
      S(id, SpreadKind.fromKw(kw))
    // fun f(.._)
    // fun f(..._)
    case Spread(kw, S(und: Under)) =>
      S(new Ident("_").withLocOf(und), SpreadKind.fromKw(kw))
    // fun f(..)
    // fun f(...)
    case Spread(kw, N) =>
      S(new Ident("_").withLocOf(kw), SpreadKind.fromKw(kw))
    case _ => N

object Desugared:
  def unapply(t: Tree): S[Tree] = S(t.desugared)

object PlainTup:
  def apply(fields: Tree*): Tree = Tup(fields.toList)

object Apps:
  def apply(t: Tree, as: Ls[Tup]): Tree = as match
    case Nil => t
    case arg :: args => Apps(App(t, arg), args)
  def unapply(t: Tree): S[(Tree, Ls[Tup])] = t match
    case App(Apps(base, args), arg: Tup) => S(base, args :+ arg)
    case t => S(t, Nil)
    
object PossiblyAnnotated:
  def apply(anns: Ls[Tree], t: Tree): Tree = anns.foldRight(t)(Annotated(_, _))
  def unapply(t: Tree): Opt[(Ls[Tree], Tree)] = t match
    case Annotated(q, PossiblyAnnotated(qs, target)) => S(q :: qs, target)
    case other => S((Nil, other))

object PossiblyParenthesized:
  def unapply(t: Tree): S[Tree] = t match
    case Bra(BracketKind.Round, inner) => S(inner)
    case _ => S(t)


sealed abstract class OuterKind(val desc: Str)(using line: Line) extends Ordered[OuterKind]:
  val ordinal: Int = line.value // YOLO
  assert(!OuterKind.kinds.contains(ordinal))
  OuterKind.kinds += (ordinal -> this)
  def compare(that: OuterKind): Int = this.ordinal - that.ordinal
object OuterKind:
  private var counter = 0
  private val kinds = mutable.Map.empty[Int, OuterKind]

// Please don't put any of these on the same line...
case object BlockKind extends OuterKind("block")
sealed abstract class DeclKind(val str: Str, desc: Str)(using Line) extends OuterKind(desc)
sealed abstract class TermDefKind(str: Str, desc: Str)(using Line) extends DeclKind(str, desc):
  /** Whether this kind guarantees that a member stores a value that cannot be reassigned.
    * Record fields can be mutable, and getters can compute a fresh value on each read.
    */
  def isImmutable: Bool = (this is ImmutVal) || (this is Ins)
sealed abstract class ValLike(str: Str, desc: Str)(using Line) extends TermDefKind(str, desc)
sealed abstract class Val(str: Str, desc: Str)(using Line) extends ValLike(str, desc)
case object ImmutVal extends Val("val", "value")
case object MutVal extends Val("mut val", "mutable value")
case object RecordField extends ValLike("field", "record field")
case object LetBind extends ValLike("let", "let binding")
// Constructor parameters can have lexical storage without declaring a selectable member.
case object ParamBind extends ValLike("parameter", "immutable parameter")
case object HandlerBind extends TermDefKind("handler", "handler binding")
case object Fun extends TermDefKind("fun", "function")
case object Ins extends Val("using", "implicit instance")
sealed abstract class TypeDefKind(str: Str, desc: Str)(using Line) extends DeclKind(str, desc)
sealed trait ObjDefKind:
  val desc: Str
sealed trait ClsLikeKind extends ObjDefKind:
  val str: Str
  val desc: Str
case object Cls extends TypeDefKind("class", "class") with ClsLikeKind
case object Trt extends TypeDefKind("trait", "trait") with ObjDefKind
case object Mxn extends TypeDefKind("mixin", "mixin") with ObjDefKind
case object Als extends TypeDefKind("type", "type alias") with ObjDefKind
case object Pat extends TypeDefKind("pattern", "pattern") with ClsLikeKind
case object Obj extends TypeDefKind("object", "object") with ClsLikeKind
case object Mod extends TypeDefKind("module", "module") with ClsLikeKind



trait TermDefImpl extends TypeOrTermDef:
  this: TermDef =>
  
  def isParameterizedMethod: Bool =
    (k is Fun) && paramLists.length > 0
  
  def isSeparateSignature: Bool =
    rhs.isEmpty && paramLists.isEmpty && annotatedResultType.isDefined
  

trait TypeOrTermDef extends Located:
  this: TypeDef | TermDef =>
  
  def describe: Str
  
  def k: DeclKind
  def head: Tree
  
  type MaybeIdent = Diagnostic \/ Ident
  
  lazy val (symbName, name, paramLists, typeParams, annotatedResultType, reft)
      : (Opt[MaybeIdent], MaybeIdent, Ls[Tup], Opt[TyTup], Opt[Tree], Ls[Block]) =
    
    val k = this match
      case td: TypeDef => td.k
      case td: TermDef => td.k
    def rec(t: Tree, symbName: Opt[MaybeIdent], annot: Opt[Tree], refts: Ls[Block]):
      (Opt[MaybeIdent], MaybeIdent, Ls[Tup], Opt[TyTup], Opt[Tree], Ls[Block]) =
      def canonicalize(id: Ident): Ident =
        symbolicSuffixBase(id.name) match
        case S(base) =>
          new Ident(base).withLocOf(id)
        case _ =>
          id
      def symbolicName(id: Ident): Opt[MaybeIdent] =
        symbolicSuffixBase(id.name) match
        case S(_) if symbName.isEmpty => S(R(id))
        case S(_) => S(L:
          ErrorReport:
            msg"Cannot combine an explicit symbolic name with a symbolic suffix identifier." -> id.toLoc :: Nil)
        case _ => symbName
      t match
      
      // use Foo as foo = ...
      case InfixApp(typ, Keywrd(Keyword.`as`), id: Ident) if k == Ins =>
        (S(R(id)), R(id), Nil, N, S(typ), refts)
      
      // use Foo = ...
      case typ if k == Ins =>
        val name = typ.toString // FIXME! This is an extremely hacky way of naming implicit instances
        val id: Ident = Ident(s"instance$$$name")
        (S(R(id)), R(id), Nil, N, S(typ), refts)
      
      // class C { ... }
      case Reft(base, body) =>
        rec(base, symbName, annot, body :: refts)
      
      // In `class C(...): R { ... }`, the parser attaches the brace body to R.
      // Extract it as the class body, just as for a body following `extends`.
      // Parenthesized result refinements remain part of the result annotation.
      case InfixApp(tree, kw @ Keywrd(Keyword.`:`), Reft(ann, body)) if this.isInstanceOf[TypeDef] =>
        rec(InfixApp(tree, kw, ann), symbName, annot, body :: refts)
      
      case InfixApp(tree, Keywrd(Keyword.`:`), ann) =>
        rec(tree, symbName, S(ann), refts)
      
      // fun f
      // fun f(n1: Int)
      // fun f(n1: Int)(nn: Int)
      case Apps(PossiblyParenthesized(id: Ident), paramLists) =>
        (symbolicName(id), R(canonicalize(id)), paramLists, N, annot, refts)
      
      // fun f[T]
      // fun f[T](n1: Int)
      // fun f[T](n1: Int)(nn: Int)
      case Apps(App(PossiblyParenthesized(id: Ident), typeParams: TyTup), paramLists) =>
        (symbolicName(id), R(canonicalize(id)), paramLists, S(typeParams), annot, refts)
      
      case Jux(id: Ident, rhs) =>
        val err = L:
          ErrorReport:
            msg"Invalid ${k.desc} definition head: unexpected ${rhs.describe} in this position" -> rhs.toLoc :: Nil
        (S(err), R(id), Nil, N, annot, refts)
      
      case Jux(lhs, rhs) => // happens in `fun (op) nme` form
        val sn = lhs match
          case Bra(BracketKind.Round, id: Ident) =>
            require(symbName.isEmpty) // TODO
            R(id)
          case Bra(BracketKind.Round, lhs) =>
            L:
              ErrorReport:
                msg"This ${lhs.describe} is not a valid symbolic name" -> lhs.toLoc :: Nil
          case tree =>
            L:
              ErrorReport:
                msg"Invalid ${k.desc} definition head: unexpected ${lhs.describe} in this position" -> lhs.toLoc :: Nil
        rec(rhs, S(sn), annot, refts)
        
      case _ =>
        (N, L(ErrorReport(
          msg"Expected a valid ${k.desc} definition head; found ${t.describe} instead" -> t.toLoc :: Nil)),
          Nil, N, annot, refts)
      
    rec(baseHead, N, N, extensionRefts)
  
  val (baseHead, (extension, extensionRefts), withPart) =
    def splitExt(t: Tree): (Opt[Tree], Ls[Block]) = t match
      case Reft(base, body) =>
        val (base2, refts) = splitExt(base)
        (base2, body :: refts)
      case _ =>
        (S(t), Nil)
    head match
    case InfixApp(InfixApp(base, Keywrd(Keyword.`extends`), ext), Keywrd(Keyword.`with`), wp) =>
      (base, splitExt(ext), S(wp))
    case InfixApp(base, Keywrd(Keyword.`with`), wp) =>
      (base, (N, Nil), S(wp))
    case InfixApp(base, Keywrd(Keyword.`extends`), ext) =>
      (base, splitExt(ext), N)
    case h => 
      (h, (N, Nil), N)
  
  /** The span from this definition's keyword through the end of its head:
    * its name, type and value parameter lists, result annotation, and parent clause.
    * It excludes the definition's bodies (`{ ... }` refinements, `with` parts, and
    * right-hand sides), which can span many lines and are noise in diagnostics
    * that only need to identify the definition, such as arity errors.
    * Modifiers and annotations of the definition are outside of its tree,
    * so they are not covered either.
    * Only the parts written within the definition's own span are included:
    * desugarings can synthesize parts out of trees located elsewhere, as when
    * `semantics.BlockImpl.desugStmts` gives the classes of ADT constructors
    * a parent clause referring to the name of the enclosing class. */
  lazy val headLoc: Opt[Loc] =
    val parts =
      symbName.flatMap(_.toOption).iterator
        ++ name.toOption.toList ++ typeParams.toList
        ++ paramLists ++ annotatedResultType.toList ++ extension
    val written = parts.flatMap(_.toLoc).filter(part => toLoc.forall(_.covers(part)))
    Loc.mk(written).map(head => toLoc.fold(head)(_.left ++ head))
  
end TypeOrTermDef


trait TypeDefImpl(using State) extends TypeOrTermDef:
  this: TypeDef =>
  
  import semantics.*
  
  lazy val symbol: DefinitionSymbol[? <: TypeLikeDef] = k match
    case Cls => ClassSymbol(this, name.getOrElse(Ident("‹error›")))
    case Mod | Obj => ModuleOrObjectSymbol(this, name.getOrElse(Ident("‹error›")))
    case Als => TypeAliasSymbol(name.getOrElse(Ident("‹error›")))
    case Pat => PatternSymbol(
      name.getOrElse(Ident("‹error›")),
      paramLists.headOption,
      rhs.getOrElse(Empty()))
    case Trt | Mxn => ???
  
  // Brace bodies and `with` bodies must expose the same members to builtin lookup
  // and elaboration. Keep all candidates so elaboration can diagnose multiple bodies.
  lazy val bodies: Ls[Tree] = reft ++ withPart
  
  lazy val definedSymbols: Map[Str, BlockMemberSymbol] =
    // val fromParams = 
    // val fromTypeParams = 
    bodies.headOption match
    case S(blk: Block) =>
      blk.definedSymbols.toMap
    case _ =>
      Map.empty
  
  lazy val clsParams: Ls[Ls[TermSymbol]] =
    this.paramLists.map: tup =>
      val pts = tup.fields
      val inUsing = pts.headOption.exists(_.isModified(Ins))
      pts.flatMap(_.desugared.asParam(inUsing = inUsing).toOption).collect:
        case pt @ ParamTree(ident = id, spd = N) =>
          val k = if pt.flags.mut then MutVal else ImmutVal
          TermSymbol(k, symbol.asClsLike, id)
      .toList
    
  lazy val allSymbols = definedSymbols ++
    clsParams.iterator.flatMap(_.iterator.map(s => s.nme -> s)).toMap
