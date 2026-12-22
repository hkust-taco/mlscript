package hkmc2
package typing
package logicsub

import scala.collection.mutable
import semantics.*, Term.*
import syntax.{Fun, ImmutVal, Mod}
import utils.*, shorthands.*

/** Orders a block's definitions by their resolved dependencies. Each group can
  * use the completed signatures of all earlier groups. Strict statements
  * retain their source order, including inside a recursive group.
  *
  * A module contributes its members directly to the enclosing graph. A class
  * or object contributes one vertex here and has its own graph inside. A use
  * of a member from outside that graph needs the enclosing instance signature.
  */
private[logicsub] object DefinitionGroups:
  /** Whether `term` is a function literal that the checker types as a function. Evaluating one
    * creates a function and runs none of its body. The checker supports no literal that takes
    * context parameters, which counts as an ordinary expression. */
  def closure(term: Term): Bool = term match
    case Lam(ps, _) => !ps.flags.ctx
    case _ => false

  /** Only a function body or a literal closure can wait until a call to
    * run. Other initializers must run once in strict statement order. */
  def delayed(td: TermDefinition): Bool = td.k === Fun || (td.k === ImmutVal && td.sign.isEmpty &&
    td.body.exists(closure))

  /** A declaration followed immediately by its defining statement initializes
    * one fresh binding. Every other definition can run after a previous read
    * or repeatedly in a loop or closure. */
  object Initializer:
    def unapply(stats: Ls[Statement]): Opt[(DefineVar, Ls[Statement])] = stats match
      case LetDecl(sym, _) :: (binding @ DefineVar(target, _)) :: rest if sym is target => S(binding -> rest)
      case _ => N

  /** A statement of the block, at position `index` among its vertices. `initializer` tells whether the
    * statement is the definition that directly follows the declaration of its variable, as in
    * `let x = e`, so that no code runs between the two. A definition `x = e` at any other place
    * writes a variable that closures and branches may already use. */
  final class Node(val statement: Statement, val index: Int, val initializer: Bool):
    private[DefinitionGroups] val edges = mutable.LinkedHashSet.empty[Node]
    def recursive: Bool = edges.contains(this)

  def apply(stats: Ls[Statement])(using codegen.Erasure): Ls[Ls[Node]] =
    val nodes = mutable.ArrayBuffer.empty[Node]
    val definitions = mutable.HashMap.empty[Symbol, Node]
    var previous = Option.empty[Node]

    def add(stat: Statement, strict: Bool, initializer: Bool): Node =
      val node = new Node(stat, nodes.length, initializer)
      nodes += node
      if strict then
        // One edge suffices to order the whole chain of initializers.
        previous.foreach(node.edges.add)
        previous = S(node)
      node

    // Elaboration reports the definitions that give one member several bodies of the same kind, and
    // resolves the uses of the member to the last of them. Only that definition takes part in checking:
    // an earlier one would be checked against a type that the block gives the member for another body.
    def redefined(td: TermDefinition, rest: Ls[Statement]): Bool =
      td.body.isDefined &&
        // Most members have one definition tree, and need no search of the statements that follow.
        td.sym.trees.count { case tree: syntax.Tree.TermDef => tree.rhs.isDefined && tree.k == td.k; case _ => false } > 1 &&
        rest.exists:
          case later: TermDefinition => (later.sym is td.sym) && later.k == td.k && later.body.isDefined
          case _ => false

    def collect(stats: Ls[Statement]): Unit = stats match
      case Nil => ()
      case Initializer(binding, rest) =>
        val node = add(binding, strict = true, initializer = true)
        definitions(binding.sym) = node
        collect(rest)
      case (decl @ LetDecl(sym, _)) :: rest =>
        definitions(sym) = add(decl, strict = true, initializer = false)
        collect(rest)
      case stat :: rest =>
        stat match
          case mod: ModuleOrObjectDef if Inheritance.isExternal(mod) => ()
          case mod: ModuleOrObjectDef if mod.kind is Mod =>
            collect(mod.body.blk.stats)
            mod.body.blk.res match
              case _: OmittedResult => ()
              case term => add(term, strict = true, initializer = false)
          case pd: PatternDef =>
            val node = add(pd, strict = false, initializer = false)
            definitions(pd.sym) = node
            definitions(pd.bsym) = node
          case cls: (ClassDef | ModuleOrObjectDef) =>
            definitions(cls.sym) = add(cls, strict = cls.kind isnt syntax.Cls, initializer = false)
          case td: TermDefinition if redefined(td, rest) => ()
          case td: TermDefinition =>
            val node = add(td, strict = !delayed(td) && td.body.isDefined, initializer = false)
            if td.body.isDefined || td.tsym.defn.forall(_.body.isEmpty) then
              definitions(td.sym) = node
              definitions(td.tsym) = node
          case _ => add(stat, strict = stat.isInstanceOf[Term | DefineVar | RcdField | RcdSpread], initializer = false)
        collect(rest)
    collect(stats)

    // Project a reference to a nested member onto its nearest enclosing
    // vertex in this graph. A declared function signature breaks the
    // dependency on the implementation, even in a polymorphic cycle.
    def dependency(sym: Symbol): Opt[Node] = definitions.get(sym) match
      case S(node) => node.statement match
        case td: TermDefinition if td.k === Fun && td.fullSignature.nonEmpty && td.publicParams.nonEmpty => N
        case _ => S(node)
      case N => sym match
        case ctor: ClassCtorSymbol => dependency(ctor.associatedCls)
        case t: TermSymbol => t.owner.flatMap(dependency)
        case cls: (ClassSymbol | ModuleOrObjectSymbol) => cls.defn.flatMap(_.owner).flatMap(dependency)
        case _ => N

    def scan(node: Node): Unit =
      val seen = mutable.HashSet.empty[Identity[Statement]]
      def use(sym: Symbol): Unit = dependency(sym).foreach(node.edges.add)
      def visit(stat: Statement): Unit = if seen.add(Identity(stat)) then
        stat match
          case SimpleRef(sym) => use(sym)
          case ref: MemberRef =>
            use(ref.sym)
            ref.resolvedTargets.foreach(use)
          case sel: NewSel =>
            sel.resolvedTargets.foreach(use)
            visit(sel.prefix)
          case New(cls, args, refinement) =>
            cls.classHead.resolvedSym.flatMap(_.asClsOrMod).foreach(use)
            args.foreach(visit)
            refinement.foreach((_, body) => visit(body.blk))
          case td: TermDefinition => td.body.foreach(visit)
          case pd: PatternDef => pd.pattern.subTerms.foreach(visit)
          case cls: ClassLikeDef =>
            cls.ext.foreach(visit)
            visit(cls.body.blk)
          case Asc(term, _) => visit(term)
          case Lam(_, body) => visit(body)
          case TyApp(term, _) => visit(term)
          case _: (Import | semantics.TypeDef) => ()
          case _ => stat.subStatements.foreach(visit)
      visit(node.statement)
    nodes.foreach(scan)
    SccAnalysis.sccsFrom[Node](_.edges, nodes).map:
      case single @ (_ :: Nil) => single
      case cycle => cycle.sortBy(_.index)
