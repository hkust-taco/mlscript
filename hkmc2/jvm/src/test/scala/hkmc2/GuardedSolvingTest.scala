package hkmc2
package typing.logicsub

import org.scalatest.funsuite.AnyFunSuite

import hkmc2.utils.*, shorthands.*
import semantics.{Elaborator, InfVarSymbol, TempSymbol, Term}
import syntax.Tree
import scala.collection.mutable

/** Checks bounds on the work and storage of guarded inference. Diff tests
  * exercise the inferred schemes but cannot count the stored graph or
  * isolate a single simplification snapshot from subsequent display. */
class GuardedSolvingTest extends AnyFunSuite:
  private val compiler = TestFolders.compilerCtx(os.pwd)
  private given DebugPrinter = new DebugPrinter()
  private given TL = TraceLogger.silent
  private given Raise = diagnostic => fail(diagnostic.theMsg)
  private given Elaborator.Ctx = compiler.getPrelude(compiler.paths.preludeFile).ctx
  private given Config = compiler.rootConfig

  test("repeated products interpret one body per distinct alias application"):
    // A source test observes the final type but cannot distinguish sharing
    // from repeatedly interpreting identical children during a traversal.
    import semantics.{BlockMemberSymbol, FldFlags, TypeAliasSymbol, TypeDef, TyParam, VarSymbol}
    given Elaborator.State = new Elaborator.State
    given InfCtx = InfCtx.init
    val parameter = new VarSymbol(Tree.Ident("T"), mut = false)
    val symbol = new TypeAliasSymbol(Tree.Ident("Dup"))
    val definition = TypeDef(N, symbol, new BlockMemberSymbol("Dup", Nil),
      TyParam(FldFlags.empty, N, parameter)(N, N, N) :: Nil, S(Term.Rcd(false, Nil)), N, Nil)(N, N)
    var visits = 0
    val template = new AliasTemplate(new AliasScope, definition, Set.single(parameter), env =>
      visits += 1
      val child = env(parameter).posPart
      InfCtx.refinedObj((Tree.Ident("left") -> child) :: (Tree.Ident("right") -> child) :: Nil))
    def nested(depth: Int): Type = (0 until depth).foldLeft[Type](Bot): (ty, _) =>
      template.bind(ty :: Nil)(_ => fail("unexpected capture"))
    val roots = Iterator(nested(128), nested(128), nested(64))
    assert(CallDomain.of(roots).contains(Bot))
    assert(CallDomain.of(Iterator.single(nested(128))).contains(Bot))
    assert(visits == 128)

  test("publishing many members shares the work and storage for receiver inputs"):
    // A diff test can check the inferred types but cannot detect a walk
    // and a copy of the whole input graph for each individual member.
    given Elaborator.State = new Elaborator.State
    given ctx: InfCtx = InfCtx.init
    def variable(name: Str) =
      InfVar(ctx.lvl, InfVarSymbol(TempSymbol(None, None, name), ""), isSkolem = false)
    for width <- List(8, 32, 128) do
      val inputs = List.tabulate(width)(i => variable(s"input$i"))
      val results = List.tabulate(width)(i => variable(s"copy$i"))
      // The only edge to each result lives on its constructor input.
      inputs.lazyZip(results).foreach: (seed, copy) =>
        val state = new InfVarState
        state.upperBounds.prepend(SubOr(seed, copy, N))
        ctx.varSt(seed.sym) = state
      var visits = 0
      val publish = new MemberTypes(inputs, _ =>
        visits += 1
        false)
      val retained = mutable.HashSet.empty[Identity[Ls[InfVar]]]
      results.foreach: copy =>
        val own = variable("local")
        val member = publish(WhenInhabited.always(InfCtx.tupTy(copy :: own :: Nil)))
        var rest = member.scheme.tvs
        while rest.nonEmpty && retained.add(new Identity(rest)) do rest = rest.tail
      info(s"width $width, $visits variable visits, ${retained.size} retained binder nodes")
      assert(visits <= 4 * width)
      assert(retained.size <= 4 * width)

  test("a bounded snapshot retains the obligations beyond the sixteenth round"):
    given Elaborator.State = new Elaborator.State
    given InfCtx = InfCtx.init
    val vars = List.tabulate(21)(i =>
      InfVar(1, InfVarSymbol(TempSymbol(None, None, s"domain$i"), ""), isSkolem = true))
    val seed = SubOr(vars.head, Bot, N)
    val links = vars.init.lazyZip(vars.tail).map((prev, next) =>
      SubOr(next, Bot, Some(SubOr(Top, prev, N) :: Nil)))
    val input = TypeSimplifier.Result(InfCtx.tupTy(vars), (seed :: links).map(TypeSimplifier.Bound(_, None)), Nil)
    val (_, output) = TypeSimplifier.forDisplay(input).view(false)
    assert(output.clauses.toSet == (vars.take(17).map(SubOr(_, Bot, N)) ::: links.drop(16)).toSet)

  test("guard implication lookup finds union members with linearly many probes on one subject"):
    given Elaborator.State = new Elaborator.State
    given InfCtx = InfCtx.init
    val subject = InfVar(1, InfVarSymbol(TempSymbol(None, None, "subject"), ""), isSkolem = true)
    val result = InfVar(1, InfVarSymbol(TempSymbol(None, None, "result"), ""), isSkolem = true)
    for width <- List(32, 128, 512) do
      val limits = Vector.tabulate(width)(i => InfCtx.litTy(Tree.IntLit(i)))
      val facts = new StructuralFacts
      var probes = 0
      val assumptions = new TypeSimplifier.GuardAssumptions((a, b) =>
        probes += 1
        facts.below(a, b))
      val scope = new assumptions.Conjunction(limits.iterator.map(t =>
        SubOr(subject, t, Some(SubOr(t, result, N) :: Nil))).toList)
      for i <- limits.indices do
        val a = limits(i)
        val b = limits((i + 1) % width)
        val premises = scope.consequences(SubOr(subject, Union(a, b), N), _ => true).toList
        assert(assumptions.bounds(premises, result, lower = true).toSet == Set(a, b))
      assert(probes <= width * 20)

  test("wide record comparisons share the emptiness tests across all target fields"):
    given Elaborator.State = new Elaborator.State
    given InfCtx = InfCtx.init
    given Scope = Scope.empty(Scope.Cfg.default)
    given MethodProjection with
      def read(view: ClassLikeType, owner: semantics.BaseTypeSymbol, symbol: semantics.TermSymbol)
          (using InfCtx, CCtx): Opt[Readable] = fail("A product of stored fields needs no method projection")
    for width <- List(8, 32, 128) do
      val fields = List.tabulate(width): i =>
        val variable = InfVar(1, InfVarSymbol(TempSymbol(None, None, s"source$i"), ""), isSkolem = false)
        Tree.Ident(s"field$i") -> variable
      val source = InfCtx.refinedObj(fields)
      val targets = fields.indices.map(i => InfCtx.litTy(Tree.IntLit(i))).toList
      val required = InfCtx.refinedObj(fields.lazyZip(targets).map((f, t) => f._1 -> t).reverse)
      given CCtx = CCtx.init(Term.Lit(Tree.IntLit(0)), None)
      summon[InfCtx].constrain(SubOr(source, required, N))

      val visited = mutable.HashSet.empty[Identity[SubOr]]
      val empty = mutable.HashSet.empty[Type]
      val comparisons = mutable.HashSet.empty[(Type, Type)]
      var edges = 0
      def visit(c: SubOr): Unit = if visited.add(new Identity(c)) then
        if c.y.toBasic == Bot then empty += c.x.toBasic
        else comparisons += c.x.toBasic -> c.y.toBasic
        c.cs.foreach(_.foreach: next =>
          edges += 1
          visit(next))
      TypeSimplifier.snapshot(source).bounds.foreach(b => visit(b.c))
      assert(empty.toSet == fields.iterator.map(_._2).toSet)
      assert(comparisons.toSet == fields.lazyZip(targets).map((f, t) => f._2 -> t).toSet)
      assert(visited.size + edges <= 4 * width)
