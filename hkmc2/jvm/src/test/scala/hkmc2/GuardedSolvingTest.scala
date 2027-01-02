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

  test("projecting one field per member never follows the entire input graph"):
    // Diff tests cannot tell how many unrelated fields the projection
    // visits. A cycle makes every input reachable from each single use.
    given Elaborator.State = new Elaborator.State
    given ctx: InfCtx = InfCtx.init
    for width <- List(8, 32, 128) do
      val inputs = List.tabulate(width)(i =>
        InfVar(ctx.lvl, InfVarSymbol(TempSymbol(None, None, s"input$i"), ""), isSkolem = false))
      inputs.lazyZip(inputs.tail ::: inputs.head :: Nil).foreach: (seed, copy) =>
        val state = new InfVarState
        state.upperBounds.prepend(SubOr(seed, copy, N))
        ctx.varSt(seed.sym) = state
      val fields = inputs.map(v => Tree.Ident(v.sym.nme) -> v)
      val receiver = new Receiver(Nil, fields, Nil, Nil, mutable.HashMap.empty, Set.empty, N, N, N)
      // Count the total size of the per-member interfaces. Any copied
      // slice of the cycle contains every input and makes this quadratic.
      val size = inputs.iterator.map: v =>
        val body = InfCtx.tupTy(v :: Nil)
        val method = MemberVariables.bindCalls(PolyType(Nil, N, Nil, body), receiver)
        val binders = method match
          case p: PolyType => p.tvs.size
          case _ => 0
        binders + MemberVariables(method).size
      .sum
      assert(size <= 2 * width)

  private def fieldContext(using Elaborator.State): CCtx =
    given Scope = Scope.empty(Scope.Cfg.default)
    given MethodProjection with
      def read(view: ClassLikeType, owner: semantics.BaseTypeSymbol, symbol: semantics.TermSymbol)
          (using InfCtx, CCtx): Opt[Readable] = fail("A product of stored fields needs no method projection")
    CCtx.init(Term.Lit(Tree.IntLit(0)), N)

  test("one structural read shares the receiver substitution across nominal field guarantees"):
    given Elaborator.State = new Elaborator.State
    given ctx: InfCtx = InfCtx.init
    given CCtx = fieldContext
    for width <- List(8, 32, 128) do
      // Count work that a diff test cannot see. Building the argument
      // map and substituting into the shared bound should each inspect
      // the parameters only linearly, regardless of the number of fields.
      var probes = 0
      val parameters = List.tabulate(width): i =>
        val sym = new InfVarSymbol(TempSymbol(N, N, s"T$i"), ""):
          override def hashCode: Int =
            probes += 1
            super.hashCode
        InfVar(ctx.lvl, sym, isSkolem = true)
      val bound = InfCtx.tupTy(parameters)
      val inputs = List.tabulate(width): i =>
        val v = InfVar(ctx.lvl, InfVarSymbol(TempSymbol(N, N, s"input$i"), ""), isSkolem = false)
        val state = new InfVarState
        state.upperBounds.prepend(SubOr(v, bound, N))
        ctx.varSt(v.sym) = state
        v
      val fields = inputs.map(v => Tree.Ident(v.sym.nme) -> v)
      val receiver = new Receiver(parameters, fields, Nil, Nil, mutable.HashMap.empty, Set.empty, N, N, N)
      receiver.recordGuarantees()
      val arguments = List.tabulate(width)(i => InfCtx.litTy(Tree.IntLit(i)))
      val view = ClassLikeType(ctx.prim.objSym, arguments, Nil, arguments.map(_ => false), N)
      val member = MemberType(InfCtx.tupTy(inputs), false, inputs)
      probes = 0
      val projected = receiver.memberBindings(view, member).get
      assert(probes <= 12 * width, s"$width fields required $probes parameter hash probes")
      val expected = InfCtx.tupTy(arguments)
      assert(inputs.forall(v => projected(v.sym).posPart == expected))

  test("polarity propagation takes linearly many steps on chains and shared aliases"):
    // A repeated traversal gives the same type but visits every use for
    // each link. Count the worklist entries processed, independent of CPU time.
    given Elaborator.State = new Elaborator.State
    given InfCtx = InfCtx.init
    for width <- List(16, 128, 1024) do
      val vars = List.tabulate(width)(i =>
        InfVar(1, InfVarSymbol(TempSymbol(None, None, s"link$i"), ""), isSkolem = false))
      val expected = TypeSimplifier.Result(InfCtx.tupTy(vars.map(_ => Bot)), Nil, Nil)
      def check(order: Ls[InfVar], bounds: Ls[SubOr]): Unit =
        val input = TypeSimplifier.Result(InfCtx.tupTy(order), bounds.map(TypeSimplifier.Bound(_, N)), Nil)
        val work = new Polarity(input, vars.toSet)
        var steps = 0
        while work.step() do steps += 1
        assert(steps <= 10 * width)
        assert(work.result() == expected)
        assert(TypeSimplifier.forDisplay(input).component == expected)

      // The last variable considered frees the preceding one, and so on.
      val links = vars.init.lazyZip(vars.tail).map((v, w) => SubOr(v, Bot, S(SubOr(Top, w, N) :: Nil)))
      check(vars.reverse, links)

      // Moving all the uses of the first variable at each substitution
      // would recheck each of these guards once per alias.
      val aliases = vars.init.lazyZip(vars.tail).map((v, w) => SubOr(w, v, N))
      val guarded = vars.indices.iterator.map: i =>
        val tag = InfCtx.litTy(Tree.IntLit(i))
        SubOr(vars.head, tag, S(SubOr(Top, tag, N) :: Nil))
      check(vars, aliases ::: guarded.toList)

  test("polarity elimination preserves the observable solutions of guarded Boolean bounds"):
    // Compare both projections on the two-element lattice. Quantifying
    // over every assignment before and after elimination checks both
    // directions, including constraints that have no solution.
    given Elaborator.State = new Elaborator.State
    given InfCtx = InfCtx.init
    val vars = Vector.tabulate(4)(i =>
      InfVar(1, InfVarSymbol(TempSymbol(None, None, s"v$i"), ""), isSkolem = false))
    val index = vars.zipWithIndex.toMap
    def solutions(input: TypeSimplifier.Result): Set[Int] =
      val outputs = input.body match
        case TupleType(fields) => fields.map(_._2)
        case _ => fail("expected product")
      (0 until (1 << vars.size)).iterator.flatMap: bits =>
        def value(t: Type): Bool = t match
          case Bot => false
          case Top => true
          case v: InfVar => (bits & (1 << index(v))) != 0
          case Neg(x) => !value(x)
          case Union(l, r) => value(l) || value(r)
          case Inter(l, r) => value(l) && value(r)
          case _ => fail("expected Boolean expression")
        def holds(c: SubOr): Bool = !value(c.x) || value(c.y) || c.cs.exists(_.forall(holds))
        if input.bounds.forall(b => holds(b.c)) then
          // Each observable output may widen independently. Its bitmask
          // must therefore contain all the bits of this lower bound.
          val lower = outputs.foldLeft(0)((n, t) => n * 2 + (if value(t) then 1 else 0))
          (0 until (1 << outputs.size)).iterator.filter(u => (lower & u) == lower)
        else Iterator.empty
      .toSet
    val random = new scala.util.Random(0)
    def atom(): Type = vars(random.nextInt(vars.size))
    def term(): Type = random.nextInt(10) match
      case 0 => Top
      case 1 => Bot
      case 2 => Neg(atom())
      case 3 => Union(atom(), atom())
      case 4 => Inter(atom(), atom())
      case _ => atom()
    def bound(depth: Int): SubOr =
      val more = depth > 0 && random.nextBoolean()
      SubOr(term(), term(), Option.when(more)(List.fill(1 + random.nextInt(2))(bound(depth - 1))))
    for i <- 0 until 4096 do
      val constraints = List.fill(1 + random.nextInt(6))(TypeSimplifier.Bound(bound(2), None))
      val input = TypeSimplifier.Result(InfCtx.tupTy(vars.head :: Neg(vars(1)) :: term() :: Nil), constraints, Nil)
      val expected = solutions(input)
      val output = new Polarity(input, vars.toSet).result()
      assert(expected == solutions(output), s"case $i, $input to $output")
      val projected = TypeSimplifier.forDisplay(input).component
      assert(expected == solutions(projected), s"case $i, $input to $projected")
      // A failed check may deliberately preserve its original constraints
      // for diagnostics. Check stability on satisfiable inputs.
      if expected.nonEmpty then
        assert(new Polarity(projected, vars.toSet).result() == projected, s"case $i, $input")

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
    for width <- List(8, 32, 128) do
      val fields = List.tabulate(width): i =>
        val variable = InfVar(1, InfVarSymbol(TempSymbol(None, None, s"source$i"), ""), isSkolem = false)
        Tree.Ident(s"field$i") -> variable
      val source = InfCtx.refinedObj(fields)
      val targets = fields.indices.map(i => InfCtx.litTy(Tree.IntLit(i))).toList
      val required = InfCtx.refinedObj(fields.lazyZip(targets).map((f, t) => f._1 -> t).reverse)
      given CCtx = fieldContext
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
