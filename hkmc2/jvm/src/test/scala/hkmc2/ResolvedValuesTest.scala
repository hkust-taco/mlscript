package hkmc2
package semantics

import org.scalatest.funsuite.AnyFunSuite
import hkmc2.utils.*, shorthands.*

/** Checks the ownership and lifetime of resolution observations. Imports and later worksheet blocks
  * must preserve completed snapshots without keeping a copy of the observations, and temporary field
  * discovery must release its graph references. */
class ResolvedValuesTest extends AnyFunSuite:
  test("completed observations are isolated from worksheet and import consumers"):
    given owner: Elaborator.State = new Elaborator.State
    given defining: ResolutionContext = owner.newResolverState.context
    val inputs = owner.newResolverState.workspace.resolvedValues
    val symbol = VarSymbol(new syntax.Tree.Ident("value"), mut = true)
    val source = new TermShapeHost
    val views = new TermShapeHost
    inputs.register(symbol)(source.subscribeToShapes)((_, record) => views.subscribeToShapes(record))
    val initial = DynShape()
    source.publish(initial)
    views.publish(initial)
    val empty = VarSymbol(new syntax.Tree.Ident("empty"), mut = false)
    inputs.register(empty)(_ => ())((shape, record) => record(shape))
    val lateView = UnknownValueShape.at(Term.UnitVal())
    views.publish(lateView)
    defining.completeBlock(Term.UnitVal())
    def observations = inputs.observations(symbol).toList
    val snapshot = observations
    val first = new Elaborator.State().newResolverState.context
    val second = new Elaborator.State().newResolverState.context
    val later = UnknownValueShape.at(Term.UnitVal())
    val other = UnknownValueShape.at(Term.Lit(syntax.Tree.IntLit(1)))
    source.publish(later)(using first)
    source.publish(other)(using second)
    source.publish(other)(using defining)
    assert(source.currentShapes(using first).toSet == Set(initial, later))
    assert(source.currentShapes(using second).toSet == Set(initial, other))
    assert(source.currentShapes(using defining).toSet == Set(initial, other))
    assert(snapshot == List(initial, lateView))
    assert(inputs.isPrepared(empty) && inputs.observations(empty).isEmpty)
    assert(observations == snapshot)
    // Each consumer copies the source that it published to, and no host of the observations.
    assert(first.copiedHostCount == 1)
    assert(second.copiedHostCount == 1)
    assert(defining.copiedHostCount == 1)
    // A view subscribed before completion can deliver later, even without a new value from the source.
    views.publish(later)(using first)
    views.publish(other)(using defining)
    assert(first.copiedHostCount == 2)
    assert(defining.copiedHostCount == 2)
    assert(observations == snapshot)

  private class Harness:
    import io.PlatformPath.given
    given owner: Elaborator.State = new Elaborator.State
    val graph = owner.newResolverState
    given context: ResolutionContext = graph.context
    given Raise = diagnostic => fail(diagnostic.theMsg)
    given DebugPrinter = new DebugPrinter
    val directory = TestFolders.mainTestDir(os.pwd)
    given Config = Config.default(directory)
    given CompilerCtx = CompilerCtx.fresh(io.FileSystem.default, TestFolders.compilerPaths(os.pwd), summon[Config])
    val resolver = NewResolver(Elaborator.Ctx.empty, summon[Config])

  // Diff tests exercise both result constraints but cannot see extra subscriptions retained by their bodies.
  test("collecting erasure inputs leaves declared result flows unchanged"):
    val h = new Harness
    import h.given
    val memberBody = Term.UnitVal()
    val lambdaBody = Term.UnitVal()
    val params = PlainParamList(Nil)(N)
    val lam = new Term.Lam(params, lambdaBody)(S(Term.UnitVal()))
    val symbol = TermSymbol(syntax.Fun, N, syntax.Tree.Ident("f"))
    val member = TermDefinition(syntax.Fun, BlockMemberSymbol("f", Nil), symbol, params :: Nil, Nil,
      N, S(Term.UnitVal()), S(memberBody), TermDefFlags.empty, Modulefulness.none, Nil, N)(N, N, N)
    val block = new Term.Blk(member :: Nil, lam)
    h.resolver.checkDeclaredResult(lambdaBody, lam.declaredResult.get)
    h.resolver.registerDefinitionSignature(symbol, member.params, Nil, Nil, member.sign.get, N)
    symbol.defn = S(member)
    def subscriptions = (memberBody.shapeListeners.size, lambdaBody.shapeListeners.size)
    val before = subscriptions
    h.graph.workspace.resolvedValues.observeBlock(block, h.resolver)(())
    assert(subscriptions == before)

  // Diff tests can check the fields of each block, but cannot detect temporary observers accumulating
  // in the sealed graph. Reuse the syntax so no new source hosts contribute to its size.
  test("completing field discovery does not grow the sealed graph"):
    val h = new Harness
    import h.{graph, resolver, given}
    val block = new Term.Blk(Nil, Term.UnitVal())
    graph.workspace.resolvedValues.observeBlock(block, resolver)(())
    graph.context.completeBlock(block)
    (1 to 10).foreach: _ =>
      graph.workspace.resolvedValues.observeBlock(block, resolver)(())
      // Reusing completed syntax should neither enqueue new hosts for
      // completion nor require private copies of the existing ones.
      assert(graph.workspace.pending.isEmpty)
      graph.context.completeBlock(block)
      assert(graph.context.copiedHostCount == 0)
