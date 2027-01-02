package hkmc2
package semantics

import org.scalatest.funsuite.AnyFunSuite
import hkmc2.syntax.{Cls, Tree}
import hkmc2.utils.*, shorthands.*


/** An occurrence whose candidates the test supplies explicitly, including
  * forward references that receive their first candidate after observation.
  */
private[hkmc2] def testResolution(source: Term)(using owner: Elaborator.State): TypeResolution =
  TypeResolution.written(source)(_ => ())(using owner.newResolverState.context)

/** A diff test cannot observe graph identity during listener replay or distinguish
  * shared inference nodes from copies that happen to publish the same candidates.
  */
class TypeResolutionTest extends AnyFunSuite:
  test("recursive type interpretations and selected targets share their unfinished nodes"):
    given owner: Elaborator.State = new Elaborator.State
    given context: ResolutionContext = owner.newResolverState.context
    val term = Term.UnitVal()
    val first = TypeAliasSymbol(Tree.Ident("First"))
    val other = TypeAliasSymbol(Tree.Ident("Other"))
    val written = TypeResolution.written(term): node =>
      assert(TypeResolution.written(term)(_ => fail("Recursive initialization")) eq node)
      val base = TypeResolution.selected(node, first): target =>
        assert(TypeResolution.selected(node, first)(_ => fail("Recursive selection")) eq target)
        target.publish(TypeShape.Unit)
      assert(base ne node)
      assert(TypeResolution.selected(node, other)(_ => ()) ne base)
      base.listen(node.publish)
    assert(written.currentShapes.toList == List(TypeShape.Unit))
    assert(testResolution(term) eq written)
    assert(testResolution(Term.UnitVal()) ne written)

  test("a recursive result connects once per activation and consumer"):
    given owner: Elaborator.State = new Elaborator.State
    val source = owner.newResolverState.context
    val term = Term.UnitVal()
    val scheme = testResolution(term)
    val parameter = VarSymbol(Tree.Ident("A"), mut = false)
    def activation() = source.instantiateTypeParameters(scheme, FlowSymbol.app(), parameter :: Nil, S(Set.empty))
    val first = activation()
    val second = activation()
    def result(instances: TypeSubstitution)(using ResolutionContext): DeclaredType =
      TypeResolution.result(term, instances, N): tpe =>
        val recursive = TypeResolution.result(term, instances, N)(_ => fail("Reconnected result"))
        assert(recursive.resolution eq tpe.resolution)
        tpe.resolution.publish(TypeShape.Unit)
    val a = result(first)(using source)
    val b = result(second)(using source)
    assert(a.resolution ne scheme)
    assert(a.resolution ne b.resolution)
    val consumer = new Elaborator.State().newResolverState.context
    val imported = consumer.inGraph(source)
    (1 to 1000).foreach: _ =>
      assert(result(first)(using imported).resolution eq a.resolution)
      assert(result(second)(using source).resolution eq b.resolution)
    a.resolution.publish(TypeShape.Top)(using imported)
    assert(a.resolution.currentShapes(using imported).size == 2)
    assert(a.resolution.currentShapes(using source).size == 1)
    assert(b.resolution.currentShapes(using imported).size == 1)

  test("operator results share a node across activations but keep separate classes and source sites"):
    given owner: Elaborator.State = new Elaborator.State
    given context: ResolutionContext = owner.newResolverState.context
    def primitive(name: Str): ClassSymbol =
      val id: Tree.Ident = Tree.Ident(name)
      val cls = ClassSymbol(Tree.TypeDef(Cls, id, N), id)
      cls.defn = S(ClassDef.Plain(N, Cls, cls, BlockMemberSymbol(name, Nil), Nil, N,
        ObjBody(Term.Blk(Nil, Term.UnitVal())), N, Nil, Nil, N, Nil, selfType = N)(N, N, N))
      cls
    def application() = new Term.App(Term.Missing, Term.UnitVal())(
      new Tree.App(Tree.Ident("+"), Tree.Tup(Nil)), N, FlowSymbol.app())
    val int = primitive("Int")
    val num = primitive("Num")
    val first = application()
    val second = application()
    val parameter = VarSymbol(Tree.Ident("A"), mut = false)
    val instances = context.instantiateTypeParameters(testResolution(first), FlowSymbol.app(), parameter :: Nil, S(Set.empty))
    val result = TypeResolution.operatorResult(int, first)(using context.withInstances(instances))
    assert(TypeResolution.operatorResult(int, first).resolution eq result.resolution)
    assert(TypeResolution.operatorResult(num, first).resolution ne result.resolution)
    assert(result.resolution.source eq first)
    assert(TypeResolution.operatorResult(int, second).resolution.source eq second)
