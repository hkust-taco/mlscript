package hkmc2
package typing.logicsub

import org.scalatest.funsuite.AnyFunSuite

import hkmc2.utils.*, shorthands.*
import semantics.{Elaborator, InfVarSymbol, TempSymbol}

/** A diff test can observe the final scheme but cannot isolate one snapshot
  * from the subsequent simplification for display. Check that a long dependency
  * chain advances one round at a time and retains the unprocessed suffix. */
class GuardedSolvingTest extends AnyFunSuite:
  test("a bounded snapshot retains the obligations beyond the sixteenth round"):
    val compiler = TestFolders.compilerCtx(os.pwd)
    given DebugPrinter = new DebugPrinter()
    given TL = TraceLogger.silent
    given Raise = diagnostic => fail(diagnostic.theMsg)
    given Elaborator.Ctx = compiler.getPrelude(compiler.paths.preludeFile).ctx
    given Config = compiler.rootConfig
    given Elaborator.State = new Elaborator.State
    given InfCtx = InfCtx.init
    val vars = List.tabulate(21)(i =>
      InfVar(1, InfVarSymbol(TempSymbol(None, None, s"domain$i")), isSkolem = true))
    val seed = SubOr(vars.head, Bot)
    val links = vars.init.lazyZip(vars.tail).map((prev, next) =>
      SubOr(next, Bot, Some(SubOr(Top, prev) :: Nil)))
    val input = TypeSimplifier.Result(InfCtx.tupTy(vars), (seed :: links).map(TypeSimplifier.Bound(_, None)))
    val (_, output) = TypeSimplifier.forDisplay(input).view(false)
    assert(output.clauses.toSet == (vars.take(17).map(SubOr(_, Bot)) ::: links.drop(16)).toSet)
