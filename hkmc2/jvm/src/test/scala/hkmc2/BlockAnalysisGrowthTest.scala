package hkmc2
package codegen

import org.scalatest.funsuite.AnyFunSuite

import hkmc2.semantics.{Elaborator, LabelSymbol, TempSymbol}
import hkmc2.syntax.Tree
import hkmc2.utils.*, shorthands.*


/** Diff tests check the results of an analysis, but cannot measure how much
  * memory it allocates as the block grows.
  */
abstract class BlockAnalysisGrowthTest extends AnyFunSuite:

  protected def analyze(block: Block): Unit

  protected given Elaborator.State = new Elaborator.State
  protected val input = Value.SimpleRef(TempSymbol(N, N))(N)

  protected def checkGrowth(small: Int, large: Int)(build: Int => Block): Unit =
    val allocation = java.lang.management.ManagementFactory.getThreadMXBean match
      case bean: com.sun.management.ThreadMXBean if bean.isThreadAllocatedMemorySupported => bean
      case _ => cancel("This JVM does not expose thread allocation counters")
    allocation.setThreadAllocatedMemoryEnabled(true)
    def measure(n: Int): Long =
      def allocated(): Long =
        // Each block caches freeVars. Measure the first read on a fresh block.
        val block = build(n)
        val before = allocation.getCurrentThreadAllocatedBytes
        analyze(block)
        allocation.getCurrentThreadAllocatedBytes - before
      allocated()
      allocated().min(allocated())
    val baseline = measure(small)
    val bytes = measure(large)
    // The input grows at most fourfold. Allow room for hash trie depth and
    // JVM bookkeeping while ruling out repeated copies of all preceding facts.
    assert(bytes <= baseline * 8, s"Analysis allocated $baseline bytes for $small and $bytes for $large")

  test("successive non-literal assignments share continuation facts"):
    checkGrowth(64, 256): n =>
      (1 to n).foldLeft[Block](End()): (rest, _) =>
        Assign(TempSymbol(N, N), input, rest)

  test("nested branches share sets from the larger arm"):
    checkGrowth(64, 256): n =>
      (1 to n).foldLeft[Block](End()): (body, i) =>
        val branch = Assign(TempSymbol(N, N), input, body)
        Match(input, (Case.Lit(Tree.IntLit(i)) -> branch) :: Nil, N, End())

  test("nested labels share sets from their bodies"):
    checkGrowth(64, 256): n =>
      (1 to n).foldLeft[Block](End()): (body, _) =>
        Label(LabelSymbol(N), false, Assign(TempSymbol(N, N), input, body), End())


class SpecializedSwitchGrowthTest extends BlockAnalysisGrowthTest:

  protected def analyze(block: Block): Unit =
    val _ = new PostCondAnalysis().analyze(block)

  test("joining many branches with distinct writes avoids copying every prefix"):
    checkGrowth(64, 256): n =>
      val arms = List.tabulate(n): i =>
        Case.Lit(Tree.IntLit(i)) -> Assign(TempSymbol(N, N), input, End())
      Match(input, arms, N, End())

  test("label analysis visits each shared continuation once"):
    checkGrowth(6, 14): n =>
      val body = (1 to n).foldLeft[Block](End()): (child, i) =>
        val branch = Assign(TempSymbol(N, N), input, child)
        Match(input, (Case.Lit(Tree.IntLit(i)) -> branch) :: Nil, S(branch), End())
      Label(LabelSymbol(N), false, body, End())


class BlockFreeVarsGrowthTest extends BlockAnalysisGrowthTest:

  protected def analyze(block: Block): Unit =
    val _ = block.freeVars

  test("successive labels share the free variables of the remaining block"):
    checkGrowth(64, 256): n =>
      (1 to n).foldLeft[Block](End()): (rest, _) =>
        Label(LabelSymbol(N), false, Assign(TempSymbol(N, N), input, End()), rest)
