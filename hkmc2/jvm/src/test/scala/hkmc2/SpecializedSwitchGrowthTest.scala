package hkmc2
package codegen

import org.scalatest.funsuite.AnyFunSuite

import hkmc2.semantics.{Elaborator, TempSymbol}
import hkmc2.utils.*, shorthands.*


/** Diff tests can observe which cases fall through, but cannot measure how much
  * memory the switch analysis allocates to summarize a growing block.
  */
class SpecializedSwitchGrowthTest extends AnyFunSuite:

  private given Elaborator.State = new Elaborator.State
  private val input = Value.SimpleRef(TempSymbol(N, N))(N)

  private def checkGrowth(small: Int, large: Int)(build: Int => Block): Unit =
    val allocation = java.lang.management.ManagementFactory.getThreadMXBean match
      case bean: com.sun.management.ThreadMXBean if bean.isThreadAllocatedMemorySupported => bean
      case _ => cancel("This JVM does not expose thread allocation counters")
    allocation.setThreadAllocatedMemoryEnabled(true)
    def measure(n: Int): Long =
      val block = build(n)
      def allocated(): Long =
        val before = allocation.getCurrentThreadAllocatedBytes
        new PostCondAnalysis().analyze(block)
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
