package hkmc2
package perf

import java.lang.management.ManagementFactory

import scala.collection.mutable.ArrayBuffer

import hkmc2.utils.*, shorthands.*


/** Measures the JVM build of the compiler. Prints one JSON object on the last line of its output.
  *
  * Usage:
  *  - `compile <iterations> <file>...`: compiles the files `iterations` times, each time in a fresh context,
  *    and reports the time and the bytes allocated by each compilation.
  *  - `retain <file>...`: the heap retained by the compiler context of a compilation of the files.
  *  - `worksheet`: the heap retained by a worksheet session (see `PerfCore.loadWorksheet`).
  */
object PerfMain:
  
  /** Heap in use after collecting garbage, in bytes. */
  def retainedHeap(): Long =
    val mem = ManagementFactory.getMemoryMXBean
    for _ <- 1 to 3 do
      System.gc()
      Thread.sleep(50)
    mem.getHeapMemoryUsage.getUsed
  
  /** The bytes allocated so far by the current thread. The compiler runs on a single thread.
    * Unlike peak RSS, this does not depend on when the garbage collector runs or grows the heap. */
  private val threads = ManagementFactory.getPlatformMXBean(classOf[com.sun.management.ThreadMXBean])
  def allocatedBytes(): Long = threads.getCurrentThreadAllocatedBytes
  
  def main(args: Array[String]): Unit =
    val core = PerfCore(os.pwd.toString)
    args.toList match
      case "compile" :: iterations :: files =>
        val times, allocated = ArrayBuffer.empty[Double]
        for _ <- 1 to iterations.toInt do
          val bytes = allocatedBytes()
          val start = System.nanoTime()
          core.compile(files)
          times += (System.nanoTime() - start) / 1e6
          allocated += (allocatedBytes() - bytes).toDouble
        println(PerfCore.json("times_ms" -> times, "allocated_bytes" -> allocated))
      case "retain" :: files =>
        // A first compilation initializes what every compilation shares, which is not counted.
        core.compile(files)
        val before = retainedHeap()
        val kept = core.compile(files)
        val after = retainedHeap()
        println(PerfCore.json(
          "retained_heap_bytes" -> (after - before),
          "kept" -> kept.hashCode))
      case "worksheet" :: Nil =>
        val before = retainedHeap()
        val start = System.nanoTime()
        val session = core.loadWorksheet()
        val time = (System.nanoTime() - start) / 1e6
        val after = retainedHeap()
        println(PerfCore.json(
          "time_ms" -> time,
          "baseline_heap_bytes" -> before,
          "retained_heap_bytes" -> after,
          "session_heap_bytes" -> (after - before),
          "session" -> session.hashCode))
      case _ =>
        System.err.println("usage: PerfMain compile <iterations> <file>... | retain <file>... | worksheet")
        sys.exit(2)
