package hkmc2
package perf

import java.lang.management.ManagementFactory

import hkmc2.utils.*, shorthands.*


/** Measures the JVM build of the compiler. Prints one JSON object on the last line of its output.
  *
  * Usage:
  *  - `compile <iterations> <file>...`: compiles the files `iterations` times, each time in a fresh context.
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
  
  def main(args: Array[String]): Unit =
    val core = PerfCore(os.pwd.toString)
    args.toList match
      case "compile" :: iterations :: files =>
        val times = core.timeCompile(files, iterations.toInt)
        println(PerfCore.json("times_ms" -> times, "retained_heap_bytes" -> retainedHeap()))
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
        System.err.println("usage: PerfMain compile <iterations> <file>... | worksheet")
        sys.exit(2)
