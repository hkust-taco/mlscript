package hkmc2

import org.scalatest.funsuite.AnyFunSuite
import hkmc2.utils.TraceLogger


class TraceLoggerTest extends AnyFunSuite:
  test("disabled tracing adds no stack frames to recursive compiler passes"):
    val logger = TraceLogger.silent(using new DebugPrinter)
    def post: Int => DebugPrinter ?=> String = fail("disabled tracing requested its post-message")

    // A diff test's maximum input depth also depends on the parser, backend, and JVM stack size.
    // Measure the extra frames at a fixed depth in the same traversal with and without tracing.
    def visit(remaining: Int, traced: Boolean): Int =
      if remaining == 0 then Thread.currentThread.getStackTrace.length
      else if traced then
        logger.trace[Int](fail("unexpected pre-message"), post):
          1 + visit(remaining - 1, traced)
      else 1 + visit(remaining - 1, traced)

    val plain = visit(8, traced = false)
    val traced = visit(8, traced = true)
    assert(traced == plain)
