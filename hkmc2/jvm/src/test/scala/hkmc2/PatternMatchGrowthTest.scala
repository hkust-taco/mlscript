package hkmc2

import org.scalatest.funsuite.AnyFunSuite

import io.PlatformPath.given


class PatternMatchGrowthTest extends AnyFunSuite:
  // Diff tests check which read a branch observes. Measure emitted IR here so a
  // duplicated fallback fails the test before the compiler runs out of memory.
  test("record and tuple alternatives generate linear-size matches"):
    val dir = os.temp.dir(prefix = "pattern-match-growth-")
    try
      val compiler = TestFolders.compilerCtx(os.pwd)
      given DebugPrinter = new DebugPrinter(None)
      given utils.TraceLogger = utils.TraceLogger.silent
      given Raise = diagnostic => fail(diagnostic.toString)
      val prelude = compiler.getPrelude(compiler.paths.preludeFile).ctx
      def size(name: String, pattern: Int => String, count: Int): Int =
        val unit = s"$name$count"
        val file = dir / s"$unit.mls"
        val arms = (0 until count).iterator.map(i => s"  ${pattern(i)} then $i").mkString("\n")
        os.write(file, s"#lang(0.3.x)\nfun $unit(x) = if x is\n$arms\n  else -1\n")
        compiler.getElaboratedBlock(file, prelude).ir.main.size
      val patterns = List[(String, Int => String)](
        "RecordValue" -> (i => s"{item: $i}"),
        "RecordConjunction" -> (i => s"({item: $i} & {next: 1})"),
        "RecordPresence" -> (i => s"{key$i: _}"),
        "TupleValue" -> (i => s"[$i]"))
      for (name, pattern) <- patterns do
        val small = size(name, pattern, 4)
        val large = size(name, pattern, 12)
        assert(large <= 4 * small, s"$name grew from $small to $large IR nodes for 4 and 12 arms")
    finally os.remove.all(dir)
