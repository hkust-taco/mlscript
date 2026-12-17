package hkmc2
package perf

import scala.scalajs.js, js.JSConverters.*
import scala.scalajs.js.annotation.*

import hkmc2.utils.*, shorthands.*


/** The entry points of the Scala.js build of the compiler, which `perf/run-js.mjs` calls.
  * Memory is measured by the caller, which also accounts for loading this module. */
object PerfJS:
  
  private def core = PerfCore(io.node.process.cwd())
  
  /** Compiles `files` `iterations` times, each time in a fresh context; returns the time of each run in ms. */
  @JSExportTopLevel("timeCompile")
  def timeCompile(files: js.Array[Str], iterations: Int): js.Array[Double] =
    core.timeCompile(files.toList, iterations).toJSArray
  
  /** Compiles `files` once in a fresh context and returns the compiler and its context,
    * so that the caller can measure the memory they retain. */
  @JSExportTopLevel("compileFiles")
  def compileFiles(files: js.Array[Str]): js.Any = core.compile(files.toList).asInstanceOf[js.Any]
  
  /** Loads a worksheet session (see `PerfCore.loadWorksheet`) and returns it, so that the caller retains it. */
  @JSExportTopLevel("loadWorksheet")
  def loadWorksheet(): js.Any = core.loadWorksheet().asInstanceOf[js.Any]
