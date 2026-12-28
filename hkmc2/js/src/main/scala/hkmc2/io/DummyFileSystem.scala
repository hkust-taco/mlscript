package hkmc2
package io

import hkmc2.utils.shorthands._
import scala.scalajs.js
import scala.scalajs.js.annotation.JSExportTopLevel

/** Synchronous storage callbacks that a JavaScript host provides to the compiler.
  * An error thrown by a callback aborts the compilation request, whose caller receives it. */
@js.native
trait JSFileSystem extends js.Object:
  /** Return the content of a file for which `exists` returns true. */
  def read(path: String): String = js.native
  /** Create or replace a file. */
  def write(path: String, content: String): Unit = js.native
  /** Tell whether `path` names a file. The compiler reads and takes the timestamp of
    * such paths only, so a host with directories must return false for them. */
  def exists(path: String): Boolean = js.native
  /** Return a whole number that identifies the current version of an existing file.
    * The compiler reuses what it cached for a file unless this number has increased,
    * so every change to a file must make it larger; a fractional part is ignored.
    * A wall-clock time in milliseconds is too coarse for a host that can change
    * a file twice within one millisecond. */
  def getLastChangedTimestamp(path: String): Double = js.native

/** A compiler file system that stores its files in a JavaScript host through the
  * callbacks of a [[JSFileSystem]]. It reports a missing file with
  * [[FileSystem.FileNotFoundException]], as the compiler expects, whatever the
  * host's own callbacks do for one.
  *
  * TODO: rename this class and its export to `HostFileSystem`. It is the adapter
  * for a host's real storage, which "dummy" does not say. */
@JSExportTopLevel("DummyFileSystem")
class DummyFileSystem(fs: JSFileSystem) extends FileSystem:
  def read(path: Path): String =
    if !exists(path) then throw new FileSystem.FileNotFoundException(path)
    fs.read(path.toString)

  def write(path: Path, content: String): Unit =
    fs.write(path.toString, content)

  def append(path: Path, content: String): Unit =
    write(path, if exists(path) then read(path) + content else content)

  def exists(path: Path): Bool =
    fs.exists(path.toString)

  def getLastChangedTimestamp(path: Path): Long =
    if !exists(path) then throw new FileSystem.FileNotFoundException(path)
    fs.getLastChangedTimestamp(path.toString).toLong
