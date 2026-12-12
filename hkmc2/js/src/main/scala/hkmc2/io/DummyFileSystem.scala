package hkmc2
package io

import hkmc2.utils.shorthands._
import scala.scalajs.js
import scala.scalajs.js.annotation.JSExportTopLevel

/** Synchronous storage callbacks for a JavaScript host. The timestamp must advance
  * when a file changes so the compiler can invalidate cached imports. */
@js.native
trait JSFileSystem extends js.Object:
  def read(path: String): String = js.native
  def write(path: String, content: String): Unit = js.native
  def exists(path: String): Boolean = js.native
  def getLastChangedTimestamp(path: String): Double = js.native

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
