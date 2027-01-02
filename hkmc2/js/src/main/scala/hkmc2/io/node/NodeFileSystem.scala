package hkmc2
package io
package node

import scala.scalajs.js
import scala.scalajs.js.annotation._

import hkmc2.utils.*, shorthands.*

@js.native
@JSImport("fs", "statSync")
private def statSync(path: Str): Stats = js.native

/**
 * JavaScript implementation of [[FileSystem]] using Node.js fs module.
 */
private[io] class NodeFileSystem extends FileSystem:
  def read(path: Path): String =
    fs.readFileSync(path.toString, "utf8")
  
  def write(path: Path, content: String): Unit =
    if !fs.existsSync(path.up.toString) then
      fs.mkdirSync(path.up.toString, js.Dynamic.literal(recursive = true))
    fs.writeFileSync(path.toString, content)
  
  def append(path: Path, content: String): Unit =
    fs.appendFileSync(path.toString, content)
  
  def exists(path: Path): Bool =
    fs.existsSync(path.toString)
  
  def getLastChangedTimestamp(path: Path): Long =
    // Follow symlinks so the cache checks the same file that readFileSync opens.
    val stat = statSync(path.toString)
    if !stat.isFile() then throw new FileSystem.FileNotFoundException(path)
    stat.mtime.getTime().toLong
