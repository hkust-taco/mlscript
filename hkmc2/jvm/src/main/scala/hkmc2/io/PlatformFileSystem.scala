package hkmc2
package io

import hkmc2.utils.*, shorthands.*

private[io] class JavaFileSystem extends FileSystem:
  def read(path: Path): String = os.read(unwrap(path))

  def write(path: Path, content: String): Unit =
    // An artifact's lock covers only one compilation session. A second session can
    // rebuild a shared dependency while Node is loading its private exports. Never
    // truncate an open module or expose a prefix of its replacement to a new reader.
    val output = unwrap(path)
    val dir = output / os.up
    os.makeDir.all(dir)
    val staged = dir / s".mls-${java.util.UUID.randomUUID()}.tmp"
    java.nio.file.Files.createFile(staged.toNIO)
    try
      os.write.over(staged, content)
      if os.exists(output) && output.toNIO.getFileSystem.supportedFileAttributeViews.contains("posix") then
        os.perms.set(staged, os.perms(output))
      os.move(staged, output, replaceExisting = true, atomicMove = true)
    finally java.nio.file.Files.deleteIfExists(staged.toNIO)

  def append(path: Path, content: String): Unit = os.write.append(unwrap(path), content)

  def exists(path: Path): Bool = os.exists(unwrap(path))
  
  def getLastChangedTimestamp(path: Path): Long =
    // A directory can replace a cached source without having a newer timestamp.
    val stat = os.stat(unwrap(path))
    if !stat.isFile then throw new FileSystem.FileNotFoundException(path)
    stat.mtime.toMillis
  
  private def unwrap(path: Path): os.Path = path match
    case path: WrappedPath => path.underlying
    case _ => lastWords(s"The given path is not compatible with the current platform (JVM).")

object PlatformFileSystem:
  val default: FileSystem = new JavaFileSystem
