package hkmc2
package io

import hkmc2.utils.*, shorthands.*

/**
 * JVM implementation of [[Path]] that wraps [[os.Path]].
 */
private[io] case class WrappedPath(private[io] val underlying: os.Path) extends Path:
  override def toString: String = underlying.toString

  // `os.Path` throws when asked for the last segment of a root, and when a `..` segment would
  // climb above a root. Source code can spell such paths, as in `import "/"` or an import with
  // more `..` segments than its directory is deep, so the operations below handle roots
  // themselves, with the results that the JavaScript implementation of `Path` gives.
  private def isRoot: Bool = underlying.segmentCount === 0

  def last: String = underlying.lastOpt.getOrElse("")

  def baseName: String = if isRoot then "" else underlying.baseName

  def ext: String = underlying.ext

  def up: Path = if isRoot then this else new WrappedPath(underlying / os.up)

  def /(relPath: RelPath): Path =
    val rel = relPath.asInstanceOf[WrappedRelPath].underlying
    new WrappedPath(
      if rel.ups <= underlying.segmentCount then underlying / rel
      else underlying / os.RelPath(rel.segments, underlying.segmentCount))
  
  def /(fragment: Str): Path =
    new WrappedPath(underlying / fragment)

  def relativeTo(base: Path): Opt[RelPath] =
    try S(new WrappedRelPath(underlying.relativeTo(base.asInstanceOf[WrappedPath].underlying)))
    catch case _: Exception => N

  def segments: Ls[String] = underlying.segments.toList

  def isAbsolute: Bool = underlying.startsWith(os.root)

/**
 * JVM implementation of [[RelPath]] that wraps [[os.RelPath]].
 */
private[io] class WrappedRelPath(private[io] val underlying: os.RelPath) extends RelPath:
  override def toString: String = underlying.toString

  def segments: Ls[String] = underlying.segments.toList

  def /(other: RelPath): RelPath =
    new WrappedRelPath(underlying / other.asInstanceOf[WrappedRelPath].underlying)
  
  def last: String = underlying.last
  
  def baseName: String = underlying.baseName

/**
 * Platform-specific factory for creating Path instances
 */
private[io] object PathFactory:
  def fromString(str: String) =
    // `os.Path` rejects a string with more `..` segments than it can remove. Normalizing first
    // drops the segments that would climb above the root.
    new WrappedPath(os.Path(java.nio.file.Paths.get(str).normalize()))
  def separator: String = "/"
  def relPathFromString(str: String) = new WrappedRelPath(os.RelPath(str))
  def relPathUp = new WrappedRelPath(os.up)

/**
 * JVM-specific utilities for Path conversion
 */
object PlatformPath:
  /** Convert os.Path to io.Path */
  def fromOsPath(osPath: os.Path): Path = new WrappedPath(osPath)

  /** Convert os.RelPath to io.RelPath */
  def fromOsRelPath(osRelPath: os.RelPath): RelPath = new WrappedRelPath(osRelPath)

  /** Implicit conversion from os.Path to io.Path (import to use) */
  given Conversion[os.Path, Path] = fromOsPath

  /** Implicit conversion from os.RelPath to io.RelPath (import to use) */
  given Conversion[os.RelPath, RelPath] = fromOsRelPath
  
  given getUnderlyingPath: Conversion[io.Path, os.Path] = _ match
    case WrappedPath(underlying) => underlying
