package hkmc2
package io

import hkmc2.utils.*, shorthands.*

/**
 * Cross-platform path abstraction.
 * Represents a file system path without performing any I/O.
 */
abstract class Path:
  /** Convert to platform-specific string representation */
  def toString: String
  
  /** Get the last segment of the path (file or directory name), which is empty for a root */
  def last: String
  
  /** Get the base name without extension, which is empty for a root */
  def baseName: String
  
  /** Get the file extension (without dot) */
  def ext: String
  
  /** Navigate to parent directory; a root is its own parent */
  def up: Path
  
  /** Join with a relative path, whose `..` segments stop at the root */
  def /(relPath: RelPath): Path
  
  /** Join with a single path fragment */
  def /(fragment: Str): Path
  
  /** Calculate relative path from this to target */
  def relativeTo(base: Path): Opt[RelPath]
  
  def relativeToOrSame(base: Path): Path | RelPath =
    relativeTo(base).getOrElse(this)
  
  /** Get segments as a list */
  def segments: Ls[String]
  
  /** Check if this is an absolute path */
  def isAbsolute: Bool

object Path:
  /** Create path from string - delegates to platform-specific implementation.
    * The `..` segments of an absolute path stop at the root. */
  def apply(str: String): Path = PathFactory.fromString(str)
  
  /** Resolve a path written in source code, such as an import path or a debug output file:
    * an absolute path is used as is, and any other path is relative to `base`. */
  def resolve(base: Path, str: String): Path =
    if str.startsWith("/") then Path(str) else base / RelPath(str)
  
  /** Platform-specific path separator */
  def separator: String = PathFactory.separator

/**
 * Represents a relative path
 */
abstract class RelPath:
  def toString: String
  def segments: Ls[String]
  def /(other: RelPath): RelPath
  def baseName: String

object RelPath:
  /** Create relative path from string - delegates to platform-specific implementation */
  def apply(str: String): RelPath = PathFactory.relPathFromString(str)
  
  /** Represents parent directory (..) */
  val up: RelPath = PathFactory.relPathUp
