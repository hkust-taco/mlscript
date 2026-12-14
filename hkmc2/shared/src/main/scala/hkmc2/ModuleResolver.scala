package hkmc2

import hkmc2.utils.*, shorthands.*
import ModuleResolver.*

trait ModuleResolver:
  /**
    * Try to resolve path if it refers to a module or a source file in a module.
    *
    * @param path the import path
    * @return the resolved path and module identifier, if any.
    */
  def tryResolveModulePath(path: Str): Opt[ResolvedModule]
  
  /** Try to resolve a module path from a specific source directory. */
  def tryResolveModulePath(path: Str, from: io.Path): Opt[ResolvedModule] =
    tryResolveModulePath(path)
  
  /**
    * Return the deployment path of a relocated MLscript output or JavaScript asset.
    * The mapping must be stable for the lifetime of the compilation session.
    */
  def targetPathForSource(sourcePath: io.Path): Opt[io.Path] = N

  /** The path of the JavaScript module that the compiler writes for the MLscript source `file`:
    * the path given by [[targetPathForSource]] if this resolver relocates the source, and the
    * `.mjs` file beside the source otherwise. For a Wasm source, it is the path of the JavaScript
    * loader of the Wasm module. */
  final def jsTarget(file: io.Path): io.Path =
    // The JavaScript emitter, the Wasm loader and the import provenance of references inlined
    // into other compilation units all take the path from here, so that they cannot disagree.
    targetPathForSource(file).getOrElse(file.up / io.RelPath(file.baseName + ".mjs"))

  /** Resolve a physical file identically through a library prefix or a local path. */
  private[hkmc2] final def resolveFile(file: io.Path): ResolvedModule.File =
    // The cached compilation unit supplies the target for MLscript. JavaScript
    // assets have no compilation unit, so resolve their deployment path here.
    val target = if file.ext === "mls" then file else targetPathForSource(file).getOrElse(file)
    ResolvedModule.File(file, target, file.baseName)

object ModuleResolver:
  /** Resolve standard-library sources in a virtual or host filesystem. */
  class StandardLibrary(root: io.Path) extends ModuleResolver:
    def tryResolveModulePath(path: Str): Opt[ResolvedModule] =
      if path.startsWith("std/") then
        // A repeated separator after the prefix must not turn the suffix into an absolute path.
        val file = root / io.RelPath(path.drop(4).dropWhile(_ === '/'))
        S(resolveFile(file))
      else N

  /** The result of module resolution. */
  enum ResolvedModule:
    /** The module's name, to be used as the identifier. */
    val moduleName: Str
    
    /**
      * The module specifier will be used as-is, e.g., built-in modules, or any
      * modules that are resolved by the runtime.
      *
      * @param specifier the module specifier used in the import statement.
      * @param moduleName the module's name, to be used as the identifier.
      */
    case Verbatim(specifier: Str, moduleName: Str)
    
    /**
      * The module is resolved to a local file.
      *
      * @param sourcePath the physical MLscript source or JavaScript asset.
      * @param targetPath the JavaScript import target. For MLscript, pass `sourcePath`
      *                   to use the compilation unit's target. An explicit output path
      *                   must agree with `jsTarget(sourcePath)` for inlined references.
      * @param moduleName the module's name, to be used as the identifier.
      */
    case File(sourcePath: io.Path, targetPath: io.Path, moduleName: Str)
