package hkmc2

import hkmc2.utils.*, shorthands.*
import ModuleResolver.*

trait ModuleResolver:
  /**
    * Resolve the path of an `import` statement to the module it denotes.
    *
    * @param path the import path, as written in the importing source.
    * @param from the directory of the importing source file. It lets a resolver give the same
    *             path different meanings in different places, as with the dependencies that
    *             each package of a project declares for itself.
    * @return the denoted module and the name it suggests for the import's binding, or `N` if this
    *         resolver assigns no meaning to `path`. The importer then takes `path` as the path
    *         of a file, relative to `from` unless it is absolute.
    */
  def tryResolveModulePath(path: Str, from: io.Path): Opt[ResolvedModule]
  
  /**
    * Return the deployment path of a relocated MLscript output or JavaScript asset.
    * The mapping must be stable for the lifetime of the compilation session.
    */
  def targetPathForSource(sourcePath: io.Path): Opt[io.Path] = N

  /** The standalone deployment path of the JavaScript module for the MLscript source `file`:
    * the path given by [[targetPathForSource]] if this resolver relocates the source, and the
    * `.mjs` file beside the source otherwise. For a Wasm source, it is the path of the JavaScript
    * loader of the Wasm module. */
  final def jsTarget(file: io.Path): io.Path =
    targetPathForSource(file).getOrElse(file.up / io.RelPath(file.baseName + ".mjs"))

  /** The JS output to reserve for a support file that may be absent from this build.
    * A resolver that restricts deployment to selected sources can return none for
    * an unselected file without accepting an import of that file. */
  private[hkmc2] def reservedJsTarget(file: io.Path): Opt[io.Path] = S(jsTarget(file))

  /** The location of a compiled JS module or Wasm loader given its standalone
    * deployment path `out`. A standalone build keeps its
    * usual URL. Group variants by profile under the owning output root, independently
    * of the entry point. Mirror the standalone path within `baseDir`, the session's base
    * directory. Outputs outside that tree use their own parent as the output root. */
  final def moduleTarget(out: io.Path, profile: CompilationProfile, standalone: CompilationProfile, baseDir: io.Path): io.Path =
    if profile == standalone then out
    else
      out.relativeTo(baseDir) match
        case S(rel) if out.isAbsolute == baseDir.isAbsolute && out.segments.startsWith(baseDir.segments) =>
          baseDir / ".mls-build" / profile.directory / rel
        case _ => out.up / ".mls-build" / profile.directory / out.last

object ModuleResolver:
  val stdPrefix = "std/"
  /** Resolve standard-library sources in a virtual or host filesystem. */
  class StandardLibrary(root: io.Path) extends ModuleResolver:
    def tryResolveModulePath(path: Str, from: io.Path): Opt[ResolvedModule] =
      // The paths that this resolver handles denote the same module wherever the import is written, so `from` is not used.
      if path.startsWith(stdPrefix) then
        // A repeated separator after the prefix must not turn the suffix into an absolute path.
        val file = root / io.RelPath(path.stripPrefix(stdPrefix).dropWhile(_ === '/'))
        S(ResolvedModule.File(file, file.baseName))
      else path match
        // These standard-library dependencies are provided by the host when
        // compiling outside a package or a local Node.js installation.
        case "binaryen" | "benchmark" | "fs" | "node:fs/promises" =>
          S(ResolvedModule.Verbatim(path, path.split('/').last))
        case _ => tryResolveUrl(path)

  def isUrlModuleSpecifier(path: Str): Bool =
    path.startsWith("https://") || path.startsWith("http://")
  
  def urlModuleName(path: Str): Str =
    val withoutFragment = path.takeWhile(ch => ch =/= '#' && ch =/= '?').stripSuffix("/")
    val lastSegment = withoutFragment.split('/').lastOption.getOrElse("module")
    val sanitized = lastSegment.map:
      case ch if ch.isLetterOrDigit || ch === '_' || ch === '$' => ch
      case _ => '_'
    val nonEmpty = if sanitized.isEmpty then "module" else sanitized
    if nonEmpty.headOption.exists(_.isDigit) then "_" + nonEmpty else nonEmpty
  
  def tryResolveUrl(path: Str): Opt[ResolvedModule.Verbatim] =
    // For URLs, we just return the path as-is.
    if isUrlModuleSpecifier(path) then S(ResolvedModule.Verbatim(path, urlModuleName(path)))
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
      * @param sourcePath the physical MLscript source or JavaScript asset. Importers load the
      *                   JavaScript module at the path that the resolver deploys it to
      *                   (see `jsTarget` and `targetPathForSource`).
      * @param moduleName the module's name, to be used as the identifier.
      */
    case File(sourcePath: io.Path, moduleName: Str)
