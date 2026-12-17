
package hkmc2

import hkmc2.utils.*, shorthands.*
import ModuleResolver.*
import io.PlatformPath.{given}
import LocalModuleResolver.Vendor

/**
  * For local tests, including `CompileTestRunner`, `DiffTestRunner`, etc.
  *
  * @param vendors the list of vendor paths.
  * @param nodeModulesPath the optional package directory used to check bare npm specifiers.
  */
class LocalModuleResolver(vendors: Ls[Vendor], nodeModulesPath: Opt[io.Path])(using fs: io.FileSystem) extends ModuleResolver:
  import LocalModuleResolver.*
  
  private def existsNodeModule(orgNameOpt: Opt[Str], moduleName: Str): Bool =
    nodeModulesPath match
    case S(basePath) =>
      val packagePath = orgNameOpt match
        case S(orgName) => basePath / s"@$orgName" / moduleName
        case N => basePath / moduleName
      fs.exists(packagePath)
    case N => false
  
  protected def tryVerbatim(path: Str): Opt[ResolvedModule.Verbatim] = path match
    case r(rawOrgName, modName, rawSubPath) =>
      val importedName = Opt(rawSubPath) match
        case S(subPath) =>
          // A nonempty spelling such as "promises/.." can normalize to a path
          // without a final segment. There is no module name to extract from it.
          val relative = os.RelPath(subPath)
          if relative.lastOpt.isEmpty then return N
          relative.baseName
        case N if modName.startsWith("node:") => modName.drop(5)
        case N => modName
      val exists = Opt(rawOrgName) match
        case orgNameOpt @ S(_) => existsNodeModule(orgNameOpt, modName)
        case N if modName.startsWith("node:") =>
          allowedNodeJsModules.contains(modName.drop(5))
        case N => allowedNodeJsModules.contains(modName) || existsNodeModule(N, modName)
      if exists then S(ResolvedModule.Verbatim(path, importedName)) else N
    case _ => N
  
  protected def tryFile(rawPath: Str): Opt[ResolvedModule] =
    vendors.iterator.map:
      case vendor @ Vendor(prefix, path, patterns) if rawPath.startsWith(prefix) =>
        // A repeated separator after the prefix must not turn the suffix into an absolute path.
        val relativePath = io.RelPath(rawPath.drop(prefix.length).dropWhile(_ === '/'))
        val absolutePath = path / relativePath
        if vendor.contains(absolutePath) then
          S(ResolvedModule.File(absolutePath, relativePath.baseName))
        else
          N
      case _ => N
    .collectFirst:
      case S(resolved) => resolved
  
  def tryResolveModulePath(path: Str, from: io.Path): Opt[ResolvedModule] =
    // The vendor roots and the package directory are fixed for the resolver, so `from` plays no role.
    ModuleResolver.tryResolveUrl(path) orElse tryVerbatim(path) orElse tryFile(path)

object LocalModuleResolver:
  def apply(stdPath: io.Path, nodeModulesPath: Opt[io.Path])(using fs: io.FileSystem): LocalModuleResolver =
    val vendors = Vendor(ModuleResolver.stdPrefix, stdPath, Ls("*.mls", "**/*.mls")) :: Nil
    new LocalModuleResolver(vendors, nodeModulesPath)
  
  import java.nio.file.FileSystems
  
  case class Vendor(prefix: Str, path: io.Path, patterns: Ls[Str]):
    private val matchers = patterns.map(pattern => FileSystems.getDefault.getPathMatcher(s"glob:$pattern"))

    def contains(file: io.Path)(using fs: io.FileSystem): Bool =
      val root = os.Path(path.toString)
      val candidate = os.Path(file.toString)
      candidate.startsWith(root) && fs.exists(file) && {
        val relative = root.toNIO.relativize(candidate.toNIO)
        matchers.exists(_.matches(relative))
      }
  
  /**
    * The pattern of valid Node.js module specifiers.
    *
    * 1. **Group 1:** `@([a-z0-9-~][a-z0-9-._~]*)\/`
    *      + Meaning: Scope (no `@`)
    *      + Example: `@my-org/foo/bar` → `"my-org"`
    * 2. **Group 2:** `(?:node:)?[a-z0-9-~][a-z0-9-._~]*`
    *      + Meaning: Package name with optional `node:` prefix
    *      + Example: `@my-org/foo/bar` → `"foo"`
    *      + Example: `mypkg/test` → `"mypkg"`
    * 3. **Group 3:** `\/([^\/].*)`
    *      + Meaning: The remaining text after the first slash, which is a relative path:
    *        it is not empty and does not start with another slash
    *      + Example: `@my-org/foo/bar/baz` → `"bar/baz"`
    *      + Example: `mypkg/sub/path` → `"sub/path"`
    *      + Example: `mypkg` → `null`
    *      + Example: `mypkg/` and `mypkg//sub` do not match
    */
  private val r = """^(?:@([a-z0-9-~][a-z0-9-._~]*)\/)?((?:node:)?[a-z0-9-~][a-z0-9-._~]*)(?:\/([^\/].*))?$""".r
  
  /**
    * An incomplete list of allowed Node.js built-in modules. Add more as needed.
    */
  private val allowedNodeJsModules = Set(
    "fs", "path", "http", "https", "url", "util", "events", "stream", "buffer",
    "os", "child_process", "vm", "assert", "tty", "process")
