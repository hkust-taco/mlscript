package hkmc2

import hkmc2.utils.*, shorthands.*
import ModuleResolver.*

/** Resolve browser sources against the worker's virtual standard library.
  * Keep host specifiers in sources that also run under Node.js. */
class WebModuleResolver(root: io.Path) extends ModuleResolver.StandardLibrary(root):
  override def tryResolveModulePath(path: Str, from: io.Path): Opt[ResolvedModule] = path match
    case "process" | "path" | "url" => S(ResolvedModule.Verbatim(path, path))
    case _ => super.tryResolveModulePath(path, from)
