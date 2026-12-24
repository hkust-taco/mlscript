package hkmc2
package semantics

import hkmc2.utils.*, shorthands.*
import hkmc2.Message.MessageContext
import hkmc2.io
import hkmc2.syntax.{Keyword, Tree}
import hkmc2.syntax.Tree.{Ident, StrLit}

import Elaborator.*


object ImportSelection:
  /** Recognize either spelling of a selector statement after desugaring declaration modifiers. */
  def unapply(tree: Tree): Opt[(Keyword, Tree)] = tree match
    case Tree.Open(body) => S(Keyword.`open` -> body)
    case Tree.PrefixApp(Tree.Keywrd(Keyword.`import`), body) => S(Keyword.`import` -> body)
    case _ => N
  
  /** The file at the root of a selector, if any. A nested group selects relative to
    * its enclosing path, so its elements cannot introduce file dependencies. */
  @scala.annotation.tailrec
  def fileRoot(tree: Tree): Opt[StrLit] = tree match
    case path: StrLit => S(path)
    case Tree.Sel(prefix, _) => fileRoot(prefix)
    case Tree.ImportIn(prefix, _) => fileRoot(prefix)
    case Tree.Reft(prefix, _) => fileRoot(prefix)
    case Tree.Jux(prefix, _: Tree.Block) => fileRoot(prefix)
    case Tree.InfixApp(prefix, Tree.Keywrd(Keyword.`as`), _) => fileRoot(prefix)
    case _ => N


class Importer:
  self: Elaborator =>
  import tl.*

  // Keep explicit source imports separate from implicit runtime and cache dependencies.
  // The linker needs the artifact whose symbols resolution used. A second path lookup
  // can find a different revision or replay diagnostics the importer already received.
  private val resolvedImports = collection.mutable.ListBuffer.empty[CompilerCache.SourceImport]

  /** The source bindings resolved by this elaborator, in import order. */
  private[hkmc2] def sourceImports: Ls[CompilerCache.SourceImport] = resolvedImports.toList


  /** Resolve a selector's file once and return its local identifier and import statement.
    * An explicit alias takes precedence over the resolver's suggested name.
    * An import of a path that names no file, or of a file with an unsupported extension, is
    * reported as an error and has no statement. */
  def importPath(rawPath: StrLit, alias: Opt[Ident], dynamic: Bool)(loc: Opt[Loc])
        (using cfg: Config, ctx: Elaborator.Ctx, rs: ResolutionContext): (Ident, Opt[Import]) =
    // The namespace marker belongs to the import clause. Strip it before resolving
    // vendor prefixes, URLs and source paths so all forms share one cache key.
    val namespace = rawPath.value.endsWith("/*")
    val path = rawPath.value.stripSuffix("/*")
    val resolved = cctx.resolveImport(path, wd).getOrElse:
      val file = io.Path.resolve(wd, path)
      ModuleResolver.ResolvedModule.File(file, file.baseName)
    
    // The receiver denotes the file. Keep its location on the path for loader and
    // backend diagnostics. The selector retains the written alias for lexical errors.
    val id = new Ident(alias.fold(resolved.moduleName)(_.name)).withLocOf(rawPath)
    // A nested file import cannot supply a runtime binding. Use the same error
    // recovery as for a missing file so references never reach codegen unbound.
    if !ctx.isTopLevel then
      raise(ErrorReport(msg"Imports must be at the top level" -> loc :: Nil,
        source = Diagnostic.Source.Compilation))
      return (id, N)
    val kind = if namespace then ImportKind.Namespace else ImportKind.DefaultOrNamespace
    
    lazy val sym = VarSymbol(id, erasedType = N, mut = false)
    
    def dynamicImport(file: io.Path, specifier: Str): Import =
      if newResolution then sym.currentShapes.add(DynShape())
      Import(sym, specifier, file, kind)(loc)
    
    if dynamic then resolved match
      case ModuleResolver.ResolvedModule.File(file, _) if file.ext === "mls" && cfg.target.backend == Backend.JS =>
      case _ =>
        raise(ErrorReport(msg"'import dyn' requires an MLscript source and a JavaScript target" -> loc :: Nil,
          source = Diagnostic.Source.Compilation))
        return (id, N)

    val stmt = resolved match
    case ModuleResolver.ResolvedModule.Verbatim(specifier, name) =>
      dynamicImport(wd / io.RelPath(name), specifier)
    
    case ModuleResolver.ResolvedModule.File(file, _) =>
      log(dbg"importing $file")
      
      val target = cctx.importFileTarget(file) match
        case S(target) => target
        case N =>
          raise(ErrorReport(msg"Cannot resolve the import path '$path'" -> rawPath.toLoc :: Nil))
          return (id, N)
      
      file.ext match
      
      case "mjs" | "js" =>
        // Importers load a JavaScript asset from the path the resolver deploys it at, which is
        // the asset's own path unless the resolver relocates it.
        dynamicImport(file, target.toString)
        
      case "mls" if dynamic =>
        // Binding this symbol requires no elaboration of the target. The linker will
        // select its deployed URL after the current file has published its symbols.
        val binding = dynamicImport(file, cctx.moduleResolver.jsTarget(file).toString)
        cctx.deferImport(binding)
        binding

      case "mls" =>
        def reportCycle(files: Ls[io.Path]): Import =
          cctx.recordImportCycle()
          raise:
            ErrorReport:
                msg"Circular imports of `mls` files are not yet supported" -> loc
                :: files.map(f => msg"  importing ${f.toString}" -> N)
          Import(sym, path, file, kind)(loc)

        if cctx.beingCompiled.contains(file) then
          reportCycle((file :: cctx.allFilesBeingImported).reverse)
        else
          cctx.withActiveDependency(file)(reportCycle):
            
            val artifact = tl.trace(dbg">>> Importing $file"):
              given TL = tl
              cctx.requestArtifact(file, prelude, S(cctx.importProfile(cfg)), cctx.outermostRequest(_ => raise))
            
            // A target directive can constrain the dependency. Charge the error to this
            // importer even if the constrained artifact came from a successful standalone build.
            if !artifact.config.target.sameBackend(cfg.target) then
              val directive = artifact.config.targetDirective.flatMap(_.toLoc)
              raise(ErrorReport(
                msg"Cannot import ${artifact.config.target.displayName} source '$path' from a ${cfg.target.displayName} compilation unit" ->
                  loc :: msg"The imported file specifies its target here" -> directive :: Nil,
                source = Diagnostic.Source.Compilation))
            
            val jsPath = artifact.compilationUnit.modulePath
            if namespace then
              // A JavaScript namespace is a dynamic object, including for .mls output.
              // JS must emit the source even though the binding has no static members.
              // It cannot stand in for a source symbol in the WASM linker.
              if cfg.target.backend == Backend.JS then
                resolvedImports += CompilerCache.SourceImport(sym, file, artifact, loc)
              dynamicImport(file, jsPath)
            else
              // Only the lexical binding takes the resolver's name or alias. The file's
              // basename determines its default export. Keeping the original symbol lets
              // resolution follow its published shapes directly, without a separate shape
              // subscription, and lets WASM link two aliases to the same definition.
              val importedSym = artifact.compilationUnit.defaultExport.getOrElse:
                val nme = file.baseName
                raise(ErrorReport(msg"File '$path' does not define a default export named '$nme'" -> id.toLoc :: Nil))
                BlockMemberSymbol(nme, Nil)
              
              resolvedImports += CompilerCache.SourceImport(importedSym, file, artifact, loc)
              Import(importedSym, jsPath, file, ImportKind.Default)(loc)
        
      case _ =>
        raise(ErrorReport(msg"Unsupported file extension: ${file.ext}" -> rawPath.toLoc :: Nil))
        return (id, N)
    
    (id, S(stmt))
