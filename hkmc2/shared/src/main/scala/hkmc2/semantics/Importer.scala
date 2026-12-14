package hkmc2
package semantics

import hkmc2.utils.*, shorthands.*
import hkmc2.Message.MessageContext
import hkmc2.io
import hkmc2.syntax.Tree.{Ident, StrLit}

import Elaborator.*


class Importer extends NewResolver:
  self: Elaborator =>
  import tl.*


  /** Resolve an import and return its local binding name, along with the import statement.
    * An explicit alias takes precedence over the resolver's suggested name.
    * An import of a missing MLscript source or of a file with an unsupported extension is
    * reported as an error and has no statement. */
  def importPath(rawPath: StrLit, alias: Opt[Ident])(loc: Opt[Loc])
        (using cfg: Config, ctx: Elaborator.Ctx, rs: ResolutionContext): (Str, Opt[Import]) =
    val path = rawPath.value
    val resolved = cctx.moduleResolver.tryResolveModulePath(path, wd).getOrElse:
      val file = io.Path.resolve(wd, path)
      if path.startsWith(".") || path.startsWith("/") then
        ModuleResolver.ResolvedModule.File(file, file.baseName)
      else ModuleResolver.ResolvedModule.Verbatim(path, file.baseName)
    
    val id = alias.getOrElse(new Ident(resolved.moduleName))
    
    lazy val sym = VarSymbol(id, erasedType = N, mut = false)
    
    def dynamicImport(file: io.Path, specifier: Str): Import =
      if newResolution then sym.currentShapes.add(DynShape())
      Import(sym, specifier, file)(loc)
    
    val stmt = resolved match
    case ModuleResolver.ResolvedModule.Verbatim(specifier, name) =>
      dynamicImport(wd / io.RelPath(name), specifier)
    
    case ModuleResolver.ResolvedModule.File(file, _) =>
      log(dbg"importing $file")
      
      file.ext match
      
      case "mjs" | "js" =>
        // Importers load a JavaScript asset from the path the resolver deploys it at, which is
        // the asset's own path unless the resolver relocates it.
        dynamicImport(file, cctx.moduleResolver.targetPathForSource(file).getOrElse(file).toString)
        
      case "mls" if cctx.sourceTimestamp(file).isEmpty =>
        cctx.recordMissingSource(file)
        raise(ErrorReport(msg"Cannot resolve the import path '$path'" -> rawPath.toLoc :: Nil))
        return (id.name, N)
        
      case "mls" =>
        def reportCycle(files: Ls[io.Path]): Import =
          raise:
            ErrorReport:
                msg"Circular imports of `mls` files are not yet supported" -> N
                :: files.map(f => msg"  importing ${f.toString}" -> N)
          Import(sym, path, file)(loc)

        if cctx.beingCompiled.contains(file) then
          reportCycle(cctx.allFilesBeingImported :+ file)
        else
          cctx.withActiveDependency(file)(reportCycle):
            
            val artifact = tl.trace(dbg">>> Importing $file"):
              given TL = tl
              cctx.getElaboratedBlock(file, prelude)
            
            // Source imports link the bindings that each unit's own backend compiles. Reporting a mismatch here
            // makes it an error of the importing unit, which its artifact records like any other.
            if !artifact.config.target.sameBackend(cfg.target) then raise(ErrorReport(
              msg"Cannot import ${artifact.config.target.displayName} source '$path' from a ${cfg.target.displayName} compilation unit" ->
                loc :: Nil,
              source = Diagnostic.Source.Compilation))
            
            // Only the lexical binding takes the resolver's name or alias. The file's
            // basename determines its default export. Keeping the original symbol lets
            // resolution follow its published shapes directly, without a separate shape
            // subscription, and lets WASM link two aliases to the same definition.
            val importedSym = artifact.compilationUnit.defaultExport.getOrElse:
              val nme = file.baseName
              raise(ErrorReport(msg"File '$path' does not define a default export named '$nme'" -> id.toLoc :: Nil))
              BlockMemberSymbol(nme, Nil)
            
            cctx.recordSourceImport(importedSym, file, artifact, loc)
            Import(importedSym, artifact.compilationUnit.modulePath, file)(loc)
        
      case _ =>
        raise(ErrorReport(msg"Unsupported file extension: ${file.ext}" -> rawPath.toLoc :: Nil))
        return (id.name, N)
    
    (id.name, S(stmt))
