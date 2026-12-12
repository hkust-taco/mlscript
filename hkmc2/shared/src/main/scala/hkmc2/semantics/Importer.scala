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


  def importPath(rawPath: StrLit, alias: Opt[Ident])(loc: Opt[Loc])
        (using cfg: Config, ctx: Elaborator.Ctx, rs: ResolutionContext): Opt[Import] =
    val path = rawPath.value
    val resolved = cctx.moduleResolver.tryResolveModulePath(path, wd).getOrElse:
      val file = io.Path.resolve(wd, path)
      if path.startsWith(".") || path.startsWith("/") then
        cctx.moduleResolver.resolveFile(file)
      else ModuleResolver.ResolvedModule.Verbatim(path, file.baseName)

    val nme = resolved.moduleName
    val id = alias.getOrElse(new Ident(nme))

    lazy val sym = VarSymbol(id, erasedType = N, mut = false)

    def dynamicImport(file: io.Path, specifier: Str): Import =
      if newResolution then sym.currentShapes.add(DynShape())
      Import(sym, specifier, file)(loc)

    val stmt = resolved match
    case ModuleResolver.ResolvedModule.Verbatim(specifier, name) =>
      dynamicImport(wd / io.RelPath(name), specifier)

    case ModuleResolver.ResolvedModule.File(file, target, _) =>
      log(dbg"importing $file")

      file.ext match
      
      case "mjs" | "js" => dynamicImport(file, target.toString)
        
      case "mls" if !cctx.fs.exists(file) =>
        cctx.recordMissingSource(file)
        raise(ErrorReport(msg"Cannot resolve the import path $path" -> rawPath.toLoc :: Nil))
        return N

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

            val jsPath = artifact.compilationUnit.modulePath
            softAssert(target === file || target.toString === jsPath,
              s"Import '$path' resolves to '$target' but the compiler emits '$jsPath'")

            // Alias only the lexical binding. Both resolution and WASM linking follow the
            // original definition, even when two aliases refer to the same source.
            val importedSym = artifact.compilationUnit.defaultExport.getOrElse:
              raise(ErrorReport(msg"File '$path' does not define a default export named '$nme'" -> id.toLoc :: Nil))
              BlockMemberSymbol(nme, Nil)

            cctx.recordSourceImport(importedSym, file, artifact, loc)
            Import(importedSym, jsPath, file)(loc)

      case _ =>
        raise(ErrorReport(msg"Unsupported file extension: ${file.ext}" -> rawPath.toLoc :: Nil))
        Import(sym, path, file)(loc)

    S(stmt)
