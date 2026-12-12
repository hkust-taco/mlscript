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
    case Tree.OpenIn(prefix, _) => fileRoot(prefix)
    case Tree.Reft(prefix, _) => fileRoot(prefix)
    case Tree.Jux(prefix, _: Tree.Block) => fileRoot(prefix)
    case Tree.InfixApp(prefix, Tree.Keywrd(Keyword.`as`), _) => fileRoot(prefix)
    case _ => N


class Importer extends NewResolver:
  self: Elaborator =>
  import tl.*


  /** Load a selector's file once. The alias controls the local name of a dynamic
    * binding. A source module retains its definition for resolution and WASM linking. */
  def importPath(rawPath: StrLit, alias: Opt[Ident])(loc: Opt[Loc])
        (using cfg: Config, ctx: Elaborator.Ctx, rs: ResolutionContext): Import =
    // The namespace marker belongs to the import clause. Strip it before resolving
    // vendor prefixes, URLs and source paths so all forms share one cache key.
    val namespace = rawPath.value.endsWith("/*")
    val path = rawPath.value.stripSuffix("/*")
    val resolved = cctx.moduleResolver.tryResolveModulePath(path, wd).getOrElse:
      val file = io.Path.resolve(wd, path)
      val target = cctx.moduleResolver.targetPathForSource(file).getOrElse(file)
      ModuleResolver.ResolvedModule.File(file, target, file.baseName)

    val nme = resolved.moduleName
    val id = alias.getOrElse(new Ident(nme).withLocOf(rawPath))
    val kind = if namespace then ImportKind.Namespace else ImportKind.Default

    lazy val sym = VarSymbol(id, erasedType = N, mut = false)

    def dynamicImport(file: io.Path, specifier: Str): Import =
      if newResolution then sym.currentShapes.add(DynShape())
      Import(sym, specifier, file, kind)(loc)

    resolved match
    case ModuleResolver.ResolvedModule.Verbatim(specifier, name) =>
      dynamicImport(wd / io.RelPath(name), specifier)

    case ModuleResolver.ResolvedModule.File(file, target, _) =>
      log(dbg"importing $file")

      // Generated .mjs files may not exist yet when compilation jobs run in parallel.
      // Runtime.mls in particular must load its helpers without elaborating them,
      // since every other source first needs the runtime's symbols.
      def generated = file.ext === "mjs" && cctx.fs.exists(file.up / io.RelPath(file.baseName + ".mls"))
      if !cctx.fs.exists(file) && !generated then
        raise(ErrorReport(msg"Cannot resolve the import path $path" -> rawPath.toLoc :: Nil))
        return Import(sym, path, file, kind)(loc)
      
      file.ext match
      
      case "mjs" | "js" => dynamicImport(file, target.toString)
        
      case "mls" =>
        def reportCycle(files: Ls[io.Path]): Import =
          raise:
            ErrorReport:
                msg"Circular imports of `mls` files are not yet supported" -> N
                :: files.map(f => msg"  importing ${f.toString}" -> N)
          Import(sym, path, file, kind)(loc)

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

            kind match
            case ImportKind.Default =>
              // Alias only the lexical binding. Both resolution and WASM linking follow the
              // original definition, even when two aliases refer to the same source.
              val importedSym = artifact.compilationUnit.defaultExport.getOrElse:
                raise(ErrorReport(msg"File '$path' does not define a default export named '$nme'" -> id.toLoc :: Nil))
                BlockMemberSymbol(nme, Nil)

              cctx.recordSourceImport(importedSym, file, artifact, loc)
              Import(importedSym, jsPath, file, kind)(loc)

            case ImportKind.Namespace =>
              // A JavaScript namespace is a dynamic object, including for .mls output.
              // It cannot stand in for a source symbol in the WASM linker.
              dynamicImport(file, jsPath)

      case _ =>
        raise(ErrorReport(msg"Unsupported file extension: ${file.ext}" -> rawPath.toLoc :: Nil))
        Import(sym, path, file, kind)(loc)
