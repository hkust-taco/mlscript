package hkmc2

import scala.collection.immutable.VectorMap
import scala.collection.mutable.{LinkedHashMap as MutLinkedHashMap, Map as MutMap, Queue as MutQueue, Set as MutSet}

import hkmc2.utils.*, shorthands.*
import io.PlatformPath.given

import hkmc2.io.FileSystem

/** A source artifact and the package-local file generated or copied from it. */
case class VendoredFile(source: os.Path, target: os.Path)

/** A manifest vendor entry after resolving source and target roots. */
case class VendorRoot(prefix: Str, root: os.Path, targetRoot: os.Path, patterns: Ls[Str])

/** Resolve imports in the source package's manifest scope and assign each reachable
  * source or static JavaScript asset a single output path in the importing package. */
class PackageModuleResolver(
    packageDir: os.Path,
    manifest: PackageManifest,
    nodeModulesPath: Opt[io.Path],
    standardLibraryRoot: os.Path,
)(using fs: io.FileSystem) extends LocalModuleResolver(Nil, nodeModulesPath):
  import PackageModuleResolver.*
  
  private case class PackageScope(root: os.Path, vendors: Ls[VendorRoot])
  
  private val packageScopes = buildPackageScopes()
  private val rootScope = packageScopes(identityPath(packageDir))
  private val allVendorRoots = packageScopes.valuesIterator.flatMap(_.vendors).toList
  private val uniqueVendorRoots = allVendorRoots.distinctBy(vendor => identityPath(vendor.root))
  private val vendorRootsByDepthDesc = uniqueVendorRoots.sortBy(vendor => -vendor.root.segmentCount)
  private val packageScopesByDepthDesc = packageScopes.valuesIterator.toList.sortBy(scope => -scope.root.segmentCount)
  
  private val closure = collectVendorClosure()
  
  val vendoredSources: Ls[VendoredFile] = closure.mlsTargets.toList.map:
    case (source, target) => VendoredFile(source, target)
  val copiedVendorFiles: Ls[VendoredFile] = closure.jsTargets.toList.map:
    case (source, target) => VendoredFile(source, target)
  
  /** Return the deployed path of a vendored source's output or a copied JavaScript asset. */
  override def targetPathForSource(sourcePath: io.Path): Opt[io.Path] =
    val source = os.Path(sourcePath.toString)
    closure.targetForSource.get(source) match
      case Some(target) => S(target)
      case None =>
        // Discovery decides which sources compile into vendors/ before compilation starts.
        // Falling back to an unselected external source would link to a module beside
        // that source, outside the package. Check this at the point of use so it applies
        // equally to imports from package sources and from vendored modules.
        require(source.startsWith(packageDir), s"$source is outside $packageDir and was not vendored")
        N
  
  override private[hkmc2] def reservedJsTarget(file: io.Path): Opt[io.Path] =
    val source = os.Path(file.toString)
    if source.startsWith(packageDir) then S(jsTarget(file))
    else closure.targetForSource.get(source).map(path => path: io.Path)

  /** Resolve vendor prefixes in the importing file's manifest before local or Node resolution. */
  override def tryResolveModulePath(path: Str, from: io.Path): Opt[ModuleResolver.ResolvedModule] =
    vendorSource(path, scopeForDirectory(os.Path(from.toString))) match
      // A declared prefix owns its specifiers even when the file is missing. Falling back
      // would silently load a similarly named Node module or a path beside the importer.
      case S(source) => S(ModuleResolver.ResolvedModule.File(source, source.baseName))
      case N => super.tryResolveModulePath(path, from)
  
  /** Find the source of a prefixed import, including during discovery before targets are known. */
  private def vendorSource(rawPath: Str, scope: PackageScope): Opt[os.Path] =
    scope.vendors.find(vendor => rawPath.startsWith(vendor.prefix)).map: vendor =>
      // Repeated separators after the prefix must leave the suffix relative to the vendor root.
      val suffix = rawPath.drop(vendor.prefix.length).dropWhile(_ === '/')
      underRoot(vendor.root, suffix)
  
  /** Collected vendored files, preserving manifest/discovery order. */
  private case class VendorClosure(
    mlsTargets: VectorMap[os.Path, os.Path],
    jsTargets: VectorMap[os.Path, os.Path],
    targetForSource: Map[os.Path, os.Path],
  )
  
  /** Build the vendored MLscript closure and static JavaScript asset set. */
  private def collectVendorClosure(): VendorClosure =
    val mlsTargets = MutLinkedHashMap.empty[os.Path, os.Path]
    val jsTargets = MutLinkedHashMap.empty[os.Path, os.Path]
    val sourceForTarget = MutMap.empty[os.Path, os.Path]
    val targetForSource = MutMap.empty[os.Path, os.Path]
    val pendingMls = MutQueue.empty[os.Path]
    
    // Two vendor roots share a target directory when different packages give them the same
    // prefix. Files at the same relative path in both would then be written to one path,
    // and the importers of the first would load the second.
    def claimTarget(source: os.Path, target: os.Path): Unit =
      val owner = sourceForTarget.getOrElseUpdate(target, source)
      if owner =/= source then
        throw new Exception(s"Vendored files $owner and $source would both be written to $target")
    
    // Add one discovered vendor file. An MLscript source is also queued for import scanning.
    // A file that does not exist is left to the compiler, which reports the import that names it.
    def include(path: os.Path): Unit =
      ownerFor(path) match
        case S(vendor) =>
          path.ext match
            case "mls" =>
              if !mlsTargets.contains(path) && os.isFile(path) then
                val target = targetFor(vendor, path)
                claimTarget(path, target)
                mlsTargets += path -> target
                targetForSource += path -> target
                // A package source may import the generated module directly. Register that
                // spelling even if discovery only saw the .mls file and no output exists yet.
                targetForSource += (path / os.up / s"${path.baseName}.mjs") -> target
                pendingMls.enqueue(path)
            case "mjs" =>
              // A clean checkout has sources but no generated JS yet.
              sourceForModule(path) match
                case S(source) => include(source)
                case N => includeStatic(vendor, path)
            case "js" =>
              includeStatic(vendor, path)
            case _ => ()
        case N => ()
    
    // `vendor` is the owner of `path`, so that a file inside nested vendor roots has one target
    // whether an import or the scan of either root finds it first.
    def includeStatic(vendor: VendorRoot, path: os.Path): Unit =
      if !jsTargets.contains(path) && os.isFile(path) then
        val target = targetFor(vendor, path)
        claimTarget(path, target)
        jsTargets += path -> target
        targetForSource += path -> target
    
    rootScope.vendors.foreach: vendor =>
      matchedVendorFiles(vendor).foreach(include)
    
    while pendingMls.nonEmpty do
      val source = pendingMls.dequeue()
      foreachImport(source): rawImport =>
        resolveSourceImport(source, rawImport.stripSuffix("/*")).foreach(include)
    
    uniqueVendorRoots.foreach: vendor =>
      staticJavaScriptFiles(vendor).foreach(include)
    
    VendorClosure(
      collection.immutable.VectorMap.from(mlsTargets),
      collection.immutable.VectorMap.from(jsTargets),
      targetForSource.toMap,
    )
  
  /** Find the MLscript source of a .mjs module, even before the compiler emits it. */
  private def sourceForModule(module: os.Path): Opt[os.Path] =
    val source = module / os.up / s"${module.baseName}.mls"
    if os.isFile(source) then S(source) else N

  // A dependency may already have been built as a package in its own right. Its
  // generated vendors/ tree must influence neither glob expansion nor asset discovery.
  private def vendorFiles(vendor: VendorRoot): Iterator[os.Path] =
    val generated = vendor.root / "vendors"
    // Below the root, only a package manifest identifies vendors/ as build output.
    def skip(path: os.Path): Bool =
      path === generated || (path.lastOpt.contains("vendors") && os.isFile(path / os.up / "manifest.json"))

    // A glob matching a generated .mjs would select its source only after a prior build.
    // Explicit imports can name the module on either a clean or a built checkout.
    os.walk(vendor.root, skip = skip).iterator.filter: file =>
      os.isFile(file) && (file.ext =/= "mjs" || sourceForModule(file).isEmpty)

  /** Resolve a literal manifest entry to an existing file inside its vendor root. */
  private def literalVendorFile(vendor: VendorRoot, pattern: Str): os.Path =
    val file = underRoot(vendor.root, pattern)
    // Skipping a missing file delays the error until an import names it, if any does.
    if !os.isFile(file) then
      throw new Exception(s"Vendor '${vendor.prefix}' lists a file that does not exist: $file")
    file

  /** Expand manifest file patterns under a vendor root. */
  private def matchedVendorFiles(vendor: VendorRoot): Ls[os.Path] =
    val (literalPatterns, globPatterns) = vendor.patterns.partition(pattern => !hasGlobMeta(pattern))
    val literalFiles = literalPatterns.map(literalVendorFile(vendor, _))
    if globPatterns.isEmpty then literalFiles
    else
      import java.nio.file.FileSystems
      val fileSystem = FileSystems.getDefault
      val matchers = globPatterns.map(pattern => fileSystem.getPathMatcher(s"glob:$pattern"))
      val globFiles = vendorFiles(vendor).filter: file =>
        val relativePath = vendor.root.toNIO.relativize(file.toNIO)
        matchers.exists(_.matches(relativePath))
      .toList
      literalFiles ::: globFiles
  
  private def hasGlobMeta(pattern: Str): Boolean =
    pattern.exists: ch =>
      ch == '*' || ch == '?' || ch == '[' || ch == ']' || ch == '{' || ch == '}'
  
  /** List static JavaScript assets under a vendor root without scanning their imports. */
  private def staticJavaScriptFiles(vendor: VendorRoot): Iterator[os.Path] =
    vendorFiles(vendor).filter(file => file.ext === "js" || file.ext === "mjs")
  
  /** Visit each top-level import once, even if it binds several names. */
  private def foreachImport(file: os.Path)(visit: Str => Unit): Unit =
    import semantics.ImportSelection
    // The resolver needs its source-to-target map before compilation starts.
    // Parse each queued source in isolation and let compilation report diagnostics
    // with the rest of the source's errors once its imports can be resolved.
    given semantics.Elaborator.State = new semantics.Elaborator.State
    given Raise = _ => ()
    ModuleParser(file, fs.read(file)).resultBlk.desugStmts.foreach:
      case syntax.PossiblyAnnotated(_, ImportSelection(_, arg)) =>
        ImportSelection.fileRoot(arg).foreach(path => visit(path.value))
      case _ => ()
  
  /** Find the file that an import in a vendored source denotes, if it denotes one. The steps
    * are those of compilation: a vendor prefix of the importing package, then a module that
    * the host provides, which is no file, then a path relative to the importing source. */
  private def resolveSourceImport(currentFile: os.Path, rawPath: Str): Opt[os.Path] =
    val from = currentFile / os.up
    tryResolveModulePath(rawPath, from) match
      case S(ModuleResolver.ResolvedModule.File(file, _)) => S(os.Path(file.toString))
      case S(_: ModuleResolver.ResolvedModule.Verbatim) => N
      // The importer reads a path that the resolver gives no meaning to as the path of a
      // file, so `import "Sibling.mls"` is a dependency like `import "./Sibling.mls"`.
      case N => S(os.Path(io.Path.resolve(from, rawPath).toString))
  
  /** Find which declared vendor root owns a filesystem path. */
  private def ownerFor(path: os.Path): Opt[VendorRoot] =
    vendorRootsByDepthDesc.find(vendor => path.startsWith(vendor.root)) match
      case Some(vendor) => S(vendor)
      case None => N
  
  /** Compute the package-local generated/copied path for a vendor file. */
  private def targetFor(vendor: VendorRoot, source: os.Path): os.Path =
    val relativePath = source.relativeTo(vendor.root)
    val target = vendor.targetRoot / relativePath
    if source.ext === "mls" then target / os.up / s"${target.baseName}.mjs"
    else target
  
  private def scopeForDirectory(dir: os.Path): PackageScope =
    packageScopesByDepthDesc
      .find(scope => dir.startsWith(scope.root))
      .getOrElse(rootScope)
  
  private def buildPackageScopes(): VectorMap[Str, PackageScope] =
    val scopes = MutLinkedHashMap.empty[Str, PackageScope]
    val queued = MutSet.empty[Str]
    val checkedManifests = MutSet.empty[Str]
    val pending = MutQueue.empty[(os.Path, PackageManifest)]
    val canonicalTargets = MutLinkedHashMap.empty[Str, os.Path]
    
    def canonicalTarget(sourceRoot: os.Path, suggestedTarget: os.Path): os.Path =
      canonicalTargets.getOrElseUpdate(identityPath(sourceRoot), suggestedTarget)
    
    def mkVendorRoot(ownerRoot: os.Path, vendor: VendorManifest): VendorRoot =
      val sourceRoot = resolvePackagePath(ownerRoot, vendor.path)
      val resolved = VendorRoot(
        vendor.prefix,
        sourceRoot,
        canonicalTarget(sourceRoot, vendorTargetRoot(packageDir, vendor.prefix)),
        vendor.files,
      )
      // Only the root package expands its patterns to select initial sources. Check
      // dependency literals here without adding unimported files to that selection.
      if ownerRoot =/= packageDir then
        vendor.files.foreach: pattern =>
          if !hasGlobMeta(pattern) then literalVendorFile(resolved, pattern)
      resolved
    
    def withCompilerSupport(roots: Ls[VendorRoot]): Ls[VendorRoot] =
      val supportFiles = Ls(RuntimeSourceFile, TermSourceFile)
      roots.find(_.prefix === StandardLibraryPrefix) match
        case S(_) =>
          roots.map:
            case root if root.prefix === StandardLibraryPrefix =>
              // Every module imports the runtime that `standardLibraryRoot` provides. Another
              // library under this prefix would take the runtime's place in `vendors/`.
              if identityPath(root.root) =/= identityPath(standardLibraryRoot) then
                throw new Exception(
                  s"Prefix '$StandardLibraryPrefix' must name $standardLibraryRoot, but names ${root.root}")
              root.copy(patterns = (supportFiles ::: root.patterns).distinct)
            case root => root
        case N =>
          roots :+ VendorRoot(
            StandardLibraryPrefix,
            standardLibraryRoot,
            canonicalTarget(standardLibraryRoot, vendorTargetRoot(packageDir, StandardLibraryPrefix)),
            supportFiles,
          )
    
    def enqueue(root: os.Path): Unit =
      val key = identityPath(root)
      if !queued(key) && !scopes.contains(key) && !checkedManifests(key) then
        checkedManifests += key
        manifestAt(root).foreach: manifest =>
          queued += key
          pending.enqueue(root -> manifest)
    
    checkedManifests += identityPath(packageDir)
    queued += identityPath(packageDir)
    pending.enqueue(packageDir -> manifest)
    
    while pending.nonEmpty do
      val (root, packageManifest) = pending.dequeue()
      val key = identityPath(root)
      if !scopes.contains(key) then
        val vendors = withCompilerSupport(packageManifest.vendors.map(mkVendorRoot(root, _)))
        // Within one scope the first binding would hide every later root with that prefix,
        // even when their deployed files have different names and pass the output check.
        val bindings = MutMap.empty[Str, os.Path]
        vendors.foreach: vendor =>
          val previous = bindings.getOrElseUpdate(vendor.prefix, vendor.root)
          require(previous === vendor.root,
            s"$root binds '${vendor.prefix}' to both $previous and ${vendor.root}")
        scopes += key -> PackageScope(root, vendors)
        vendors.foreach(vendor => enqueue(vendor.root))
    
    collection.immutable.VectorMap.from(scopes)
  
  private def manifestAt(root: os.Path): Opt[PackageManifest] =
    if os.exists(root / "manifest.json") then S(PackageManifest.read(root))
    else N
  
  private def identityPath(path: os.Path): Str =
    path.toNIO.normalize.toString

object PackageModuleResolver:
  val StandardLibraryPrefix: Str = "std/"
  val RuntimeSourceFile: Str = "Runtime.mls"
  val TermSourceFile: Str = "Term.mls"
  
  /** Resolve a manifest path relative to the package directory. */
  private def resolvePackagePath(packageDir: os.Path, path: Str): os.Path =
    if path.startsWith("/") then os.Path(path)
    else packageDir / os.RelPath(path)
  
  // A vendor can live outside the package, but its file selections and import suffixes
  // must stay under that source root. In particular a prefix also becomes an output
  // directory, so accepting a leading `..` there would let the build overwrite other files.
  private def underRoot(root: os.Path, path: Str): os.Path =
    val relative = os.RelPath(path)
    require(relative.ups === 0, s"Path '$path' escapes $root")
    root / relative
  
  /** Compute the generated vendors/ root for a vendor prefix. */
  private def vendorTargetRoot(packageDir: os.Path, prefix: Str): os.Path =
    underRoot(packageDir / "vendors", prefix.stripSuffix("/"))
