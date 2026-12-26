package hkmc2

import hkmc2.utils.*, shorthands.*
import io.PlatformPath.given

case class PackageManifest(
  name: Str,
  main: Str,
  moduleName: Str,
  vendors: Ls[VendorManifest],
)

/** Represents an entry in the `vendors` field of the manifest. */
case class VendorManifest(prefix: Str, path: Str, files: Ls[Str])

object PackageManifest:
  
  /** Read a package manifest and check that its entry source defines the named symbol.
    * A dependency's entry may be absent from the files selected by its importer, so validate
    * each manifest independently of which sources this build compiles. */
  def read(packageDir: os.Path): PackageManifest =
    val manifestPath = packageDir / "manifest.json"
    val json = ujson.read(os.read(manifestPath))
    val obj = json match
      case ujson.Obj(value) => value
      case _ => throw new Exception(s"Expected JSON object in $manifestPath")
    val manifest = PackageManifest(
      stringField(obj, "name", manifestPath),
      stringField(obj, "main", manifestPath),
      stringField(obj, "moduleName", manifestPath),
      vendors(obj, manifestPath),
    )
    val main = os.RelPath(manifest.main)
    require(main.ups === 0, s"Entry '${manifest.main}' in $manifestPath must stay inside the package")
    val entry = packageDir / main
    require(!entry.startsWith(packageDir / "vendors") &&
      TestFolders.isTestSource(entry) && os.isFile(entry),
      s"Expected an MLscript entry file inside the package for 'main' in $manifestPath, got '${manifest.main}'")
    given semantics.Elaborator.State = new semantics.Elaborator.State
    given Raise = diagnostic => throw new IllegalArgumentException(s"$entry: ${diagnostic.theMsg}")
    val block = ModuleParser(entry, os.read(entry)).resultBlk
    require(block.definedSymbols.exists(_._1 === manifest.moduleName),
      s"Entry $entry does not define '${manifest.moduleName}' declared in $manifestPath")
    manifest
  
  /** Parse a required string field. */
  private def stringField(obj: collection.Map[Str, ujson.Value], name: Str, manifestPath: os.Path): Str =
    obj.get(name) match
      case S(ujson.Str(value)) => value
      case S(_) => throw new Exception(s"Expected string field '$name' in $manifestPath")
      case N => throw new Exception(s"Missing string field '$name' in $manifestPath")
  
  /** Parse the optional vendors array. */
  private def vendors(obj: collection.Map[Str, ujson.Value], manifestPath: os.Path): Ls[VendorManifest] =
    obj.get("vendors") match
      case S(ujson.Arr(values)) =>
        values.toList.map:
          case ujson.Obj(vendor) =>
            VendorManifest(
              stringField(vendor, "prefix", manifestPath),
              stringField(vendor, "path", manifestPath),
              stringArrayField(vendor, "files", manifestPath),
            )
          case _ => throw new Exception(s"Expected object entries in 'vendors' in $manifestPath")
      case S(_) => throw new Exception(s"Expected array field 'vendors' in $manifestPath")
      case N => Nil
  
  /** Parse a required string array field. */
  private def stringArrayField(obj: collection.Map[Str, ujson.Value], name: Str, manifestPath: os.Path): Ls[Str] =
    obj.get(name) match
      case S(ujson.Arr(values)) =>
        values.toList.map:
          case ujson.Str(value) => value
          case _ => throw new Exception(s"Expected string entries in '$name' in $manifestPath")
      case S(_) => throw new Exception(s"Expected string array field '$name' in $manifestPath")
      case N => throw new Exception(s"Missing string array field '$name' in $manifestPath")
