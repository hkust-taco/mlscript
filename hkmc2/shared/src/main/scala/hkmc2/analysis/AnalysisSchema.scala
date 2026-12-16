package hkmc2.analysis

import hkmc2.{Diagnostic, Loc}
import hkmc2.utils.*, shorthands.*

enum SymbolKind(val wireName: Str):
  case File extends SymbolKind("file")
  case Module extends SymbolKind("module")
  case Object extends SymbolKind("object")
  case Class extends SymbolKind("class")
  case Trait extends SymbolKind("trait")
  case Mixin extends SymbolKind("mixin")
  case Type extends SymbolKind("type")
  case Pattern extends SymbolKind("pattern")
  case Constructor extends SymbolKind("constructor")
  case Function extends SymbolKind("function")
  case Value extends SymbolKind("value")
  case MutableValue extends SymbolKind("mutable-value")
  case Parameter extends SymbolKind("parameter")
  case Field extends SymbolKind("field")
  case Unknown extends SymbolKind("unknown")

enum SymbolOrigin(val wireName: Str):
  case Source extends SymbolOrigin("source")
  case Import extends SymbolOrigin("import")
  case Synthetic extends SymbolOrigin("synthetic")
  case Error extends SymbolOrigin("error")

final case class SourceRange(
    file: Str,
    start: Int,
    end: Int,
    startLine: Int,
    startColumn: Int,
    endLine: Int,
    endColumn: Int,
)
object SourceRange:
  def fromLoc(loc: Loc): SourceRange =
    val (startLine, _, startColumn) = loc.origin.fph.getLineColAt(loc.spanStart)
    val (endLine, _, endColumn) = loc.origin.fph.getLineColAt(loc.spanEnd)
    SourceRange(
      loc.origin.fileName.toString,
      loc.spanStart,
      loc.spanEnd,
      loc.origin.startLineNum + startLine,
      startColumn,
      loc.origin.startLineNum + endLine,
      endColumn,
    )

/** One import statement of the analyzed file (see `semantics.Import`).
  *
  * `file` is the MLscript source or the JavaScript file that the statement imports.
  * For a host module such as `"fs"`, it is a path made from the module name, which names no file.
  *
  * `range` is the source range of the statement. */
final case class DependencyInfo(
    file: Str,
    range: Opt[SourceRange],
)

final case class SymbolFlags(
    exported: Bool,
    overloaded: Bool,
    mutable: Bool,
    hasBody: Bool,
)

final case class SourceInfo(
    treeKind: Str,
    description: Str,
)

final case class SymbolNode(
    id: Str,
    stableId: Str,
    name: Str,
    displayName: Str,
    kind: SymbolKind,
    origin: SymbolOrigin,
    range: Opt[SourceRange],
    selectionRange: Opt[SourceRange],
    signature: Opt[Str],
    detail: Opt[Str],
    flags: SymbolFlags,
    children: Ls[SymbolNode],
    source: Opt[SourceInfo],
)

/** The diagnostics of one request that are about the file at `path`. */
final case class FileDiagnostics(
    path: Str,
    diagnostics: Ls[Diagnostic],
)
object FileDiagnostics:
  
  /** Collects the diagnostics of one request and groups them by the file that each is about.
    *
    * A request reports the diagnostics of every source it builds, including the imports of the
    * requested file, and the source offsets of a diagnostic only make sense in the file that
    * its locations belong to. A diagnostic is therefore about the file of its first message
    * that has a location, which is the main message whenever that one has a location. */
  final class Collector:
    private val groups = collection.mutable.LinkedHashMap.empty[Str, collection.mutable.ListBuffer[Diagnostic]]
    
    /** The `Raise` to use while processing `file`,
      * which is the file of the diagnostics that have no location at all. */
    def raiseFor(file: hkmc2.io.Path): hkmc2.Raise = diagnostic =>
      val located = diagnostic.allMsgs.collectFirst:
        case (_, S(loc)) => loc.origin.fileName
      groups.getOrElseUpdate(located.getOrElse(file).toString, collection.mutable.ListBuffer.empty) += diagnostic
    
    /** The groups, in the order in which their files first received a diagnostic. */
    def result: Ls[FileDiagnostics] =
      groups.iterator.map((path, diagnostics) => FileDiagnostics(path, diagnostics.toList)).toList
    
    /** Forget the collected diagnostics, so that the next request starts without any. */
    def clear(): Unit = groups.clear()

final case class AnalysisDocument(
    schema: Str,
    version: Int,
    revision: Opt[Int],
    rootFile: Str,
    root: Opt[SymbolNode],
    diagnostics: Ls[FileDiagnostics],
    dependencies: Ls[DependencyInfo],
)
