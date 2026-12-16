package hkmc2.analysis

import hkmc2.{Diagnostic, Loc}
import hkmc2.utils.*, shorthands.*

/** What a [[SymbolNode]] stands for. `wireName` is the name of the kind in a serialized document. */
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

/** Where the declaration of a [[SymbolNode]] comes from. `wireName` is the name of the origin in
  * a serialized document. */
enum SymbolOrigin(val wireName: Str):
  /** The declaration is written in the analyzed file. */
  case Source extends SymbolOrigin("source")
  /** The declaration is located in another file. */
  case Import extends SymbolOrigin("import")
  /** The compiler generated the declaration or its name. Generated declarations include the field
    * that a class parameter declares, the type that a pattern declares under its name, the `apply`
    * method of a pattern that takes pattern parameters, and the parameters of that method. A case
    * function and a placeholder lambda also have generated parameters. A placeholder has a source
    * span, but an implicit scrutinee has none. */
  case Synthetic extends SymbolOrigin("synthetic")
  case Error extends SymbolOrigin("error")

/** A span of the text of `file`. `start` and `end` are zero-based offsets into the text, in UTF-16
  * code units, and `end` is exclusive. Lines and columns are one-based. The end line and column
  * are those of the offset `end`, which is the position that follows the span. */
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

/** Properties of the declaration of a [[SymbolNode]].
  *
  * @param exported True for a definition without the `private` modifier, even when its enclosing
  *   scope limits its visibility. It is false for a parameter. The field that a class parameter
  *   declares has its own node.
  * @param overloaded Whether the source has several definitions of the declared name in the same
  *   block, such as a signature and its implementation.
  * @param mutable Whether the declaration is a `mut val` or a `mut` parameter.
  * @param hasBody Whether a term or type definition has a right-hand side, and whether the body of
  *   a class, an object or a module has statements other than generated definitions. It is false
  *   for a pattern and for a parameter. */
final case class SymbolFlags(
    exported: Bool,
    overloaded: Bool,
    mutable: Bool,
    hasBody: Bool,
)

/** The syntax of the first definition of a [[SymbolNode]]'s declaration. `treeKind` is `"TermDef"`,
  * `"TypeDef"`, or `"Block"` for the node of the file, and `description` is a phrase such as
  * `"term definition"`. */
final case class SourceInfo(
    treeKind: Str,
    description: Str,
)

/** A node of the outline of a file: the file, a definition or a parameter. A definition or a
  * parameter that the compiler generates has a node as well (see [[SymbolOrigin.Synthetic]]).
  *
  * @param id Identifies the node within its document. Different requests can reuse the same identifier.
  * @param stableId Identifies the node by its kind, its name and its source location, and by those
  *   of its owners. The node of a declaration keeps its `stableId` from one request to the next
  *   until an edit moves the declaration or one of its owners in the text of the file.
  * @param name The declared name. For the node of the file, it is the last segment of its path.
  * @param displayName The text to show for the node: the path of the file for its node, and
  *   `name` for any other node.
  * @param range The span of the whole declaration, if it has a location.
  * @param selectionRange The span of the declared name, or `range` if the name has no location.
  * @param signature Empty: the analyzer does not compute it.
  * @param detail A description of the kind of declaration, such as `"function"` or `"mutable value"`.
  * @param children The type and value parameters of the declaration, followed by the definitions
  *   nested in it, each in source order. An anonymous function inside an expression has no node
  *   of its own and does not contribute parameters to the enclosing declaration.
  * @param source The syntax of the declaration. A parameter has none. */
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

/** The result of one analysis request (see [[Analyzer.analyze]]).
  *
  * @param schema The name of the document format, `"mlscript.symbol-tree"`.
  * @param version The version of the document format.
  * @param revision Empty: the analyzer does not compute it.
  * @param rootFile The path of the analyzed file.
  * @param root The outline of the analyzed file, whose root is the node of the file.
  * @param diagnostics The diagnostics of the request, grouped by file (see [[FileDiagnostics.Collector]]).
  * @param dependencies The import statements of the analyzed file, in source order. */
final case class AnalysisDocument(
    schema: Str,
    version: Int,
    revision: Opt[Int],
    rootFile: Str,
    root: Opt[SymbolNode],
    diagnostics: Ls[FileDiagnostics],
    dependencies: Ls[DependencyInfo],
)
