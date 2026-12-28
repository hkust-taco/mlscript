package hkmc2.analysis

import scala.scalajs.js
import js.JSConverters.*

import hkmc2.{Diagnostic, Message, ShowCtx}
import hkmc2.utils.*, shorthands.*

/** Converts an [[AnalysisDocument]] and its parts to plain JavaScript objects with the same field
  * names. An absent root or range is `null`, and any other absent field is left out. */
object AnalysisJsCodec:

  def document(document: AnalysisDocument): js.Dynamic =
    val result = js.Dynamic.literal(
      schema = document.schema,
      version = document.version,
      rootFile = document.rootFile,
      root = document.root.map(symbolNode).orNull,
      diagnostics = document.diagnostics.map(fileDiagnostics).toJSArray,
      dependencies = document.dependencies.map(dependencyInfo).toJSArray,
    )
    document.revision.foreach: revision =>
      result.updateDynamic("revision")(revision)
    result

  private def symbolNode(node: SymbolNode): js.Dynamic =
    val result = js.Dynamic.literal(
      id = node.id,
      stableId = node.stableId,
      name = node.name,
      displayName = node.displayName,
      kind = node.kind.wireName,
      origin = node.origin.wireName,
      range = node.range.map(sourceRange).orNull,
      selectionRange = node.selectionRange.map(sourceRange).orNull,
      flags = symbolFlags(node.flags),
      children = node.children.map(symbolNode).toJSArray,
    )
    node.signature.foreach: signature =>
      result.updateDynamic("signature")(signature)
    node.detail.foreach: detail =>
      result.updateDynamic("detail")(detail)
    node.source.foreach: source =>
      result.updateDynamic("source")(sourceInfo(source))
    result

  private def sourceRange(range: SourceRange): js.Dynamic =
    js.Dynamic.literal(
      file = range.file,
      start = range.start,
      end = range.end,
      startLine = range.startLine,
      startColumn = range.startColumn,
      endLine = range.endLine,
      endColumn = range.endColumn,
    )

  private def symbolFlags(flags: SymbolFlags): js.Dynamic =
    js.Dynamic.literal(
      exported = flags.exported,
      overloaded = flags.overloaded,
      mutable = flags.mutable,
      hasBody = flags.hasBody,
    )

  private def sourceInfo(source: SourceInfo): js.Dynamic =
    js.Dynamic.literal(
      treeKind = source.treeKind,
      description = source.description,
    )

  private def dependencyInfo(info: DependencyInfo): js.Dynamic =
    js.Dynamic.literal(
      file = info.file,
      range = info.range.map(sourceRange).orNull,
    )

  private[hkmc2] def fileDiagnostics(file: FileDiagnostics): js.Dynamic =
    js.Dynamic.literal(
      path = file.path,
      diagnostics = file.diagnostics.iterator.map(diagnostic(file.path, _)).toJSArray,
    )

  private def diagnostic(origin: Str, diagnostic: Diagnostic): js.Dynamic =
    js.Dynamic.literal(
      origin = origin,
      kind = diagnostic.kind.toString().toLowerCase(),
      source = diagnostic.source.toString().toLowerCase(),
      mainMessage = diagnostic.theMsg,
      allMessages = diagnostic.allMsgs.map:
        case (message, loc) =>
          lazy val ctx = ShowCtx.mk:
            message.bits.collect:
              case Message.Code(t) => t
          js.Dynamic.literal(
            messageBits = message.bits.map:
              case Message.Text(text) => js.Dynamic.literal(text = text)
              case Message.Code(ty) => ty.showIn(0)(using ctx)
            .toJSArray,
            // The offsets of a location index into the location's own file, which can
            // differ from the file of the group for a message about another file.
            location = loc match
              case S(loc) => sourceRange(SourceRange.fromLoc(loc))
              case N => null
          )
      .toJSArray,
    )

end AnalysisJsCodec
