package hkmc2.analysis

import hkmc2.{Loc, Origin}
import hkmc2.io
import hkmc2.semantics.*
import hkmc2.syntax
import hkmc2.syntax.Tree
import hkmc2.utils.*, shorthands.*

/** Builds the outline of one source file from its elaborated statements: a tree with one node for
  * each definition and each of its named parameters (see [[SymbolNode]]), and the list of the file's
  * import statements. The definitions that the elaborator generates from those written in the
  * file have nodes too, whose origin is [[SymbolOrigin.Synthetic]].
  *
  * @param rootFile The analyzed file.
  * @param origin The origin of the locations in `rootFile`, which gives the extent of its text.
  * @param elaborated The elaborated statements of `rootFile`. */
class SymbolTreeBuilder(
    rootFile: io.Path,
    origin: Origin,
    elaborated: Term.Blk,
):
  private var nextId: Int = 0
  private val rootFileName = rootFile.toString

  def buildRoot(): SymbolNode =
    val stableId = s"file:$rootFileName"
    SymbolNode(
      allocateId(stableId),
      stableId,
      rootFile.last,
      rootFile.toString,
      SymbolKind.File,
      SymbolOrigin.Source,
      S(fileRange()),
      S(fileRange()),
      N,
      N,
      SymbolFlags(exported = true, overloaded = false, mutable = false, hasBody = true),
      definitionNodes(elaborated.stats, stableId),
      S(SourceInfo("Block", "file")),
    )

  /** The modules that the root file imports: one entry for each of its import statements, in source order.
    * A statement that selects members, such as `import "./Foo.js".{ value as item }`, is one entry:
    * it loads its module once, and the selected names are aliases of members of that module's value. */
  def dependencies(): Ls[DependencyInfo] =
    elaborated.stats.collect:
      case imp: Import =>
        DependencyInfo(imp.file.toString, imp.toLoc.map(SourceRange.fromLoc))

  private def allocateId(stableId: Str): Str =
    nextId += 1
    s"$stableId#$nextId"

  private def fileRange(): SourceRange =
    SourceRange.fromLoc(Loc(0, origin.fph.blockStr.length, origin))

  /** The nodes of the definitions in `stats`, in the order of the statements. A definition nested
    * in a statement that has no node, such as the initializer of a `let` binding or a branch of a
    * conditional, is listed like a statement of `stats`. */
  private def definitionNodes(stats: Ls[Statement], ownerStableId: Str): Ls[SymbolNode] =
    val nodes = List.newBuilder[SymbolNode]
    // Numbers the nodes of this owner, which tells apart its definitions that have no location (see `memberStableId`).
    var nodeCount = 0
    def visit(statement: Statement): Unit = statement match
      case definition: Definition =>
        val node = definition match
          case definition: TermDefinition => termDefinitionNode(definition, ownerStableId, nodeCount)
          case definition: ClassLikeDef => classLikeNode(definition, ownerStableId, nodeCount)
          case definition: hkmc2.semantics.TypeDef => typeDefinitionNode(definition, ownerStableId, nodeCount)
        nodes += (if isGenerated(definition) then synthetic(node) else node)
        nodeCount += 1
      // The traversal stops at each definition above: the node of a definition lists the definitions nested in it.
      // For these expressions subStatements flattens the members to their subterms.
      // Visit the original declarations so their parameters and local definitions stay under them.
      case Term.Rcd(_, statements) => statements.foreach(visit)
      case Term.New(cls, args, S((_, refinement))) =>
        visit(cls)
        args.foreach(visit)
        visit(refinement.blk)
      case handler: Term.Handle if !handler.isAbortive =>
        visit(handler.rhs)
        handler.args.foreach(visit)
        handler.defs.foreach: method =>
          // The handler stores a copy without the resumption parameter or annotations.
          // Its symbol retains the complete definition as written in the source.
          visit(method.td.tsym.defn.getOrElse(method.td))
        visit(handler.body)
      case _ => statement.subStatements.foreach(visit)
    stats.foreach(visit)
    nodes.result()

  /** Whether the elaborator generated `definition` from another declaration of the source: the
    * field of a class parameter, the `apply` method of a pattern that takes pattern parameters, or
    * the type that a pattern declares under its name (see `PatternDef.matchedType`). */
  private def isGenerated(definition: Definition): Bool =
    // A generated member has a symbol of its own, which has no syntax tree.
    definition.bsym.trees.isEmpty || (definition match
      // The type of a pattern shares the member symbol of the pattern, which has the pattern's syntax tree.
      case declaration: hkmc2.semantics.TypeDef =>
        declaration.bsym.asPat.flatMap(_.defn).exists(_.matchedType.exists(_ is declaration))
      case _ => false)

  /** `node` and its descendants, with the origin of generated declarations: the parameters and
    * the nested definitions of a generated definition are generated along with it. */
  private def synthetic(node: SymbolNode): SymbolNode =
    node.copy(origin = SymbolOrigin.Synthetic, children = node.children.map(synthetic))

  private def termDefinitionNode(definition: TermDefinition, ownerStableId: Str, index: Int): SymbolNode =
    val stableId = memberStableId(ownerStableId, definition.sym.nme, kindForTerm(definition), definition.toLoc, index)
    val typeParameters = parametersInList(definition.tparams.getOrElse(Nil), stableId)
    // A bodiless method can name its parameters in the domains of its signature.
    // When it has an implementation, use the names bound by that implementation.
    val parameterChildren = parameterNodes(definition.physicalParams, stableId)
    val nestedChildren = definitionNodes(definition.body.toList, stableId)
    SymbolNode(
      allocateId(stableId),
      stableId,
      definition.sym.nme,
      definition.sym.nme,
      kindForTerm(definition),
      originFor(definition.sym.nameIsMeaningful, definition.toLoc),
      definition.toLoc.map(SourceRange.fromLoc),
      definition.tsym.toLoc.map(SourceRange.fromLoc).orElse(definition.toLoc.map(SourceRange.fromLoc)),
      N,
      S(termDetail(definition)),
      SymbolFlags(
        exported = isExported(definition.annotations),
        overloaded = definition.sym.trees.distinct.length > 1,
        mutable = definition.k is syntax.MutVal,
        hasBody = definition.body.isDefined,
      ),
      typeParameters ::: parameterChildren ::: nestedChildren,
      sourceInfo(definition.sym),
    )

  private def classLikeNode(definition: ClassLikeDef, ownerStableId: Str, index: Int): SymbolNode =
    val stableId = memberStableId(ownerStableId, definition.bsym.nme, kindForClassLike(definition), definition.toLoc, index)
    val parameterChildren = definition match
      // A pattern has no constructor: `parameters` holds the parameters written in its header.
      case pattern: PatternDef => parametersInList(pattern.parameters, stableId)
      case _ => parameterNodes(definition.paramsOpt.toList ::: definition.auxParams, stableId)
    // Parent arguments can contain local definitions before the first body member.
    val memberChildren = definitionNodes(definition.ext.toList ::: definition.body.blk.stats, stableId)
    // Exclude both forms of generated constructor bindings. A non-field parameter
    // of `constructor(x)` introduces a lexical declaration and its initializer.
    val hasBody = definition.body.blk.stats.exists:
      case member: Definition => !isGenerated(member)
      case LetDecl(sym: TermSymbol, _) => sym.k isnt syntax.ParamBind
      case DefineVar(sym: TermSymbol, _) => sym.k isnt syntax.ParamBind
      case _ => true
    SymbolNode(
      allocateId(stableId),
      stableId,
      definition.bsym.nme,
      definition.bsym.nme,
      kindForClassLike(definition),
      originFor(definition.bsym.nameIsMeaningful, definition.toLoc),
      definition.toLoc.map(SourceRange.fromLoc),
      definition.sym.toLoc.map(SourceRange.fromLoc).orElse(definition.toLoc.map(SourceRange.fromLoc)),
      N,
      S(definition.kind.str),
      SymbolFlags(
        exported = isExported(definition.annotations),
        overloaded = definition.bsym.trees.distinct.length > 1,
        mutable = false,
        hasBody = hasBody,
      ),
      parametersInList(definition.tparams, stableId) ::: parameterChildren ::: memberChildren,
      sourceInfo(definition.bsym),
    )

  private def typeDefinitionNode(definition: hkmc2.semantics.TypeDef, ownerStableId: Str, index: Int): SymbolNode =
    val stableId = memberStableId(ownerStableId, definition.bsym.nme, SymbolKind.Type, definition.toLoc, index)
    SymbolNode(
      allocateId(stableId),
      stableId,
      definition.bsym.nme,
      definition.bsym.nme,
      SymbolKind.Type,
      originFor(definition.bsym.nameIsMeaningful, definition.toLoc),
      definition.toLoc.map(SourceRange.fromLoc),
      definition.sym.toLoc.map(SourceRange.fromLoc).orElse(definition.toLoc.map(SourceRange.fromLoc)),
      N,
      S("type"),
      SymbolFlags(
        exported = isExported(definition.annotations),
        overloaded = definition.bsym.trees.distinct.length > 1,
        mutable = false,
        hasBody = definition.rhs.isDefined,
      ),
      parametersInList(definition.tparams, stableId),
      sourceInfo(definition.bsym),
    )

  private def parameterNodes(params: Ls[ParamList], ownerStableId: Str): Ls[SymbolNode] =
    params.zipWithIndex.flatMap:
      case (paramList, listIndex) =>
        val nodes = parametersInList(paramList.allParams, s"$ownerStableId/params:$listIndex")
        // A case function or placeholder lambda has no written parameter list.
        // Its individual placeholders can have locations despite their generated names.
        if paramList.toLoc.isEmpty then nodes.map(synthetic) else nodes

  private def parametersInList(params: Ls[Param | TyParam], ownerStableId: Str): Ls[SymbolNode] =
    // Unlabeled types in an arrow domain have no parameter name to show or select.
    params.iterator.zipWithIndex.collect:
      case (param, index) if param.sym.nme.nonEmpty =>
        val mutable = param match
          case value: Param => value.flags.mut
          case _: TyParam => false
        val stableId = memberStableId(ownerStableId, param.sym.nme, SymbolKind.Parameter, param.toLoc, index)
        SymbolNode(
          allocateId(stableId),
          stableId,
          param.sym.nme,
          param.sym.nme,
          SymbolKind.Parameter,
          originFor(true, param.toLoc),
          param.toLoc.map(SourceRange.fromLoc),
          param.sym.toLoc.map(SourceRange.fromLoc).orElse(param.toLoc.map(SourceRange.fromLoc)),
          N,
          N,
          SymbolFlags(exported = false, overloaded = false, mutable = mutable, hasBody = false),
          Nil,
          N,
        )
    .toList

  private def memberStableId(
      ownerStableId: Str,
      name: Str,
      kind: SymbolKind,
      loc: Opt[Loc],
      index: Int,
  ): Str =
    val locationPart = loc.fold(s"index:$index")(loc => s"${loc.origin.fileName}:${loc.spanStart}:${loc.spanEnd}")
    s"$ownerStableId/${kind.wireName}:$name@$locationPart"

  private def kindForTerm(definition: TermDefinition): SymbolKind =
    definition.k match
      case syntax.Fun => SymbolKind.Function
      case syntax.MutVal => SymbolKind.MutableValue
      case syntax.RecordField => SymbolKind.Field
      case syntax.ParamBind => SymbolKind.Parameter
      case _: syntax.ValLike => SymbolKind.Value
      case _ => SymbolKind.Unknown

  private def kindForClassLike(definition: ClassLikeDef): SymbolKind =
    definition.kind match
      case syntax.Mod => SymbolKind.Module
      case syntax.Obj => SymbolKind.Object
      case syntax.Cls => SymbolKind.Class
      case syntax.Pat => SymbolKind.Pattern

  private def originFor(nameIsMeaningful: Bool, loc: Opt[Loc]): SymbolOrigin =
    if !nameIsMeaningful then SymbolOrigin.Synthetic
    else
      loc match
        case S(loc) if loc.origin.fileName.toString =/= rootFileName => SymbolOrigin.Import
        case _ => SymbolOrigin.Source

  private def isExported(annotations: Ls[Annot]): Bool =
    !annotations.exists:
      case Annot.Modifier(syntax.Keyword.`private`) => true
      case _ => false

  private def termDetail(definition: TermDefinition): Str = definition.k.desc

  private def sourceInfo(symbol: BlockMemberSymbol): Opt[SourceInfo] =
    symbol.trees.headOption.map: tree =>
      val treeKind = tree match
        case _: Tree.TypeDef => "TypeDef"
        case _: Tree.TermDef => "TermDef"
      SourceInfo(treeKind, tree.describe)

end SymbolTreeBuilder
