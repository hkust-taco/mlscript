package hkmc2

import hkmc2.utils.*, shorthands.*
import utils.*
import codegen.*
import semantics.*
import semantics.Elaborator.{Ctx, State}
import syntax.Tree
import scala.collection.mutable

/** Restores the dynamic part of an instance test when lifting shares a single
  * constructor between many evaluations of the same class declaration.
  * Member classes use their enclosing instance. Local declarations in the
  * same block share an integer that changes on every entry to that block.
  */
private class ScopedClassPatterns(input: Block, scopes: ScopeData)(using State, Ctx):
  case class Identity(key: LocalOrReceiverSymbol, field: TermSymbol, binding: BlockMemberSymbol)

  private val identities = mutable.Map.empty[BaseTypeSymbol, Identity]
  private val ids = mutable.Map.empty[ScopeData.ScopeUID, VarSymbol]
  private lazy val counter = VarSymbol(Tree.Ident("scopeCounter"), S(ErasedType.Int), mut = true)

  /** The constructor argument and corresponding private field for a lifted class test. */
  def identityOf(sym: ClassLikeDefSymbol): Opt[Identity] = sym match
    case cls: BaseTypeSymbol => identities.get(cls)
    case _ => N

  private def identify(cls: BaseTypeSymbol, node: ScopeData.ScopeNode): Identity =
    val defn = node.obj match
      case ScopeData.ScopedObject.Class(d, _) => d
      case _ => die
    val (key, name, tpe): (LocalOrReceiverSymbol, Str, Opt[ErasedValueType]) = defn.owner.orElse(cls.defn.flatMap(_.owner)) match
      case S(outer: ClassLikeDefSymbol) => (outer, "outer", outer.asThis.erasedType)
      case N =>
        val uid = node.ancestor.get.obj match
          case ScopeData.ScopedObject.ScopedBlock(uid, _) => uid
          case _ => lastWords("Local class outside a lexical block")
        val id = ids.getOrElseUpdate(uid, VarSymbol(Tree.Ident("scopeId"), S(ErasedType.Int), mut = false))
        (id, "scopeId", id.erasedType)
    Identity(key, TermSymbol(syntax.LetBind, S(cls), Tree.Ident(name), tpe), defn.sym)

  new BlockTraverser:
    applyBlock(input)
    override def applyCase(cse: Case): Unit = cse match
      case Case.Cls(cls: BaseTypeSymbol, _, true) =>
        for node <- scopes.scopeTree.nodesMap.get(cls) if node.isLifted do
          identities.getOrElseUpdate(cls, identify(cls, node))
      case _ => ()

  private def expected(identity: Identity, path: Path): Path = identity.key match
    case id: LocalVarSymbol => id.asSimpleRef
    case owner: ClassLikeDefSymbol => path match
      case Select(qual, _) => qual
      case ClassOf(Select(qual, _)) => qual
      case _ => owner.asThis

  private def guarded(cse: Case): Bool = cse match
    case Case.Cls(cls: BaseTypeSymbol, _, true) => identities.contains(cls)
    case _ => false

  /** A nominal mismatch and a failed identity comparison both fall through
    * to the following arm. A common exit keeps every arm and fallback unique. */
  private def lowerMatch(m: Match): Block =
    val done = LabelSymbol(N, "matched")
    val saved = m.scrut match
      case _: Value => N
      case p => S(TempSymbol(N, p.erasedType, "scrut"))
    val value = saved.fold(m.scrut)(_.asSimpleRef)
    val arms = m.arms.foldRight(m.dflt.getOrElse(End(): Block)):
      case ((cse, body), fallback) =>
        val hit = if body.isAbortive then body else Begin(body, Break(done))
        val arm = cse match
          case Case.Cls(cls: BaseTypeSymbol, path, true) if identities.contains(cls) =>
            val identity = identities(cls)
            val result = TempSymbol(N, S(ErasedType.Bool), "sameScope")
            val args = value.sel(identity.field).asArg :: expected(identity, path).asArg :: Nil
            val check = Call(State.builtinOpsMap("===").asSimpleRef, args ne_:: Nil)(CallMetadata.defaultMlsFun, N)
            val test = Match(result.asSimpleRef, (Case.Lit(Tree.BoolLit(true)), hit) :: Nil, N, End())
            Case.Cls(cls, identity.binding.asMemberRef(cls), scoped = false) ->
              Scoped(Set.single(result), Assign(result, check, test))
          case _ => cse -> hit
        Match(value, arm :: Nil, N, fallback)
    val body = Label(done, false, arms, m.rest)
    saved.fold[Block](body)(sym => Scoped(Set.single(sym), Assign(sym, m.scrut, body)))

  /** Separate the nominal and dynamic tests before capture analysis so
    * closures that perform the comparison retain the expected identity. */
  def transform: Block =
    if identities.isEmpty then return input
    val rewrite = new BlockTransformer(SymbolSubst.Id):
      override def applyBlock(b: Block): Block =
        super.applyBlock(b) match
          case m: Match if m.arms.exists(a => guarded(a._1)) => lowerMatch(m)
          case other => other

      override def applyScopedBlock(b: Block): Block =
        val rewritten = super.applyScopedBlock(b)
        b match
          case scoped: Scoped if scoped isnt input =>
            ids.get(scopes.getUID(scoped)) match
              case S(id) =>
                val args = counter.asSimpleRef.asArg :: Value.Lit(Tree.IntLit(1))(N).asArg :: Nil
                val inc = Call(State.builtinOpsMap("+").asSimpleRef, args ne_:: Nil)(CallMetadata.defaultMlsFun, N)
                Scoped(Set.single(id), Assign(counter, inc, Assign(id, counter.asSimpleRef, rewritten)))
              case _ => rewritten
          case _ => rewritten
    val result = rewrite.applyBlock(input)
    if ids.isEmpty then result
    else
      // Nominal class identity partitions the counter by compilation unit.
      // Overflow is undefined. Each activation needs just one integer, even
      // when no local variables need heap-allocated capture storage.
      val init = Value.Lit(Tree.IntLit(0))(N)
      result match
        case Scoped(syms, body) => Scoped(syms.toSet + counter, Assign(counter, init, body))
        case _ => Scoped(Set.single(counter), Assign(counter, init, result))
end ScopedClassPatterns
