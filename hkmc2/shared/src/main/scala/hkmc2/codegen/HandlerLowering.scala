package hkmc2
package codegen

import scala.annotation.tailrec
import scala.collection.mutable
import scala.util.boundary
import sourcecode.{ Line, FileName, Name }

import hkmc2.utils.*, shorthands.*
import hkmc2.utils.*
import hkmc2.utils.SymbolSubst
import hkmc2.Message.MessageContext

import syntax.{Literal, Tree}
import semantics.*
import semantics.Elaborator.ctx
import semantics.Elaborator.State
import hkmc2.Config.EffectHandlers


object HandlerLowering:

  private val pcIdent: Tree.Ident = Tree.Ident("pc")
  private val nextIdent: Tree.Ident = Tree.Ident("next")
  private val lastIdent: Tree.Ident = Tree.Ident("last")
  private val contTraceIdent: Tree.Ident = Tree.Ident("contTrace")
  private def unit = Value.Lit(Tree.UnitLit(true))(N)
  private def intLit(i: BigInt) = Value.Lit(Tree.IntLit(i))(N)

  private def locToStr(loc: Loc) =
    val (line, _, col) = loc.origin.fph.getLineColAt(loc.spanStart)
    Value.Lit(Tree.StrLit(s"${loc.origin.fileName.last}:${line + loc.origin.startLineNum - 1}:$col"))(N)
  
  extension (p: Path)
    def pc = p.selN(pcIdent)
    def value = p.selN(Tree.Ident("value"))
    def next = p.selN(nextIdent)
    def last = p.selN(lastIdent)
    def contTrace = p.selN(contTraceIdent)
  
  type FnOrCls = Either[BlockMemberSymbol, DefinitionSymbol[? <: ClassLikeDef] & InnerSymbol]

  private enum HandlerCtx:
    case FunctionLike(ctx: FunctionCtx)
    case Ctor
    case ModCtor(trulyNested: Bool)
    case TopLevel

    // Since constructors are not named, they cannot be resumed
    def inCtor = this === Ctor || this.isInstanceOf[ModCtor]
    def currentBlockIsTrulyNested = this match
      case FunctionLike(_) => true
      case Ctor => true
      case ModCtor(trulyNested) => trulyNested
      case TopLevel => false
    def instrument(enabled: Bool) = this match
      case FunctionLike(ctx) => ctx.instrument
      case _ => enabled
    
  
  // currentFun: path to the current function for resumption
  // thisPath: path to `this` binding if the function is a method, `this` will be rebinded on resumption
  private case class FunctionCtx(currentFun: Path, thisPath: Option[Path], resumeInfo: ResumeInfo, debugInfo: DebugInfo, inGetter: Bool, instrument: Bool):
    def doUnwind(loc: Value, state: Path, restoreList: List[LocalVarSymbol])(using paths: HandlerPaths): Block =
      // An active effect makes the caller ignore this return value. Discard the
      // bookkeeping call's Unit result and return undefined, which fits every
      // payload representation without claiming that Unit has the payload's type.
      val unwind = Assign(NoSymbol, Call(paths.unwindPath,
          Iterator(
            currentFun, state, loc, debugInfo.debugInfoPath,
            thisPath.getOrElse(unit), intLit(resumeInfo.argLists.length),
          ).map(_.asArg)
          .++(resumeInfo.argLists.iterator.flatMap(_.encoded))
          .++(
            Iterator.single(intLit(restoreList.length))
            .++(restoreList.iterator.map(_.asPath))
            .map(_.asArg))
          .toList ne_:: Nil
        )(CallMetadata.mlsFunWithEffect, N), Return(Value.Lit(Tree.UnitLit(false))(N)))
      resumeInfo.argLists.foldRight[Block](unwind): (argList, rest) =>
        argList.lengthDefn.fold(rest)((sym, length) => Assign(sym, length, rest))
  
  /** The arguments of a parameter list, saved when unwinding so that `FunctionContFrame.resume` can pass them
    * back to the function. They are encoded as their number (`length`) followed by the arguments themselves.
    * A rest parameter is spread into the saved arguments, so that the resumed function collects them again.
    * Omitting it would lose its arguments, including those of trailing parameters, which lowering gathers
    * into a rest parameter (see `Lowering.lowerTrailingParams`). The number of arguments then depends on
    * the length of the rest parameter, so `lengthDefn` computes it into a temporary before unwinding. */
  private case class SavedArgList(length: Path, args: Ls[Arg], lengthDefn: Opt[(TempSymbol, Result)]):
    def encoded: Ls[Arg] = length.asArg :: args
  
  // argLists: the argument lists saved for resumption (see `SavedArgList`).
  // currentLocals: All locals to be saved and reloaded, this cannot include any variables in outer scopes
  // currentStackSafetySym: The symbol to be used for stack safety
  private case class ResumeInfo(
    argLists: List[SavedArgList],
    currentLocals: List[LocalVarSymbol],
    currentStackSafetySym: FnOrCls,
  )
  
  private case class DebugInfo(
    debugNme: Str,
    debugInfoPath: Path,
  )

  object EffectfulResult:
    def unapply(r: Result)(using Config): Bool = r match
      // A parent constructor obeys the same suspension rules as a new expression.
      // An unconditional effect check here would read the runtime during eager
      // initialization of its dependencies, e.g. Stack.Nil extends Stack.Base.
      case Call(Value.SimpleRef(sym: BuiltinSymbol), _) if sym.nme === "super" => config.checkInstantiateEffect
      case c: Call if c.metadata.mayRaiseEffects => true
      case _: Instantiate if config.checkInstantiateEffect => true
      case _ => false
  
  type StateId = BigInt

import HandlerLowering.*

class HandlerPaths(using Elaborator.State):
  val runtimePath: Path = State.runtimeSymbol.asSimpleRef
  val contClsPath: Path = runtimePath.selSN("FunctionContFrame").selSN("class")
  val mkEffectPath: Path = runtimePath.selSN("mkEffect")
  val handleBlockImplPath: Path = runtimePath.selSN("handleBlockImpl")
  val stackDelayClsPath: Path = runtimePath.selSN("StackDelay")
  val topLevelEffectPath: Path = runtimePath.selSN("topLevelEffect")
  val illegalEffectPath: Path = runtimePath.selSN("illegalEffect")
  val enterHandleBlockPath: Path = runtimePath.selSN("enterHandleBlock")
  val stackHandlerIdent = new Tree.Ident("stackHandler")
  val stackDepthIdent = new Tree.Ident("stackDepth")
  val stackDepthPath: Path = runtimePath.selN(stackDepthIdent)
  val checkDepthPath: Path = runtimePath.selN(Tree.Ident("checkDepth"))
  val runStackSafePath: Path = runtimePath.selN(Tree.Ident("runStackSafe"))
  val fnLocalsPath: Path = runtimePath.selSN("FnLocalsInfo").selSN("class")
  val localVarInfoPath: Path = runtimePath.selSN("LocalVarInfo").selSN("class")
  val curEffect: Path = runtimePath.selSN("curEffect")
  val unwindPath: Path = runtimePath.selSN("unwind")
  val resetEffects: Path = runtimePath.selSN("resetEffects")
  val resumePc: Path = runtimePath.selSN("resumePc")
  val resumeIdx: Path = runtimePath.selSN("resumeIdx")
  val resumeValueIdent = new Tree.Ident("resumeValue")
  val resumeValue: Path = runtimePath.selN(resumeValueIdent)

class HandlerLowering(paths: HandlerPaths, opt: Opt[EffectHandlers])(using TL, Raise, Elaborator.State, Elaborator.Ctx, Config):
  
  val debugEnabled = opt.exists(_.debug)
  val stackSafety = opt.flatMap(_.stackSafety)
  
  private def freshTmp(erasedType: Opt[ErasedValueType], dbgNme: Str = "tmp") = new TempSymbol(N, erasedType, dbgNme)
  private def freshLabel(nme: Str) = new LabelSymbol(N, nme)
  
  private def rtThrowMsg(msg: Str) = Throw.error(msg)
  
  object PureCall:
    def apply(fun: Path, args: List[Path]) = Call(fun, args.map(Arg(N, _)) ne_:: Nil)(CallMetadata.defaultMlsFun, N)
    def unapply(res: Result) = res match
      case Call(fun, args :: Nil) => args.foldRight[Opt[List[Path]]](S(Nil)): (arg, acc) =>
          acc.flatMap: acc =>
            arg match
              case Arg(N, p) => S(p :: acc)
              case _ => N
        .map((fun, _))
      case _ => N
  
  object StateTransition:
    private val transitionSymbol = freshTmp(erasedType = N, "transition")
    def apply(uid: StateId) =
      Return(PureCall(transitionSymbol.asSimpleRef, List(Value.Lit(Tree.IntLit(uid))(N))))
    def unapply(blk: Block) = blk match
      case Return(PureCall(Value.SimpleRef(`transitionSymbol`), List(Value.Lit(Tree.IntLit(uid))))) =>
        S(uid)
      case _ => N

  object Unwind:
    private val unwindSymbol = freshTmp(erasedType = N, "unwind")
    def apply(uid: StateId, loc: Value) =
      Return(PureCall(unwindSymbol.asSimpleRef, List(Value.Lit(Tree.IntLit(uid))(N), loc)))
    def unapply(blk: Block) = blk match
      case Return(PureCall(Value.SimpleRef(`unwindSymbol`), List(Value.Lit(Tree.IntLit(uid)), loc: Value))) =>
        S(uid, loc)
      case _ => N

  abstract class LazyId extends Lazy[StateId]:
    def isUsed: Bool = !isEmpty
    def transitionOrBlk(blk: => Block) =
      if isEmpty then blk else StateTransition(force_!)
  
  private class IdAllocator:
    var id: Int = 0
    def apply() =
      val tmp = id
      id += 1
      tmp
  
  // blk: the block of code within this state
  private case class BlockPartition(blk: Block, resumable: Bool)
  private case class PartitionedBlock(
    entry: StateId,
    states: Map[StateId, BlockPartition],
    allocId: IdAllocator,
    needsStackSafety: Bool,
    containsError: Bool
  )
  
  private def partitionBlock(blk: Block): PartitionedBlock =
    val result = mutable.HashMap.empty[StateId, BlockPartition]
    val labelIds = mutable.HashMap.empty[LabelSymbol, (LazyId, LazyId)]
    val allocId = new IdAllocator()
    var needsStackSafety = false
    var containsError = false

    // * blk: The block to transform
    // * partitioned: whether we are already in a partitioned state
    // *              if we are not partitioned, we do not need to jump to afterEnd,
    // *              this is because we are still in the original block, which shares
    // *              the same code path.
    // * labelIds: maps label IDs to the state at the start of the label and the state after the label
    // * afterEnd: The block that follows End, None if the function ends.
    def go(blk: Block)(using afterEnd: Option[LazyId], partitioned: Bool): Block = boundary:
      // First check if the current block contain any non trivial call, if so we need a partition

      def forceId(blk: Block, resumable: Bool): StateId = blk match
        case StateTransition(uid) if result.contains(uid) =>
          if !result(uid).resumable && resumable then
            result(uid) = BlockPartition(result(uid).blk, true)
          uid
        case _ =>
          val id = allocId()
          result(id) = BlockPartition(blk, resumable)
          id

      def doNewEffectPartition(res: Result, rst: Block) =
        val stateId = forceId(go(rst)(using partitioned = true), true)
        val newBlock = blockBuilder
          .assignFieldN(paths.runtimePath, paths.resumeValueIdent, res)
          .ifthen(
            paths.curEffect,
            Case.Lit(Tree.UnitLit(true)),
            End(),
            S(Unwind(stateId, res.toLoc.fold(unit)(locToStr(_))))
          )
          .rest(StateTransition(stateId))
        boundary.break(newBlock)
      class RestLazyId(rst: Block) extends LazyId:
        def compute: StateId = forceId(go(rst)(using partitioned = true), false)
        def transitionSoft: Block = transitionOrBlk(go(rst))

      val nonTrivialBlockChecker = new BlockDataTransformer(SymbolSubst.Id):
        override def applyBlock(b: Block) = b match
          // Special handling for tail calls
          case Return(c @ Call(fun, args)) =>
            needsStackSafety = true
            b // Prevents the recursion into applyResult
          case _ => super.applyBlock(b)
        override def applyResult(r: Result)(k: Result => Block) = r match
          case r @ EffectfulResult() =>
            needsStackSafety = true
            // The runtime slot erases the call result's type while the continuation
            // still consumes that result at its original representation.
            doNewEffectPartition(r, k(paths.resumeValue.coerceTo(r.erasedType_!, r.toLoc)))
          case _ => super.applyResult(r)(k)
      
      // If current block contains direct effectful result the following call will early exit.
      nonTrivialBlockChecker.applyBlock(blk)

      blk match

      case Match(scrut, arms, dflt, rest) =>
        val restId = RestLazyId(rest)
        val newArms = arms.map((cse, blkk) => (cse, go(blkk)(using afterEnd = S(restId))))
        val newDflt = dflt.map(blkk => go(blkk)(using afterEnd = S(restId)))
        Match(scrut, newArms, newDflt, restId.transitionSoft)

      case Label(label, loop, body, rest) =>
        val restId = RestLazyId(rest)
        val startId = new LazyId:
          def compute = allocId()
        labelIds(label) = (startId, restId)
        val newBody = go(body)(using S(restId))
        // A nested loop can move a prefix containing a break or continue into
        // another state before that prefix encounters an effectful call. Once
        // any part of this body leaves the label's lexical scope, all exits (and
        // loop backedges) must use states, including those visited before the split.
        var bodyIsSplit = false
        new BlockTraverserShallow:
          override def applyBlock(b: Block): Unit = b match
            case StateTransition(_) => bodyIsSplit = true
            case _ => super.applyBlock(b)
          applyBlock(newBody)
        if bodyIsSplit then
          restId.force_!
          if loop then startId.force_!
        if startId.isUsed then
          // We break down the label, and force the usage of rest so that all Break will be rewritten later
          result(startId.force_!) = BlockPartition(Begin(newBody, StateTransition(restId.force_!)), false)
          StateTransition(startId.force_!)
        else
          Label(label, loop, newBody, restId.transitionSoft)

      case Break(label) =>
        val (start, end) = labelIds.get(label) match
          case N => raise(InternalError(
            msg"Could not find label '${label.nme}'" ->
            label.toLoc :: Nil,
            source = Diagnostic.Source.Compilation))
            return blk
          case S(value) => value
        if partitioned then
          StateTransition(end.force_!)
        else
          // We might still need to do a StateTransition if the label is broken down.
          // This is done afterwards in a replacement pass.
          Break(label)

      case Continue(label) =>
        val (start, end) = labelIds.get(label) match
          case N => raise(InternalError(
            msg"Could not find label '${label.nme}'" ->
            label.toLoc :: Nil,
            source = Diagnostic.Source.Compilation))
            return blk
          case S(value) => value
        if partitioned then
          StateTransition(start.force_!)
        else
          // Same as above.
          Continue(label)

      case Begin(sub, rest) =>
        val restId = RestLazyId(rest)
        val newSub = go(sub)(using afterEnd = S(restId))
        Begin(newSub, restId.transitionSoft)

      case u: Unreachable => u
      
      case End(_) =>
        if partitioned then
          afterEnd.fold(blk)(id => StateTransition(id.force_!))
        else
          blk

      // identity cases

      case Define(defn, rest) => Define(defn, go(rest))
      case Assign(lhs, rhs, rest) => Assign(lhs, rhs, go(rest))
      case blk @ AssignField(lhs, nme, rhs, rest) => AssignField(lhs, nme, rhs, go(rest))(blk.symbol)
      case AssignDynField(lhs, fld, kind, rhs, rest) => AssignDynField(lhs, fld, kind, rhs, go(rest))
      case _: Return => blk

      // ignored cases
      case TryBlock(sub, finallyDo, rest) =>
        containsError = true
        Lowering.fail(ErrorReport(
          msg"`try`-`finally` blocks are not currently supported with effect handlers enabled." ->
          N :: Nil,
          source = Diagnostic.Source.Compilation))
      case Throw(_, _) => blk
      case Scoped(_, body) => go(body) // PreHandlerLowering

    val initId = allocId()
    // Note: initial part will only be resumed if stack safety is on.
    val initPart = BlockPartition(go(blk)(using N, false), stackSafety.isDefined)
    result(initId) = initPart

    val replaceStaleLabels = new BlockTransformerShallow(SymbolSubst.Id):
      override def applyBlock(b: Block): Block = b match
        case Break(label) if labelIds(label)._2.isUsed => StateTransition(labelIds(label)._2.force_!)
        case Continue(label) if labelIds(label)._1.isUsed => StateTransition(labelIds(label)._1.force_!)
        case _ => super.applyBlock(b)
    val newMap = Map.from(result.map: (id, part) =>
      id -> BlockPartition(replaceStaleLabels.applyBlock(part.blk), part.resumable))
    PartitionedBlock(initId, newMap, allocId, needsStackSafety, containsError)

  private def computeRestoreList(parts: PartitionedBlock)(using ctx: FunctionCtx): List[LocalVarSymbol] =
    // We compute the restore list by taking the union of live variables at each resumption point
    // The live variable analysis uses a classic work list approach
    val locals = ctx.resumeInfo.currentLocals

    val localSetMap = locals.zipWithIndex.toMap
    val allocId = parts.allocId

    type PartitionVarInfo = (used: mutable.BitSet, assigned: mutable.BitSet, outgoing: List[StateId])
    val states = mutable.HashMap.from(parts.states)
    val labelMap = mutable.HashMap.empty[LabelSymbol, (StateId, StateId)]

    def createState(blk: Block): StateId =
      val newId = allocId()
      states(newId) = BlockPartition(blk, false)
      newId

    def computeVarInfo(blk: Block): PartitionVarInfo =
      // Variables that are assigned in the block
      val assigned = mutable.BitSet.empty
      // Variables that are used before any assignment in the block, which means they must be live
      val used = mutable.BitSet.empty
      val outgoing = mutable.HashSet.empty[StateId]

      def assignToSym(l: LocalVarSymbol) =
        localSetMap.get(l).foreach: idx =>
          assigned += idx

      new BlockTraverserShallow():
        applyBlock(blk)
        override def applyBlock(b: Block): Unit = b match
          case Unwind(uid, loc) => ()
          case StateTransition(uid) =>
            outgoing += uid
          case Match(scrut, arms, dflt, rest) =>
            applyPath(scrut)
            val restId = createState(rest)
            arms.foreach: arm =>
              val newId = createState(Begin(arm._2, StateTransition(restId)))
              outgoing += newId
            dflt match
              case N => outgoing += restId
              case S(blk) =>
                outgoing += createState(Begin(blk, StateTransition(restId)))
          case Label(label, loop, body, rest) =>
            val restId = createState(rest)
            val bodyId = createState(Begin(body, StateTransition(restId)))
            labelMap(label) = (bodyId, restId)
            outgoing += bodyId
          case Break(label) =>
            outgoing += labelMap(label)._2
          case Continue(label) =>
            outgoing += labelMap(label)._1
          case Assign(lhs, rhs, rest) =>
            applyResult(rhs)
            lhs match
            case lhs: LocalVarSymbol => assignToSym(lhs)
            case NoSymbol =>
            applyBlock(rest)
          case Define(defn: ValDefn, rest) =>
            applyPath(defn.rhs)
            applyBlock(rest)
          case Define(defn, rest) =>
            applyBlock(rest)
          case _ => super.applyBlock(b)
        override def applySymbol(sym: Symbol): Unit =
          sym match
          case sym: LocalVarSymbol =>
            localSetMap.get(sym).foreach: idx =>
              if !assigned.contains(idx) then
                used += idx
          case _ =>

      (used, assigned, outgoing.toList)

    val worklist = mutable.Queue.empty[StateId]
    val worklistSet = mutable.Set.empty[StateId]
    val stateInfo = mutable.HashMap.empty[StateId, (live: mutable.BitSet, varInfo: PartitionVarInfo, incoming: mutable.ArrayBuffer[StateId])]

    def traverse(id: StateId): Unit =
      if stateInfo.contains(id) then return ()
      val info = computeVarInfo(states(id).blk)
      stateInfo(id) = (mutable.BitSet.empty, info, mutable.ArrayBuffer.empty)
      info.outgoing.foreach: entry =>
        traverse(entry)
        stateInfo(entry).incoming += id
      worklist.enqueue(id)
      worklistSet += id

    traverse(parts.entry)

    while worklist.nonEmpty do
      val cur = worklist.dequeue()
      worklistSet -= cur
      val info = stateInfo(cur)
      val newLive = info.varInfo.outgoing
        .map: entry =>
          stateInfo(entry).live
        .fold(mutable.BitSet.empty)(_ | _).diff(info.varInfo.assigned) | info.varInfo.used
      if newLive != info.live then
        stateInfo(cur).live |= newLive
        stateInfo(cur).incoming.foreach: id =>
          if !worklistSet.contains(id) then
            worklist.enqueue(id)
            worklistSet += id

    parts.states
      .flatMap: (id, part) =>
        if !part.resumable then N
        else
          S(stateInfo.get(id).fold(mutable.BitSet.empty)(_.live))
      .fold(mutable.BitSet.empty)(_ | _)
      .toList
      .map(locals(_))

  private def computeEdges(parts: PartitionedBlock): Map[StateId, List[StateId]] =
    val edges = mutable.ListBuffer.empty[(StateId, StateId)]
    def findEdges(uid: StateId, b: Block) =
      new BlockTraverser:
        override def applyBlock(b: Block): Unit = b match
          case StateTransition(uid2) => edges.addOne((uid, uid2))
          case _ => super.applyBlock(b)
        applyBlock(b)
    for (uid, blk) <- parts.states do
      findEdges(uid, blk.blk)
    edges.groupBy(_._1).map:
      case uid -> ids => uid -> ids.map:
          case (a, b) => b
        .toList
        .distinct
  
  // Denotes whether a block transitions to another state only on the outer level,
  // i.e. should return false iff there is a state transition within an if, label, etc.
  // A precondition is that the state corresponding to the input block has an out-degree
  // of 1. This means if a state transition cannot be found on the outer level, there
  // must be a state transition within another construct and should return false.
  @tailrec
  private def isSimpleTransition(b: Block): Bool = b match
    case StateTransition(uid) => true
    case b: NonBlockTail => isSimpleTransition(b.rest)
    case _: BlockTail => false

  // Given a directed graph, computes the "straight line" segments of the graph, i.e. partitions it
  // into segments such that the out-degree of all elements in each segment is 1, except
  // for the last element. Note that the partitioning is not necessarily unique and this does
  // not necessarily produce a "maximal" partitioning. (I actually suspect that producing a
  // maximal partitioning is NP-hard...)
  //
  // I do have some ideas to improve this though, but those can be done later.
  private def computeStraightLines(entry: StateId, edges: Map[StateId, List[StateId]]): List[List[StateId]] =
    val visited = mutable.HashSet.empty[StateId]
    val ret = mutable.ListBuffer.empty[List[StateId]]
    // Algorithm: Perform a DFS and accumulate the current straight-line segment as we visit nodes.
    // Once we reach a node that has an out degree of != 1, we end the current straight line segment.
    def dfs(state: StateId, acc: List[StateId]): Unit =
      var curAcc = acc
      def concludeSegment =
        ret.addOne(curAcc)
        curAcc = List.empty
      if !visited.contains(state) then
        // Not yet visited: Add this node to the current segment.
        curAcc = state :: curAcc
        visited.add(state)
        edges.get(state) match
        case Some(nexts) =>
          // If this state has an out degree of != 1, then end the current segment.
          if nexts.size != 1 then
            concludeSegment
          for n <- nexts do dfs(n, curAcc)
        case None => concludeSegment
      // If this state was visited from a node u with an out-degree of 1, but this state
      // has already been previously visited, then we must conclude the current segment,
      // ending at the node u.
      else if !curAcc.isEmpty then
        concludeSegment
    dfs(entry, List.empty)
    ret.sortBy(x => x.headOption.getOrElse(BigInt(-1))).toList

  private def lifterReport(kind: Str, loc: Opt[Loc])(using Line, FileName, Name) =
    if config.liftDefns.isEmpty then
      ErrorReport(msg"Handler instrumentation of a nested $kind requires definition lifting" -> loc :: Nil,
        source = Diagnostic.Source.Compilation)
    else
      val msgs = msg"Unexpected nested $kind: lambdas may not function correctly." -> loc :: Nil
      if opt.exists(_.softLifterError) then WarningReport(msgs, source = Diagnostic.Source.Compilation)
      else InternalError(msgs, source = Diagnostic.Source.Compilation)

  /**
   * The actual translation:
   * 1. rewrite handler blocks in terms of classes and functions (directly during Lowering)
   * 2. class lifter
   * 3. state machine transformation of all functions (HandlerLowering, this class)
   *    a) translate nested definition (pre translate)
   *    b) partitioning
   *    c) translate code in current block (post translate)
   */

  private def translateBlock(blk: Block, h: HandlerCtx, scopedVars: collection.Set[ScopedSymbol]): Block =
    given HandlerCtx = h

    def translateFunLike(fun: FunDefn, funcPath: Path, thisPath: Option[Path], debugNme: Str) =
      val scopedVars = fun.body.scopedVars
      val varList = scopedVars.collect:
        case sym: LocalVarSymbol => sym
      val sortedVars = varList.toList.sortBy(_.uid)
      val debugInfo = Value.Lit(Tree.StrLit(debugNme))(N).asArg :: sortedVars.zipWithIndex.filter(_._1.isInstanceOf[VarSymbol])
        .flatMap: (sym, idx) =>
          List(intLit(idx), Value.Lit(Tree.StrLit(sym.nme))(N))
        .map(_.asArg)
      val debugInfoSym = freshTmp(erasedType = S(ErasedType.Array), s"$debugNme$$debugInfo")
      val rtArgLists = fun.params.map: pl =>
        val args = pl.params.map(_.sym.asSimpleRef.asArg)
        pl.restParam match
        case N => SavedArgList(intLit(pl.params.length), args, N)
        case S(rest) =>
          val length = freshTmp(erasedType = S(ErasedType.Int), "argCount")
          val restLength = rest.sym.asSimpleRef.selSN("length").coerceTo(ErasedType.Int, rest.toLoc)
          SavedArgList(length.asSimpleRef, args :+ Arg(S(syntax.SpreadKind.Eager), rest.sym.asSimpleRef),
            S(length -> Call(State.builtinOpsMap("+").asSimpleRef,
              (intLit(pl.params.length).asArg :: restLength.asArg :: Nil) ne_:: Nil)(CallMetadata.defaultFun, N)))
      val newCtx = HandlerCtx.FunctionLike(FunctionCtx(funcPath, thisPath, ResumeInfo(rtArgLists, sortedVars, L(fun.sym)),
        DebugInfo(debugNme, if debugEnabled then debugInfoSym.asSimpleRef else unit), thisPath.isDefined && fun.params.isEmpty,
        fun.async || (opt.isDefined && !fun.sync)))
      val translated = translateBlock(fun.body, newCtx, scopedVars)
      // The runtime's sync primitives implement the trampoline. In particular,
      // checkDepth must see the caller's handler and runStackSafe installs its own.
      val bod2 = if fun.sync && stackSafety.isDefined && (State.runtimeModuleSymbol.getState isnt State)
        then withoutStackSuspension(translated)
        else translated
      val fun2 = if fun.body is bod2 then fun else
        fun.withBody(bod2)
      (debugInfoSym, debugInfo, fun2)

    // transform inner function/class and effect handler intrinsics to the runtime functions.
    val preTransform = new BlockTransformer(SymbolSubst.Id):
      override def applyResult(r: Result)(k: Result => Block): Block = r match
        case Call(Value.MemberRef(sym, _), args) if sym is Elaborator.ctx.builtins.runtime.suspend =>
          k(Call(paths.mkEffectPath, args)(CallMetadata.mlsFunWithEffect, N))
        case Call(Value.MemberRef(sym, _), args) if sym is Elaborator.ctx.builtins.runtime.handle_suspension =>
          k(Call(paths.enterHandleBlockPath, args)(CallMetadata.mlsFunWithEffect, N))
        case _ => super.applyResult(r)(k)
      override def applyDefn(defn: Defn)(k: Defn => Block): Block = defn match
        case fun: FunDefn =>
          if h.currentBlockIsTrulyNested && opt.isDefined then
            raise(lifterReport("function", fun.sym.toLoc))
          val (debugInfoSym, debugInfo, fun2) = translateFunLike(fun, fun.sym.asMemberRef(fun.dSym), N, fun.sym.nme)
          if debugEnabled then Scoped(Set.single(debugInfoSym), Assign(debugInfoSym, Tuple(false, debugInfo)(N), k(fun2))) else k(fun2)
        case defn @ ClsLikeDefn(owner, isym, sym, ctorSym, kind, paramsOpt, auxParams, parentPath, methods, privateFields, publicFields, preCtor, ctor, companion, bufferable, termCompanion, _) =>
          if h.currentBlockIsTrulyNested && opt.isDefined then
            raise(lifterReport("class", isym.toLoc))
          val debugInfos = mutable.ArrayBuffer.empty[(TempSymbol, List[Arg])]
          val newMtds = methods.mapConserve: f =>
            val (debugInfoSym, debugInfo, fun2) = translateFunLike(f, isym.asThis.sel(f.dSym),
              S(isym.asThis), s"${sym.nme}#${f.sym.nme}")
            debugInfos += debugInfoSym -> debugInfo
            fun2
          val companion2 = companion.mapConserve: bod =>
            val newMtds = bod.methods.mapConserve: f =>
              val (debugInfoSym, debugInfo, fun2) = translateFunLike(f, bod.isym.asThis.sel(f.dSym),
                S(bod.isym.asThis), s"${sym.nme}.${f.sym.nme}")
              debugInfos += debugInfoSym -> debugInfo
              fun2
            // We cannot use this bc there is no subblock transform...
            // val newCtor = translateTrivialOrTopLevel(bod.ctor)
            // TODO: Companion's ctor is more well behaved so it is possible to handle it
            // However, JSBuilder inserts extra statements between preCtor and ctor and it's not possible to replicate the exact behavior
            // without many special handling.
            // Skipping instrumentation of module initialization must still visit
            // nested definitions: their async methods need await/resumption lowering.
            val newCtor = if opt.fold(true)(_.doNotInstrumentTopLevelModCtor) && !h.currentBlockIsTrulyNested then applyBlock(bod.ctor) else
              translateCtorLike(bod.ctor, bod.isym.asThis, true)
            tl.log(dbg"companion name: ${bod.isym.nme}")
            if (bod.methods is newMtds) && (bod.ctor is newCtor) then
              bod
            else
              ClsLikeBody(bod.isym, newMtds, bod.privateFields, bod.publicFields, newCtor, bod.annotations, bod.methodKeys)
          val newPreCtor = translateCtorLike(preCtor, isym.asThis, false)
          val newCtor = translateCtorLike(ctor, isym.asThis, false)
          val c2 =
            if (methods is newMtds) && (preCtor is newPreCtor) && (ctor is newCtor) && (companion is companion2) then
              defn
            else
              defn.copy(methods = newMtds, preCtor = newPreCtor, ctor = newCtor, companion = companion2)(defn.configOverride, defn.annotations)
          if debugEnabled then
            Scoped(debugInfos.map(_._1).toSet, debugInfos.foldRight(k(c2)): (elem, blk) =>
              Assign(elem._1, Tuple(false, elem._2)(N), blk))
          else k(c2)
        case _ => super.applyDefn(defn)(k)
    val b = preTransform.applyBlock(blk)
    // Visit nested definitions even when the enclosing frame opts out.
    if !h.instrument(opt.isDefined) then
      return b
    if !h.currentBlockIsTrulyNested then
      return postTranslateTopLevelCtx(b)
    if h.inCtor then
      return postTranslateIllegalEffectCtx(b, "in a constructor")
    val ctx = h.asInstanceOf[HandlerCtx.FunctionLike].ctx
    if ctx.inGetter then
      return postTranslateIllegalEffectCtx(b, "in a getter")
    given FunctionCtx = ctx
    val parts = partitionBlock(b)
    val needsStackSafety = parts.needsStackSafety && stackSafety.isDefined
    val oneState = parts.states.size <= 1
    if oneState && !parts.containsError && !needsStackSafety then
      return b
    val vars = if debugEnabled then ctx.resumeInfo.currentLocals else computeRestoreList(parts)

    val pcVar = freshTmp(erasedType = S(ErasedType.Int), "pc")
    val curDepth = freshTmp(erasedType = S(ErasedType.Int), "curDepth")
    val mainLoopLbl = freshLabel("main")

    val edges = computeEdges(parts)
    val straightLines = computeStraightLines(parts.entry, edges)

    def postTransform(transition: BigInt => Block) = new BlockTransformerShallow(SymbolSubst.Id):
      override def applyBlock(b: Block) = b match
        case StateTransition(uid) => transition(uid)
        case Unwind(uid, loc) =>
          ctx.doUnwind(loc, intLit(uid), vars)(using paths)
        case _ => super.applyBlock(b)
      override def applyResult(r: Result)(k: Result => Block): Block = r match
        case EffectfulResult() if needsStackSafety =>
          AssignField(paths.runtimePath, paths.stackDepthIdent, curDepth.asSimpleRef, super.applyResult(r)(k))(N)
        case _ => super.applyResult(r)(k)
    // The fallback form which always works
    val fallbackPostTransform = postTransform(id => Assign(pcVar, intLit(id), Continue(mainLoopLbl)))
    // Note: `line` has the last state as the head, and the first state at the end
    def straightLineToArms(line: List[StateId]): Block => Block =
      def transformState(state: StateId) =
        val blk = parts.states(state)
        // If the state transition does not appear in tail position on the outer level,
        // we must wrap the transformed state in a label, and jump to that label when
        // encountering a state transition
        val isSimple = isSimpleTransition(blk.blk)
        lazy val lblSym = LabelSymbol(N, "brk" + state.toString())
        val nextState = edges(state).head
        val transform = postTransform: uid =>
          assert(uid === nextState)
          if isSimple then
            Assign(pcVar, Value.Lit(Tree.IntLit(uid))(N), End())
          else
            Break(lblSym)
        val transformed = transform.applyBlock(blk.blk)
        if isSimple then transformed
        else Label(
          lblSym, false, transformed,
          Assign(pcVar, Value.Lit(Tree.IntLit(nextState))(N), End())
        )
      line match
        case head :: next =>
          val headTransformed = fallbackPostTransform.applyBlock(parts.states(head).blk)
          val initial: Block => Block = blk =>
            Match(
              pcVar.asSimpleRef,
              Case.Lit(Tree.IntLit(head)) -> headTransformed :: Nil,
              N,
              blk
            )
          next.foldLeft(initial):
            // Applying this function to a block b will result in b appearing in the tail
            // of the sequence of match blocks
            case (acc, uid) => 
              val transformed = transformState(uid)
              blk =>
              Match(
                pcVar.asSimpleRef,
                Case.Lit(Tree.IntLit(uid)) -> transformed :: Nil,
                N,
                acc(blk)
              )
        case Nil => id
      
      

    var mainBody =
      if oneState then
        fallbackPostTransform.applyBlock(parts.states.head._2.blk)
      else
        val matches = straightLines.map(straightLineToArms).foldLeft[Block](End()):
          case (acc, f) => f(acc)
        Label(mainLoopLbl, true, matches, End())
        
    val getSavedTmp = freshTmp(erasedType = S(ErasedType.Int), "saveOffset")
    // Runtime fields and the saved-local array carry unknown references. Restore
    // their representations before assigning the control state and each local.
    val resumeArrIndexed = DynSelect(paths.runtimePath.selSN("resumeArr"), getSavedTmp.asSimpleRef, DynSelectKind.ArrayIdx)(N)
    val plus = State.builtinOpsMap("+").asSimpleRef
    val preRestore = blockBuilder
        .assign(pcVar, paths.resumePc.coerceTo(ErasedType.Int, N))
        .scopedVars(Set(getSavedTmp))
    val restoreVars = vars.zipWithIndex.foldLeft(preRestore):
      case (builder, (local, idx)) => builder
        .assign(getSavedTmp, if idx == 0 then paths.resumeIdx.coerceTo(ErasedType.Int, N) else Call(plus, (getSavedTmp.asSimpleRef.asArg :: intLit(1).asArg :: Nil) ne_:: Nil)(CallMetadata.defaultFun, N))
        .assign(local, resumeArrIndexed.coerceTo(local.erasedType.getOrElse(ErasedType.Unknown), local.toLoc))
    
    if needsStackSafety then
      mainBody = blockBuilder
        .assign(NoSymbol, PureCall(paths.checkDepthPath, Nil))
        .ifthen(paths.curEffect, Case.Lit(Tree.UnitLit(true)), End(), S(
          ctx.doUnwind(ctx.resumeInfo.currentStackSafetySym.fold(_.toLoc, _.toLoc).fold(unit)(locToStr(_)), 
          if oneState then intLit(-1) else pcVar.asSimpleRef, vars)(using paths)))
        .assign(curDepth, Call(plus, (paths.stackDepthPath.coerceTo(ErasedType.Int, N).asArg :: intLit(1).asArg :: Nil) ne_:: Nil)(CallMetadata.defaultFun, N))
        .rest(mainBody)
    
    if !oneState then
      mainBody = Match(
        paths.resumePc,
        Case.Lit(Tree.IntLit(-1)) ->
          Assign(pcVar, intLit(parts.entry), End()) :: Nil,
        S(restoreVars.assignFieldN(paths.runtimePath, new Tree.Ident("resumePc"), intLit(-1)).end),
        mainBody
      )
    
    val argCountVars = ctx.resumeInfo.argLists.flatMap(_.lengthDefn.map(_._1))
    val extraVars = (if needsStackSafety then Set(pcVar, curDepth) else Set.single(pcVar)) ++ argCountVars

    Scoped(
      scopedVars ++ extraVars,
      mainBody)
  
  // Skipping a sync function's own depth check is insufficient. A checked callee
  // can suspend through it, abandoning the caller's pending work. Mask the active
  // stack handler for the dynamic extent of the body. Checked callees also write
  // stackDepth, so restore both slots on every exit, including throws.
  private def withoutStackSuspension(body: Block): Block =
    val handler = freshTmp(N, "savedStackHandler")
    val depth = freshTmp(S(ErasedType.Int), "savedStackDepth")
    val restore = blockBuilder
      .assignFieldN(paths.runtimePath, paths.stackDepthIdent, depth.asSimpleRef)
      .assignFieldN(paths.runtimePath, paths.stackHandlerIdent, handler.asSimpleRef)
      .end
    blockBuilder
      .scopedVars(Set(handler, depth))
      .assign(handler, paths.runtimePath.selN(paths.stackHandlerIdent))
      .assign(depth, paths.stackDepthPath.coerceTo(ErasedType.Int, N))
      .assignFieldN(paths.runtimePath, paths.stackHandlerIdent, unit)
      .rest(TryBlock(body, restore, End()))

  private def translateCtorLike(b: Block, thisPath: Path, isModCtor: Bool)(using h: HandlerCtx): Block =
    translateBlock(b, if isModCtor then HandlerCtx.ModCtor(h.currentBlockIsTrulyNested) else HandlerCtx.Ctor, Set.empty)
    
  /**
   * These functions does not recurse into nested definitions
   */

  private def postTranslateTopLevelCtx(b: Block)(using HandlerCtx): Block =
    postTranslateIllegalEffectCtx(b, Call.raw(paths.topLevelEffectPath, (Value.Lit(Tree.BoolLit(debugEnabled))(N).asArg :: Nil) ne_:: Nil)(CallMetadata.defaultMlsFun, N), stackSafety.map(_.stackLimit))

  private def postTranslateIllegalEffectCtx(b: Block, reason: Str)(using HandlerCtx): Block =
    postTranslateIllegalEffectCtx(b, Call.raw(paths.illegalEffectPath, (Value.Lit(Tree.StrLit(reason))(N).asArg :: Nil) ne_:: Nil)(CallMetadata.defaultMlsFun, N), N)

  /**
    * Translate the block and apply stack safety wrapper if needed. If needsStackSafety is true,
    * it is assumed that the current block is at top level and lambda definition will be created for each call
    */
  private def postTranslateIllegalEffectCtx(b: Block, onEffect: Call, needsStackSafety: Opt[Int])(using HandlerCtx): Block =
    def effectCheck(l: Assignable, r: Result, rst: Block): Block =
      // These runtime helpers return the resumed result through an untyped call.
      // Preserve the slot's representation on both normal and effectful completion.
      def restored(value: Result): Result = l match
        case sym: LocalVarSymbol => value.coerceTo(sym.erasedType.getOrElse(ErasedType.Unknown), sym.toLoc)
        case NoSymbol => value
      val withStackSafe = needsStackSafety match
        case S(stackLimit) =>
          val bodSym = BlockMemberSymbol("‹stack safe body›", Nil, false)
          val bodFun = FunDefn.withFreshSymbol(N, bodSym, LoweredParamList(ParamListFlags.empty, Nil, N)(N) :: Nil, N, Ret(r))(configOverride = N, annotations = Nil)
          blockBuilder
            .scopedVars(Set.single(bodSym))
            .define(bodFun)
            .assign(l, restored(Call(paths.runStackSafePath, (intLit(stackLimit).asArg :: Value.MemberRef(bodSym, bodFun.dSym)(N).asArg :: Nil) ne_:: Nil)(CallMetadata.defaultMlsFun, N)))
        case N =>
          blockBuilder.assign(l, r)
      withStackSafe
        .ifthen(
          paths.curEffect,
          Case.Lit(Tree.UnitLit(true)),
          End(),
          S(Assign(l, restored(onEffect), End())))
        .rest(rst)
    val topLevelPostTransform = new BlockTransformerShallow(SymbolSubst.Id):
      override def applyBlock(b: Block) = b match
        case Assign(lhs, r @ EffectfulResult(), rest) =>
          // Optimization to reuse lhs instead of fresh local
          effectCheck(lhs, r, applyBlock(rest))
        case _ => super.applyBlock(b)
      override def applyResult(r: Result)(k: Result => Block) = r match
        case r @ EffectfulResult() =>
          // Fallback case, this may lead to unnecessary assignments if it is assign-like
          val l = freshTmp(erasedType = r.erasedType)
          Scoped(Set(l), effectCheck(l, r, k(l.asSimpleRef)))
        case _ => super.applyResult(r)(k)
    topLevelPostTransform.applyBlock(b)


  def translateProgram(prog: Program): Program =
    val ctx = HandlerCtx.TopLevel
    val transformed = blockBuilder
        .staticif(
          // Only worksheet blocks can follow an aborted computation in the same
          // runtime. Static modules share the initialization in Runtime.mls.
          // Resetting here would access Runtime before a cyclic import initializes it.
          State.compilationUnitConfig.isEmpty && opt.exists(!_.doNotInstrumentTopLevelModCtor),
          _.assign(NoSymbol, Call(paths.resetEffects, Nil ne_:: Nil)(CallMetadata.defaultMlsFun, N))
        )
        .rest(translateBlock(prog.main, ctx, Set.empty))
    if transformed is prog.main then prog
    else
      Program(
        prog.imports,
        transformed
      )
