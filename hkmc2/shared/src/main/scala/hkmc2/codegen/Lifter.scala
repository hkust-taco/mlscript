package hkmc2

import hkmc2.utils.*, shorthands.*
import utils.*

import syntax.{Keyword, SpreadKind}
import hkmc2.codegen.*
import hkmc2.semantics.*
import hkmc2.Message.*
import hkmc2.ScopeData.*
import hkmc2.semantics.Elaborator.State
import hkmc2.syntax.Tree

import scala.collection.mutable.LinkedHashMap
import scala.collection.mutable.Map as MutMap
import scala.collection.mutable.Set as MutSet
import scala.collection.mutable.ListBuffer

  
/** Values whose lexical access can be lost by lifting. Neighbouring definitions are tracked separately
  * by their definition symbols; the synthetic top-level receiver is available in every scope. */
type LocalOrReceiverSymbol = LocalVarSymbol | ClassLikeDefSymbol


object Lifter:
  
  extension (l: List[Lazy[Defn] | Defn])
    def gatherUsed: List[Defn] = l.collect:
      case l: Lazy[?] if !l.isEmpty => l.force_!
      case d: Defn => d

  /**
    * Describes previously defined locals and definitions which could possibly be accessed or mutated by particular definition.
    * Here, a "previously defined" local or definition means it is accessible to the particular definition (which we call `d`), 
    * but is not defined *by* `d`.
    *
    * @param accessed Previously defined locals which could possibly be accessed or mutated.
    * @param mutated Such locals which could also be mutated by this definition.
    * @param refdDefns Previously defined definitions which could possibly be used by this definition.
    */
  case class AccessInfo(
      accessed: Set[LocalOrReceiverSymbol], 
      mutated: Set[LocalVarSymbol], 
      refdDefns: Set[ScopedInfo]
    ):
    def ++(that: AccessInfo) = AccessInfo(
        accessed ++ that.accessed,
        mutated ++ that.mutated,
        refdDefns ++ that.refdDefns
      )
    def withoutLocals(locals: Set[LocalOrReceiverSymbol]) = AccessInfo(
        accessed -- locals,
        mutated.filterNot(locals.contains),
        refdDefns
      )
    def intersectLocals(locals: Set[LocalOrReceiverSymbol]) = AccessInfo(
        accessed.intersect(locals),
        mutated.filter(locals.contains),
        refdDefns
      )
    def addAccess(l: LocalOrReceiverSymbol) = copy(accessed = accessed + l)
    def addMutated(l: LocalVarSymbol) = copy(accessed = accessed + l, mutated = mutated + l)
    def addRefdScopedObj(l: ScopedInfo) = copy(refdDefns = refdDefns + l)
    
  object AccessInfo:
    val empty = AccessInfo(Set.empty, Set.empty, Set.empty)

  object RefOfDefn:
    def unapply(p: Path): Opt[(Opt[LiftedSym], Bool)] = p match
      case Value.MemberRef(binding, cls: ClassLikeDefSymbol) if cls.irClsLikeDefn.exists(_.sym isnt binding) => N
      case Value.MemberRef(_, disamb: LiftedSym) => S(S(disamb), false)
      case s @ Select(_, _) => s.symbol match
        case Some(value: ClassLikeDefSymbol) if value.asObj.isDefined => N
        case Some(value: LiftedSym) => S(S(value), true)
        case _ => N
      case _ => N
  
  /** The definition that the parent path of a class names: a class, or an object that the path
    * references directly, whose class is then the parent (see `ClassOf`). Other parent paths are
    * expressions, whose value the lifter does not know. Among them is the class of an object selected from
    * a receiver, as in `this.Obj.class`: the receiver is not in scope where a lifted class is defined. */
  object ParentDefn:
    def unapply(p: Path): Opt[ClassSymbol | ModuleOrObjectSymbol] = p match
      case ClassOf(Value.MemberRef(_, obj: ModuleOrObjectSymbol)) => S(obj)
      case RefOfDefn(S(parent: (ClassSymbol | ModuleOrObjectSymbol)), _) => S(parent)
      case _ => N
  
  def modOrObj(d: Defn) = d match
    case c: ClsLikeDefn => c.companion.isDefined || c.isSingleton
    case _ => false

/**
  * Lifts classes and functions to the top-level. Also automatically rewrites lambdas.
  * Assumes the input block does not have any `HandleBlock`s.
  */
class Lifter(input: Block)(using State, Raise, Config, Elaborator.Ctx):
  // TODO: implement tracing debug system

  import Lifter.*
  
  /** Symbols that can appear as a direct local-like `LocalPath.Sym` in the lifter.
    *
    * More structured references, such as block members, `this`, and fields, have
    * their own `LocalPath` cases so lifting cannot accidentally treat them as
    * assignable block-local variables.
    */
  type LocalPathSymbol = LocalVarSymbol | BuiltinSymbol
  
  extension (l: LocalPathSymbol)
    def asLocalPath: LocalPath = LocalPath.Sym(l)
  extension (l: LocalVarSymbol)
    def asDefnRef: DefnRef = DefnRef.Sym(l)
  
  enum LocalPath:
    case Sym(l: LocalPathSymbol)
    case ThisPath(sym: InnerSymbol)
    case BmsRef(l: BlockMemberSymbol, d: DefinitionSymbol[?])
    /** A source local whose storage has been moved to a field while lifting.
      *
      * This is not used for arbitrary source field selections: those should
      * already have been lowered to `Select`/`AssignField`. It is specifically
      * for locals that the lifter itself makes field-backed, such as captured
      * locals inside capture classes, values passed into lifted classes, and
      * neighboring lifted object references stored as private fields.
      */
    case Field(lhs: Path, field: TermSymbol)
    
    def read(using ctx: LifterCtxNew): Path = this match
      case Sym(l) => l.asSimpleRef
      case ThisPath(sym) => sym.asThis
      case BmsRef(l, d) => l.asMemberRef(d)
      case Field(path, field) => Select(path, field.id)(S(field), N)(false)
      
    def asArg(using ctx: LifterCtxNew) = read.asArg
    
    def assign(value: Result, rest: Block)(using ctx: LifterCtxNew): Block = this match
      case Sym(l: Assignable) => Assign(l, value, rest)
      case Sym(l) => lastWords(s"Tried to assign to non-variable local ${l.nme}")
      case ThisPath(sym) => lastWords(s"Tried to assign to this-path ${sym.nme}")
      case BmsRef(l, d) => lastWords("Tried to assign to a BlockMemberSymbol")
      case Field(path, field) => AssignField(path, field.id, value, rest)(S(field))
      
  end LocalPath
  object LocalPath:
    /** Use when the lifter deliberately stores a captured value, passed local,
      * or neighboring lifted object in a private field of the class it is
      * currently rewriting. The map still has to be keyed by the original
      * local symbol because the lifted body mentions that original symbol;
      * the value says that reads and writes are now field selections on self.
      * Source private members should already have been lowered to selections,
      * so this is not a recovery path for arbitrary private `Value.Ref`s.
      */
    def privateSelfField(field: TermSymbol): LocalPath =
      field.owner match
      case S(owner) => Field(owner.asThis, field)
      case N => lastWords(s"tried to build a private field path for ownerless symbol ${field.nme}")
  end LocalPath
  
  enum DefnRef:
    case Sym(l: LocalVarSymbol)
    case PathRef(path: Path)
    case InScope(l: BlockMemberSymbol, d: DefinitionSymbol[?])
    case Field(isym: InnerSymbol, l: BlockMemberSymbol, d: DefinitionSymbol[?])
  
    def read(using ctx: LifterCtxNew): Path = this match
      case Sym(l) => l.asSimpleRef
      case PathRef(path) => path
      case InScope(l, d) => l.asMemberRef(d)
      case Field(isym, l, d) => Select(ctx.symbolsMap(isym).read, Tree.Ident(l.nme))(S(d), N)(false)
    
    def asArg(using ctx: LifterCtxNew) = read.asArg
  
  type ClsLikeSym = DefinitionSymbol[? <: ClassDef | ModuleOrObjectDef]
  type ClsSym = DefinitionSymbol[? <: ClassLikeDef]
  type ModuleOrObjSym = DefinitionSymbol[? <: ModuleOrObjectDef]
  
  /** A constructor can escape through a selection in a different top-level
    * definition. Inspect the entire unit before propagating through subclasses. */
  private def unliftable(data: ScopeData): Set[ScopedInfo] =
    var ignored: Set[ClsSym | ModuleOrObjSym] = Set.empty
    val nestedScopes = data.scopeTree.nodesMap.keySet.filterNot(id => data.getNode(id).inModOrTopLevel)
    
    val moduleObjs: List[ScopedObject.Companion | ScopedObject.Class] = data.root.allChildNodes.collect:
      case s @ ScopeNode(obj = o: ScopedObject.Companion) if !s.inModOrTopLevel => o
      case s @ ScopeNode(obj = o: ScopedObject.Class) if !s.inModOrTopLevel && o.isObj => o
    
    for m <- moduleObjs do
      m match
        case c: ScopedObject.Class =>
          ignored += c.cls.isym
          assert(c.cls.k is syntax.Pat)
          raise(ErrorReport(
            msg"Cannot yet lift pattern `${c.cls.isym.nme}`." -> c.cls.isym.toLoc ::
              msg"Definition lifting only supports the patterns defined at the top level or in a module." -> N :: Nil,
            N, Diagnostic.Source.Compilation
          ))
        case m: ScopedObject.Companion =>
          ignored += m.compDefn.isym
          ignored += m.clsBody.isym
          raise(WarningReport(
            msg"Modules are not yet lifted." -> m.clsBody.isym.toLoc :: Nil,
            N, Diagnostic.Source.Compilation
          ))
    
    var inheritanceTree: Set[(ClsSym, ClsSym)] = Set.empty
    
    // search for unliftable classes and build the extends graph
    new BlockTraverser:
      this.applyScopedObject(data.root.obj)
      override def applyPath(p: Path): Unit = p match
        // A direct superclass reference, like an extends or Instantiate operand, does not
        // let the class escape as a value. Its receiver still needs ordinary capture analysis.
        case sel @ SuperSelect(qual, RefOfDefn(S(cls: BaseTypeSymbol), _), key) =>
          applyPath(key)
          applyPath(qual)
          cls.traverse
          sel.symbol.traverse
        case sel @ SuperSelect(qual, ClassOf(value), key) =>
          applyPath(key)
          applyPath(qual)
          applyPath(value)
          sel.symbol.traverse
        case projection @ ClassOf(value) =>
          projection.classSymbol.foreach(firstClass(_, projection.toLoc))
          applyPath(value)
        case sel: Select =>
          sel.symbol.flatMap(_.asCls).foreach(firstClass(_, sel.toLoc))
          super.applyPath(sel)
        case _ => super.applyPath(p)
      // Constructor tests retain the nominal class and test its scope separately.
      override def applyCase(cse: Case): Unit = ()
      
      override def applyResult(r: Result): Unit = r match
        // do not search the ref to the class
        case Instantiate(_, projection @ ClassOf(value), argss) =>
          projection.classSymbol.filter(nestedScopes).foreach(ignored += _)
          applyPath(value)
          argss.flatten.foreach(applyArg)
        case Instantiate(mut, RefOfDefn(S(d), _), argss) =>
          argss.flatten.foreach(applyArg)
        // for class constructors
        case Call(RefOfDefn(S(d), _), argss) =>
          argss.flatten.foreach(applyArg)
        case _ => super.applyResult(r)
      
      override def applyDefn(defn: Defn): Unit = defn match
        case defn: FunDefn => applyFunDefn(defn)
        case ValDefn(tsym, sym, rhs) =>
          tsym.owner.foreach(_.traverse)
          sym.traverse
          applyPath(rhs)
        case cls @ ClsLikeDefn(own, isym, sym, ctorSym, k, paramsOpt, auxParams, parentPath, methods,
            privateFields, publicFields, preCtor, ctor, mod, bufferable, termCompanion, _)
        =>
          assert(k isnt syntax.Obj, "Unlowered object in lifter")
          // An exported member constructor can be called from another unit, where
          // the caller cannot supply extra arguments for this scope's captures.
          if isym.asObj.exists(_.defn.exists(d => d.owner.isDefined && Inheritance.isExtensible(d))) then
            ignored += isym
          own.foreach(_.traverse)
          isym.traverse
          sym.traverse
          termCompanion.foreach(_.traverse)
          // Computed names are evaluated when this class is defined. Moving the
          // class out of its enclosing invocation could read a key before its
          // initialization or share the first invocation's key with later calls.
          if cls.methodKeys.nonEmpty || mod.exists(_.methodKeys.nonEmpty) then ignored += isym
          cls.methodKeys.valuesIterator.foreach(applyPath)
          // Check if `extends` is a complex expression, i.e. not just extending a class.
          // If it's just a class, add it to an graph where edges are class extensions.
          // If B extends A, then A -> B is an edge
          parentPath match
            case None => ()
            case Some(ParentDefn(s)) =>
              if nestedScopes.contains(s) then inheritanceTree += (s -> isym)
            case Some(path) if nestedScopes(isym) && !ignored.contains(isym) =>
              path.classSymbol.filter(nestedScopes).foreach(ignored += _)
              raise(WarningReport(
                msg"Cannot yet lift definition `${sym.nme}` as it extends an expression." -> N :: Nil,
                N, Diagnostic.Source.Compilation
              ))
              ignored += isym
            case _ => ()
          paramsOpt.foreach(applyParamList)
          auxParams.foreach(applyParamList)
          methods.foreach(applyFunDefn)
          privateFields.foreach(_.traverse)
          publicFields.foreach: f =>
            f._1.traverse; f._2.traverse
          applyBlock(preCtor)
          applyBlock(ctor)
          mod.foreach(applyCompanionModule)
      
      private def firstClass(cls: BaseTypeSymbol, loc: Opt[Loc]): Unit =
        if nestedScopes(cls) && cls.asMod.isEmpty && !ignored.contains(cls) then
          raise(WarningReport(
            msg"Cannot yet lift class `${cls.nme}` as it is used as a first-class class." -> loc :: Nil,
            N, Diagnostic.Source.Compilation
          ))
          ignored += cls

      override def applyValue(v: Value): Unit = v match
        // A parameterized constructor used as a function has a curried wrapper.
        case RefOfDefn(S(cls: BaseTypeSymbol), _) => firstClass(cls, v.toLoc)
        case _ => super.applyValue(v)
    
    // analyze the extends graph
    val extendsEdges = inheritanceTree.groupBy(_._1).map:
        case (a, bs) => a -> bs.map(_._2)
      .toMap
    var newUnliftable: Set[ClsSym] = Set.empty
    // dfs starting from unliftable classes
    def dfs(s: ClsSym): Unit =
      for 
        edges <- extendsEdges.get(s)
        b <- edges if !newUnliftable.contains(b) && !ignored.contains(b) 
      do 
        raise(WarningReport(
          msg"Cannot yet lift definition `${b.nme}` as it extends an unliftable class." -> N :: Nil,
          N, Diagnostic.Source.Compilation
        ))
        newUnliftable += b
        dfs(b)
    for case s: ClsLikeSym <- ignored do
      dfs(s)
    
    (ignored ++ newUnliftable).iterator.map[ScopedInfo](sym => sym).toSet
  
  private def liftedParent(path: Path)(using ctx: LifterCtxNew): Opt[LiftedClass] =
    path.classSymbol.flatMap(ctx.liftedScopes.get).collect { case cls: LiftedClass => cls }

  // The class binding is global after lifting. Only the call to super
  // needs the original selection to supply the parent's enclosing instance.
  private def parentReference(path: Path)(using LifterCtxNew): Path =
    liftedParent(path).fold(path)(parent => parent.cls.sym.asMemberRef(parent.cls.isym))

  class BlockRewriter(superClass: Opt[(LiftedClass, Path)])(using ctx: LifterCtxNew) extends ScopeRewriter:
    // Closure symbols that point to an initialized closure in this scope
    var activeClosures: Set[TempSymbol] = Set.empty
    // Map from block member symbols to initialized closures
    val closureMap: MutMap[DefinitionSymbol[?], TempSymbol] = MutMap.empty
    val extraLocals: MutSet[ScopedSymbol] = MutSet.empty
    
    def rewrite(b: Block) =
      val ret = applyBlock(b)
      Scoped(extraLocals, ret)
    
    // Replaces references to definitions as needed with fresh variables, and
    // returns the mapping from the symbol to the required variable. When possible,
    // it also directly rewrites Results (Calls and Instantiates).
    // Since first-class classes can't be lifted, this is where class
    // instantiations are rewritten.
    //
    // Does *not* rewrite references to non-lifted definition symbols.
    //
    // References to methods and unlifted classes nested inside classes/modules are
    // always rewritten using `this.defnName` (when accessed internally) or `object.defnName`.
    def rewriteDefnRefs(b: Block) =
      // Defn refs that need to be rewritten, and variables that need to be created
      val syms: LinkedHashMap[LiftedSym, LocalVarSymbol] = LinkedHashMap.empty
      val extraLocals: MutSet[ScopedSymbol] = MutSet.empty

      val walker = new BlockDataTransformer(SymbolSubst.Id):
        // only scan within the block. don't traverse
        
        // Resolve references to unlifted objects
        def resolveDefnRef(d: DefinitionSymbol[?], r: RewrittenScope[?]) =
          ctx.defnsMap.get(d) match
          case Some(defnRef) => S(defnRef.read) // Found reference to unlifted definition
          case None => r.obj match
            case c: ScopedObject.Class if c.isObj =>
              ctx.symbolsMap.get(c.cls.isym).map(_.read) // Reference to an unlifted object
            case c: ScopedObject.Companion =>
              ctx.symbolsMap.get(c.clsBody.isym).map(_.read) // Reference to an unlifted module
            case _ => N

        override def applyResult(r: Result)(k: Result => Block): Block =
          r match
          case c @ Call(Value.RefLike(State.superSymbol), argss) => superClass match
            case S((sc, path)) => applyArgss(argss): newArgs =>
              sc.rewriteSuperCall(c, path, newArgs)(k)
            case N => super.applyResult(c)(k)
          
          case c @ Call(RefOfDefn(S(d), _), argss) =>
            ctx.rewrittenScopes.get(d) match
              case N => super.applyResult(r)(k) // External call, or have not yet traversed that function
              case S(r) =>
                applyArgss(argss): newArgss =>
                  def join2: Block =
                    // Resolve reference to unlifted object
                    resolveDefnRef(d, r) match
                      case Some(value) => k(c.copy(fun = value, argss = newArgss.ne_!)(c.metadata, c.toLoc))
                      case None => super.applyPath(c.fun): fun2 =>
                        // Nothing to rewrite
                        if (fun2 is c.fun) && (argss is newArgss) then k(c)
                        else k(c.copy(fun = fun2, argss = newArgss.ne_!)(c.metadata, c.toLoc))
                  r match
                    // Call to lifted function: Rewrite using the efficient version
                    case f: LiftedFunc => k(f.rewriteCall(c, newArgss))
                    // Call to lifted class (without using `new`)
                    case ctor: RewrittenClassCtor => ctor.getRewrittenCls match
                      case cls: LiftedClass =>
                        cls.rewriteCall(c, newArgss)(k)
                      case _ => join2
                    case _ => join2
          case inst @ Instantiate(mut, RefOfDefn(S(d), _), argss) =>
            applyArgss(argss): newArgss =>
              def join =
                if argss is newArgss then inst
                else inst.copy(argss = newArgss)(inst.metadata, inst.toLoc)
              ctx.rewrittenScopes.get(d) match
                case N => k(join)
                case S(c: LiftedClass) => c.rewriteInstantiate(inst, newArgss)(k)
                case S(r) => resolveDefnRef(d, r) match
                  case Some(value) => k(Instantiate(inst.mut, value, newArgss)(inst.metadata, inst.toLoc))
                  case None => k(join)
          case _ => super.applyResult(r)(k)
        
        // extract the call
        override def applyPath(p: Path)(k: Path => Block): Block = p match
          case r @ RefOfDefn(S(d), isSel) => ctx.rewrittenScopes.get(d) match
            case S(f: LiftedFunc) =>
              if f.isTrivial then k(r)
              else
                val newSym = closureMap.get(d) match
                  case None =>
                    // The closure replaces the reference, so it keeps the reference's representation.
                    val newSym = TempSymbol(N, initErasedType = r.erasedType, d.nme + "$here")
                    extraLocals.add(newSym)
                    syms.addOne(d -> newSym) // add to `syms`: this closure will be initialized in `applyBlock`
                    closureMap.addOne(d -> newSym) // add to `closureMap`: `newSym` refers to the closure and can be used later
                    newSym

                  // symbol exists, and is initialized
                  case Some(value) if activeClosures.contains(value) => value
                  // symbol exists, needs initialization
                  case Some(value) =>
                    syms.addOne(d -> value)
                    value
                k(newSym.asSimpleRef)
            
            // Naked reference to a parameterized class constructor (used as a first-class function).
            // Replace with a partially applied curried C$ wrapper.
            case S(ctor: RewrittenClassCtor) if !isSel => ctor.getRewrittenCls match
              case cls: LiftedClass if !cls.isTrivial =>
                val newSym = closureMap.get(d) match
                  case None =>
                    val newSym = TempSymbol(N, initErasedType = r.erasedType, d.nme + "$here")
                    extraLocals.add(newSym)
                    syms.addOne(d -> newSym)
                    closureMap.addOne(d -> newSym)
                    newSym
                  case Some(value) if activeClosures.contains(value) => value
                  case Some(value) =>
                    syms.addOne(d -> value)
                    value
                k(newSym.asSimpleRef)
              case _ =>
                resolveDefnRef(d, ctor) match
                case Some(value) => k(value)
                case None => super.applyPath(p)(k)
            
            // Other naked references to definitions.
            // 
            // For now, do not immediately rewrite selections if they are not referencing
            // a lifted function, and instead rewrite `qual`. This is so that, when we reference
            // a nested object or class using a selection `A.B`, we just rewrite the reference to `A`
            // instead of trying to rewrite the whole reference to `B`. The variable analyzer is
            // written so that a reference to `A` is available (in the case that `A` is a module or object),
            // as a passed parameter if needed.
            //
            // Once we properly support lifting objects, which involves putting the object instance in
            // a new public field belonging to its owner, we will need to replace the selection's 
            // disambiguation with that public field's symbol.
            case S(r) if !isSel =>
              resolveDefnRef(d, r) match
              case Some(value) => k(value)
              case None => super.applyPath(p)(k)
            case _ => super.applyPath(p)(k)
          
          case _ => super.applyPath(p)(k)
      (walker.applyBlock(b), syms.toList, extraLocals)
    end rewriteDefnRefs
    
    def applySubBlockAndReset(b: Block): Block =
      val curActive = activeClosures
      val ret = applySubBlock(b)
      activeClosures = curActive
      ret
    
    override def applyBlock(b: Block): Block =
      // extract references to definitions in the block which now may
      // need to be enriched with aux parameters
      val (rewritten, syms, extras) = rewriteDefnRefs(b)
      extraLocals.addAll(extras)
      val pre = syms.foldLeft(blockBuilder):
        case (blk, (funSym, local)) =>
          ctx.liftedScopes.get(funSym) match
            case Some(l: LiftedFunc) => blk.assign(local, l.rewriteRef)
            case _ =>
              // ClassCtor reference: look up the rewritten class ctor to get the LiftedClass
              ctx.rewrittenScopes(funSym) match
                case ctor: RewrittenClassCtor => ctor.getRewrittenCls match
                  case cls: LiftedClass => blk.assign(local, cls.rewriteCtorRef)
                  case _ => die
                case _ => die
      
      // Rewrite the rest
      val remaining = rewritten match
        
        // We create closures once the first time we see them, then re-use them later.
        // We store already-created closures in a set in the BlockRewriter class.
        // This set needs to be reset after processing an if-else branch or while loop,
        // since closures nested inside each branch may not be re-used elsewhere.
        case Match(scrut, arms, dflt, rst) =>
          applyPath(scrut): scrut2 =>
            applyListOf(
              arms,
              (tup, k) =>
                val (cse, blk) = tup
                val blk2 = applySubBlockAndReset(blk)
                applyCase(cse): cse2 =>
                  if (cse2 is cse) && (blk is blk2) then k(tup) else k(cse2 -> blk2)
            ): arms2 =>
                val dflt2 = dflt.mapConserve(applySubBlockAndReset)
                val rst2 = applySubBlock(rst)
                if (scrut2 is scrut) &&
                    (arms2 is arms) &&
                    (dflt2 is dflt) && (rst2 is rst)
                  then rewritten else Match(scrut2, arms2, dflt2, rst2)
            
        case Label(lbl, false, bod, rst) =>
          val lbl2 = lbl.subst
          val bod2 = applySubBlockAndReset(bod)
          val rst2 = applySubBlock(rst)
          if (lbl2 is lbl) && (bod2 is bod) && (rst2 is rst) then rewritten else Label(lbl2, false, bod2, rst2)
        case TryBlock(sub, fin, rst) =>
          val sub2 = applySubBlockAndReset(sub)
          val fin2 = applySubBlockAndReset(fin)
          val rst2 = applySubBlock(rst)
          if (sub2 is sub) && (fin2 is fin) && (rst2 is rst) then rewritten else TryBlock(sub2, fin2, rst2)
        
        // Assignment to variables
        case Assign(NoSymbol, _, _) => super.applyBlock(rewritten)
        case Assign(lhs: LocalVarSymbol, rhs, rest) => ctx.symbolsMap.get(lhs) match
          case Some(path) => applyResult(rhs): rhs2 =>
            path.assign(rhs2, applySubBlock(rest))
          case _ => super.applyBlock(rewritten)
        // rewrite object definitions, assigning to the saved symbol
        case Define(d: ClsLikeDefn, rest: Block) if d.isSingleton => ctx.liftedScopes.get(d.isym) match
          case Some(l: LiftedClass) if l.obj.isObj =>
            ctx.symbolsMap(l.cls.isym).assign(l.instObject, applySubBlock(rest))
          case _ => super.applyBlock(rewritten)
        case _ => super.applyBlock(rewritten)
      
      pre.rest(remaining)
    
    override def applyPath(p: Path)(k: Path => Block): Block = p match
      case sel @ SuperSelect(qual, base, key) =>
        super.applyPath(SuperSelect(qual, parentReference(base), key)(sel.symbol, sel.toLoc))(k)
      // This rewrites naked references to locals,
      case r: Value.RefLike => ctx.symbolsMap.get(r.symbol) match
        case Some(value) => k(value.read)
        case _ => super.applyPath(p)(k)
      
      case _ => super.applyPath(p)(k)
  
  case class LifterResult[+T](liftedDefn: T, extraDefns: List[Lazy[Defn] | Defn])
  case class LifterCtxNew(
    liftedScopes: MutMap[LiftedSym, LiftedScope[?]] = MutMap.empty,
    rewrittenScopes: MutMap[ScopedInfo, RewrittenScope[?]] = MutMap.empty,
    var symbolsMap: Map[ValueSymbol, LocalPath] = Map.empty,
    var defnsMap: Map[DefinitionSymbol[?], DefnRef] = Map.empty,
    var capturesMap: Map[ScopedInfo, Path] = Map.empty
  )
  
  /**
    * Creates a capture class for a function consisting of its mutable (and possibly immutable) local variables.
    * @param f The function to create the capture class for.
    * @param ctx The lifter context. Determines which variables will be captured.
    * @return The tuple (defn, varsMap), where `defn` is the capture class's definition, and
    * `varsMap` maps the function's locals to the corresponding `VarSymbol` (for the class parameters) in the correct order. 
    */
  def createCaptureCls(s: ScopedObject)
      : (ClsLikeDefn, List[(LocalVarSymbol, TermSymbol)]) =
    val nme = "Capture$" + s.nme

    val clsSym = ClassSymbol(
      Tree.DummyTypeDef(syntax.Cls),
      Tree.Ident(nme)
    )

    val cap = usedVars.reqdCaptures(s.toInfo)

    val fresh = new Uid.Symbol.State
    
    val sortedVars: Array[(ctorSyms: (local: LocalVarSymbol, vs: VarSymbol), param: Param, valDefn: ValDefn)] =
      cap.toArray.sortBy(_.uid).map: sym =>
        val id = fresh.nextUid.asInt
        val nme = sym.nme + "$" + id
        
        val ident = new Tree.Ident(nme)
        // * The capture field stands for the same slot as the captured local, so it takes the local's type.
        val capturedType = sym.erasedType
        val varSym = VarSymbol(ident, erasedType = capturedType, mut = false)
        val fldSym = BlockMemberSymbol(nme, Nil)
        val tSym = TermSymbol(syntax.MutVal, S(clsSym), ident, erasure = capturedType)
        
        val p = Param(FldFlags.empty.copy(isVal = true), varSym, N, Modulefulness.none, Nil)(varSym.toLoc)
        varSym.decl = S(p) // * Currently this is only accessed to create the class' toString method
        
        // Capture slots are ordinary mutable fields. The plain-field annotation
        // avoids allocating JavaScript accessors for these internal writes.
        val vd = ValDefn(
          tSym,
          fldSym,
          varSym.asSimpleRef
        )(N, Annot.PlainField()(N) :: Nil)
        
        (sym -> varSym, p, vd)
    
    val ctorSym = ClassCtorSymbol(syntax.Fun, N, clsSym)
    ctorSym.initializeErasure(N)
    val defn = ClsLikeDefn(
      None, clsSym, BlockMemberSymbol(nme, Nil),
      S(ctorSym),
      syntax.Cls,
      N,
      LoweredParamList.plain(sortedVars.iterator.map(_.param).toList)(N) :: Nil, None, Nil, Nil,
      sortedVars.iterator.map(v => v.valDefn.sym -> v.valDefn.tsym).toList,
      End(),
      sortedVars.iterator.foldLeft[Block](End()):
        case (acc, (_, _, vd)) => Define(vd, acc),
      N,
      N,
      N,
      Map.empty,
    )(N, Nil)
    
    (defn, sortedVars.iterator.map(x => (x.ctorSyms.local, x.valDefn.tsym)).toList)
  
  class ScopeRewriter(using ctx: LifterCtxNew) extends BlockTransformerShallow(SymbolSubst.Id):
    
    val extraDefns: ListBuffer[Defn] = ListBuffer.empty
    
    def applyRewrittenScope[T](r: RewrittenScope[T]): T =
      val LifterResult(rewritten, defns) = liftNestedScopes(r)
      extraDefns ++= defns.gatherUsed
      rewritten
    
    override def applyBlock(b: Block): Block = b match
      case s: Scoped =>
        val uid = data.getUID(s)
        applyRewrittenScope(ctx.rewrittenScopes(uid)) match
          case b: Block => b
          case _ => die
      case l: Label if l.loop =>
        val blk = applyRewrittenScope(ctx.rewrittenScopes(l.label)) match
          case b: Block => b
          case _ => die
        val rst2 = applySubBlock(l.rest)
        if (blk is l.body) && (rst2 is l.rest) then l else l.copy(body = blk, rest = rst2)
      case Define(defn, rest) =>
        val dsym: LiftedSym = defn match
          case f: FunDefn => f.dSym
          case v: ValDefn => v.tsym
          case c: ClsLikeDefn => c.isym
        ctx.liftedScopes.get(dsym) match
          case Some(_) => applySubBlock(rest)
          case None => super.applyBlock(b)
      case _ => super.applyBlock(b)
    override def applyFunDefn(fun: FunDefn) =
      applyRewrittenScope(ctx.rewrittenScopes(fun.dSym)) match
        case f: FunDefn => f
        case _ => die
    override def applyDefn(defn: Defn)(k: Defn => Block) = defn match
      case f: FunDefn => k(applyFunDefn(f))
      case c: ClsLikeDefn =>
        val newCls = applyRewrittenScope(ctx.rewrittenScopes(c.isym)) match
          case c: ClsLikeDefn => c
          case _ => die
        val newComp = c.companion.map(comp => applyRewrittenScope(ctx.rewrittenScopes(comp.isym))) match
          case Some(c: ClsLikeBody) => S(c)
          case Some(_) => die 
          case None => N
        
        k(newCls.copy(companion = newComp)(newCls.configOverride, newCls.annotations))
      case _ => super.applyDefn(defn)(k)

  /**
    * Represents a scoped object that will be rewritten to reference the lifted version of objects and variables.
    */
  sealed abstract class RewrittenScope[T](val obj: TScopedObject[T]):
    val node = obj.node.get
    
    protected final val thisCapturedLocals = usedVars.reqdCaptures(obj.toInfo)
    val hasCapture = !thisCapturedLocals.isEmpty
    
    // These are lazy, because we don't necessarily need a captrue 
    private final lazy val captureInfo: (ClsLikeDefn, List[(ValueSymbol, TermSymbol)]) = createCaptureCls(obj)
    
    lazy val captureClass = captureInfo._1
    
    /** The type of the capture instance. Kept lazy so scopes without captures never create a capture class. */
    private[Lifter] final lazy val captureType: Opt[ErasedValueType] = instantiateCapture.erasedType
    
    lazy val captureMap = captureInfo._2.toMap
    lazy val liftedObjsMap: Map[InnerSymbol, LocalPath]
    
    lazy val capturePath: Path
    
    protected def rewriteImpl: LifterResult[T]
    
    protected final def instantiateCapture: Instantiate =
      if hasCapture then
        Instantiate(
          true,
          captureClass.sym.asMemberRef(captureClass.isym),
          captureInfo._2.map(
            (sym, _) => sym.asPath.asArg) :: Nil
        )(InstantiateMetadata.empty, N)
      else lastWords("tried to instantiate an empty capture")
    
    protected final def addExtraSyms(b: Block, captureSym: => LocalVarSymbol, objSyms: Iterable[ScopedSymbol]): Block =
      if hasCapture then
        val inst = instantiateCapture
        Scoped(
          objSyms.toSet + captureSym,
          Assign(captureSym, inst, b)
        )
      else
        Scoped(objSyms.toSet, b)
    
    /**
      * Rewrites the contents of this scoped object to reference the lifted versions of variables.
      *
      * @return The rewritten scoped object, plus any extra scoped definitions arising from lifting the nested scoped objects.
      */
    final def rewrite =
      if hasCapture then
        val LifterResult(defn, extra) = rewriteImpl
        LifterResult(defn, captureClass :: extra)
      else rewriteImpl
    
    /** The path to access locals defined by this object. The primary purpose of this is to rewrite accesses
      * to locals that have been moved to a capture.
      */
    protected final def pathsFromThisObj: Map[LocalOrReceiverSymbol, LocalPath] =
      // Locals introduced by this object
      val fromThisObj: Map[LocalOrReceiverSymbol, LocalPath] = obj.definedLocals
        .map: s =>
          s match
            case s: LocalVarSymbol => s -> s.asLocalPath
            case s: ClassLikeDefSymbol => s -> LocalPath.ThisPath(s)
        .toMap
      // Locals introduced by this object that are inside this object's capture
      val fromCap: Map[LocalOrReceiverSymbol, LocalPath] = thisCapturedLocals
        .map: s =>
          val tSym = captureMap(s)
          s -> LocalPath.Field(capturePath, tSym)
        .toMap
      // Inner symbols of nested modules and objects
      val isyms: Map[LocalOrReceiverSymbol, LocalPath] = node.children
        .collect:
          case ScopeNode(obj = c: ScopedObject.Companion) =>
            c.clsBody.isym -> LocalPath.BmsRef(c.bsym, c.clsBody.isym)
          case ScopeNode(obj = c: ScopedObject.Class) if c.isObj =>
            c.cls.isym -> (liftedObjsMap.get(c.cls.isym) match
              case Some(value) => value // lifted
              case None => LocalPath.BmsRef(c.bsym, c.cls.isym) // not lifted
            )
          
        .toMap
      // Note: the order here is important, as fromCap must override keys from
      // fromThisObj.
      isyms ++ fromThisObj ++ fromCap
    
    lazy val capturePaths =
      if thisCapturedLocals.isEmpty then Map.empty
      else Map(obj.toInfo -> capturePath)
    
    // Defn refs from ignored defns (including child defns of modules)
    protected val defnPathsFromThisObj: Map[DefinitionSymbol[?], DefnRef] =
      node.children.filter:
        case s @ ScopeNode(obj = r: ScopedObject.Class) if r.isObj => false
        case s @ ScopeNode(obj = r: ScopedObject.Func) if r.isMethod.isDefined => false
        case _ => true
      .collect:
        case s @ ScopeNode(obj = r: ScopedObject.Referencable[?]) if !s.isLifted => 
          val path = r.owner match
            case Some(isym) => DefnRef.Field(isym, r.bsym, r.sym)
            case None => DefnRef.InScope(r.bsym, r.sym)
          r.sym -> path
      .toMap
    
    lazy val defnPaths: Map[DefinitionSymbol[?], DefnRef] = defnPathsFromThisObj
    
    lazy val symbolsMap: Map[LocalOrReceiverSymbol, LocalPath] = pathsFromThisObj
  
  /** Represents a scoped object that is to be rewritten and lifted. */
  sealed abstract class LiftedScope[T <: Defn](override val obj: ScopedObject.Liftable[T])(using ctx: LifterCtxNew) extends RewrittenScope[T](obj):
    private val AccessInfo(accessed, _, refdScopes) = usedVars.accessMap(obj.toInfo)
    private val AccessInfo(_, _, allRefdScopes) = usedVars.accessMapWithIgnored(obj.toInfo)
    private val refdDSyms = refdScopes.collect:
        case d: LiftedSym => d
      .toSet
    
    /** Symbols that this object will lose access to once lifted, and therefore must receive
      * as a parameter. Does not include neighbouring objects that this definition may lose
      * access to. Those are in a separate list.
      * 
      * Includes symbols introduced by modules and objects, which could be introduced when
      * accessing their member functions.
      */
    final val reqSymbols = accessed
    
    private val (reqPassedSymbols, captures) = reqSymbols
      .partitionMap: s =>
        s match
          case l: LocalVarSymbol => usedVars.capturesMap.get(l) match
            case Some(info) => R((l, info))
            case None => L(l)
          case s: ClassLikeDefSymbol => L(s)
    
    /** Locals that are directly passed to this object, i.e. not via a capture. */
    final val passedSyms: Set[LocalOrReceiverSymbol] = reqPassedSymbols
    /** Maps locals to the scope where they were defined. */
    final val capturesOrigin: Map[LocalVarSymbol, ScopedInfo] = captures.toMap
    /** Scopes whose captures this object requires. */
    final val reqCaptures: Set[ScopedInfo] = captures.map(_._2)
    /**
      * Neighbouring objects that this definition may lose access to
      * once lifted, referenced by their *definition symbol*.
      */
    final val reqDefns = node.reqCaptureObjs
      .map(_.sym)
      .toSet.intersect(refdDSyms)
    
    /** Maps directly passed locals to the path representing that local within this object. */
    protected def passedSymsMap: Map[LocalOrReceiverSymbol, LocalPath]
    /** Maps scopes to the path representing their captures within this object. */
    protected def capSymsMap: Map[ScopedInfo, Path]
    /** Maps definition symbols to the path representing that definition. */
    protected def passedDefnsMap: Map[LiftedSym, DefnRef]
    
    protected lazy val capturesOrdered: List[ScopedInfo] = reqCaptures.toList.sorted
    protected final lazy val passedSymsOrdered: List[LocalOrReceiverSymbol] = reqPassedSymbols.toList.sortBy(_.uid)
    protected final lazy val reqDefnsOrdered: List[LiftedSym] = reqDefns.toList.sortBy(_.uid)
    
    override lazy val capturePaths: Map[ScopedInfo, Path] =
      if thisCapturedLocals.isEmpty then capSymsMap
      else capSymsMap + (obj.toInfo -> capturePath)
    
    // Note: we have to make this lazy because Scala's type system is unsound and
    // lets you access the above two fields before they are initialized
    // (since this constructor runs before the child classes' constructors)
    
    /** Captured locals are fields of a capture instance. A lifted class's pre-constructor receives
      * that instance through a parameter, while its body reads it from a field on `this`. */
    protected final def capturedSymbolPaths(capturePaths: Map[ScopedInfo, Path]): Map[LocalVarSymbol, LocalPath] =
      capturesOrigin.map: (sym, fromScope) =>
        val field = ctx.rewrittenScopes(fromScope).captureMap(sym)
        sym -> LocalPath.Field(capturePaths(fromScope), field)
    
    /** Maps symbols to the path representing that local within this object.
      * Includes locals defined by this object's parents, and this object's own defined locals.
      */
    override lazy val symbolsMap: Map[LocalOrReceiverSymbol, LocalPath] = 
      val fromParents = passedSymsMap ++ capturedSymbolPaths(capSymsMap)
      fromParents ++ pathsFromThisObj
    
    override lazy val defnPaths: Map[DefinitionSymbol[?], DefnRef] =
      val fromParents = reqDefns
        .map: s =>
          s -> passedDefnsMap(s)
        .toMap
      defnPathsFromThisObj ++ fromParents
    
    final def formatArgs: List[Arg] = argumentsFor(N)

    /** A selected constructor gets its enclosing instance from the selection.
      * Other lexical inputs, including a local class's scope ID, follow the caller. */
    protected final def argumentsFor(receiver: Opt[(InnerSymbol, Path)]): List[Arg] =
      val defnsArgs = reqDefnsOrdered.map(d => ctx.defnsMap(d).asArg)
      val captureArgs = capturesOrdered.map(c => ctx.capturesMap(c).asArg)
      val localArgs = passedSymsOrdered.map: l =>
        receiver match
          case S((owner, path)) if owner is l => path.asArg
          case _ => ctx.symbolsMap(l).asArg
      defnsArgs ::: captureArgs ::: localArgs
    
    final lazy val liftedFromStagedModule: Bool =
      node.allAncestors.exists:
        case ScopeNode(ScopedObject.Companion(comp, _), _, _) => comp.isStaged
        case _ => false
  
    /** Type of a lexical slot passed into a lifted definition, including captured receivers. */
    protected def reqPassedSymErasedType(s: LocalOrReceiverSymbol): Opt[ErasedValueType] = s match
      case l: LocalVarSymbol => l.erasedType
      case cls: ClassLikeDefSymbol => cls.asThis.erasedType

    /** Receiver bindings are fixed; only passed locals can be reassigned by the lifted body. */
    protected def reqPassedSymMutated(s: LocalOrReceiverSymbol): Bool = s match
      case l: LocalVarSymbol => usedVars.accessMapWithIgnored(obj.toInfo).mutated(l)
      case _: ClassLikeDefSymbol => false

    /** Type of a neighbouring definition passed as a value, rather than as a receiver. */
    protected def reqDefnErasedType(s: LiftedSym): Opt[ErasedValueType] = s match
      case t: TermSymbol => t.erasedType
      case m: ModuleOrObjectSymbol => m.erasedType
      case _: (ClassSymbol | PatternSymbol) => S(ErasedType.Unknown)
  
  /* MIXINS */
  
  /**
    * A rewritten scope with a generic VarSymbol capture symbol.
    */
  sealed trait GenericRewrittenScope[T] extends RewrittenScope[T]:
    lazy val captureSym = VarSymbol(Tree.Ident(obj.nme + "$cap"), erasedType = captureType, mut = false)
    override lazy val capturePath = captureSym.asSimpleRef
    protected val liftedObjsOrdered: List[InnerSymbol] = node.liftedObjSyms.toList.sortBy(_.uid)
    protected val liftedObjsSyms: Map[InnerSymbol, VarSymbol] = liftedObjsOrdered.map: s =>
        s -> VarSymbol(Tree.Ident(s.nme + "$"), erasedType = N, mut = false)
      .toMap
    override lazy val liftedObjsMap: Map[InnerSymbol, LocalPath] = liftedObjsSyms.map:
      case k -> v => k -> v.asLocalPath
    
    protected def addExtraSyms(b: Block): Block = addExtraSyms(b, captureSym, liftedObjsSyms.values)
    
  /**
    * A rewritten scope with a TermSymbol capture symbol.
    */
  sealed trait ClsLikeRewrittenScope[T](sym: InnerSymbol) extends RewrittenScope[T]:
    lazy val captureSym = TermSymbol(syntax.ImmutVal, S(sym), Tree.Ident(obj.nme + "$cap"), erasure = captureType)
    override lazy val capturePath = Select(sym.asThis, captureSym.id)(S(captureSym), N)(false)
    protected val liftedObjsOrdered: List[InnerSymbol] = node.liftedObjSyms.toList.sortBy(_.uid)
    protected val liftedObjsSyms: Map[InnerSymbol, TermSymbol] = liftedObjsOrdered.map: s =>
        s -> TermSymbol(syntax.ImmutVal, S(sym), Tree.Ident(s.nme + "$"), erasure = N)
      .toMap
    override lazy val liftedObjsMap: Map[InnerSymbol, LocalPath] = liftedObjsSyms.map:
      case k -> v => k -> LocalPath.privateSelfField(v)
    protected def appendCaptureField(privFields: List[TermSymbol]) =
      if hasCapture then captureSym :: privFields else privFields
    protected def rewriteMethods(node: ScopeNode, methods: List[FunDefn])(using ctx: LifterCtxNew) =
      val mtds = node.children
        .map: c =>
          ctx.rewrittenScopes(c.obj.toInfo)
        .collect:
          case r: RewrittenFunc if r.obj.isMethod.isDefined => r 
      val (liftedMtds, extras) = mtds.map(liftNestedScopes).unzip(using l => (l.liftedDefn, l.extraDefns))
      LifterResult(liftedMtds, extras.flatten)
    protected final def initCaptureField(b: Block): Block =
      if hasCapture then
        val inst = instantiateCapture
        AssignField(sym.asThis, captureSym.id, inst, b)(S(captureSym))
      else b
  
  // These fresh bindings only forward arguments; the callee body runs in a separate scope.
  private def dupParam(p: Param): Param = p.copy(sym = VarSymbol(p.sym.id, erasedType = p.sym.erasedType, mut = false))(p.toLoc)
  private def dupParams(plist: List[Param]): List[Param] = plist.map(dupParam)
  private def dupParamList(plist: LoweredParamList): LoweredParamList =
    plist.copy(params = dupParams(plist.params), restParam = plist.restParam.map(dupParam))(plist.toLoc)
  
  /* CONCRETE IMPLS */
  
  class RewrittenScopedBlock(override val obj: ScopedObject.ScopedBlock)(using ctx: LifterCtxNew) extends RewrittenScope[Block](obj) with GenericRewrittenScope[Block]:
    override def rewriteImpl: LifterResult[Block] =
      val rewriter = new BlockRewriter(N)
      
      // Remove symbols belonging to lifted scopes
      val liftedChildSyms = node.allChildNodes.collect:
        case s @ ScopeNode(obj = l: ScopedObject.Liftable[?]) if s.isLifted => l.defn.sym
      
      val syms = if obj.block.syms.forall(!liftedChildSyms.contains(_))
        then obj.block.syms else obj.block.syms.toSet -- liftedChildSyms
      val rewritten = rewriter.rewrite(obj.block.body)
      val withCapture = addExtraSyms(rewritten)
      if (syms is obj.block.syms) && (withCapture is obj.block.body) then
        LifterResult(obj.block, Nil)
      else
        LifterResult(Scoped(syms, withCapture), rewriter.extraDefns.toList)
  
  class RewrittenLoop(override val obj: ScopedObject.Loop)(using ctx: LifterCtxNew) extends RewrittenScope[Block](obj) with GenericRewrittenScope[Block]:
    override def rewriteImpl: LifterResult[Block] =
      val rewriter = new BlockRewriter(N)
      
      val rewritten = rewriter.rewrite(obj.body)
      val withCapture = addExtraSyms(rewritten)
      LifterResult(withCapture, rewriter.extraDefns.toList)
  
  class RewrittenFunc(override val obj: ScopedObject.Func)(using ctx: LifterCtxNew) extends RewrittenScope[FunDefn](obj) with GenericRewrittenScope[FunDefn]:
    override def rewriteImpl: LifterResult[FunDefn] =
      val rewriter = new BlockRewriter(N)
      
      val rewritten = rewriter.rewrite(obj.fun.body)
      val withCapture = addExtraSyms(rewritten)
      LifterResult(obj.fun.withBody(withCapture), rewriter.extraDefns.toList)
  
  class RewrittenClassCtor(override val obj: ScopedObject.ClassCtor)(using ctx: LifterCtxNew) extends RewrittenScope[Unit](obj):
    override lazy val capturePath: Path = lastWords("tried to create a capture class for a class ctor")
    override lazy val liftedObjsMap: Map[InnerSymbol, LocalPath] = lastWords("tried to create obj syms for a class ctor")

    override protected def rewriteImpl: LifterResult[Unit] = LifterResult((), Nil) // dummy
    
    def getRewrittenCls = ctx.rewrittenScopes(obj.cls.isym)
  
  class RewrittenValDef(override val obj: ScopedObject.ValDef)(using ctx: LifterCtxNew) extends RewrittenScope[ValDefn](obj):
    override lazy val capturePath: Path = lastWords("tried to create a capture class for a val defn")
    override lazy val liftedObjsMap: Map[InnerSymbol, LocalPath] = lastWords("tried to create obj syms for a val defn")

    override protected def rewriteImpl: LifterResult[ValDefn] = die // dummy
  
  class RewrittenClass(override val obj: ScopedObject.Class)(using ctx: LifterCtxNew)
      extends RewrittenScope[ClsLikeDefn](obj)
      with ClsLikeRewrittenScope[ClsLikeDefn](obj.cls.isym):
    
    private val captureSym = TermSymbol(syntax.ImmutVal, S(obj.cls.isym), Tree.Ident(obj.nme + "$cap"), erasure = N)
    override lazy val capturePath: Path = Select(obj.cls.isym.asThis, captureSym.id)(S(captureSym), N)(false)
    
    override def rewriteImpl: LifterResult[ClsLikeDefn] =
      val liftedSuper = obj.cls.parentPath.flatMap(p => liftedParent(p).map(_ -> p))
      
      val rewriterCtor = new BlockRewriter(liftedSuper)
      val rewriterPreCtor = new BlockRewriter(liftedSuper)
      val rewrittenCtor = rewriterCtor.rewrite(obj.cls.ctor)
      val rewrittenPrector = rewriterPreCtor.rewrite(obj.cls.preCtor)
      val ctorWithCap = initCaptureField(rewrittenCtor)
      val rewrittenPrivateFields = appendCaptureField(liftedObjsOrdered.map(liftedObjsSyms) ::: obj.cls.privateFields)
      
      val LifterResult(newMtds, extras) = rewriteMethods(node, obj.cls.methods)
      if liftedSuper.isEmpty && (obj.cls.ctor is ctorWithCap) && (obj.cls.preCtor is rewrittenPrector) &&
          (obj.cls.privateFields is rewrittenPrivateFields) && (obj.cls.methods is newMtds)
      then LifterResult(obj.cls, Nil)
      else
        val newCls = obj.cls.copy(
          parentPath = obj.cls.parentPath.map(parentReference),
          ctor = ctorWithCap,
          preCtor = rewrittenPrector,
          privateFields = rewrittenPrivateFields,
          methods = newMtds,
        )(obj.cls.configOverride, obj.cls.annotations)
        LifterResult(newCls, rewriterCtor.extraDefns.toList ::: rewriterPreCtor.extraDefns.toList ::: extras)
      

  class RewrittenCompanion(override val obj: ScopedObject.Companion)(using ctx: LifterCtxNew)
      extends RewrittenScope[ClsLikeBody](obj)
      with ClsLikeRewrittenScope[ClsLikeBody](obj.clsBody.isym):
    
    private val captureSym = TermSymbol(syntax.ImmutVal, S(obj.clsBody.isym), Tree.Ident(obj.nme + "$cap"), erasure = N)
    override lazy val capturePath: Path = Select(obj.clsBody.isym.asThis, captureSym.id)(S(captureSym), N)(false)
      
    override def rewriteImpl: LifterResult[ClsLikeBody] =
      val rewriterCtor = new BlockRewriter(N)
      val rewrittenCtor = rewriterCtor.rewrite(obj.clsBody.ctor)
      val ctorWithCap = initCaptureField(rewrittenCtor)
      val rewrittenPrivateFields = appendCaptureField(liftedObjsOrdered.map(liftedObjsSyms) ::: obj.clsBody.privateFields)
      val LifterResult(newMtds, extras) = rewriteMethods(node, obj.clsBody.methods)
      if (obj.clsBody.ctor is ctorWithCap) && (obj.clsBody.privateFields is rewrittenPrivateFields) &&
          (obj.clsBody.methods is newMtds)
      then LifterResult(obj.clsBody, Nil)
      else
        val newComp = obj.clsBody.copy(
          ctor = ctorWithCap,
          privateFields = rewrittenPrivateFields,
          methods = newMtds
        )
        LifterResult(newComp, rewriterCtor.extraDefns.toList ::: extras)
  
  class LiftedFunc(override val obj: ScopedObject.Func)(using ctx: LifterCtxNew) extends LiftedScope[FunDefn](obj) with GenericRewrittenScope[FunDefn]:
    private val passedSymsMap_ : Map[LocalOrReceiverSymbol, VarSymbol] = passedSymsOrdered.map: s =>
        // * The auxiliary parameter stands for the same slot as the passed local, so it takes the local's
        // * type. A directly passed local may be written by a single lifted mutator without
        // * needing shared capture storage; use the access analysis to preserve those writes.
        s -> VarSymbol(Tree.Ident(s.nme), erasedType = reqPassedSymErasedType(s),
          mut = reqPassedSymMutated(s))
      .toMap
    private lazy val capSymsMap_ : Map[ScopedInfo, VarSymbol] = capturesOrdered.map: i =>
        val nme = data.getNode(i).obj.nme
        i -> VarSymbol(Tree.Ident(nme + "$cap"), erasedType = ctx.rewrittenScopes(i).captureType, mut = false)
      .toMap
    private val defnSymsMap_ : Map[LiftedSym, VarSymbol] = reqDefnsOrdered.sortBy(_.uid).map: i =>
        val nme = data.getNode(i).obj.nme
        i -> VarSymbol(Tree.Ident(nme + "$"), erasedType = reqDefnErasedType(i), mut = false)
      .toMap
    
    override protected val passedSymsMap = passedSymsMap_.view.mapValues(_.asLocalPath).toMap
    override protected lazy val capSymsMap = capSymsMap_.view.mapValues(s => s.asSimpleRef).toMap
    override protected val passedDefnsMap = defnSymsMap_.view.mapValues(_.asDefnRef).toMap
    
    lazy val auxParams: List[Param] =
      (reqDefnsOrdered.map(defnSymsMap_) ::: capturesOrdered.map(capSymsMap_) ::: passedSymsOrdered.map(passedSymsMap_))
      .map: s =>
        val decl = Param(FldFlags.empty.copy(isVal = false), s, N, Modulefulness.none, Nil)(s.toLoc)
        s.decl = S(decl)
        decl
    
    // Whether this can be lifted without the need to pass extra parameters.
    lazy val isTrivial = auxParams.isEmpty
    
    val fun = obj.fun
    
    val mainSym = fun.sym
    private lazy val mainParams = if isTrivial then fun.params else fun.params match
      case head :: next => head.copy(params = auxParams ::: head.params)(head.toLoc) :: next
      case Nil => LoweredParamList.plain(auxParams)(N) :: Nil
    private lazy val mainSignature =
      if isTrivial then fun.signature else FunDefn.Signature.fromParams(mainParams, fun.signature.result)
    private lazy val mainAnnotations =
      if liftedFromStagedModule && !fun.isStaged then Annot.Modifier(Keyword.`staged`)(N) :: fun.annotations
      else fun.annotations
    // Captures change the physical signature, but not the definition's symbol (see `TermSymbol.irErasure`).
    // Rewritten direct calls and the partial-application wrapper refer to the lifted definition through it.
    def mainDsym: TermSymbol = fun.dSym
    val auxSym = BlockMemberSymbol(fun.sym.nme + "$", Nil, fun.sym.nameIsMeaningful)
    private lazy val auxDsym = new TermSymbol(syntax.Fun, N, Tree.Ident(auxSym.nme))
    
    // Definition with the auxiliary parameters merged into the first parameter list.
    private def mkFlattenedDefn: LifterResult[FunDefn] =  
      val rewriter = new BlockRewriter(N)
      val newBod = rewriter.rewrite(fun.body)
      val withCapture = addExtraSyms(newBod)
      val newDefn = fun.copy(owner = N, sym = mainSym, dSym = mainDsym,
        signature = mainSignature, body = withCapture)(fun.configOverride, mainAnnotations)
      LifterResult(newDefn, rewriter.extraDefns.toList)
    
    // Definition with the auxiliary parameters as a new first parameter list.
    private def mkAuxDefn: FunDefn =
      val newPList = LoweredParamList.plain(dupParams(auxParams))(N)
      val (newPlists, syms, restSym) = fun.params match
        case head :: _ =>
          val duped = dupParamList(head)
          (
            newPList :: duped :: Nil,
            newPList.params.map(_.sym) ::: duped.params.map(_.sym),
            duped.restParam.map(_.sym))
        case Nil => lastWords("tried to make an aux defn for a function with no parameter list")
      val args = restSym match
        case Some(value) =>
          syms.map(sym => Arg(N, sym.asSimpleRef)) ::: Arg(S(SpreadKind.Eager), value.asSimpleRef) :: Nil
        case None => syms.map(s => Arg(N, s.asSimpleRef))
      
      val call = Call(mainSym.asMemberRef(mainDsym), args ne_:: Nil)(CallMetadata.mlsFunWithEffect, N)
      val bod = Return(call)
      // The wrapper forwards a Promise, Iterator, or remaining function directly. Its Direct signature
      // must not be lowered as another async or generator body. The added capture list still shifts
      // the parameter list indices used by affine annotations.
      val annotations = fun.annotations.collect:
        case a @ Annot.Affine(n) => Annot.Affine(n + 1)(a.toLoc)
        case a if !a.isInstanceOf[Annot.Generator] && !a.isInstanceOf[Annot.Async] => a
      
      FunDefn(
        N,
        auxSym,
        auxDsym,
        FunDefn.Signature.fromParams(newPlists, ErasedResult.Direct(call.erasedType)),
        bod
      )(N, if fun.noInline then annotations else Annot.Inline()(N) :: annotations)
    
    private val aux = Lazy[Defn](mkAuxDefn)
    
    def rewriteCall(c: Call, argss: NELs[List[Arg]])(using ctx: LifterCtxNew): Call =
      if isTrivial then
        if argss is c.argss then c
        else c.copy(argss = argss)(c.metadata, c.toLoc)
      else
        Call.raw(
          mainSym.asMemberRef(mainDsym),
          (formatArgs ::: argss.head) ne_:: argss.tail
        )(c.metadata.copy(isMlsFun = true), c.toLoc)
    
    def rewriteRef(using ctx: LifterCtxNew): Call =
      if isTrivial then lastWords("tried to rewrite a ref to a trivial function")
      aux.force // forces computation
      Call.raw(
        auxSym.asMemberRef(auxDsym),
        formatArgs ne_:: Nil
      )(CallMetadata.defaultMlsFun, N)
    
    def rewriteImpl: LifterResult[FunDefn] =
      val LifterResult(lifted, extra) = mkFlattenedDefn
      if isTrivial then LifterResult(lifted, extra)
      else LifterResult(lifted, aux :: extra)
  class LiftedClass(override val obj: ScopedObject.Class)(using ctx: LifterCtxNew)
      extends LiftedScope[ClsLikeDefn](obj)
      with ClsLikeRewrittenScope[ClsLikeDefn](obj.cls.isym):
    
    private val captureSym = TermSymbol(syntax.ImmutVal, S(obj.cls.isym), Tree.Ident(obj.nme + "$cap"), erasure = N)
    override lazy val capturePath: Path = Select(obj.cls.isym.asThis, captureSym.id)(S(captureSym), N)(false)
    
    private val passedSymsMap_ : Map[LocalOrReceiverSymbol, (vs: VarSymbol, ts: TermSymbol)] = passedSymsOrdered.map: s =>
        val erasedType = reqPassedSymErasedType(s)
        s ->
          (
            VarSymbol(Tree.Ident(s.nme), erasedType, mut = reqPassedSymMutated(s)),
            patterns.identityOf(obj.cls.isym).filter(_.key is s).fold(
              TermSymbol(syntax.LetBind, S(obj.cls.isym), Tree.Ident(s.nme), erasedType))(_.field)
          )
      .toMap
    private lazy val capSymsMap_ : Map[ScopedInfo, (vs: VarSymbol, ts: TermSymbol)] = capturesOrdered.map: i =>
        val nme = data.getNode(i).obj.nme + "$cap"
        val capturedType = ctx.rewrittenScopes(i).captureType
        i ->
          (
            VarSymbol(Tree.Ident(nme), capturedType, mut = false),
            TermSymbol(syntax.LetBind, S(obj.cls.isym), Tree.Ident(nme), capturedType)
          )
      .toMap
    private val defnSymsMap_ : Map[LiftedSym, (vs: VarSymbol, ts: TermSymbol)] = reqDefnsOrdered.map: i =>
        val erasedType = reqDefnErasedType(i)
        i -> 
          (
            VarSymbol(Tree.Ident(i.nme + "$"), erasedType, mut = false),
            TermSymbol(syntax.LetBind, S(obj.cls.isym), Tree.Ident(i.nme + "$"), erasedType)
          )
      .toMap
    
    private lazy val extraPrivSyms: List[TermSymbol] = 
      liftedObjsOrdered.map(liftedObjsSyms)
      ::: reqDefnsOrdered.map(defnSymsMap_(_).ts)
      ::: capturesOrdered.map(capSymsMap_(_).ts)
      ::: passedSymsOrdered.map(passedSymsMap_(_).ts)
    
    override protected val passedSymsMap = passedSymsMap_.view.mapValues(x => LocalPath.privateSelfField(x.ts)).toMap
    override protected lazy val capSymsMap = capSymsMap_.view.mapValues(x => LocalPath.privateSelfField(x.ts).read).toMap
    override protected val passedDefnsMap = defnSymsMap_.view.mapValues(x => DefnRef.PathRef(LocalPath.privateSelfField(x.ts).read)).toMap

    private val passedSymsMapVs = passedSymsMap_.view.mapValues(x => LocalPath.Sym(x.vs)).toMap
    private lazy val capSymsMapVs = capSymsMap_.view.mapValues(x => LocalPath.Sym(x.vs).read).toMap
    private val passedDefnsMapVs = defnSymsMap_.view.mapValues(x => DefnRef.PathRef(LocalPath.Sym(x.vs).read)).toMap
    
    lazy val auxParams: List[Param] =
      (reqDefnsOrdered.map(x => defnSymsMap_(x).vs)
        ::: capturesOrdered.map(x => capSymsMap_(x).vs)
        ::: passedSymsOrdered.map(x => passedSymsMap_(x).vs))
      .map(Param.simple(_))
    lazy val auxParamList = LoweredParamList.plain(auxParams)(N)
    
    // Whether this can be lifted without the need to pass extra parameters.
    lazy val isTrivial = auxParams.isEmpty
    
    val cls = obj.cls
    
    val flattenedSym = BlockMemberSymbol(obj.cls.sym.nme + "$", Nil, true)
    val flattenedDSym = TermSymbol(syntax.Fun, N, Tree.Ident(flattenedSym.nme))
    
    // Contains *all* parameters, and applies them all at once in a single `Instantiate`
    def mkFlattenedDefn: FunDefn =
      // Symbols for the aux parameter list
      val auxSyms = auxParams.map(p => VarSymbol(p.sym.id, erasedType = p.sym.erasedType, mut = false))
      val auxParamListLocal = LoweredParamList.plain(auxSyms.map(Param.simple(_)))(N)
      
      val dupedClsAuxParams = cls.auxParams.map(dupParamList(_))
      val dupedMainOpt = cls.paramsOpt.map(dupParamList(_))
      val clsParamLists = dupedMainOpt match
        case Some(dupedMain) => dupedMain :: dupedClsAuxParams
        case None => dupedClsAuxParams
      // Contains aux param list
      val allParamLists = auxParamListLocal :: clsParamLists
      
      // Uses the symbols from pl1.
      def applyPlToPl(pl1: LoweredParamList, pl2: LoweredParamList): List[Arg] = (pl1.restParam, pl2.restParam) match
        case (S(rp), S(_)) => pl1.params.foldRight(Arg(S(SpreadKind.Eager), rp.sym.asSimpleRef) :: Nil)((p, ls) => p.sym.asSimpleRef.asArg :: ls)
        case (N, N) => pl1.paramSyms.map(s => s.asSimpleRef.asArg)
        case _ => die
      
      // If class has a main param list, the aux list comes after it
      inline def appliedMainAndAuxArgs(rest: List[List[Arg]]): List[List[Arg]] = (dupedMainOpt, cls.paramsOpt) match
        case (S(dupedMain), S(clsParams)) => applyPlToPl(dupedMain, clsParams) :: applyPlToPl(auxParamListLocal, auxParamList) :: rest
        case (N, N) => applyPlToPl(auxParamListLocal, auxParamList) :: rest
        case _ => die
      
      val appliedClsAuxArgs = (dupedClsAuxParams zip cls.auxParams).map(applyPlToPl)
      
      // main :: aux :: clsAuxArgs
      // or aux :: clsAuxArgs
      val argsList = appliedMainAndAuxArgs(appliedClsAuxArgs)
      
      val ref = obj.cls.sym.asMemberRef(obj.cls.isym)
      val inst = Instantiate(false, ref, argsList)(InstantiateMetadata.empty, N)
      val bod = Return(inst)
      
      FunDefn(N, flattenedSym, flattenedDSym, FunDefn.Signature.fromParams(allParamLists, ErasedResult.Direct(inst.erasedType)), bod)(N, Nil)
    
    private val flat = Lazy[Defn](mkFlattenedDefn)
    
    def instObject = Instantiate(false, cls.sym.asMemberRef(cls.isym), formatArgs :: Nil)(InstantiateMetadata.empty, N)
    
    // Rewrite a naked reference to a parameterized class constructor.
    // Returns a Call to the curried C$ wrapper partially applied with formatArgs.
    def rewriteCtorRef: Call =
      if isTrivial then lastWords("tried to rewrite a ref to a trivial class ctor")
      flat.force
      Call.raw(
        flattenedSym.asMemberRef(flattenedDSym),
        formatArgs ne_:: Nil
      )(CallMetadata.defaultMlsFun, N)
    
    private def constructorArgs(path: Path): List[Arg] = path match
      case Select(qual, _) => argumentsFor(cls.owner.map(_ -> qual))
      case _ => formatArgs

    def rewriteInstantiate(inst: Instantiate, argss: List[List[Arg]])(k: Result => Block): Block =
      if obj.isObj then lastWords("tried to rewrite instantiate for an object")
      val path = cls.sym.asMemberRef(cls.isym)
      if isTrivial then
        if (inst.cls === path) && (inst.argss is argss) then k(inst)
        else k(inst.copy(cls = path, argss = argss)(inst.metadata, inst.toLoc))
      else if cls.paramsOpt.isEmpty && cls.auxParams.isEmpty then
        // Paramless class: lifter args go directly into the Instantiate constructor
        k(Instantiate(inst.mut, path, (constructorArgs(inst.cls) ::: argss.head) :: argss.tail)(inst.metadata, inst.toLoc))
      else
        // Parameterized class: use Instantiate with original args + lifter args inserted after the first list
        k(Instantiate(inst.mut, path, argss.head :: constructorArgs(inst.cls) :: argss.tail)(inst.metadata, inst.toLoc))
    
    def rewriteSuperCall(superCall: Call, path: Path, argss: List[List[Arg]])(k: Result => Block): Block =
      if obj.isObj then lastWords("tried to rewrite instantiate for an object")
      if isTrivial then k(superCall)
      else if cls.paramsOpt.isEmpty && cls.auxParams.isEmpty then
        // Paramless class: lifter args go directly into the Instantiate constructor
        k(Call(superCall.fun, (constructorArgs(path) ::: argss.head) ne_:: argss.tail)(CallMetadata.defaultMlsFun, superCall.toLoc))
      else
        // Parameterized class: use Instantiate with original args + lifter args inserted after the first list
        k(Call(superCall.fun, argss.head ne_:: constructorArgs(path) ne_:: argss.tail)(CallMetadata.mlsFunWithEffect, superCall.toLoc))
    
    def rewriteCall(c: Call, argss: NELs[List[Arg]])(k: Result => Block)(using ctx: LifterCtxNew): Block =
      if obj.isObj then lastWords("tried to rewrite instantiate for an object")
      val path = cls.sym.asMemberRef(cls.isym)
      val clsParamLists = cls.paramsOpt.toList ::: cls.auxParams
      def callFlattenedCtor: Call =
        flat.force
        Call.raw(
          flattenedSym.asMemberRef(flattenedDSym),
          (constructorArgs(c.fun) :: argss).ne_!
        )(c.metadata.copy(isMlsFun = true, mayRaiseEffects = false), c.toLoc)
      if isTrivial then
        if c.argss is argss then k(c)
        else k(c.copy(argss = argss)(c.metadata, c.toLoc))
      else if cls.paramsOpt.isEmpty && cls.auxParams.isEmpty then
        // Paramless class: unreachable
        lastWords("Call to paramless class")
      else if argss.lengthCompare(clsParamLists.length) === 0 then
        // Parameterized class: Same as Instantiate case
        k(Instantiate(false, path, argss.head :: constructorArgs(c.fun) :: argss.tail)(InstantiateMetadata(c.metadata.annotations), c.toLoc))
      else
        // Unsaturated constructor calls must remain ordinary curried calls to
        // the lifted wrapper; only saturated constructor applications may
        // become Instantiate nodes after the global class-param flattening pass.
        k(callFlattenedCtor)
    
    def rewriteImpl: LifterResult[ClsLikeDefn] =
      val liftedSuper = obj.cls.parentPath.flatMap(p => liftedParent(p).map(_ -> p))
      
      val rewriterCtor = new BlockRewriter(liftedSuper)
      val rewriterPreCtor = new BlockRewriter(liftedSuper)
      val rewrittenCtor = rewriterCtor.rewrite(obj.cls.ctor)
      
      // We must reference the VarSymbols in the PreCtor
      // manually add them for now.
      val rewrittenPreCtor = runAndPreserveCtx:
        val fromParents = passedSymsMapVs ++ capturedSymbolPaths(capSymsMapVs)
        ctx.symbolsMap ++= fromParents
        ctx.capturesMap ++= capSymsMapVs
        ctx.defnsMap ++= passedDefnsMapVs
        rewriterPreCtor.rewrite(obj.cls.preCtor)
      
      val ctorWithCap = initCaptureField(rewrittenCtor)
      
      // Assign passed locals and captures
      val ctorWithPassed = passedSymsOrdered.foldRight(ctorWithCap):
        case (sym, acc) =>
          val (vs, ts) = passedSymsMap_(sym)
          LocalPath.privateSelfField(ts).assign(vs.asPath, acc)
      val ctorWithCaps = capturesOrdered.foldRight(ctorWithPassed):
        case (sym, acc) =>
          val (vs, ts) = capSymsMap_(sym)
          LocalPath.privateSelfField(ts).assign(vs.asPath, acc)
      val ctorWithDefns = reqDefnsOrdered.foldRight(ctorWithCaps):
        case (sym, acc) =>
          val (vs, ts) = defnSymsMap_(sym)
          LocalPath.privateSelfField(ts).assign(vs.asPath, acc)
      
      val newAuxList = 
        if isTrivial then cls.auxParams
        else auxParamList :: cls.auxParams
      
      val LifterResult(newMtds, extras) = rewriteMethods(node, obj.cls.methods)
      
      val newCls = obj.cls.copy(
        owner = N,
        parentPath = obj.cls.parentPath.map(parentReference),
        ctor = ctorWithDefns,
        preCtor = rewrittenPreCtor,
        privateFields = appendCaptureField(extraPrivSyms ::: obj.cls.privateFields),
        methods = newMtds,
        auxParams = newAuxList
      )(obj.cls.configOverride,
        if liftedFromStagedModule && !obj.cls.isStaged then Annot.Modifier(Keyword.`staged`)(N) :: obj.cls.annotations
        else obj.cls.annotations)
      val extrasDefns = rewriterCtor.extraDefns.toList ::: rewriterPreCtor.extraDefns.toList ::: extras
      LifterResult(newCls, flat :: extrasDefns)
  
  private def createRewritten[T](s: TScopeNode[T])(using ctx: LifterCtxNew): RewrittenScope[T] = s.obj match
    case _: ScopedObject.Top => lastWords("tried to rewrite the top-level scope")
    case o: ScopedObject.Class =>
      if s.isLifted then LiftedClass(o)
      else RewrittenClass(o)
    case o: ScopedObject.Companion => RewrittenCompanion(o)
    case o: ScopedObject.ClassCtor => RewrittenClassCtor(o)
    case o: ScopedObject.Func =>
      if s.isLifted then LiftedFunc(o)
      else RewrittenFunc(o)
    case o: ScopedObject.Loop => RewrittenLoop(o)
    case o: ScopedObject.ScopedBlock =>
      RewrittenScopedBlock(o)
    case o: ScopedObject.ValDef => RewrittenValDef(o)
  
  // Note: we must write this as a definition here to have tighter types
  private def rewriteScope[T <: Defn](l: LiftedScope[T])(using ctx: LifterCtxNew) =
    val LifterResult[T](d1, d2) = liftNestedScopes[T](l)
    (d1, d2)
  
  /**
    * Lifts scopes nested within `s`, and then rewrites `s`.
    *
    * @param s The scope to be rewritten.
    * @param r The rewritten scope associated with `s`.
    * @param ctx The lifter context.
    * @return The rewritten scope with the additional definitions.
    */
  private def liftNestedScopesImpl[T](scope: RewrittenScope[T])(using ctx: LifterCtxNew): LifterResult[T] =
    val node = scope.node
    
    // Add the symbols map of the current scope
    // Note: this will be reset to the original value in liftNestedScopes
    ctx.symbolsMap ++= scope.symbolsMap
    ctx.capturesMap ++= scope.capturePaths
    ctx.defnsMap ++= scope.defnPaths
    
    // Unliftable definitions are rewritten in place when traversing the block.
    val lifted = node.children.iterator.map(n => ctx.rewrittenScopes(n.obj.toInfo))
      .collect { case s: LiftedScope[?] => s }.toList
    
    val LifterResult(rewrittenObj, extraDefns) = scope.rewrite
    val (res1, res2) = lifted.map(rewriteScope).unzip
    val defns = res1 ++ res2.flatten ++ extraDefns
    LifterResult(rewrittenObj, defns)
    
  inline def runAndPreserveCtx[T](thunk: => T)(using ctx: LifterCtxNew): T =
    val curSyms = ctx.symbolsMap
    val curCaptures = ctx.capturesMap
    val curDefns = ctx.defnsMap
    val ret = thunk
    ctx.symbolsMap = curSyms
    ctx.capturesMap = curCaptures
    ctx.defnsMap = curDefns
    ret

  def liftNestedScopes[T](r: RewrittenScope[T])(using ctx: LifterCtxNew): LifterResult[T] = runAndPreserveCtx:
    if r.node.isLifted then
      ctx.symbolsMap = Map.empty
      ctx.capturesMap = Map.empty
      ctx.defnsMap = Map.empty
    liftNestedScopesImpl(r)
  
  // entry point
  given ignoredScopes: IgnoredScopes = IgnoredScopes(N)
  private val initialScopes = ScopeData(input)
  ignoredScopes.ignored = S(unliftable(initialScopes))
    
  private val patterns = ScopedClassPatterns(input, initialScopes)
  private val topLevelBlk = patterns.transform
  val data = if topLevelBlk is input then initialScopes else ScopeData(topLevelBlk)
  val usedVars = UsedVarAnalyzer(topLevelBlk, data, cls => patterns.identityOf(cls).map(_.key))
  
  def transform =
    given ctx: LifterCtxNew = new LifterCtxNew
    val root = data.root
    
    // A function can construct a member of a class defined later in the
    // block. Plan every signature before rewriting any calls.
    root.allChildNodes.foreach: node =>
      if node isnt root then
        val rewritten = createRewritten(node)
        ctx.rewrittenScopes.put(node.obj.toInfo, rewritten)
        rewritten match
          case l: LiftedScope[?] => ctx.liftedScopes.put(l.obj.sym, l)
          case _ => ()
    
    val topLevelRewriter = new BlockRewriter(N)
    
    val (syms, top) = root.obj.contents match
      case Scoped(syms, body) =>
        (syms.toSet, body)
      case b => (Set.empty, b)
    
    val transformed = topLevelRewriter.rewrite(top)
    val lifted = topLevelRewriter.extraDefns.toList
    val newSyms = syms ++ lifted.iterator.map(_.sym)
    // The lifted definitions come first in the program, before the statements that use them. The
    // definition of a class reads its parent, though, and a parent that a top-level statement of this
    // program defines does not exist before that statement. A lifted class with such a parent is defined
    // right after that statement, and so is a lifted class whose parent is a lifted class defined there.
    // A parent that this program does not define (an imported class, for instance) exists from the start
    // of the program.
    // FIXME: The statement that defines the parent can itself run code that uses the lifted class. A
    // companion module can call a function that instantiates the class, which is not
    // defined at that point. The definition of the lifted class belongs inside the definition of the
    // parent, between the creation of the parent class and the execution of that body.
    // See [test:lifted-subclass-in-parent-initializer].
    //  * The fix is to refactor module initialization so it can be separated from the class' static block
    //  * (see branch `LPTK/module-init-ctors`)
    // FIXME: A parent that is a member of a module is defined by a statement of the module's body, where
    // `placer` does not look for it. A lifted class with such a parent is defined at the start of the
    // program, before the module. See [test:lifted-subclass-of-module-member].
    val liftedClasses: Map[Symbol, ClsLikeDefn] = lifted.iterator.collect:
        case cls: ClsLikeDefn => cls.isym -> cls
      .toMap
    // A lifted member and a subclass in another method can be collected
    // in either order. Visit each parent chain once, parent first, retaining
    // the existing order for definitions without a dependency.
    val ordered = ListBuffer.empty[Defn]
    val ancestors = MutMap.empty[Symbol, Opt[Symbol]]
    val following = MutMap.empty[Symbol, ListBuffer[ClsLikeDefn]]
    def parentOf(cls: ClsLikeDefn): Opt[Symbol] =
      cls.parentPath.collect { case ParentDefn(parent) => parent }
    lifted.reverseIterator.foreach:
      case cls: ClsLikeDefn =>
        var chain = List.empty[ClsLikeDefn]
        var next: Opt[ClsLikeDefn] = S(cls)
        var ancestor: Opt[Symbol] = N
        while next.isDefined && !ancestors.contains(next.get.isym) do
          val current = next.get
          ancestors(current.isym) = N
          chain = current :: chain
          ancestor = parentOf(current)
          next = ancestor.flatMap(liftedClasses.get)
        next.foreach(p => ancestor = ancestors(p.isym))
        chain.foreach: current =>
          ancestors(current.isym) = ancestor
          ordered += current
          ancestor.foreach(a => following.getOrElseUpdate(a, ListBuffer.empty) += current)
      case other => ordered += other
    val placed: MutSet[Symbol] = MutSet.empty
    val placer = new BlockTransformerShallow(SymbolSubst.Id):
      override def applyBlock(b: Block): Block = b match
        case Define(parent: ClsLikeDefn, rest) if following.contains(parent.isym) =>
          val subclasses = following(parent.isym)
          placed ++= subclasses.iterator.map(_.sym)
          Define(parent, subclasses.foldRight(applyBlock(rest))(Define(_, _)))
        case _ => super.applyBlock(b)
    val withSubclasses = if following.isEmpty then transformed else placer.applyBlock(transformed)
    val withDefns = ordered.foldRight(withSubclasses):
      case (d, acc) => if placed.contains(d.sym) then acc else Define(d, acc)
    Scoped(newSyms, withDefns)
