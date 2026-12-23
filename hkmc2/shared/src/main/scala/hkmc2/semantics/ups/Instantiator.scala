package hkmc2
package semantics
package ups

import hkmc2.utils.*, shorthands.*
import Elaborator.{Ctx, State, ctx}
import Message.MessageContext, ucs.{TermSynthesizer, error, safeRef}
import semantics.Pattern as SP, Pattern.*
import syntax.Tree, Tree.{Ident, StrLit}
import collection.mutable.{Map as MutMap, Queue as MutQueue}
import collection.immutable.BitSet
import scala.annotation.tailrec
import utils.TL
import scala.collection.immutable.SeqMap

object Instantiator:
  /** A pattern argument can also appear as a value in a guard or transformation.
    * Materialize its runtime matcher only if such a reference needs it.
    */
  final class Argument(val pattern: Pat, matcher: => Term):
    lazy val value: Term = matcher
  type Subst = Map[VarSymbol, Argument]

  /** What a use of a pattern tells about one of the places that the definition of the
    * pattern can read values from: the class, object or module that owns the pattern, or
    * one of those around this owner. A copy of the definition at the use has to read the
    * same values as the definition.
    */
  enum Enclosing:
    /** The pattern, as the use reaches it, belongs to `instance`. */
    case Selected(instance: Term)
    /** The use reaches the pattern the way the code next to the definition does: by the
      * name that the enclosing scope gives it, or through `this`. The copy then reads
      * this place as the definition does.
      */
    case Own
    /** The use does not tell: it takes the pattern from a value, such as a variable. */
    case Unknown

  /** What a use of a pattern lacks for a copy of the definition to read the values that
    * the definition reads.
    */
  enum Missing:
    /** The definition reads the members of `owner`, whose instance the use does not tell. */
    case Instance(owner: InnerSymbol)
    /** The definition reads `variable`, which a function, a block or a pattern around the
      * definition binds once per run. The use does not tell which run the pattern comes
      * from.
      */
    case Variable(variable: Term)

class Instantiator(splitCompiler: SplitCompiler, stringPosition: Bool, expand: Opt[SP])(using codegen.Erasure)(using tl: TL)(using Ctx, State, Raise, Config) extends TermSynthesizer:
  import tl.*
  private val budget = new PatternCompilationBudget
  
  /** Each declaration, receiver and list of pattern arguments determines
    * one substituted body. A pending instantiation has no body yet.
    */
  val progress: MutMap[Instantiation, Opt[Pat]] = MutMap.empty
  
  /** We instantiate patterns in a breadth-first manner. The queue contains all
   *  patterns that need to be instantiated. */
  private val worklist = MutQueue.empty[(Instantiation, Ls[Instantiator.Argument])]

  // Term identity participates in matcher equality. Reuse the same closure when
  // recursive calls supply the same arguments to the same source expression.
  private val closures = MutMap.empty[(Term, Ls[(VarSymbol, Pat)]), Term]

  // Clone once per selection, before substituting pattern arguments. A
  // recursive call passing a fixed transform must reuse its term identity
  // across specializations or every call will create another specialization.
  private val copiedBodies = MutMap.empty[(PatternSymbol, Instantiator.Enclosing), Instantiator.Missing \/ SP]

  // A specialization compares its receiver by identity, as terms compare. Each copy of a
  // body has its own terms for the receivers that it names. A pattern that reaches itself
  // through such a name, as in `object Tree { pattern Node = Leaf | Box(Tree.Node) }`,
  // would get another specialization and another copy of its body at every round, until
  // the specialization limit. One term therefore represents all the receivers that are
  // the same path: the first one that this instantiator meets.
  private val receivers = MutMap.empty[Ls[Symbol | Str], Term]

  /** The references and selections that make up a receiver, from its last selection back
    * to the reference that the path starts with. A selection contributes its name and the
    * members that resolution found for it. A receiver of another form has no path.
    */
  private def receiverPath(receiver: Term): Opt[Ls[Symbol | Str]] = receiver.withoutCaptures match
    case Term.SimpleRef(sym) => S(sym :: Nil)
    case Term.MemberRef(sym) => S(sym :: Nil)
    case Term.SelfRef(sym) => S(sym :: Nil)
    case sel @ Term.NewSel(prefix, id, N) if sel.tupleIndex.isEmpty =>
      receiverPath(prefix).map(id.name :: sel.resolvedMembers ::: _)
    case _ => N

  /** The term that a reference selects its member from: the prefix of a selection, or
    * the prefix that resolution found for a name written without one.
    */
  private def selectionPrefix(reference: Term): Opt[Term] = reference.classHead match
    case sel: Term.NewSel => S(sel.prefix.withoutCaptures)
    case ref: Term.UnresolvedRef => ref.resolvedMembers.headOption.map(_._1.withoutCaptures)
    case _ => N

  /** What the use `target` of the pattern `symbol` tells about the place next to the
    * definition that the definition can read values from (see `Instantiator.Enclosing`):
    * the instance of the class, object or module that owns the pattern, or the run of the
    * function or block that declares a pattern without an owner.
    *
    * Outside the body of its owner, the definition has no other way to name the instance
    * that the use selects, which for an object can be an instance of a subclass of its
    * class. A use by the name that the declaring scope gives the pattern is `Own`. So is
    * every use of a pattern that the program has one instance of: a pattern of a module
    * that `SplitCompiler.ownerPath` names, or one that the top level declares.
    */
  private def enclosing(symbol: PatternSymbol, target: Term): Instantiator.Enclosing =
    import Instantiator.Enclosing.*, Elaborator.OuterCtx
    symbol.defn match
      // The references of the legacy resolver do not record what they select from.
      case S(defn) if splitCompiler.newResolution => target.withoutCaptures match
        // The name that the declaring scope gives the pattern.
        case Term.MemberRef(member) if member is defn.bsym => Own
        case _ => defn.owner match
          case S(owner: (ClassSymbol | ModuleOrObjectSymbol)) =>
            if splitCompiler.ownerPath(owner).isDefined then Own
            else selectionPrefix(target) match
              // An implicit self call shares the entry of the enclosing definition.
              case S(Term.SelfRef(self)) if self is owner => Own
              case S(other) => Selected(receiverPath(other).fold(other)(receivers.getOrElseUpdate(_, other)))
              case N => Unknown
          // The body of a pattern declares this pattern, and names it for each of its runs.
          case S(_: PatternSymbol) => Own
          case N => defn.path.outer match
            case OuterCtx.LocalScope(_, true) => Own
            case _ => Unknown
      case _ => Own

  /** What the use that reaches `defn` as `start` (see `enclosing`) tells about all the
    * places around the definition that its body can read values from. `defn.path` lists
    * these places, from the scope that declares the pattern to the top level. The result
    * has two parts.
    *
    * The first part lists each class, object or module on the way whose instance a copy
    * of the body has to name, innermost first, with what the use tells about this
    * instance. An object or a module declared in a class or in an object belongs to the
    * instance that a selection takes it from: `other` for `other.Inner`. Resolution writes
    * this selection for a name that has none in the source, as `this.Inner` for `Inner`.
    * A receiver of another form does not tell, such as a variable that holds the object,
    * or an instance of a class declared in a class.
    *
    * The second part is about the functions, blocks and patterns on the way. Each run of
    * one of these binds its variables anew. A use shares the run that made an object or a
    * module when it names the binding that the run declares, and the run around the body
    * of a class, an object or a module when it lies in this body. An instance that a
    * variable holds can come from any run. The set holds a number for each run that the
    * use does not share: how many resolution boundaries (see
    * `OuterCtx.resolutionBoundary`) lie between the definition and the variables of this
    * run, which is how `foreignRead` finds the references to them.
    */
  private def surroundings(defn: PatternDef, start: Instantiator.Enclosing)
      : (Ls[(InnerSymbol, Instantiator.Enclosing)], BitSet) =
    import Instantiator.Enclosing.*, Elaborator.OuterCtx
    val owners = Ls.newBuilder[(InnerSymbol, Instantiator.Enclosing)]
    var foreign = BitSet.empty
    // `expected` is the owner that the definitions record for `scope`, when `scope` is the
    // body of an owner. A copy of a definition keeps the scopes of its source, which hold
    // the symbols of the source, and the references of its body use the symbols that the
    // copies of its owners have.
    @tailrec def loop(scope: SrcScope, expected: Opt[InnerSymbol], state: Instantiator.Enclosing, crossed: Int): Unit =
      def run: Instantiator.Enclosing =
        if state is Own then Own
        else
          foreign += crossed
          Unknown
      val outside: Opt[(Opt[InnerSymbol], Instantiator.Enclosing)] = scope.outer match
        case OuterCtx.LocalScope(_, true) => N
        case OuterCtx.InnerScope(declared) => expected.getOrElse(declared) match
          // A pattern matches each input in a run of its own, as a function runs for each call.
          case pattern: PatternSymbol => S((pattern.defn.flatMap(_.owner), run))
          // The program has one instance of this module and of the modules around it.
          case owner: ModuleOrObjectSymbol if splitCompiler.ownerPath(owner).isDefined => N
          case owner: (ClassSymbol | ModuleOrObjectSymbol) =>
            owners += owner -> state
            val around = state match
              case Own => Own
              // The use lies in the body of the owner.
              case Selected(Term.SelfRef(self)) if self is owner => Own
              case Selected(selection) => owner match
                case owner: ModuleOrObjectSymbol => selection.classHead match
                  // The name that the declaring scope gives the object or the module.
                  case Term.MemberRef(member) if owner.bms.exists(_ is member) => Own
                  // A dynamic target can be a member of another class with the same name.
                  case sel: Term.NewSel if !sel.hasDynamicTarget && sel.resolvedSym.exists(_ is owner) =>
                    selectionPrefix(sel).fold(Unknown)(Selected(_))
                  case ref: Term.UnresolvedRef if ref.resolvedSym.exists(_ is owner) =>
                    selectionPrefix(ref).fold(Unknown)(Selected(_))
                  case _ => Unknown
                // An instance of a class can come from anywhere.
                case _: ClassSymbol => Unknown
              case Unknown => Unknown
            S((owner.asDefnSym.defn.flatMap(_.owner), around))
        case _: (OuterCtx.Function | OuterCtx.NonReturnContext | OuterCtx.LambdaOrHandlerBlock.type | OuterCtx.LocalScope) =>
          softAssert(expected.isEmpty,
            s"The owner of a definition around pattern '${defn.sym.nme}' does not declare it directly")
          S((N, run))
      outside match
        case S((expected, state)) => scope.parent match
          case S(parent) =>
            loop(parent, expected, state, if scope.outer.resolutionBoundary.isDefined then crossed + 1 else crossed)
          case N => ()
        case N => ()
    loop(defn.path, defn.owner, start, 0)
    (owners.result(), foreign)

  /** A reference in the body of `defn` to a variable of a run that the use does not share
    * with the definition, if there is one. `foreign` tells these runs and `owners` the
    * classes, objects and modules around the definition (see `surroundings`). A copy of
    * the body at the use would read the variable of the same name that the use can see,
    * or none.
    */
  private def foreignRead(defn: PatternDef, owners: Ls[(InnerSymbol, Instantiator.Enclosing)], foreign: BitSet)
      : Opt[Term] =
    // The owner whose member a reference reads through `this`, if it reads one.
    def instanceOf(term: Term): Opt[ThisSymbol] = term match
      case Term.SelfRef(owner) => S(owner)
      case sel: Term.NewSel => instanceOf(sel.prefix)
      case Term.Capture(base, _) => instanceOf(base)
      case _ => N
    // Elaboration wraps a reference in one `Capture` per resolution boundary between the
    // reference and its binding, with the boundary nearest to the reference outermost.
    // The pattern is such a boundary. The wrappers inside the one of the pattern count
    // the boundaries around the definition that the reference leaves, whatever symbols
    // these boundaries have.
    @tailrec def binding(term: Term, left: Opt[Int]): (Term, Opt[Int]) = term match
      case Term.Capture(base, thru) => binding(base, left match
        case S(count) => S(count + 1)
        case N => if thru is defn.sym then S(0) else N)
      case base => (base, left)
    def find(statement: Statement): Opt[Term] = statement match
      case capture: Term.Capture =>
        val (base, left) = binding(capture, N)
        val read = left.flatMap: count =>
          instanceOf(base) match
            case S(owner) =>
              // `copiedBody` finds the instance of this owner by its symbol. The scopes
              // give the symbols of the owners that lie beyond a run, and a copy of a
              // definition keeps the scopes of its source (see `Cloner`). An owner that
              // the body names by another symbol would keep its `this` at the use.
              softAssert(foreign.headOption.forall(count < _) || splitCompiler.ownerPath(owner).isDefined ||
                  owners.exists(_._1 is owner),
                s"The scopes around pattern '${defn.sym.nme}' do not list its enclosing '${owner.nme}'")
              N
            case N => if foreign(count) then S(base) else N
        read.orElse(base.subStatements.iterator.map(find).collectFirst { case S(read) => read })
      case _ => statement.subStatements.iterator.map(find).collectFirst { case S(read) => read }
    defn.pattern.subTerms.iterator.map(find).collectFirst { case S(read) => read }

  /** A copy of the body of `defn` for a use that reaches the pattern as `start` (see
    * `enclosing`). The body refers to its owner and to the owners around it as `this`.
    * The copy reads their members from the instances that the use tells (see
    * `surroundings`), or from their paths (see `SplitCompiler.ownerPath`). The result
    * tells what is missing when the use does not tell where the copy can read a value
    * that the definition reads.
    */
  private def copiedBody(defn: PatternDef, start: Instantiator.Enclosing): Instantiator.Missing \/ SP =
    import Instantiator.Enclosing.*
    val (owners, foreign) = surroundings(defn, start)
    (if foreign.isEmpty then N else foreignRead(defn, owners, foreign)) match
      case S(variable) => L(Instantiator.Missing.Variable(variable))
      case N if owners.isEmpty => R(splitCompiler.portableBody(defn))
      case N =>
        var unknown: Opt[InnerSymbol] = N
        val substitution = new SymbolSubst:
          override def receiverFor(symbol: ThisSymbol): Opt[Term] =
            splitCompiler.ownerPath(symbol).orElse:
              owners.find(_._1 is symbol) match
                case S((_, Selected(instance))) => S(instance)
                case S((owner, Unknown)) =>
                  if unknown.isEmpty then unknown = S(owner)
                  N
                // The use lies in the body of this owner, or the body of the pattern
                // declares the owner.
                case S((_, Own)) | N => N
        val body = Cloner(substitution).pattern(defn.pattern)
        unknown.map(Instantiator.Missing.Instance(_)).toLeft(body)

  /** Close a term over the pattern parameters it reads, including references
    * inside local functions. The matcher compiler clones the block together
    * with the body so each use gets fresh local symbols.
    */
  private def close(term: Term)(using subst: Instantiator.Subst): Term =
    if subst.isEmpty then term
    else
      val used = collection.mutable.LinkedHashSet.empty[VarSymbol]
      SplitCompiler.foreachReference(Iterator.single(term)): (symbol, _) =>
        symbol match
          case parameter: VarSymbol if subst.contains(parameter) => used += parameter
          case _ => ()
      if used.isEmpty then term
      else
        val key = used.iterator.map(sym => sym -> subst(sym).pattern).toList
        closures.getOrElseUpdate((term, key), {
          val bindings = used.iterator.flatMap: sym =>
            Iterator(LetDecl(sym, Nil)(N), DefineVar(sym, subst(sym).value)(N))
          Term.Blk(bindings.toList, term).withLocOf(term)
        })
  
  // All specializations of a structure share the same source decision.
  private val reconstruction = MutMap.empty[Identity[SP], Bool]
  private def rebuild(pattern: SP): Bool =
    reconstruction.getOrElseUpdate(Identity(pattern), !PatternAnalysis.preservesOriginalScrutinee(pattern))

  /** Select the pattern bindings that the guard reads. A Boolean
    * matcher may skip transformations supplying all other bindings.
    */
  private def guardInputs(pattern: SP, guard: Term): Ls[VarSymbol] =
    val candidates = pattern.variables.symbols
    if candidates.isEmpty then Nil
    else
      val used = SplitCompiler.referencedSymbols(Iterator.single(guard))
      candidates.filter(used.contains)

  /** Instantiate an anonymous pattern. The instantiated pattern binds the variables in `exported`, which are
    * bindings of `pattern`, and no other variable of `pattern`.
    */
  def apply(pattern: SP, exported: Iterator[SP.Binding]): (Pat, Context) = scoped("ucs:instantiation"):
    if PatternAnalysis.hasGrowingRecursion(Iterator.single(pattern), skipSpecialization, pattern.toLoc) then (Never, new Context(Map.empty))
    else
      val entryPoint = inScope(pattern, exported)(using Map.empty)
      (entryPoint, runInstantiationLoop)
  
  /** Expand calls inside one string sequence after substituting its pattern
    * arguments. The automaton needs the definitions to choose a split.
    * Other uses of the same name or parameter can keep calling its matcher.
    */
  def stringRegion(root: Pat)(using outer: Context): (Pat, Context) =
    softAssert(stringPosition, "A string region needs string instantiation")
    val calls = collection.mutable.ArrayBuffer.empty[SP.Constructor]
    def visit(p: Pat): Pat = p.map:
      case Concat(parts) => Concat(parts.map(visit))
      case ref @ Synonym(inst) =>
        // Mark the instance before visiting its body. Recursive sequences
        // refer back to this same instance, including through arguments.
        if !progress.contains(inst) then
          budget.newSpecialization(progress.size)
          progress(inst) = N
          val body = outer.get(inst)
          budget.visit(body)
          progress(inst) = S(visit(body))
        ref
      case RuntimeCall(ctor: SP.Constructor) =>
        // A call to unapply would commit to a single split. Only
        // parameterless calls can be opaque, so no substitution is needed.
        calls += ctor
        inScope(ctor, Iterator.empty)(using Map.empty)
      case other => other
    budget.visit(root)
    val sequence = visit(root)
    // The enclosing matcher stopped at these calls. Check their shared
    // graph once before instantiating any of the queued bodies.
    if calls.nonEmpty && PatternAnalysis.hasGrowingRecursion(calls.iterator, nonStringLeaf, root.diagnosticLoc)
    then (Never, new Context(Map.empty))
    else (sequence, runInstantiationLoop)

  /** Instantiate the steps and final alternatives of a fixed point under
    * the same pattern arguments. Aliases do not escape these matches.
    */
  def fixedPoint(groups: Ls[Ls[SP]], arguments: Ls[(Param, SP)]): (Ls[Ls[Pat]], Context) =
    val subst = arguments.iterator.map: (param, arg) =>
      val p = inScope(arg, Iterator.empty)(using Map.empty)
      param.sym -> new Instantiator.Argument(p, splitCompiler.compileAnonymousPattern(arg))
    .toMap
    val patterns = groups.map(_.map(p => inScope(p, Iterator.empty)(using subst)))
    (patterns, runInstantiationLoop)

  /** Give a parameterless definition the same entry as its recursive
    * references, so one matcher can handle the root and its children.
    */
  def named(name: PatternSymbol): (Pat, Context) = scoped("ucs:instantiation"):
    val key = Instantiation(name, Nil, Instantiator.Enclosing.Own)(name.toLoc)
    (Synonym(schedule(key, Nil)), runInstantiationLoop)

  private def callMatcher(ctor: SP.Constructor, symbol: PatternSymbol): Bool =
    !stringPosition && splitCompiler.newResolution && !expand.exists(_ is ctor) &&
      PatternAnalysis.ordinaryCall(symbol, ctor.arguments, explicit = expand.isDefined)

  // A separate matcher owns its own recursion. The growth check must
  // follow exactly the definitions that this instantiation expands.
  private def skipSpecialization(pattern: SP): Bool = pattern match
    case ctor @ SP.Constructor(target, _) if !stringPosition =>
      target.resolvedSym.flatMap(_.asPat).exists(callMatcher(ctor, _))
    case _ => nonStringLeaf(pattern)

  /** Whether this leaf cannot match the input of a string region. */
  private def nonStringLeaf(pattern: SP): Bool = stringPosition && (pattern match
    case SP.Range(lower, upper, _) =>
      !(lower.isInstanceOf[StrLit] && upper.isInstanceOf[StrLit])
    case _: (SP.Tuple | SP.Record) => true
    case SP.Constructor(target, _) => target.resolvedSym.flatMap(_.asClsLike) match
      case S(symbol: ClassSymbol) => !(symbol is ctx.builtins.Str)
      case S(_: ModuleOrObjectSymbol) => true
      case _ => false
    case _ => false)

  /** Run the loop to recursively instantiate needed patterns. */
  private def runInstantiationLoop: Context =
    while worklist.nonEmpty do
      val (instantiation, arguments) = worklist.dequeue()
      val defn = instantiation.symbol.defn.get
      // Check if the number of pattern parameters and pattern arguments match.
      if defn.patternParams.size != instantiation.arguments.size then
        val parameterCount = "pattern parameter" countBy defn.patternParams.size
        val argumentCount = "pattern argument" countBy instantiation.arguments.size
        error(msg"Pattern `${instantiation.symbol.nme}` has $parameterCount." -> Loc(defn.patternParams),
          msg"But $argumentCount were provided." -> instantiation.toLoc)
        // The entire pattern will not be instantiated. Use never instead.
        progress += (instantiation -> S(Pattern.Never))
      else
        val subst = defn.patternParams.lazyZip(arguments).map((param, arg) => param.sym -> arg).toMap
        log("Instantiating " + instantiation.showDbg)
        // Bind free references to the selected instance, including in
        // recursive calls and delayed transforms. Cloning also freshens
        // aliases, so the extraction projection must use their new symbols.
        val source = instantiation.enclosing match
          case Instantiator.Enclosing.Own => R(splitCompiler.portableBody(defn))
          case enclosing =>
            copiedBodies.getOrElseUpdate((instantiation.symbol, enclosing), copiedBody(defn, enclosing))
        source match
          case L(missing) =>
            // A use without arguments calls the matcher of such a pattern, which reads
            // these values where the pattern is taken from at run time. A copy of the
            // definition has to name them at the use.
            val name = instantiation.symbol.nme
            val reason = missing match
              case Instantiator.Missing.Instance(around) =>
                // The selections that lead from an instance of `around` to the pattern,
                // when only objects and modules lie between them.
                def selections(inner: Opt[InnerSymbol], names: Ls[Str]): Opt[Ls[Str]] = inner match
                  case S(inner) if inner is around => S(names)
                  case S(inner: ModuleOrObjectSymbol) => selections(inner.defn.flatMap(_.owner), inner.nme :: names)
                  case _ => N
                msg"The definition reads the members of `${around.nme}`, and the use does not tell which instance of `${around.nme}` the pattern belongs to." -> around.toLoc ::
                  selections(defn.owner, name :: Nil).map: names =>
                    msg"Select the pattern through that instance, as in `x.${names.mkString(".")}`." -> N
                  .toList
              case Instantiator.Missing.Variable(variable) =>
                val read = variable match
                  case Term.SimpleRef(symbol) => s"`${symbol.nme}`"
                  case Term.MemberRef(symbol) => s"`${symbol.nme}`"
                  case _ => "a local definition"
                msg"The definition reads ${read}, which each call of the enclosing function defines anew." -> variable.toLoc ::
                  msg"The use does not tell which of these calls the pattern comes from." -> N :: Nil
            error(msg"Pattern compilation cannot copy the definition of `${name}` to this use." -> instantiation.toLoc :: reason*)
            progress += (instantiation -> S(Pattern.Never))
          case R(source) =>
            val exported = defn.extractionParams.map: param =>
              source.variables.varMap.get(param.sym.name)
            val body = inScope(source, exported.iterator.flatten)(using subst)
            // Extraction parameters select the declared bindings even when the
            // caller omits the extraction arguments. Keep this projection inside
            // the synonym so enclosing patterns see its output at every use.
            val instantiated = defn.extractionParams match
              case Nil => body
              case params =>
                val bindings = params.lazyZip(exported).map: (param, binding) =>
                  binding.fold(param.sym)(_.symbol) -> VarSymbol(param.sym.id, erasedType = N, mut = false)
                val output = bindings match
                  case (_, sole) :: Nil => sole.safeRef
                  case several => tup(several.map(_._2.safeRef))
                Extract(body, bindings, output)
            log(dbg"Instantiated ${instantiation.showDbg}\n" +
              s"arity = ${instantiation.symbol.defn.get.patternParams.size}\n" +
              s"arguments = ${instantiation.arguments.iterator.map(_.showDbg).mkString(", ")}\n" +
              s"instantiated = ${instantiated.showDbg}")
            // Add the instantiated pattern to the progress map.
            progress += (instantiation -> S(instantiated))
    // Finally, return the synonym representing the entry point pattern and all
    // instantiated pattern definitions.
    val definitions = progress.view.mapValues:
      _.getOrElse(lastWords("The pattern is expected to be instantiated."))
    .toMap
    new Context(definitions)
  
  /** Add the instantiation to the queue if it has not been instantiated yet. */
  private def schedule(instantiation: Instantiation, arguments: Ls[Instantiator.Argument]): Instantiation =
    // Structural hashing expands shared argument DAGs. Bound its cost before
    // touching the map, even for finite but exponentially duplicated arguments.
    budget.spend(1)
    instantiation.arguments.foreach(budget.visit)
    if !progress.contains(instantiation) then
      budget.newSpecialization(progress.size)
      progress += (instantiation -> N)
      worklist.enqueue((instantiation, arguments))
    else
      log(dbg"Already instantiated ${instantiation.showDbg}")
    progress(instantiation)
    instantiation
  
  /** The matcher returns a record keyed by the names that escape this
    * scope. Project each contributing site to its final join before
    * specialization flattens disjunctions. Local aliases must not add
    * fields, even if an enclosing binding has the same name.
    */
  private def inScope(pattern: SP, exported: Iterator[SP.Binding])(using subst: Instantiator.Subst): Pat =
    val outputs = exported.flatMap: binding =>
      binding.aliases.map(alias => alias.symbol -> binding.symbol)
    loop(pattern)(using subst, outputs.toMap)

  /** Select the bindings needed by a guard or transformation in pattern order.
    * Index the reads once so a wide pattern that uses every binding takes linear time.
    */
  private def readBindings(pattern: SP, reads: Iterator[VarSymbol]): Iterator[SP.Binding] =
    val symbols = reads.toSet
    pattern.variables.varMap.valuesIterator.filter(binding => symbols.contains(binding.symbol))

  private def loop(pattern: SP)(using subst: Instantiator.Subst, outputs: Map[VarSymbol, VarSymbol]): Pat =
    budget.spend(1)
    if nonStringLeaf(pattern) then Never else pattern match
    // A term can denote a local variable whose value is a constructor.
    // Match the class selected by resolution while keeping the source path.
    case ctor @ SP.Constructor(target, arguments) =>
      (if splitCompiler.newResolution then splitCompiler.resolvedConstructor(ctor) else target.resolvedSym) match
      // Look up the corresponding pattern from the substitution.
      case S(symbol: VarSymbol) =>
        splitCompiler.validatePatternParameter[Pat](target, symbol, arguments, pattern.toLoc, Never):
          subst.get(symbol).fold[Pat](RuntimeCall(symbol))(_.pattern)
      // Recursively instantiate the arguments of constructor patterns.
      case S(symbol) => symbol.asClsLike match
        case S(symbol: ClassSymbol) =>
          val head = ClassLikeHead(symbol, ctor.classOperand)
          val keyedArguments = symbol.defn.get.paramsOpt match
            case S(ParamList(_, params, _)) => arguments match
              case S(arguments) =>
                if params.size != arguments.size then
                  error(msg"Class `${symbol.nme}` has ${params.size} parameters." -> Loc(params),
                    msg"But ${arguments.size} arguments were provided." -> Loc(arguments))
                S(params.iterator.zip(arguments).flatMap:
                  case (param, argument) if param.flags.isVal =>
                    // The names are not from the source and are retrieved from
                    // parameters in class definitions. Therefore, no `Loc`
                    // should be attached.
                    S(new Ident(param.sym.id.name) -> loop(argument))
                  case (param, argument) =>
                    error(msg"Parameter `${param.sym.nme}` is not accessible." -> param.toLoc)
                    N
                .to(SeqMap))
              case N => N // The class has parameters but no arguments are provided.
            case N => arguments match
              case N => N // No arguments are provided.
              case S(arguments) =>
                // Do not turn an invalid application such as Str("x") into
                // an unconditional class test after reporting the error.
                error(msg"Class `${symbol.nme}` has no parameters." -> Loc(arguments))
                return Never
          ClassLike(head, keyedArguments, rebuild(pattern))
        case S(symbol: ModuleOrObjectSymbol) =>
          val head = ClassLikeHead(symbol, target)
          arguments match
            case N => ()
            case S(arguments) => error(
              msg"`${symbol.nme}` is a module, thus it cannot have arguments." -> Loc(arguments))
          ClassLike(head, N, rebuild = false)
        case S(symbol: PatternSymbol) if callMatcher(ctor, symbol) =>
          RuntimeCall(ctor)
        case S(symbol: PatternSymbol) =>
          // TODO(after we defined the semantics of pattern parameters): We need
          // to partition the arguments into pattern arguments and extraction
          // arguments here.
          def argument(source: SP): Instantiator.Argument =
            // Forwarding must keep the original closure. In particular a
            // recursive call forwarding P must not define P in terms of itself.
            val forwarded = source match
              case SP.Constructor(target, N) => target.resolvedSym match
                case S(sym: VarSymbol) => subst.get(sym)
                case _ => N
              case _ => N
            forwarded.getOrElse:
              new Instantiator.Argument(loop(source), close(splitCompiler.compileAnonymousPattern(source)))
          val args = arguments.getOrElse(Nil).map(argument)
          val instantiation = Instantiation(symbol, args.map(_.pattern), enclosing(symbol, target))(pattern.toLoc)
          Synonym(schedule(instantiation, args))
        case N => lastWords(s"Expected target symbol to be a Class-like Symbol, got ${symbol.getClass.getSimpleName}")
      case N if splitCompiler.newResolution => Never // Resolution reported the error.
      case N => lastWords(s"Missing symbol for constructor pattern `${target.showAsTree}`")
    case SP.Composition(true, left, right) => loop(left) or loop(right)
    case SP.Composition(false, left, right) => loop(left) and loop(right)
    case SP.Negation(pattern) => Not(loop(pattern))
    case SP.Wildcard() => Wildcard
    case SP.Literal(literal) => Literal(literal)
    case SP.Range(StrLit(lower), StrLit(upper), rightInclusive) if lower.nonEmpty && upper.nonEmpty &&
        (stringPosition || lower.length > 1 || upper.length > 1) =>
      // Keep character classes compact, splitting supplementary code points into surrogate pairs.
      codePointRange(lower.codePointAt(0), upper.codePointAt(0), rightInclusive).withLocOf(pattern)
    case SP.Range(lower, upper, rightInclusive) =>
      // A range stays one node, which tests its domain and both bounds. Expanding it into the
      // literals that it contains would make the matcher as large as the range.
      rangeDomain(lower) match
        case S(domain) => Range(ClassLikeHead(domain, ref(domain)), lower, upper, rightInclusive)
        case N =>
          error(msg"Range patterns are not supported in pattern compilation." -> pattern.toLoc)
          Never
    case SP.Concatenation(left, right) =>
      // A nested concatenation keeps its grouping. The output of a sequence
      // is the left fold of its elements' outputs under JS `+`, which is not
      // associative across mixed operand types, so re-associating
      // `a ~ (b ~ c)` would change the value that a grouped sub-pattern
      // produces. Flattening after substitution would also give one
      // sub-pattern different values depending on whether a synonym
      // references it or a pattern argument supplies it.
      // `StringCompiler.build` recurses through nested `Concat`s.
      Concat(loop(left) :: loop(right) :: Nil).withLocOf(pattern)
    case SP.Tuple(leading, spread) =>
      val instantiatedSpread = spread.map:
        case (spreadKind, middle, trailing) =>
          (spreadKind, loop(middle), trailing.map(loop(_)))
      // A tuple pattern's location spans its brackets, which none of its sub-patterns covers.
      Tuple(leading.map(loop(_)), instantiatedSpread, rebuild(pattern)).withLocOf(pattern)
    case SP.Record(fields) =>
      val entries = fields.iterator.map((id, pattern) => (id, loop(pattern))).to(SeqMap)
      Record(entries, rebuild(pattern))
    case SP.Chain(first, second) =>
      error(msg"Pattern chaining is not supported in pattern compilation." -> pattern.toLoc)
      Never
    case alias @ SP.Alias(pattern, id) => outputs.get(alias.symbol) match
      case N => loop(pattern)
      case S(symbol) => Rename(loop(pattern), symbol)
    // Pattern arguments are accessible throughout the pattern. The variables of
    // `pattern` are visible only in the transformation, so the match computes
    // only those that it reads.
    case SP.Transform(pattern, parameters, transform) =>
      val used = SplitCompiler.transformParameters(parameters, transform)
      val exported = readBindings(pattern, used.iterator.map(_._1))
      Extract(inScope(pattern, exported), used, close(transform))
    case annotated: SP.Annotated =>
      splitCompiler.checkInstantiatedAnnotations(annotated)
      loop(annotated.pattern)
    case SP.Guarded(inner, guard) =>
      // Every site of a joined binding has the same destination. A guard
      // can also read bindings that do not escape its alternative.
      val exports = inner.variables.varMap.valuesIterator.flatMap: binding =>
        outputs.get(binding.first.symbol).map(binding.symbol -> _)
      .toList
      val inputs = guardInputs(inner, guard)
      // Only the guard and the enclosing pattern read the bindings of `inner`.
      val read = readBindings(inner, inputs.iterator ++ exports.iterator.map(_._1))
      Guarded(inScope(inner, read), inputs, exports, close(guard))
