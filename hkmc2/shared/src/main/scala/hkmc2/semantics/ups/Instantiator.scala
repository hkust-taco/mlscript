package hkmc2
package semantics
package ups

import hkmc2.utils.*, shorthands.*
import Elaborator.{Ctx, State, ctx}
import Message.MessageContext, ucs.{TermSynthesizer, error, safeRef}
import semantics.Pattern as SP, Pattern.*
import syntax.Tree, Tree.{Ident, StrLit}
import collection.mutable.{Map as MutMap, Queue as MutQueue}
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
    /** The pattern, as the use reaches it, belongs to `instance`, a term that a copy of
      * the definition can repeat wherever it reads a member (see `stable`).
      */
    case Selected(instance: Term)
    /** The pattern, as the use reaches it, belongs to the value of `receiver`, a term
      * that runs code of the program (see `stable`). The match has to evaluate it once,
      * as a call of the pattern does.
      */
    case Computed(receiver: Term)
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
    /** The use selects the pattern from `receiver`, which the match has to evaluate once
      * (see `Enclosing.Computed`).
      */
    case Receiver(receiver: Term)
    /** Only code in the defining file can name this member's private storage. */
    case PrivateMember(member: DefinitionSymbol[?])
    /** The definition lies in another file and reads `variable`, which that file declares
      * outside of the pattern. A file exports its members, and no variable.
      */
    case ForeignVariable(variable: Term.SimpleRef)

  /** The term that a reference selects its member from: the prefix of a selection, or
    * the prefix that resolution found for a name written without one.
    */
  private def selectionPrefix(reference: Term): Opt[Term] = reference.classHead match
    case sel: Term.NewSel => S(sel.prefix.withoutCaptures)
    case ref: Term.UnresolvedRef => ref.resolvedMembers.headOption.map(_._1.withoutCaptures)
    case _ => N

  /** Whether evaluating `receiver` runs no code of the program: it is `this`, a variable,
    * or a selection from such a receiver of an object, of a module or of a field. A call
    * does not qualify, nor does a member that a `fun` without parameters computes, which
    * can have effects and can give another object each time.
    *
    * A call of a pattern evaluates the expression that the use selects the pattern from
    * once. A copy of the definition evaluates it wherever it reads a member, and not at
    * all when it reads none, so it can only stand for a receiver that this function
    * accepts. A variable or a field can still change during a match, when a guard or a
    * transformation of this match assigns it. The language asks programs not to rely on
    * such effects (see "When Transformations Run" in `doc/reference.md`).
    */
  private def stable(receiver: Term): Bool =
    def stored(member: Symbol): Bool = member.asModOrObj.nonEmpty || member.asTrm.exists: term =>
      term.k match
        case _: syntax.ValLike => true
        case _ => false
    receiver.withoutCaptures match
      case _: (Term.SelfRef | Term.SimpleRef) => true
      case Term.MemberRef(member) => stored(member)
      case sel @ Term.NewSel(prefix, _, N) =>
        // A dynamic selection can find a member that a `fun` computes.
        sel.tupleIndex.isEmpty && !sel.hasDynamicTarget && sel.resolvedMembers.nonEmpty &&
          sel.resolvedMembers.forall(stored) && stable(prefix)
      case ref: Term.UnresolvedRef if ref.dynamicPrefixes.isEmpty => ref.resolvedMembers.distinct match
        case (prefix, member) :: Nil => stored(member) && stable(prefix)
        case _ => false
      case _ => false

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
  private[ups] def enclosing(symbol: PatternSymbol, target: Term, splitCompiler: SplitCompiler): Instantiator.Enclosing =
    import Instantiator.Enclosing.*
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
              case S(other) => if stable(other) then Selected(other) else Computed(other)
              case N => Unknown
          // The body of a pattern declares this pattern, and names it for each of its runs.
          case S(_: PatternSymbol) => Own
          case N => if defn.enclosing.isEmpty then Own else Unknown
      case _ => Own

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
    // A wildcard import such as `open M.{ * }` resolves `X` to the
    // same path as `M.X`. Only a unique, static selection identifies it.
    case ref: Term.UnresolvedRef if ref.dynamicPrefixes.isEmpty =>
      ref.resolvedMembers.distinct match
        case (prefix, member) :: Nil => receiverPath(prefix).map(ref.id.name :: member :: _)
        case _ => N
    case _ => N

  /** What a use tells about the place around `owner`, given that it tells `state` about
    * `owner` itself. A selection such as `other.Inner` names both the object `Inner` and
    * the instance that it belongs to. A variable that holds the object gives no name for
    * this instance, and neither does an instance of a class declared in a class.
    */
  private def outside(owner: ClassSymbol | ModuleOrObjectSymbol, state: Instantiator.Enclosing)
      : Instantiator.Enclosing =
    import Instantiator.Enclosing.*
    state match
      case Selected(Term.SelfRef(self)) if self is owner => Own
      case Selected(selection) if owner.isInstanceOf[ModuleOrObjectSymbol] =>
        selection.classHead match
          case Term.MemberRef(member) if owner.bms.exists(_ is member) => Own
          // A dynamic selection can resolve to a member of another class with the same name.
          case sel: Term.NewSel if !sel.hasDynamicTarget && sel.resolvedSym.exists(_ is owner) =>
            Instantiator.selectionPrefix(sel).fold(Unknown)(Selected(_))
          case ref: Term.UnresolvedRef if ref.resolvedSym.exists(_ is owner) =>
            Instantiator.selectionPrefix(ref).fold(Unknown)(Selected(_))
          case _ => Unknown
      case _ => Unknown

  /** Whether a use that reaches `symbol` as `receiver` can take the body that
    * `SplitCompiler.portableBody` gives, which every such use shares: the use reads each
    * place around the definition as the definition does, and lies in the same file.
    */
  private def portable(symbol: PatternSymbol, receiver: Instantiator.Enclosing): Bool =
    (receiver is Instantiator.Enclosing.Own) && (symbol.getState is State)

  /** The copy of the body of `defn` that the uses reaching the pattern as `receiver`
    * share, or what such a copy lacks (see `copiedBody`).
    */
  private def selectedBody(defn: PatternDef, receiver: Instantiator.Enclosing): Instantiator.Missing \/ SP =
    copiedBodies.getOrElseUpdate((defn.sym, receiver), copiedBody(defn, receiver))

  /** A copy of the body of `defn` for a use that reaches the pattern as `start` (see
    * `Instantiator.enclosing`). The body refers to its owner and to the owners around it as `this`.
    * The copy reads their members from the instances that the use tells (see
    * `outside`), or from their paths (see `SplitCompiler.ownerPath`). The result
    * tells what is missing when the use does not tell where the copy can read a value
    * that the definition reads.
    */
  private def copiedBody(defn: PatternDef, start: Instantiator.Enclosing): Instantiator.Missing \/ SP =
    import Instantiator.Enclosing.*
    start match
      // A copy would evaluate the receiver at each read of a member, and not at all
      // when the definition reads none.
      case Computed(receiver) => return L(Instantiator.Missing.Receiver(receiver))
      case _ => ()
    // A path to an imported module gives access to its public members.
    // Moving a transformation or guard can also move private accesses
    // that were legal in the defining file, and reads of the variables
    // of that file, which no other file can name.
    if defn.sym.getState isnt State then
      // Elaboration wraps a reference in one `Capture` per resolution boundary between
      // the reference and its binding, and a pattern is such a boundary. A variable
      // under the `Capture` of this pattern is one that the pattern does not bind.
      @tailrec def outerVariable(term: Term, leaves: Bool): Opt[Term.SimpleRef] = term match
        case Term.Capture(base, thru) => outerVariable(base, leaves || (thru is defn.sym))
        case ref @ Term.SimpleRef(variable: VarSymbol) if leaves && (variable.getState is defn.sym.getState) => S(ref)
        case _ => N
      def inaccessible(s: Statement): Opt[Instantiator.Missing] =
        val direct = s match
          case ref: NewResolvable =>
            ref.resolvedTargets.find(AccessPath.inaccessible).map(Instantiator.Missing.PrivateMember(_))
          case capture: Term.Capture =>
            outerVariable(capture, leaves = false).map(Instantiator.Missing.ForeignVariable(_))
          case _ => N
        direct.orElse(s.subStatements.iterator.map(inaccessible).collectFirst { case S(missing) => missing })
      defn.pattern.subTerms.iterator.map(inaccessible).collectFirst { case S(missing) => missing } match
        case S(missing) => return L(missing)
        case N => ()
    if start is Own then return R(splitCompiler.portableBody(defn))
    val owners = Ls.newBuilder[(InnerSymbol, Instantiator.Enclosing)]
    @tailrec def follow(path: Ls[PatternDef.Enclosing], state: Instantiator.Enclosing): Opt[Term] =
      if state is Own then N else path match
        case Nil => N
        case (owner: (ClassSymbol | ModuleOrObjectSymbol)) :: rest =>
          if splitCompiler.ownerPath(owner).isDefined then N else
            owners += owner -> state
            follow(rest, outside(owner, state))
        case (ref: (Term.SimpleRef | Term.MemberRef)) :: _ => S(ref)
    follow(defn.enclosing, start) match
      case S(variable) => L(Instantiator.Missing.Variable(variable))
      case N =>
        val instances = owners.result()
        var unknown: Opt[InnerSymbol] = N
        val substitution = new SymbolSubst:
          override def receiverFor(symbol: ThisSymbol): Opt[Term] =
            splitCompiler.ownerPath(symbol).orElse:
              instances.find(_._1 is symbol) match
                case S((_, Selected(instance))) => S(instance)
                case S((owner, Unknown | Computed(_))) =>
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
      (entryPoint, runInstantiationLoop(S(pattern)))
  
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
        // A call to unapply would commit to a single split. Opaque
        // calls are independent of the enclosing specialization.
        calls += ctor
        inScope(ctor, Iterator.empty)(using Map.empty)
      case other => other
    budget.visit(root)
    val sequence = visit(root)
    // The enclosing matcher stopped at these calls. Check their shared
    // graph once before instantiating any of the queued bodies.
    if calls.nonEmpty && PatternAnalysis.hasGrowingRecursion(calls.iterator, nonStringLeaf, root.diagnosticLoc)
    then (Never, new Context(Map.empty))
    else (sequence, runInstantiationLoop(N))

  /** Instantiate the steps and final alternatives of a fixed point under
    * the same pattern arguments. Aliases do not escape these matches.
    */
  def fixedPoint(groups: Ls[Ls[SP]], arguments: Ls[(Param, SP)]): (Ls[Ls[Pat]], Context) =
    val subst = arguments.iterator.map: (param, arg) =>
      val p = inScope(arg, Iterator.empty)(using Map.empty)
      param.sym -> new Instantiator.Argument(p, splitCompiler.compileAnonymousPattern(arg))
    .toMap
    val patterns = groups.map(_.map(p => inScope(p, Iterator.empty)(using subst)))
    (patterns, runInstantiationLoop(N))

  /** Give a parameterless definition the same entry as its recursive
    * references, so one matcher can handle the root and its children.
    */
  def named(name: PatternSymbol): (Pat, Context) = scoped("ucs:instantiation"):
    val key = Instantiation(name, Nil, Instantiator.Enclosing.Own)(name.toLoc)
    (Synonym(schedule(key, Nil)), runInstantiationLoop(N))

  /** The receiver for a specialization, or none to call the matcher
    * on the original pattern object and keep its captured values there.
    */
  private def specialization(ctor: SP.Constructor, symbol: PatternSymbol): Opt[Instantiator.Enclosing] =
    val whole = !stringPosition && splitCompiler.newResolution
    if whole && !expand.exists(_ is ctor) &&
        PatternAnalysis.ordinaryCall(symbol, ctor.arguments, explicit = expand.isDefined) then return N
    val receiver = Instantiator.enclosing(symbol, ctor.target, splitCompiler) match
      case Instantiator.Enclosing.Selected(other) =>
        Instantiator.Enclosing.Selected(receiverPath(other).fold(other)(receivers.getOrElseUpdate(_, other)))
      case other => other
    // RuntimeCall passes the original arguments and returns one output.
    // It cannot substitute enclosing parameters or export bindings from
    // extraction subpatterns. A parametric string site would request
    // this same specialization again to choose a split.
    def closed = !SplitCompiler.referencedSymbols(ctor.subTerms).exists:
      case sym: VarSymbol => sym.decl.exists(_.isPatternConstructor)
      case _ => false
    if whole && !portable(symbol, receiver) && symbol.defn.exists: defn =>
      ctor.arguments.fold(0)(_.size) == defn.patternParams.size &&
        selectedBody(defn, receiver).isLeft && closed && !StringRegion.isParametricStringSite(symbol, ctor.arguments)
    then N else S(receiver)

  // A separate matcher owns its own recursion. The growth check must
  // follow exactly the definitions that this instantiation expands.
  private def skipSpecialization(pattern: SP): Bool = pattern match
    case ctor @ SP.Constructor(target, _) if !stringPosition =>
      target.resolvedSym.flatMap(_.asPat).exists(s => specialization(ctor, s).isEmpty)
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

  /** Instantiate pending calls. `entry` is the source pattern already expanded in the caller's scope, if any. */
  private def runInstantiationLoop(entry: Opt[SP]): Context =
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
        val source =
          if !portable(defn.sym, instantiation.enclosing) then selectedBody(defn, instantiation.enclosing)
          // The entry already has the right receiver for its own recursive calls.
          // Cloning it would give the string compiler a second binding slot and
          // action for the same step, preventing a single fold over the input.
          else if stringPosition && entry.exists(_ is defn.pattern) then R(defn.pattern)
          else R(splitCompiler.portableBody(defn))
        source match
          case L(missing) =>
            // A string sequence must choose its split jointly. A call
            // whose arguments need substitution also needs a copy.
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
              case Instantiator.Missing.Receiver(receiver) =>
                msg"A copy would evaluate this expression each time it reads a member of the object, where a call of the pattern evaluates it once." -> receiver.toLoc ::
                  msg"Hold the object in a `let` variable, and select the pattern from this variable." -> N :: Nil
              case Instantiator.Missing.PrivateMember(member) =>
                msg"The definition uses private member `${member.nme}` of another file." -> member.toLoc ::
                  msg"Call the pattern directly or define the enclosing match in that file." -> N :: Nil
              case Instantiator.Missing.ForeignVariable(variable) =>
                msg"The definition reads `${variable.sym.nme}`, a variable of another file." -> variable.toLoc ::
                  msg"Call the pattern directly or define the enclosing match in that file." -> N :: Nil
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
        case S(symbol: PatternSymbol) =>
          val receiver = specialization(ctor, symbol) match
            case N => return RuntimeCall(ctor)
            case S(value) => value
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
          val instantiation = Instantiation(symbol, args.map(_.pattern), receiver)(pattern.toLoc)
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
