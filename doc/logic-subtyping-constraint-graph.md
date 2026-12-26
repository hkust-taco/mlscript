# The logic-subtyping constraint graph

When the MLscript checker learns `L <: α`, it looks up the upper bounds of
`α` and propagates `L` through each one. An upper bound can be conditional.
For example, `(α <: ¬Int) ∨ (1 <: β)` says that admitting an integer as an
input makes `1` a possible result. Learning `0 <: α` forces `1 <: β`.
The solver can then remove the disjunction from the bounds of `α`.

Two indices answer different questions. The variable graph answers **what
must I check when this variable gets a new bound?** The reverse index of
fallbacks answers **which stored clauses became redundant when this fallback
became unconditional?** Both operate during inference, before a scheme is
generalized or its bounds are simplified for display.

## The reference algorithm

In *Effective Type Inference through Logic Subtyping*, a disjunction has a
subtyping head and a right-hand constraint, called its *tail*. Either side
suffices. A head involving an unknown variable can stay in the inferred
scheme. Different calls can then resolve the same disjunction differently.

The paper's “Constraint Solving” figure uses the state `⟨Σₕ, K | Ξ⟩`.
`Σₕ` is the append-only history of processed bounds, `Ξ` is the worklist,
and `K` contains every constraint that has entered the worklist, including
pending work. Initially the history is empty and both other components
contain the input. `Simp` normalizes and decomposes a constraint, `Skip`
recognizes a bound already in the history, and `Next` records a new bound and
enqueues its interactions with complementary bounds on the same variable.
For example, pairing `L <: α` with `(α <: U) ∨ D` yields `(L <: U) ∨ D`.

The paper defines `active_K(Σₕ)` by filtering out disjunctive bounds whose
tail is in `K`. This filters **all parents with that tail**. Their heads
can differ. The test is whether the tail has been scheduled, so retirement
can precede the result of solving it. The graph implementation changes how
the checker finds and removes those parents.

The Lean reference gives the following executable rules.

- **Propagation.** `NF.SolverGate.candidateTail` recognizes a canonical
  disjunctive bound. `inactive` tests membership of that tail in `seen`.
  `activeHistory` filters the history for closure. The executable `step?`
  uses `SelectiveClosure.close`, which checks candidate partners for a
  matching variable before testing their activity. An already inactive
  incoming bound emits no closure constraints.
- **Failure of a head.** Lean's `NF.simpSubOr` emits the tail for a
  decomposition error only when the right operand of the head passes
  `emOKRQ`. A stuck normalization or an ineligible decomposition error
  fails the check. Scala dispatches solver failures through the current
  `KCtx.err` method. In a `SuffixCtx` this selects the tail. Consequently
  the cases that call `err` under a suffix matter for correctness.
- **Scheme export.** The paper's `DefPlain` rule exports `active_K(Σₕ)`.
  In the accompanying Lean checkout, `inferCore` uses `schemeOutput`, which
  **also retains an inactive history entry if that bound was in the original
  input**. Such an entry remains inactive for propagation. Scala generalizes
  from its live graph and has no corresponding original-input exception.

For a completed reference run with `PredOK` inputs, the two exports admit
exactly the same substitutions **in every resolved use context**. Such a
context has a consistency witness and recursively decides its stored
predicates. The Lean theorem `SolverReconstruction.retained_holds_iff_active`
in `Research/Unused/SolvedSchemeExport.lean` fixes both the context and
the substitution in its equivalence. Its reverse direction reconstructs a
retired disjunction from the processed tail.

The distinction matters for ordinary subtyping in an unresolved context.
Lean's proof of typing a definition uses its exported bounds as assumptions
and derives the constraints emitted by its body. Retaining an original
disjunction lets that proof use it directly as a hypothesis. A closed
definition already distinguishes the two exports for this purpose.

```mlscript
let witness =
  fun helper(x) = a => b => [b, x, [a]].3
  helper(true)
```

The projection requests the absent fourth field. In the reference solver,
both exports give the same scheme for `helper`. Its use copies the clause
`'x <: ⊥ ∨ {0: 'a} <: ⊥ ∨ 'b <: ⊥`. The argument `true` forces the
solver to process its tail. The active export contains the residue
`'a <: ⊥ ∨ 'b <: ⊥`. Even with the other bounds on `'x` and the call
result, ordinary subtyping cannot derive the copied clause. The retained
export can. The proof is `FilteredExport.Closed.active_only_counterexample`
in `new/LogicSubtyping/Temp/FilteredExport/Closed.lean` (paper commit
`b050789f`). Whether a different typing derivation suffices remains open.
Scala also reduces the nested record's emptiness test. Its helper orders
the alternatives as `'b <: ⊥ ∨ 'x <: ⊥ ∨ 'a <: ⊥`, and the specialized
result displays `'b <: ⊥ ∨ 'a <: ⊥`. Transferring the formal result to
Scala would require relating its scoped fallback selections to the reference run.

### Structural decomposition

Scala interprets a tuple as a tagged product of required fields. In
`[b, x, [a]] <: ⊥`, an empty field suffices at either nesting level.
`ConstraintSolver.emptyAlternatives` descends through required fields and
congruent argument slots, visiting each shared subproduct once. A union
inside a field stays a single test because all its members must be empty.
The same decomposition applies when scheme simplification substitutes a
product for a variable in an unselected alternative.

For a record target with several fields, the source can satisfy every field
comparison by being empty. In particular, checking `{x: A, y: B} <: {x: C, y: D}`
requires `B <: ⊥ ∨ A <: C` and `A <: ⊥ ∨ B <: D`. Lean represents the target
as an intersection of single-field records. Its negative normalization
(`negNF` in `Definitions/Normalize.lean`) separates the two comparisons.
The record rule in `Definitions/Decompose.lean` includes the unmatched sibling
for each one. Scala keeps one disjunction of source emptiness checks with the
conjunction of field comparisons at its end. The two formulas agree because
an empty field already satisfies its own subtype comparison. With `n` distinct
emptiness tests and `m` residual comparisons, the grouped constraint takes
`O(n + m)` clause nodes and edges. The same rule handles tuple indices.

The checker represents a structural row as field refinements on `Object`.
A class instance uses the same representation with its own tag. Reading a
field requires the source output to be below the requested output. Writing
requires a writable source and reverses the comparison of inputs. Only
outputs participate in the product emptiness test. A field that accepts
no writes may contain an ordinary readable value.

An unannotated writable location has one type variable for both bounds.
The initializer and subsequent writes add lower bounds. Reads can impose
upper bounds. A definition `x = e` that is written apart from the `let` of
its variable is such a write: a branch, a closure or a method can run
between the two. The constructor scheme quantifies that variable, and each
method opening connects both ends to the selected receiver. A spread
copies the read type of each stored field of its source and allocates fresh
storage for each writable destination field.

A mutable array literal such as `mut [1, 2]` allocates one such location for
all its elements and has the type `Array[T]` of that location. A call to `pop`
changes the length of the array and `reverse` moves its elements. The tuple
type of the literal fixes both, so it describes the array only until such a call.

For a union of record types, alternatives at the same label join their
field types. For example, checking `{a: X} <: {a: Int} | {a: Str}` reduces
to `X <: Int | Str`. Alternatives at distinct labels give a disjunction
of field comparisons. An unmatched required field on the left can make
the whole product empty. A right-hand alternative with two outstanding
field comparisons keeps both together. This preserves correlations such
as those in `(Int, Str) | (Str, Int)`. Joins beyond the single exposed
variable of the normal form, and multiple general field comparisons that
could need guarded lower bounds, go through Scala's discriminator rule.

An overloaded function must cover the target domain. On each live
overload the solver checks the portion of that domain matching its
discriminator. An inhabited portion requires both the return and effect
comparisons. For an empty target domain, neither supplies a bound.
The preliminary emptiness check uses structural inclusion and
disjointness on the shared type nodes. It can miss contradictions that
would require distributing a nested intersection of unions.

For an application whose callee has one known arrow, checking its arguments
against the input type suffices to obtain the declared result and latent
effect. Either is observable only when the callee and its arguments have
values. The typer carries that condition with the synthesized result.
Checking the result against an upper bound `U` then requires
`D <: ⊥ ∨ R <: U`, where `D` is the argument domain and `R` the result on
a live call. Effects produced while evaluating the callee or arguments
belong to the enclosing expression even when the call cannot take place.

An enclosing arrow can discharge its own input factors from the result
and latent effect. For example, `x => constantInt(x)` returns `Int` on every
call. An ascription inside the body observes the result earlier.
`x => constantInt(x) as Str` requires `x <: ⊥`. A fresh, unrestricted
parameter occurring only covariantly in a postcondition can stand for the
actual argument's least type. For identity its result already requires
that very parameter to be inhabited. For a pair of copies, the fields
can share the parameter as a name for the argument. Neither body needs
an extra guarded application variable. When a conditional value feeds
both a parameter check and a subsequent call's domain, a single name
can share its lower bound across the two uses.

If the result is a function that takes a polymorphic argument, it cannot
appear as an endpoint in the monomorphic constraint graph. The typer keeps
the conditional result until it is consumed. To display it, the printer
introduces a local result name and gives it the guarded lower bound
`D <: ⊥ ∨ R <: 'res` in the `Where` clause. The name occurs covariantly,
so its least solution is `R` when the domain is inhabited and `⊥` otherwise.
[Known-call regressions](../hkmc2/shared/src/test/mlscript/slop/logicsub/Decomposition.mls) · [Mutable arrays](../hkmc2/shared/src/test/mlscript/slop/logicsub/MutableArrays.mls)

The reference revision is `2688085c7a` of the paper repository. Within its
`logic-subtyping/` directory, see `sec/decltype.tex` for disjunction, and
`fig/cons.tex`, `sec/algotype.tex`, and `fig/infer.tex` for closure, filtered
output, and generalization. Under `new/LogicSubtyping/Definitions/`,
`Cons.lean` defines `simpSubOr` and the closure operations, `SolverGate.lean`
defines activity and export, `SolverExec.lean` defines `step?`, and
`Inference/Algorithm.lean` selects the store for a definition. The paper's
proofs concern the formal system and its Lean implementation. The
correspondences below describe the Scala prototype.

## Transparent and recursive aliases

The resolver supplies the regularity result and the free binders of each
alias body. The checker uses the resolved body as a template. An application
binds its parameters and lexical captures to pairs of input and output types.
Omitted arguments have bounds `Nothing` and `Any`. A type declaration without
a body remains opaque.

Each inference scope interns applications by declaration and projected
environment. A variable in a key denotes its binder, so adding solver bounds
does not invalidate a key. Two details of the resolver's regularity check also
matter here.

* A formal that the body never reads contributes nothing to the key. For
  `type Loop[A] = { next: Loop[Array[A]] }` this removes the growing argument.
* Forwarding aliases and Boolean arguments reduce to the same keys as their
  expansions. The resolver's `TypeFormula` implements absorption and
  idempotence, so `A | Int` and `(A | Int) | Int` share a key. The size of
  the normalized formula can itself be exponential in the number of atoms.

Interning allocates a rigid name before interpreting the body. For example,
`type Chain[A] = { value: A, next: Chain[A] }` gives one equation for
`Chain[Int]`. Its right side points back to that name. Every equation provides
both a lower and an upper bound. Normalization replaces a name at the head
of a comparison with its exact body in either polarity, stopping at the next
constructor. Guardedness bounds this step. Regularity bounds the number of
names reached by further comparisons from fixed inputs. The ordinary solver
cache handles repeated comparisons, including their pending alternatives.

An exported signature can contain a named application. Generalization,
instantiation and extrusion visit the argument environment, with opposite
polarities for the two endpoints. Renaming interns the new application and
leaves the original equation intact. This also preserves sharing for finite
aliases. For `type Dup[A] = { left: A, right: A }`, a chain of depth *n*
contains *n* applications. Each pair of fields shares its child. A graph
test in `GuardedSolvingTest` counts body interpretations across multiple
traversals of shared inputs.

## Variables, edges, and propagation

| Scala representation | Meaning |
| --- | --- |
| `InfCtx.varSt(α.sym)` | The state of one inference variable, shared by lexical contexts that refer to that variable. Variables mentioned inside a type or fallback can lead to other variable states. |
| `InfVarState.lowerBounds` | A list of types `L`, each representing the unconditional bound `L <: α`. |
| `InfVarState.upperBounds` | A `StoredBounds` collection of clauses with head `α <: U`, each with its own optional fallback. |
| `ConstraintScope.extruded` | The current level's collection of obligations too deep to attach to their variable. These are additional roots when generalizing. |
| `ConstraintScope.pending` | A map from a whole fallback to handles for the live, registered parent occurrences in that scope. Those occurrences can reside in different collections. |

The constraint language is recursive. `SubOr(x, y, None)` means `x <: y`.
`SubOr(x, y, Some(List(d1, d2)))` means `(x <: y) ∨ (d1 ∧ d2)`. Each
element of the list can itself be a `SubOr`. The empty conjunction is true,
so `Some(Nil)` makes the clause vacuous. A type union `U | V` is a single
operand of a subtype check. Constraint disjunction `∨` connects obligations.
[Constraint and storage definitions](../hkmc2/shared/src/main/scala/hkmc2/typing/infctx.scala)

`ConstraintSolver.constrainImpl` checks `X <: Y` by requiring every
conjunction in the disjunctive normal form of `X & ¬Y` to be empty.
`constrainConj` isolates a variable when possible and passes a lower or
upper bound to the context. For example, the paper can keep the companions
in `I & α <: J` and `L <: α | U` until closure. For complementable companions
these read as `α <: ¬I | J` and `L & ¬U <: α`. This is why Scala can store a
type at a lower endpoint and a subtype clause at an upper endpoint. With
structural heads the solver decomposes comparisons into further obligations,
including checks on fields and function branches.
[Solver](../hkmc2/shared/src/main/scala/hkmc2/typing/ConstraintSolver.scala) · [Normal forms](../hkmc2/shared/src/main/scala/hkmc2/typing/NormalForm.scala)

Both insertion orders have to work. `InfCtx.addub` registers an upper bound
**before** propagating it against existing lowers, since the first pairing
can already force its fallback. `addlb` prepends a lower bound and scans
the live uppers. In either order a pairing submits the new head with the
original fallback. These recursive calls perform the work represented by
the paper's worklist. A bound that mentions a variable deeper than its
chosen endpoint goes into the current scope's extruded collection for
generalization and replay.

An explicit signature, a type parameter on a member or class, or a written
`forall` introduces a checking boundary. An inferred definition inside that
boundary generalizes its own constraints as usual. Only a use of that
definition replays them in the checking scope. When checking finishes,
`extrudeChecked` takes each live obligation there into the enclosing level,
including every alternative of a guarded bound. It widens the left side
and narrows the right, reversing direction under negation and in input
positions. A local skolem contributes its declared upper bounds when
widening and its lower bounds when narrowing. A cyclic reference in the
same direction contributes no extra fact. For example, checking
`x <: Token[out A]` for every `A` requires `x <: Token[out Nothing]`
when `A` has no declared lower bound.

For a local flexible variable `v`, the solver shares one enclosing variable
`p` per direction. Widening adds `v <: p`, so the lower bounds of `v`
flow to `p`. Narrowing adds `p <: v`, so the upper bounds flow to `p`.
Propagating a link can produce another obligation involving local types.
The checker processes these in the same scope until none remain.
[Inferred captures](../hkmc2/shared/src/test/mlscript/slop/logicsub/CaptureLevels.mls) · [Explicit binders](../hkmc2/shared/src/test/mlscript/slop/logicsub/ExplicitBinders.mls) · [Captured values, bounds and guarded calls](../hkmc2/shared/src/test/mlscript/slop/logicsub/RigidTypeParameters.mls)

## Taking a fallback

Suppose two variables in the same scope have the following upper bounds.
The labels identify particular stored occurrences.

```text
D  =  (1 <: β)
e₁ in α.upperBounds     (α <: ¬Int) ∨ D
e₂ in γ.upperBounds     (γ <: Str)  ∨ D
pending[D]              [e₂, e₁]
```

1. Adding `0 <: α` produces `(0 <: ¬Int) ∨ D`. `KCtx.constrain` checks
   the head with a `SuffixCtx` containing the obligations for `D` and the
   continuation that should enforce them.
2. The head fails. If its continuation is an unguarded `InfCtx` in the
   owning scope, `SuffixCtx.err` first records the fallback selection.
   `ConstraintScope.discharge` removes the bucket for `D` and retires
   both handles. There is no reason to inspect `γ`. Once `D` is required,
   the conjunction `D ∧ ((γ <: Str) ∨ D)` has exactly the solutions of `D`.
3. `SuffixCtx.err` submits each obligation in the fallback to the
   continuation. Here the new lower bound is `1 <: β`. If an existing bound
   requires `β <: Str`, propagation reports the resulting type error. The
   two parents have already been removed.

`SuffixCtx` carries the tail through derived checks, even when decomposition
or propagation has changed the head. It can therefore look up the parents
from the tail alone. The lookup uses structural equality of the complete,
ordered list of `SubOr` values. A reconstructed equal tail finds the same
bucket. Logical equivalence under reordering or simplification does not
enter into the lookup.

An upper bound derived while checking the head can already have its own
fallback. For example, if decomposition produces `B ∨ (P ∧ Q)` and the
inherited alternative is `D`, the resulting upper bound is
`B ∨ ((P ∨ D) ∧ (Q ∨ D))`. `SuffixCtx.addub` uses `SubOr.appendResidual`
to attach the same `D` to each leaf. If a comparison already occurs on
the inherited disjunction's spine, the residual can omit its duplicate.
A conjunction in `D` stays shared. The corresponding
`SuffixCtx.addlb` operation is unimplemented.

**An outer guard changes what the solver can remove.** Under another
alternative `E`, refuting `A` in `A ∨ D ∨ E` only forces `D ∨ E`. Similarly,
forcing `D` within a conditional arm can leave it optional outside the arm.
`SuffixCtx.err` passes the obligations through the enclosing continuation in
both cases. It calls scope-wide discharge only when the immediate continuation
is an `InfCtx` with no active arm. Levels also limit which entries it can
retire. An upper bound on a captured variable is registered at its owning
level, while an extrusion belongs to the current level. A discharge consults
only the selected scope's index. [Conditional and level regressions](../hkmc2/shared/src/test/mlscript/logicsub/Simplify.mls)

## Storage during recursive propagation

`StoredBounds.prepend` allocates an `Entry(Some(clause))`, adds it to the
front of an immutable list, and returns the entry. A guarded insertion via
`ConstraintScope.store` registers that handle in one fallback bucket.
Unconditional bounds need no handle in the index. A frozen scheme can also
use plain `prepend` because calls register their own copies.

Consider a lower-bound scan that begins with entries `[a, b, c]`. While it
processes `a`, recursive propagation prepends `d` and retires `b`. The
outer iterator retains its original list and reads each entry's current
contents as it advances. It skips `b`, visits `c` if live, and never picks
up `d`. The insertion of `d` itself propagates against the lowers already
present. Replacing a collection's current list during compaction preserves
the entry objects that older iterators can still reach.

`Entry.retire` clears the clause reference and increments the collection's
retired count. **Each entry can be retired once.** The scope removes the
entire bucket before walking it, and a registered occurrence belongs to a
single bucket. When dead entries reach at least half the backing list,
`StoredBounds` filters the list once and resets its counters. Prepending
takes constant time. A compaction of `n` entries costs `O(n)` and removes
at least `n/2` dead entries, so collection maintenance costs amortized
`O(1)` per retirement. Iterators in progress can retain older list cells
until traversal ends. `reverseIterator` walks oldest first, which preserves
order when rebuilding a store by repeated prepends.

Two per-propagation caches complement the longer-lived collections.

- `Cache.visited` keys a subtype comparison by its two operands and its
  `KCtx`. The same failed head under `D₁` and under `D₂` has different
  obligations to enforce. `CCtx.nest` shares the cache across
  recursive checks, including revisits through cyclic variable bounds.
- `Cache.forced` keys a selected fallback by `(ConstraintScope, suffix)`.
  If a later conjunct tries to install another parent with that key in
  the same propagation, `store` skips it. This set suppresses redundant
  parents. The caller still submits the fallback obligations when it takes
  the fallback.

Retirement of an existing entry persists. The memory of a **selection**
lasts only until a fresh `CCtx.init` starts another propagation. In the
paper and Lean, `K` or `seen` grows throughout a complete solver run and
includes every scheduled constraint. Scala records explicit fallback
selections, so it can retain or later register a logically redundant parent
that the reference's membership test would filter.

## From a conditional to a polymorphic call

In `fun pick(x, y) = if x is Int and y is Str then x else 2`, the else arm
can be reached by failing either test. `typeSplit` checks each arm once under
its joint path condition. `MatchCtx` represents conjunctions and disjunctions
of tests on the original scrutinees. Partitioning one subject keeps the
conditions on the other subjects attached to each partition. This preserves
which pairs of values can reach the same arm.

When several alternatives reach a join, `SplitTyping.guard` can name it
with a fresh `reach` variable. Each incoming alternative contributes an
obligation that forces `⊤ <: reach` when that path is possible. A downstream
obligation `C` can then use `(reach <: ⊥) ∨ C`. Several consumers can reuse
that one variable. This shares a path condition across consumers, whereas
`pending[D]` groups existing clauses that have the same consequence. The
four-pair `probe` fixture exercises sixteen ways to reach one else expression.
[Match contexts](../hkmc2/shared/src/main/scala/hkmc2/typing/MatchCtx.scala) · [Join regressions](../hkmc2/shared/src/test/mlscript/logicsub/MatchCtx.mls)

At generalization, the checker starts from the function type and the level's
live extruded obligations. It follows the bounds of flexible variables at
the definition level, including occurrences in effects and nested fallbacks.
`BoundTraverser` visits each variable's state once, including cycles.
`TypeSimplifier.scheme` simplifies a snapshot and writes the surviving
quantified variables' bounds onto private, fresh variable states. Captures
keep their outer identities. A surviving obligation without an appropriate
quantified endpoint goes into the scheme's explicit `PolyType.xbds` list.
An empty `xbds` is therefore compatible with a scheme carrying guarded bounds.

At a call, `instantiate` allocates fresh quantified variables. `copyBounds`
renames the bounds, registers the copied uppers with fresh entries in the
caller's scope, and copies the lowers. The caller then enforces the renamed
`xbds`. A call can retire its own entries while the frozen scheme retains
its conditional information for the next call. For a concrete trace,
`specialize` in the diff tests shows the forced result `1 <: 'res` even in
the raw signature. `underGuard` shows the corresponding result staying
conditional when the call occurs inside another arm.
[Generalization and calls](../hkmc2/shared/src/main/scala/hkmc2/typing/logicsub.scala) · [Scheme simplification](../hkmc2/shared/src/main/scala/hkmc2/typing/TypeSimplifier.scala) · [Signature examples](../hkmc2/shared/src/test/mlscript/logicsub/Simplify.mls)

After checking the whole block, the diff-test runner visits its
declarations in source order. A module shares the enclosing scope.
The `class C` line gives the type of construction with `new`. Its
`with { … }` block lists the declared members, including aliases and
nested declarations. Only the constructor result's refinements describe
additional information about the instance. A field such as `val x: Int`
already has that type on the nominal class. Display can omit a refinement
when the declared field or a published input guarantee implies it,
including the write bound for mutable fields.

A primary parameter list also binds a `fun C` with the same constructor
type. A body-only constructor has no such term binding. An object has
both a `class O` constructor and an `object O` value. The value uses the
single instantiation made at initialization, so its location variables
are shared with reads and writes in the enclosing scope. A local helper
or anonymous implementation can contribute to the type of a result
without a separate signature.
[Constructor overloads](../hkmc2/shared/src/test/mlscript/slop/logicsub/CurriedConstructors.mls) · [Object bindings](../hkmc2/shared/src/test/mlscript/slop/logicsub/NestedStorage.mls)

Generalization simplifies only the flexible variables it quantifies.
An enclosing variable can acquire more bounds through another definition,
call or write. Display reads the final graph and uses the same polarity
rules with a level cutoff of zero. Rigid variables and variables bound
by an inner quantifier retain their scopes. For example, `choose(1)`
can leave `cell <: result` on a captured variable. The raw `:ns` view
shows that edge. The call's result has no other use in the signature of
`choose`, so the simplifier removes it. If the remaining uses of
`cell` are positive, its lower bounds can replace it too.
[Captured variables](../hkmc2/shared/src/test/mlscript/slop/logicsub/CaptureLevels.mls)

Polarity elimination runs to a fixed point within each scope. For a
positive occurrence of `X`, an unconditional `T <: X` contributes to
the least solution for `X`. A guarded `G ∨ T <: X` counts as a negative
use and blocks that substitution. If `G` becomes true, the use disappears.
If `G` becomes false, the bound can contribute to the solution. Negative
occurrences use the dual rule with upper bounds.

For example, the recursive constructor of `Flip` can leave an effect
`E`, an auxiliary effect `F`, and two constraints.

```text
E <: F
X <: ¬true ∨ F <: E
```

Substituting `E` for `F` makes the second constraint true. That removes
the last negative use of `E`. Its only remaining occurrence is the
constructor effect, so its least solution is the empty union `⊥`.
[Recursive constructors](../hkmc2/shared/src/test/mlscript/slop/logicsub/AlternatingReceivers.mls)

The initial passes handle unreachable components and redundant propagated
bounds in dependency order. The [worklist](../hkmc2/shared/src/main/scala/hkmc2/typing/Polarity.scala)
indexes the remaining signed occurrences. When a test or a Boolean type
loses an operand, only its affected uses need reconsideration. The index
keeps counts for both signs so a blocked variable can be checked in
constant time. A compound solution moves into one use, preserving its
descendants' signs. At multiple uses it stays shared. When two variables
merge, only the smaller occurrence list changes owners. Reconstruction
visits the surviving operands once after the queues drain. The separate
limit on deductions between guards does not limit polarity propagation.
[Growth and projection tests](../hkmc2/jvm/src/test/scala/hkmc2/GuardedSolvingTest.scala)

The class signature uses the constructor's original variables so that
a method referring to a constructor input sees the same binder. Each
member first simplifies its own quantified variables. Its body and
remaining obligations then contribute uses of the enclosing variables
to the class signature. A method's local obligations cannot justify
substitutions outside that method. A writable field contributes both
a read and a write. For example, `Deferred` has a private location
shared by `put` and `read`. Analyzing the two methods together retains
one variable in the argument of `put` and the result of `read`.
Each method keeps its own quantifiers and local `where` clause.
[Class signatures](../hkmc2/shared/src/main/scala/hkmc2/typing/ClassSignature.scala) · [Shared locations](../hkmc2/shared/src/test/mlscript/slop/logicsub/LocalWrites.mls) · [Nested scopes](../hkmc2/shared/src/test/mlscript/slop/logicsub/InferredMembers.mls)

The two additional `:ns` views show the graph before and after
simplification. They retain the actual refinement fields, the implicit
arrow of a getter, and the literal bounds. A label beginning with `@`
identifies an internal key. For example, in
`Reload {val @Reload: (() -> Object & {mut @A: (() -> 'A)})}`,
`@Reload` identifies the storage row and `@A` a slot in it. The arrows
let the checker compare witnesses without asserting that their result
types are inhabited. The ordinary display projects this information
through the class members as `Reload {get: Box[in out 'A]}`. Both
internal views use the same key names, including under method binders.
[Internal rows](../hkmc2/shared/src/test/mlscript/slop/logicsub/CaptureRefinements.mls) · [Explicit fields](../hkmc2/shared/src/test/mlscript/slop/logicsub/Constructors.mls)

## Generalizing recursive definitions across levels

The resolver identifies the declarations that each reference or selection
can reach. `DefinitionGroups` uses these targets as dependencies and adds an
edge from each strict initializer to the preceding one. A module contributes
its definitions directly to the surrounding graph. A class or object has
its own graph for the body, so a dependency on its members from outside
also depends on its constructor. `SccAnalysis.sccsFrom` visits the strongly
connected components in dependency order. Within each component the checker
visits bodies in source order.

For each component the checker installs provisional bindings before checking
the first body. Sibling functions have private parameter environments at the
same level. Their recursive references share monomorphic variables until
every body has contributed its constraints. A complete written signature
can supply a polymorphic type even during recursion. A literal lambda bound
by an immutable `val` can generalize with its sibling methods. An initializer
that runs a call must retain that call's effects and result in the enclosing
scope. In a mixed cycle, the call uses input slots at that scope's level.

Suppose `Left.run` calls `Right.run` and the second method calls the first.
Both constructors belong to one component. Each method has its own inner
scope, even though the two scopes have the same numeric level. A recursive
selection uses a placeholder in the common enclosing component. To link
that placeholder, the checker opens the selected method, checks the receiver
parameters, and extrudes the resulting obligations into the common scope.
A call inside a further nested definition carries its obligations in the
intervening schemes until use. Lexical calls between sibling methods use
their shared bindings directly. Top-level modules also share a level.
An object needs its own receiver because a subclass or another construction
can run the object body again.

A class has one scope for the constructor and the free variables of its
members. For example, these signatures bind `'x` at the class and `'y`
inside `pair`.

```
class Box: ['x] -> ('x) -> Box {x: 'x, copy: 'x} with {
  val x: 'x
  val copy: 'x
  fun read: () -> 'x
  fun pair: ['y] -> ('y) -> ['x, 'y]
}
```

Construction instantiates the class scope once. The refinement of
`new Box(1)` supplies the type of `x` to both methods. Two calls to
`pair` on this instance can choose different `'y`s. Widening to `Box`
forgets the input. Only unconditional bounds the constructor establishes
in terms of written class parameters remain available. For example, if
the class checks `val checked: A = x`, reading `x` through an instance
with argument `out Int` guarantees `Int`.

In `Store`, `val kept = id(x)` can leave the only edge `x <: kept` on
the constructor input `x`. Traversing from the result of `fun read() = kept`
alone misses it. The checker collects constraints from the whole class
and solves positive field aliases using the same polarity analysis as
generalization. Method constraints contribute uses of class variables.
They cannot establish facts that hold for every instance.

Each member records which receiver variables occur in its type or its
local bounds. Selection substitutes the corresponding field projections
and type arguments. A private intermediate with an incoming constraint
from the instance can use a read-only witness in the private row.
Selection never copies the constructor's bound graph. In particular, a
method reading one of many inferred inputs requires just that input,
even if the constructor imposes constraints on the others. Deferred
recursive calls can leave temporary variables at the common level of the
component. The method binds its own call variables after linking.

[Class scope](../hkmc2/shared/src/test/mlscript/slop/logicsub/ClassScope.mls) · [Input dependencies](../hkmc2/shared/src/test/mlscript/slop/logicsub/InferredMembers.mls) · [Growth test](../hkmc2/jvm/src/test/scala/hkmc2/GuardedSolvingTest.scala)

Recursive constructions check their arguments against a fresh copy of the
inferred input requirements. Otherwise a method that constructs `new Box(1)`
would add `1` to the possible values of its own receiver's `x`. Public fields
use structural labels. Private fields use declaration identity so a parent
and a child can each store a different value named `x`.

When a provisional constructor has inferred slots, each lookup records a
request that pairs those slots with the written type arguments for this
use. For example, in `class Checked[A](val x)` with `val checked: A = x`,
a method that constructs `new Checked[Int](y)` requires `y <: Int`, even on
a `Checked[Str]` receiver. After checking the bodies, the checker opens the
input bounds once per request, substituting that request's arguments. It
keeps the request variables of the whole component fixed during this step
so that copying one constructor does not recursively copy all its callees.

The resulting receiver still gets fresh field refinements. For example,
`class Flip(x, y)` can define `val first = x` and compute its second field by reading
`new Flip(y, x).first` on one branch. Opening that constructor can exchange
the two field types. The fixed promise in the Lean symbolic algorithm
covers both inputs and outputs. Its alternating constructor example shows
how that restriction can lose precision. Scala's
[alternating receiver tests](../hkmc2/shared/src/test/mlscript/slop/logicsub/AlternatingReceivers.mls)
check that `new Flip(true, false).second` admits `false` and rejects `true`.

A writable slot carries information in both directions. An initializer or
a write in a constructor contributes a lower bound to the location returned
by a recursive call. Otherwise even a field initialized to `1` could be read
at type `Nothing`. For a nested location, such as the `x` in
`val cell = { mut x: 1 }`, an instance also records a private row of
captured locations. A method that closes over a local record can share a
location with another method even if no public field exposes the record.
The checker tracks these variables when copying and simplifying schemes.
Selecting a member relates the variables it uses back to the row on the
receiver. This also applies to a selection made before a cousin's body
has been checked.

An early selection reserves a projection in the common scope of the
recursive component. When the body finishes, the checker opens the
selected member with this projection, including any bounds that refer
to the receiver indirectly. For example, in `let saved = identity(this)`
the receiver can occur only in a lower bound on the type of `saved`.
Copying the method's arrow alone would lose that connection. Pending
calls keep their monomorphic variables throughout this step, so bounds
that arrive later reach all of them. A nominal receiver supplies only
what the constructor guarantees for *all* written type arguments at
this stage. After the component closes, ordinary selections can also
use the arguments of the particular nominal type.

A strict initializer such as `val slot = make()` runs once per instance,
including when `make` calls back into the class. If it returns a
`Slot[A]` with a mutable field of type `A`, two selections of `slot`
must agree on `A`. Reopening the method's quantifiers on every selection
would let one call write a string and another read an integer. The same
problem arises when different methods close over a private value or a
child reads storage initialized by its parent.

The checker follows the uses of each stored value through its type and
bounds. A use can supply a lower bound to a function argument, a writable
field or the input side of an invariant type argument. Variables reached
in this direction can represent storage even when no record field directly
identifies a location. The checker connects these variables and the bounds
that depend on them to the instance. A function literal can quantify the
variables of an allocation in its body because each call runs that body
again. A location that the function captures from outside stays shared.

The location has one type across the whole program. For example,
`val current = identity(cell.x)` saves the value read at construction.
A later write of a string to `cell.x` cannot change a saved integer.
It does widen the type of the location and therefore the inferred type of
that read. Accepting the snapshot at type `Int` would require knowing
which writes can precede the read, including writes through aliases and
calls during construction.

The row uses private labels and adds no written type arguments or runtime
fields. A zero-argument arrow with result `T` represents a covariant type
witness for `T`. It stays inhabited even for `Nothing`, so a pending witness
cannot make the entire receiver empty. Each captured location uses the
same witness for its input and output at construction. A member selection
opens two fresh variables for the location. If the instance chose `X`,
the requested input `I` and output `O` satisfy `I <: X <: O`. Substitution
uses `I` in negative positions and `O` in positive ones throughout the
member's type, including the bounds of nested functions. Two reads can
have different endpoints while a write through one always reaches the other.
Only variables local to a member use get fresh copies of their bounds.

A nominal annotation forgets the particular `X`. It keeps the unconditional
lower and upper bounds that the constructor establishes in terms of the
written class parameters. With no such bounds, the input is `Nothing` and
the output is `Any`. Separate constructions and allocations inside a method
call get fresh locations. These rules apply to inferred results of ordinary
applications, record fields, and state shared between closures. A class
parameter's default `in` or `out` abbreviates a type argument in source
annotations and plays no role in deciding which variables to share.

For example, consider these two classes.

```mlscript
class Box[out A](mut val value: A)
class Crate() {
  val box = new Box(1)
}
```

The inferred constructor quantifies the field's type argument. In
schematic notation, its type is
`forall X where 1 <: X. () -> Crate { box: Box[in out X] }`.
The input and output share a single variable. Introducing an additional
output `Y` with `X <: Y` in this result would add no flexibility. Since
`Y` occurs only positively in the result, choosing `Y = X` satisfies
every demand that any larger `Y` can satisfy. The same reasoning applies
to an ordinary function that allocates and returns the box.

Each construction chooses its own `X`. A write of a string through an
alias adds a lower bound to that instance's `X`. A getter returning a
private `let b = Box(1)` shares the same choice across all its reads.
When projecting the getter through a receiver, the checker introduces
`I <: X <: O`. The least output satisfying both `I <: O` and `1 <: O`
is `I | 1`. The projected result can therefore print as
`Box[in I out I | 1]` with no separate bound on `I`. The `1` keeps the
initial value readable even when `I` is empty.

A parameter annotated `c: Crate` accepts all such instances. Selecting
`c.box` therefore gives `Box[in 1 out Any]`, abbreviated `Box[in 1]`.
The known lower bound permits writing `1`. The upper bound cannot exclude
a string written through another alias. If the initializer also checks
that the output is below `Int`, the class guarantees `Box[in 1 out Int]`.
An annotation `val box: Box[Int]` promises only `Box[out Int]`, so that
view permits no writes to `value`.

[Recursive type arguments](../hkmc2/shared/src/test/mlscript/slop/logicsub/RecursiveTypeArguments.mls) · [Recursive writes](../hkmc2/shared/src/test/mlscript/slop/logicsub/RecursiveStorage.mls) · [Captured locations](../hkmc2/shared/src/test/mlscript/slop/logicsub/NestedStorage.mls) · [Private getters](../hkmc2/shared/src/test/mlscript/slop/logicsub/PrivateGetters.mls)

[Dependency analysis](../hkmc2/shared/src/main/scala/hkmc2/typing/DefinitionGroups.scala) · [Recursive groups](../hkmc2/shared/src/test/mlscript/slop/logicsub/RecursiveGroups.mls) · [Cross-level calls](../hkmc2/shared/src/test/mlscript/slop/logicsub/LevelExtrusion.mls) · [Inferred members](../hkmc2/shared/src/test/mlscript/slop/logicsub/InferredMembers.mls) · [Generic fields](../hkmc2/shared/src/test/mlscript/slop/logicsub/GenericFields.mls)

### Curried constructors and anonymous subclasses

For `class Pair(val a)(val b)`, both `Pair(1)(true)` and
`new Pair(1)(true)` construct a `Pair` with fields `a: 1` and `b: true`.
The first call returns a function. Each call of that function chooses
its own type for `b` and runs the class body. The constructor scheme
binds a variable at the first parameter list that needs it, following
bounds as well as occurrences in parameter types. Written class type
parameters belong to the first list.

`new C { ... }` and `new C with { ... }` both construct a single
anonymous subclass. Construction needs all the parent argument lists.
The parent runs first, then the new fields initialize in order. The
instance keeps its parent's type arguments and field refinements. An
anonymous method can also refer to a variable from the enclosing scope.
For example, `fun make(x) = new C { fun read() = x }` must keep the
types of `make(1).read()` and `make(true).read()` independent. The
anonymous tag carries the free variables of its members as internal
type arguments. Selection substitutes the chosen instance's arguments
before opening the method's own quantifiers.

### Override checking

An open or abstract method needs a full signature. A separate signature
can specify an effect. An inline header with all parameters and the
result annotated promises a pure implementation. The overriding method
can infer its own type unless it too is open.

An open field needs a type annotation for the same reason. The methods
of its class read the field of the instance, which a subclass can define
with any value that the annotation accepts. The type inferred from the
initializer written in the class describes that initializer alone.

The resolver supplies each override edge. The checker interprets the
ancestor's signature with the type arguments of the constructed parent
and checks the implementation against that type. This works even when
the base and subclass belong to the same recursive group. The override
must accept every inherited call, return a subtype of the promised
result, and stay within the declared effect. Immutable fields admit
narrower read types. Mutable fields must also accept all inherited writes.

[Curried constructors](../hkmc2/shared/src/test/mlscript/slop/logicsub/CurriedConstructors.mls) · [Anonymous instances](../hkmc2/shared/src/test/mlscript/slop/logicsub/RefinedInstances.mls) · [Override checks](../hkmc2/shared/src/test/mlscript/slop/logicsub/Overrides.mls) · [Open fields](../hkmc2/shared/src/test/mlscript/slop/logicsub/OpenFieldOverrides.mls)

## Checking a compilation unit

A source file opts into checking with `#lang(0.3.x, typeCheck: TypeChecking())`.
A direct compilation request checks that file. Importing it only requires the
interfaces available after resolution. The compiler caches check diagnostics
separately from the diagnostics it replays to importers, so the order of
direct and transitive requests makes no difference.

For an imported `class Box[A](val x: A)`, the checker can infer `A` at a call
and substitute it into the declaration of `x`. For an imported
`fun inc(x) = x + 1`, the missing result type gives callers only `Any`.
A caller that needs an `Int` gets a diagnostic pointing back to the missing
annotation. Computed access `x.(key)` also yields `Any`. Explicitly unchecked
operations such as `x!a`, `x!(key)` and `new! C(x)` yield `dyn`. The checker
keeps the effects of evaluating the receiver, key and arguments in each case.

[Imported members](../hkmc2/shared/src/test/mlscript/slop/logicsub/ImportedMembers.mls) · [Dynamic operations](../hkmc2/shared/src/test/mlscript/slop/logicsub/Dynamic.mls)

### Stored fields and computed reads

A standalone `{a: T}` requires a pure read. It means the same as
`Object {fun a: T}`. Writing `{a: T ! E}` permits a read with effect `E`.
Passing the receiver around performs no read. Selection, extraction by a
record pattern and a spread of the receiver account for the effect.

A field type that spells out parameter lists declares a method, as in
`{run: () ->{E} T}`: calling `run` performs `E`. A class implements this
member with a method. The function that a selection reads from a method
does not hold the instance, so calling it later runs the body of the
method without `this`. The checker therefore accepts a selection of a
method only where the program calls it, whether the receiver has the type
of a class or of a record that declares the method. The parenthesized
`{run: (() ->{E} T)}` declares a property that holds a function. Selecting
it is pure, and the program can keep its value. A stored function and a
getter that returns one supply both members. A method supplies the first
one only, so a record pattern cannot bind it either.

A spread copies the properties that its operand holds itself. A record
holds its fields and an instance holds its `val` fields, whereas the getters
and the methods of a class stay with the class. The copy therefore has the
fields that the type of the operand declares with `val` or `mut`, each as a
field of its own. A property that the type declares without either keyword
can be a getter, so the copy has no field of that name. An earlier field of
the literal with that name has no type either, because an operand that holds
the property replaces it. The spread accounts for the read effect of every
property: an object that JavaScript code creates can hold a getter, which
the spread calls.

Two kinds of members escape this rule. A class keeps a public `mut val` in a
private field behind a getter and a setter. Its instances supply a `val` or
`mut` field of a record type without holding that property, so the copy of
such an instance misses a field that its type has. A declaration of a
JavaScript class has the same result when it gives as a `val` a property
that a spread leaves out, such as `message` of `Error`.

A bare key in a refinement refers to an existing public member.
For `class C(val x) { fun y = throw 'missing }`, the type
`C {x: Nothing}` is empty because construction would have to store a value
of type `Nothing`. The type `C {y: Nothing}` admits instances whose getter
never returns. A structural type can explicitly require storage with
`{val x: T}`. Only stored components can witness that a receiver is empty.
Two getters with disjoint result types can both describe a nonreturning
getter, so their result types cannot distinguish overloads.

A refinement can introduce a requirement with an explicit declaration.
For example, `Object {val 0: Int}` requires a stored number at key `0`.
Both `{0: Int}` and `Object & {0: Int}` require only a pure read, while
`Object {0: Int}` tries to refine a missing member of `Object`.

```mlscript
class Box[out A](mut val value: A)
class C {
  let b = Box(1)
  fun get = b
}
let c = new C
```

The printer shows `c` as `C {get: Box[in out 'A]}` with `1 <: 'A`. The
expanded spelling `C & {fun get: Box[in out 'A]}` expresses the same
requirement. The variable identifies a location shared by all reads
on that instance. A second construction gets its own variable.
The private row does not add a source type parameter or a runtime field.
The printer uses the same variable names in projections and cyclic bounds.

A receiver's type variable can appear in a method's constraints even
when it is absent from the argument and result types. For example,
`pick` returns the captured box under a guard.

```mlscript
class Cache(val fallback) {
  let b = Box(1)
  fun pick(flag) = if flag is true then b else fallback
}
new Cache('none)
```

The printer shows the guarded lower bound in a local `where` block.

```
Cache {
  pick: ['flag, 'res] -> ('flag) -> 'res where {
    'flag <: true ∨ "none" <: 'res
    'flag >:< true => Box[in out 'A] <: 'res
  },
  fallback: "none"
}
Where:
  1 <: 'A
```

Here each call chooses its own `'flag` and `'res`. All calls on the
instance share `'A`. The printer substitutes the receiver's arguments in
the signature and its bounds together. This keeps the storage bound on
the receiver.

The signature of a recursive method can mention variables bound by its
enclosing class. Once the block finishes, the printer can distinguish
the variables shared by an instance from the ones freshened by each
selection. In this class the result of `next` has a fresh location with
the initializer's bound.

```mlscript
class Cell() {
  mut val item = 1
  fun next() = new Cell()
}
```

```
class Cell: ['item] -> () -> Cell {mut item: 'item} with {
  mut val item: 'item
  fun next: ['item1] -> () -> Cell {mut item: 'item1} where {
    1 <: 'item1
  }
}
Where:
  1 <: 'item
fun Cell: ['item] -> () -> Cell {mut item: 'item}
Where:
  1 <: 'item
```

An early reference reserves space for private storage. The printer
omits that space when the completed class needs no extra storage. When
a public field or method exposes a stored variable, its type shows the
variable. Projecting public methods can reveal a recursive type, even
when the graph of the underlying storage has no cycle. For example,
`Linked.self()` returns the receiver with its own `self` method.
In this excerpt from the class signature, `'xx` refers to the location
bound by the enclosing class.

```
fun self: () -> 'Linked1 where {
  Linked {cell: Object & {mut x: 'xx}, self: () -> 'Linked1} <: 'Linked1
}
```

The printer adds the recursive bound to the displayed signature only.
The bound follows the position of the receiver. A method returning
`this` supplies a lower bound as in `Linked.self`. A function such as
`fun readMirror(m) = m.Mirror#get` requires an argument with the
corresponding members, so the bound goes the other way.

```
Signature of readMirror: ['A, 'A1, 'Mirror] -> ('Mirror) -> Box[in 'A out 'A1]
Where:
  'Mirror <: Mirror {get: Box[in 'A out 'A1], self: 'Mirror}
```

When the same receiver occurs as both argument and result, the
printer shows both bounds.

The class name alone cannot identify the cycle. In
`[link, new Linked(), link]` the first and last elements share a bound.
The middle element has its own bound and an independent mutable cell.

An allocation inside a method can return a new instance of the same
class with different storage. For example, `Step.next()` passes its
box to the new instance, which allocates a second box. The inner
`self` refers to that new instance. Its `previous` field uses the
outer box variable, while its `get` method uses a fresh variable
quantified by `next`. Repeating the `next` refinement indefinitely
would require a fresh binder at each step. The printer marks the
cut in the inner type with `/* omitted recursive expansion of next */`.
The method remains available through the nominal class. The comment
records where the printer stopped expanding a changing receiver. It
does not claim that every continued expansion would be infinite.

The printer prefers public members. When only a private declaration
exposes a variable, the printer qualifies its name in the same way as
for a private field, for example `HiddenBox#get`.

A comparison between private storage rows checks each required
location. If the source stores `'a` and a selection needs an input
`'x` and an output `'y`, the two obligations are `'x <: 'a` and
`'a <: 'y`. They stay under the same guard as the selection. Two
locations with the same parameter name have distinct identities.

The raw `:ns` view shows the two endpoints of each intermediate row
variable. These names describe projections in the display. They do
not introduce extra inference variables at a construction. The
simplified view first eliminates whole rows, so a directly returned
box can retain the same variable for reads and writes.

[Recursive constructions](../hkmc2/shared/src/test/mlscript/slop/logicsub/RecursiveStorage.mls) · [Recursive receivers](../hkmc2/shared/src/test/mlscript/slop/logicsub/NestedStorage.mls)

[Member refinements](../hkmc2/shared/src/test/mlscript/slop/logicsub/MethodRefinements.mls) · [Read effects](../hkmc2/shared/src/test/mlscript/slop/logicsub/EffectfulFields.mls) · [Methods read as values](../hkmc2/shared/src/test/mlscript/slop/logicsub/MethodValues.mls) · [Copies of instances](../hkmc2/shared/src/test/mlscript/slop/logicsub/SpreadCopies.mls) · [Shared variables](../hkmc2/shared/src/test/mlscript/slop/logicsub/CaptureRefinements.mls)

### Matching and stored values

Both outcomes of a record pattern require the keys it inspects. For
`if x is {a: 1} then true else false`, the fallback covers a different
value of `a`. The type `{b: Int}` gives no evidence that `a` exists.
In a chained test such as `x is Item {count: Int}`, only the branch
matching `Item` needs to supply `count`.

A test of `x.value` refines later reads along the same branch if the path
denotes stable storage: an immutable field of a class, or a field of a
record literal that does not make it mutable. A mutable field can change
between reads. A getter can return a different value on each call. A record
type such as `{ value: Int | Str }` also describes the records and the
instances whose `value` is mutable, which another reference can assign
between the test and the read. In each of these cases a local binding can
capture the value before testing it. A `val` of a foreign declaration counts
as immutable like any other. `Array.length` is a `mut val`, so it can change
through assignment or a method call and remains available to an
`Array(length)` pattern. `Set.size` and `Map.size` are read-only getters.
Calls such as `add` and `set` can change their results.

The checker uses the pattern compiler's decision trees to infer a named
pattern's matcher. A successful match supplies the transformed output in
`MatchSuccess`. A call to `apply` projects that output because failure throws.
A pattern parameter requires the public `unapply` operation. The private
worker that can delay computing the output is a runtime optimization.

The checker types a definition from a split that the pattern compiler makes
for the checker alone. This split keeps the tests, the guards and the
transformations of the source pattern and has no compiled matcher. Lowering
compiles the same definition with its optimizations, so a diagnostic of the
pattern compiler about a definition can appear twice. The checker types a
match from the split that lowering also translates. A match annotated with
`@compile` can have the code of a compiled matcher in that split. This code
calls functions that the pattern compiler generates and compares their results
with `false` to tell a failure. The checker has no types for these functions
and learns nothing from the comparison. It rejects a match whose split has
this code.

[Stable reads](../hkmc2/shared/src/test/mlscript/slop/logicsub/StableSelections.mls) · [Named patterns](../hkmc2/shared/src/test/mlscript/slop/logicsub/NamedPatterns.mls) · [Repeated diagnostics](../hkmc2/shared/src/test/mlscript/slop/logicsub/PatternWarnings.mls) · [Compiled matchers](../hkmc2/shared/src/test/mlscript/slop/logicsub/CompiledMatchers.mls)

### Scoped effects and transfers of control

Each handler binds a fresh rigid effect variable. An operation uses its
declared parameter and response types and carries that effect. Its
continuation accepts the response and returns the answer of the entire
handled computation. For example, an implementation of `read(key: Str): Int`
can call `resume(1)` even when the surrounding computation returns a string.
A `return` in a clause ends the handled computation, so the value that it
gives has the type of that answer.

The handler discharges its own effect and propagates the rest. A helper
can call `h.read(key)` inside the handler. Returning a closure that calls
the helper later would carry the rigid variable through the result type.
The checker rejects that escape when it moves the constraints to the
enclosing level. This also catches a closure stored in an outer variable.
Nonlocal returns and labelled exits use the same scope check. A `return`
gives the value of the `fun` definition whose body contains it, including a
definition that has no parameter list. A `throw`
has no normal result and adds no checked exception effect. A `finally`
block contributes its effects even on an exit path.

An async function checks the payload against the written result type.
Callers see a promise with nested promises flattened. An abstract payload
whose fulfillment type is unknown gives only `Any` on awaiting it. A promise
also calls the public `then` member of the value that resolves it, and takes
the result that this member passes on. Awaiting an instance whose type shows
such a member therefore gives `Any` too: a record with a `then` field, or an
instance of a class that declares or inherits a `then` member. Awaiting an
instance of any other class gives the instance. For this to hold for every
instance, a class that extends another class and an instance body
`new C(...) { ... }` cannot add a public `then` member that the parent class
lacks. A class without a parent class can define one. A
generator defers its body effects until the iterator's `next()` call.
The step's `value` admits both yielded elements and the final return.

[Handlers and escaping closures](../hkmc2/shared/src/test/mlscript/slop/logicsub/Handlers.mls) · [Control transfers](../hkmc2/shared/src/test/mlscript/slop/logicsub/ControlTransfers.mls) · [Async functions and generators](../hkmc2/shared/src/test/mlscript/slop/logicsub/ResultWrappers.mls)

### Initialization

The checker does not check that a variable or a field holds a value when
the program reads it. A `let` declared without a value, a field read
before the statement of the class body that defines it, and a local
variable read before its definition all hold `undefined` at that point.
The checker gives each read the type of the values that the definitions
supply, so these programs type-check and compute with `undefined`.
Initialization checking is out of scope for now. A later refinement of
the type system will rule these reads out.

[Reads before initialization](../hkmc2/shared/src/test/mlscript/slop/logicsub/UninitializedReads.mls)

## Solving under a shared guard

At generalization and when displaying an inferred type, the simplifier takes
a snapshot of the bounds. If `Y <: ⊥` guards both `false <: R` and
`R <: false`, and only those consequences mention `R`, choosing `R = false`
satisfies both for every `Y`. Multi-argument calls can also leave guarded
constraints on an instantiation's parameters. In `y => t1(false,y) as false`,
`false <: X` is required only when `Y` is inhabited. Other clauses of the
instantiated scheme mention `X`. The current group-local projection retains
those clauses in the displayed signature.

Each round groups clauses with the same leading comparison in the current
conjunction. For example, `(G ∨ P) ∧ (G ∨ Q)` requires both `P` and `Q` when
`G` fails. Both endpoints of `G` must match. A single `G ∨ P` also goes
through structural decomposition. For example, `maybeEmptyReg` simplifies
its single guarded comparison of two `Reg` types to a guard on `E <: ⊥`.
Further comparisons shared by all the consequences can extend the prefix.
At a branch, each fallback conjunction groups its own clauses. The pass
never distributes a prefix over its branches. A suffix already visited
through another nested group in the same round can keep its original
obligations. A nested quantifier has its own scope.

Suppose `X <: ¬Int` guards both `1 <: A` and `A <: Str`. Those bounds together
would require `1 <: Str`, so the group reduces to `X <: ¬Int`. If one bound
has guard `X <: ¬Str` instead, the two bounds belong to different groups.
Failure of `X <: ¬Int` witnesses an integer in `X`. Other members of `X` can
have any type. When a whole prefix guards a contradiction, its disjunction
survives. An unconditional bound from the enclosing snapshot can also
establish a contradiction. A consequence from one round can therefore help
another group on the next. The pass stops at a fixed point or after 16 rounds.
Every outstanding obligation survives the cap.

Guards on the same subject can also share premises in one direction. Given
`(X <: S) ∨ B` and `(X <: T) ∨ D` with `S <: T`, a value witnessing the
failure of `X <: T` witnesses the failure of `X <: S` too. The simplifier
can therefore use `B` while checking `D`. In `outsideUnion`, the first
clause is `(X <: Int) ∨ (1 <: R)`. Failure of `X <: Int | Str` activates
`1 <: R`, which contradicts `R <: Str` in the second fallback. This forces
`X <: Int | Str`. The first clause survives: a string argument still
requires `1 <: R`. [Regression tests](../hkmc2/shared/src/test/mlscript/slop/logicsub/Decomposition.mls)

Each fallback has a read-only index of its direct bounds and guarded clauses.
A premise inside another guard becomes available only on a path that also
rules out that guard. The simplifier checks clauses against a snapshot and
stops using a sibling's original premises as soon as it rewrites that sibling.
Otherwise, equivalent guards could each justify dropping the other's last
obligation. The next round indexes the replacements.

Lookup uses the guard subject as its first key and the upper type as its
second. Exact heads and the two operands of a union get direct lookups.
The simplifier probes up to 16 additional heads on the same subject using
structural subtyping. A path consults at most 16 premise conjunctions and
uses endpoint indexes to retrieve their bounds. These limits keep a wide
set of guards from requiring a comparison of every pair. A missed proof
leaves the corresponding obligation in place.

Local polarity elimination may project a variable whose uses are confined to
one group's live path. Variables visible in the type, in either endpoint of
its guard, in a different group, or outside the binder retain their meaning.
A remaining consequence can become unconditional if the simplifier exhibits
a solution for the bypassed path. In `map(x)(idIB)`, the input element
variable `A` occurs in the live overload comparison and in `X <: Ls[A]`.
When `X` is empty, that upper bound
allows any `A`. Choosing `A = ⊥` satisfies overload coverage and bypasses
both result comparisons for every observable output type. This permits the
three overload bounds to stand on their own. If a consequence constrains an
observable argument even when the gate is empty, its guard stays in the scheme.

The pass uses sufficient structural proofs and leaves other comparisons in
place. It never interprets an error from speculative inference as a dead-code
proof. At the end of an inferred function body, a proven empty parameter
domain produces a warning at the parameter and body. Warning checks belong to
that definition. Instantiating its scheme can constrain a caller without
issuing a new warning about the original body.

## Costs and limits

Propagation scans the opposite bounds of the variable it just updated. A
variable with `l` distinct lowers and `u` live uppers can still require
`l × u` pairings. For a selected tail with `k` registered parents, the
reverse index finds one bucket and visits `k` handles, plus amortized
compaction. Hash-table lookup also pays for hashing and comparing the
structured keys. The index stores one handle per registered guarded
occurrence. Scope storage, the per-propagation caches, the recursion stack,
and the types and suffixes themselves all contribute to space use.

These bounds describe the local operations. Distributive normal form can
produce a cross product, composing nested suffixes can expand them, and
closure can generate more obligations. Sharing the continuation in `probe`
avoids duplicating that arm per incoming path. It gives no polynomial bound
on the size of an arbitrary inferred scheme or on the whole solver.

Simplification visits an inferred type as a tree. A type that uses one
component twice at each of `n` levels, such as the type of a pair of a pair
of a pair, has `n` distinct components and `2^n` occurrences of them.
`TypeSimplifier.Rewrite` keeps no record of the types that it has rewritten
and rewrites each occurrence, and the other traversals of the simplifier
visit each occurrence as well.

[Shared components](../hkmc2/shared/src/test/mlscript/slop/logicsub/SharedComponents.mls)
