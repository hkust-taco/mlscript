NOTE: This document was written by Codex Astra and has not been deeply reviewed;
it is not meant to be official documentation and
is in fact likely to contain parts that are unintelligible to readers who lack sufficient context.


# New-resolution implementation invariants

This note describes the resolver's implementation contracts. User-facing rules
are in the [language reference](reference.md#resolution-interfaces); outstanding
ports and implementation gaps belong in the [migration worklist](new-resolution-suite-migration.md).

## Reviewing resolver state

**Every table needs a reason to exist.** Apply this review to `NewResolverState`,
`ResolutionWorkspace`, source metadata, and anything a listener or deferred
diagnostic retains. Moving an unnecessary table into temporary storage still
pays for every insert, lookup and allocation.

1. **What breaks without it?** Give a reproducer, an invariant with a counterexample,
   or a shared input on which recomputation has unacceptable cost. A worksheet
   quirk alone cannot justify compiler state.
2. **Who already knows the answer?** Check the syntax, symbol, producer, candidate
   key and existing graph edges. A node that already records an erroneous application
   can suppress another arity diagnostic. Tracking every previously reported count,
   as `reportedArities` did, adds no useful distinction. Continue to propagate later
   valid candidates. See [ArityDiagnostics.mls](../hkmc2/shared/src/test/mlscript/slop/ArityDiagnostics.mls).
3. **What distinguishes two entries?** Vary the receiver, source site, import path
   and activation independently. Keep only the dimensions that change the answer.
   Explain when a result must exist before replay, who can write it and how many
   entries a shared DAG or recursive definition can create.
4. **When is the last read?** Choose the shortest lifetime below. Review both the
   simple implementation and its worst-case time and space. Check the whole path
   from a cached artifact, including closures, method references, lazy values,
   implicit arguments, keys and synthetic outer links.

| Lifetime | Examples and boundary |
| --- | --- |
| Traversal | Visited nodes, exposure work queues and watches. Cancel observers even on failure. |
| Block | Settle references, collect distinct diagnostic witnesses, check access and validate written types. Seal original non-symbol hosts and the block's erasure observations. |
| Compilation | Keep the consumer's memoized answers, type builders, pending forward work and erasure inputs through their last use. Lowering forces erasure and uses its results. `CompilerCtx.withUnitState` releases the workspace before publishing a module or prelude, including an erroneous one. It also runs cleanup if the build throws. |
| Artifact | Consumers need source facts, completed decisions, producer and binding identities, ordered candidates, live inference edges and intermediate exporters' private host copies. The compiler also keeps erased signatures, IR, ABI, dependencies and replayable diagnostics. |

Record a declaration's lexical scope once in its defining unit. For a reference
or selection, use the flow symbol as the key for both the site and its syntax.
A type node knows whether it needs validation as a written type. Probing the
type of a parent selection alone creates no such obligation. A foreign legacy
annotation without a stored interpretation needs a consumer-owned node.

Review diagnostic suppression separately from inference. In the defining
block, the first unsupported receiver sets the checked index's error flag.
Later valid receivers must still supply element shapes. A consumer
can report a new failure without changing completed syntax.
[CheckedIndexDiagnostics.mls](../hkmc2/shared/src/test/mlscript/slop/CheckedIndexDiagnostics.mls)
shows why activation identity is a poor test for new evidence. Making an
unrelated tag parameter generic can create two activations even when both
calls pass the same invalid value. Reporting once per activation would
point to the same definition twice.

A cache hit must work with no active workspace. Recompute member lookups,
type dependencies, regularity and spread summaries in the consumer. Within
that compilation, memoization bounds repeated traversal of shared inputs.
Retaining a memo across units requires evidence that reuse pays for its retained
keys, values and lookup machinery. Weak references are suitable only if eviction
at any time preserves correctness and acceptable worst-case work. Recreating a
producer or replaying a recursively installed edge can change inference.

The [retention test](../hkmc2/jvm/src/test/scala/hkmc2/ResolverRetentionTest.scala)
walks strong references by identity from real cache entries and reports a
retaining path. It also compares the exporter's graph before and after imports.
Use growth tests for asymptotic claims. Measure retained bytes with a live
cache separately from allocations, peak memory and runtime.

## Inference ownership and completed references

[`NewResolverState`](../hkmc2/shared/src/main/scala/hkmc2/semantics/NewResolverState.scala)
owns one reusable graph per compilation unit.
[`ResolutionWorkspace`](../hkmc2/shared/src/main/scala/hkmc2/semantics/ResolutionWorkspace.scala)
holds its temporary work. Listeners have
type `TermShape => ResolutionContext ?=> Unit`. An immutable `ResolutionContext`
selects the consuming state, import path, and active substitution; changing the
substitution never creates another resolver state. Imported callbacks access hosts
through that context. Importing copies accessed hosts' candidates and
listeners lazily; caches consult individual source entries on demand. It must
not copy or enumerate an exporter's entire resolver maps.

Type-parameter references retain their originating host. This lets exporter-private
inference on third-party parameters survive re-exporting. Legacy annotation
interpretations also remain local. Consumer callbacks must leave shared prelude
syntax untouched. The process-wide `Term.Missing` placeholder has no defining
unit. Each consumer uses its own host copy, including the first consumer.

Completion seals each file or diff-test block's recorded decisions and original
host data read by erasure/lowering. Symbol flow and elimination listeners remain
active against private host data, but cannot change completed reference targets.
This applies even between worksheet blocks sharing an elaborator state. An unknown
reaching a sealed elimination can still report an error without changing its target.

The values that erasure reads for a block's declarations (`ResolvedValues`) are local to
the resolution of that block. Their subscriptions carry the slot and a block identity.
Before expanding a candidate and before recording a view, each callback checks that
identity in the active consumer. This also rejects views delivered after completion
without a new source value. Only the workspace holds the collected candidates.
`InterfaceExposure` accounts for values from other units by supplying unknown
inputs through the exposed interface before completion.
`ResolvedValuesTest` checks this isolation.

Erasure takes annotated member and lambda results from the signature.
`registerDefinitionSignature` and `checkDeclaredResult` already constrain the
body, including explicit returns, so these results need no erasure subscription.
Parameters differ. A separate signature supplies the incoming representation,
and expanding an unused inline parameter's type can diagnose an invalid
tuple spread, including through a forward or generic alias
([examples](../hkmc2/shared/src/test/mlscript/slop/SpreadTupleAnnotations.mls)).

[`PublisherTest`](../hkmc2/jvm/src/test/scala/hkmc2/PublisherTest.scala)
checks independent consumers and unchanged source candidates and listeners,
cycles, reentrant replay, transitive private inference, and bounded copying
in the presence of unrelated exporter hosts. `newres/GenericMethods.mls` covers
exported mapped arrays and imported generic functions and methods.

## Resolution is not type checking

Resolution determines what each selection, call, and other reference denotes: the member
that a selection reads, the function or method that a call invokes, and the overload that
applies. It does not establish type safety, which is the job of the type checker, and it
does not try to prevent the runtime errors of programs that the type checker rejects:

- It takes written types as given. It does not check that a value has the written type of
  the parameter, field, or variable that receives it, or that an override agrees with the
  signature it overrides.
- An ill-typed program can compile and misbehave at run time. In `VarianceSoundness.mls`,
  resolution honors a written `Array[Child]` interface while the execution inserts a `Base`
  into the array; the type checker must reject that program.

Resolution reports errors for some ill-typed programs: a selection whose candidates include
a value without the selected member has no target for that value. These errors follow from
resolving the selection; resolution does not owe them. A resolution bug therefore shows in a
well-typed program, as a selection or call that resolution rejects, leaves without a target,
or resolves to the wrong definition. A runtime error of an ill-typed program that compiles is
no such evidence. Diff tests that keep such a program pin its runtime error with `:re`, without
`:breakme` or `:fixme`.

## Flow insensitivity

Resolution is intentionally not flow-sensitive. A variable, field, or expression has one
set of candidate values for the whole program: every value that some execution can make it
hold, whenever that happens. Resolution does not order assignments, reads, and copies:

- A read of a mutable variable or field returns its initializer and every value assigned
  to it, including by an assignment that executes after the read.
- A copy holds every value of its source. A record spread copies a field's initializer and
  all the values assigned to that field, including after the copy was made.

Scopes, call sites, and type arguments separate candidates, as the following sections
describe. Program order never does.

An error that only a value from a later or an earlier point of the execution explains is
therefore correct. It is not a precision gap to close:

```
let declared = {mut item: {a: 1}}
let copied = {...declared}
set declared.item = {b: 2}
copied.item.a
```

Eager resolution rejects the selection of `a`: `copied.item` reads the field of `declared`,
which also holds `{b: 2}`. For the same reason, it rejects `x.a` after `let x = {a: 1}` if
`set x = {b: 2}` occurs anywhere in the scope of `x`, even after the read.

Diff tests pin such errors as expected behavior (`:e`), without `:fixme` and without a
to-do about accepting the program. Do not add resolver state that orders assignments,
reads, or copies. `slop/strictres/MixedRecords.mls` (`assignmentAfterCopy`) and
`newres/MutationFlow.mls` cover these cases.

## Captures and generic flow

[Instance types and parameter constraints](new-resolution-type-value-flow.md)
specifies instance wrappers, input/output constraints, variance, canonical binder
instances, shared body views, and partial-signature inference. Its
[shape roles](new-resolution-type-value-flow.md#value-views-consumed-schemes-and-activation-events)
section distinguishes captured value substitutions, consumed callable schemes,
and inference-event activations, with examples and their representation invariants.
[Regular structural types](new-resolution-regular-types.md) specifies normalization
and the conservative recursion restriction. Do not duplicate those algorithms in
member lookup or value-flow handling.

Context fragments compose from a definition to its consumer; argument flow
traverses that composition in reverse. A class and its constructor share one
resolution boundary. Methods capture their enclosing instance scope as well as
the enclosing function scopes. Alias qualification and structural type-field
projection introduce no value boundary; modules introduce no invocation boundary.

[Lexical paths in resolution](new-resolution-scopes.md) derives the normal form,
boundary agreement, and depth bound from walks in the lexical scope tree. It also
states the endpoint obligations on producers and the separate requirement for
stable identities in recursive inference graphs.

A normalized mark path contains entries followed by exits, with no repeated
lexical boundary in either direction. `Shape.scala` enables assertions for this
invariant. Checking each new tail costs linear time in its depth; it must not be
replaced by truncating or widening paths. In particular, wildcard exit followed
by wildcard entry is not an identity: it can discard a caller's activation ID.
Reference transport uses the same operations as ordinary value flow.

The prelude uses its own `#lang(0.3.x)` directive. Its loader applies file
configuration before elaboration and erasure, and supplies the block's original
symbols for builtin lookup during bootstrap. Its signatures therefore carry the
same `Capture` syntax as other new-resolution declarations.

Legacy consumers can read completed new-resolution signature symbols through
`legacyResolvedSym`. The lookup asserts that the referenced block is complete and
shares erasure's symbol-selection rules, including ambiguity and error checks.
It does not resolve imported syntax again or observe incomplete candidate sets.

`newres/SpecializationCaptures.mls`, `RecursiveEnvironment.mls`, and
`ConstructorFieldRecovery.mls` exercise captured specialization, recursion, and
partial construction. `PrimitiveMembers.mls`, `Arrays.mls`, `GenericMethods.mls`,
and `MutableArrays.mls` exercise prelude signature captures and array member paths.
Receiver reconstruction and omitted-argument context precision are
[deferred improvements](new-resolution-future-work.md).

## Declared interfaces and exposure checking

Type interpretations retain arrows, type arguments, and lexical captures.
At block completion the resolver checks each written type after its operands.
A forward declaration can supply a missing constructor, and a second wildcard
import can make a name ambiguous. Only a unique constructor determines how
many arguments an application accepts. For an alias, its own parameters
determine that count. The resolver checks the alias body once at its declaration.
[TypeApplicationResolution.mls](../hkmc2/shared/src/test/mlscript/slop/TypeApplicationResolution.mls)
exercises these checks with code generation disabled.

Generic aliases and inherited declared interfaces substitute their arguments;
declared member selections carry those contexts without reading implementation
value flow. An unannotated member read through a declared interface produces an
unknown shape, rather than consulting its initializer or method body.
Inferring these missing member types is a [deferred improvement](new-resolution-future-work.md#inferred-member-signatures)
that also requires override compatibility checks.
Callback parameter types constrain implementation parameters, and callback results
constrain inferred type arguments. `newres/DeclaredTypes.mls` covers these paths,
separate signatures, tuple constraints, and distinct generic instantiations.

[`InterfaceExposure`](../hkmc2/shared/src/main/scala/hkmc2/semantics/InterfaceExposure.scala)
checks values reachable through a file's exposed interface before completion.
Each worksheet block using new resolution starts its own pass from its public
definitions, top-level bindings and result. This runs even with strict resolution
disabled. The pass seeds unannotated parameters with `UnknownValueShape`
and follows returned functions, record and tuple contents, public instance
members, and both interpretations of exposed overloads.
Callable result annotations constrain returned implementations through their
declared domains. Private helpers retain local inference unless their values escape.

Discovery uses a queue and temporary observers of shape publishers. Each pass
processes each distinct shape once, with listeners discovering subsequent
candidates. Observers detach before completion and are never copied into
consumer states. Imported new-resolution definitions have already had their
interfaces checked and are not recursively checked by importers.

A later block can expose an earlier function again without scanning every
earlier definition. In [Records.mls](../hkmc2/shared/src/test/mlscript/basics/Records.mls), several
blocks return the variadic function from `t`. Each result lets an external caller
supply a non-callable child. Each diagnostic points to the same call to `child`
and identifies the result that exposed the function in that block.

Unknown values and unresolved spreads carry shared, lazy provenance. Messages,
locations, and diagnostic chains are materialized only on error; provenance does
not affect shape equality. Diagnostics can identify the parameter and the storage
and return steps that expose it. `newres/InterfaceExposure.mls` covers discovery,
typed closures, overloads, and later exposure of a private definition from an
earlier block; its expected failures also document remaining precision gaps.

## Structural and dynamic shapes

Record fields have their own `BlockMemberSymbol`s. Lookup follows overwrites and
spreads in source order, preserving selected values' shapes and captures. Named
fields in term tuples are expressions, not type annotations. Tuple shapes group
them into one trailing record, matching lowering while retaining source evaluation
order, last-write-wins lookup, computed-key uncertainty, and property identities
across imports. See `newres/NamedFields.mls`, `ImportedNamedFields.mls`, and
`RecordInterfaces.mls`.

Tuples preserve zero-based projections and expose the builtin Array interface.
An Array callback receives candidate shapes from every element. The
[language reference](reference.md#10-arrays) specifies mutable-array behavior and
the restriction imposed by explicit element annotations.

For a mutable literal, all element reads and writes use the builtin `Array[T]`
parameter's symbol. Marks distinguish allocations and enclosing calls. Cache the
nominal view before subscribing to the initializer so empty arrays can receive
writes and recursive arrays can refer to themselves. Numeric projections, spreads,
patterns, and callbacks all use the same element endpoint.

The nominal interface is located at the literal's use site. Its element reference
carries the allocation exit; the interface itself does not. Member lookup already
exits the nominal class scope. Adding the allocation exit to the entire view would
therefore cross that boundary twice. Initializer shapes enter the allocation
context before reaching the parameter host.

When an array is returned or otherwise exposed to callers, `InterfaceExposure`
also follows its element shapes. A function stored in that array must be checked
for calls from outside the compilation unit, just like a directly returned
function. `newres/MutableArrays.mls` and `CompilerTest` cover element flow,
separation between calls and importing compilation units, and exposed functions.
See the [migration worklist](new-resolution-suite-migration.md) for the remaining
`splice` contract and storage-reassignment gaps.

When an array's element shape is unknown, indexed access produces an unknown
shape; that does not authorize arbitrary member access on the result.
Tuple-pattern transfer handles leading, trailing, and rest elements, including
declared Array element types. See `newres/Arrays.mls` and `TuplePatternBindings.mls`.

An unknown-length tuple segment retains a deferred element field, just as a
fixed tuple position does. Tuple views instantiate both through the same field
representation, and indexing, array interfaces, argument transfer, and patterns
observe that field through `listenTupleField`. Unknown length does not erase the
element's type arguments or captured environment. A positional selection after
a spread includes every field that can occupy that position, including a fixed
suffix when the spread is empty; positions before a spread remain precise.
`newres/ArraySpreadViews.mls` covers these cases and distinct generic callers.

`DynShape` is distinct from `UnknownValueShape`: recursive widening, mutable reads,
and other losses of precision do not license dynamic lookup or calls. Known invalid
alternatives still report errors alongside dynamic candidates. Constructor patterns
narrow unknown inputs to declared class interfaces, retaining unknown type arguments
and provenance for unannotated fields instead of specializing them from local calls.

Dynamic selections have no fabricated nominal definition. Lowering retains the
runtime receiver and property name. Dynamic values propagate through record/tuple
spreads and unique wildcard imports; competing wildcard receivers still need
disambiguation. Class projections, constructor patterns, and type references require
known, unambiguous identities. See `newres/Dynamic.mls`, `Records.mls`,
`SpreadCalls.mls`, and `loose/Targets.mls`.

## Candidate identity

Graph producers compare by identity. Tuples, records, and declared-type instances
must be built through their canonical factories because their identities anchor
inference hosts. Immutable views use `ShapeIdentity.key` to compare their source
and effective substitution without including diagnostic witnesses. Member lookup
uses the observation itself so that errors retain its diagnostic evidence.

`ValueKey` caches hashes of immutable fields; keys must never include live
publisher contents or inferred bounds. `DeclaredType` interns semantic references
in the consuming unit while retaining each observation's witnesses. Importing
normalizes references without changing the exporter, and cross-unit equality
visits each shared reference pair once to avoid exponential traversal of type DAGs.

`instantiateShape` projects substitutions onto the value's binder support before
constructing a view. Captured bindings take precedence over incoming bindings;
activation environments remain separate. See
[binder support](new-resolution-type-value-flow.md#shared-bodies-and-contextual-constraints).

`Candidates` deduplicates with the payload type's key and preserves publication
order. Ordinary iteration and subscription replay use a snapshot; `foreachGrowing`
also visits candidates appended during callbacks.

## Recursive getter results

Parameterless definition bodies have a shared result host, cached by definition
and generic activation before following the body. Recursive references subscribe
to that host instead of traversing the body again. An unproductive cycle has no
normal result candidates; a productive branch publishes candidates through the
cycle, with the publisher suppressing duplicates. No unknown or dynamic fallback
is introduced to stop recursion.

The host stores results at the body's lexical endpoint, including their activation
events. Each reference still applies its own exit and capture marks. Resolver-state
caches and consumer-local publisher copies preserve this graph across imports
without sharing mutable inference between consumers. `newres/RecursiveGetters`
checks cycles, later candidates, captures, generic specializations, imports, and
runtime getter effects.

## Normal results of control flow

Resolution must agree with lowering about which expressions produce values.
Assignments, `drop`, imperative conditionals, and loops return unit; their
operands or branch results must not supply the result's member interface.
A normally completed `try` returns its body's value, preserving its capture
marks, while the `finally` clause runs for effects. `throw` and `continue` supply
no normal result. `newres/ControlFlowResults.mls` checks these contracts, including
backtracking assignment and independent calls through cleanup blocks.

For example, `try read() finally close()` returns the result of `read()`
when both calls succeed. The JavaScript backend also runs `close()` when
`read()` throws or the protected body returns early. A cleanup that throws
replaces any pending result or exception. Enclosing cleanup blocks then
run from innermost to outermost. See `slop/SourceFinally.mls` for executable
examples using the source syntax.

## Overloads, foreign declarations, and lowering

Ordinary values select function/constructor overloads; selection receivers select
companion modules. Preserve this distinction through nested captures and wildcard imports.
`newres/OverloadedCalls.mls` covers direct, generic, stored-function, module-member,
and captured uses.

Bare classes can share their name with a function definition that has a parameter
list. The generated function owns the class reference, so JS uses the existing
`.class` property for references, selections, and imports. Arbitrary values,
parameterless functions, and term declarations cannot supply that companion:
their results may be primitive, aliased, or frozen, and must never be augmented.
Instance methods cannot supply per-instance companions either, because their
function objects are shared. Inlining may replace calls to a companion function,
but must preserve its binding while the class is used. WASM identifies constructor
functions by their class symbols, separately from explicit function companions.
Session imports follow the selected definition and cast target, rather than MIR
`freeVars`, which tracks lexical bindings introduced by `Scoped`. Importing a
class must not also import its function companion: the two have independent
signatures and can be shadowed independently in later worksheet blocks.

Foreign declarations expose call and constructor capabilities explicitly.
The JS backend uses native class values for `new` and patterns without generated
MLscript `.class` storage. Bodyless foreign methods use foreign-call normalization
even when `declare` is on the enclosing class, so JavaScript `undefined` results
follow the existing unit normalization. Prelude declarations are parsed as one
compilation unit, permitting references across blank lines.

Generated runtime-helper selections, such as `runtime.assertFail`, are synthetic;
they do not provide a fallback for unresolved source selections. Free-variable
collection and assignment lowering must handle resolved direct references and
retain the existing binding/assignment checks. Constructor-pattern resolution
discards every nested capture when recovering class identity; leaving one behind
can make generated patterns test a constructor function instead of its class.

## Implicit namespaces

User-facing rules are in the [language reference](reference.md#implicit-namespaces).
An unbound capitalized value is an `UnresolvedRef` with `NameLookup.NamespacesThenWildcards`.
A leading-dot selection is one with `NameLookup.LeadingDot` and no wildcard prefixes. It
initially publishes a `NamespaceProbe`; as flow reveals namespaces, it immediately
looks up and publishes their candidates. Block settlement decides wildcard fallback
and diagnoses the resulting candidates. The probe travels along ordinary value edges and
through the operations of the chains rooted at the reference, which derive their result
from an operand: selections (including projections and checked or dynamic accesses),
applications, type applications, and instantiations (with `new` or `new!`).
Chained selection receivers (`Rcvr(chained = true)`) and the class operand of an ordinary
`new` expression (`Clss(allowImplicitNamespaces = true)`) can use an implicit namespace.
For `extends P(args)`, `Parent` marks the synthetic construction. Its operand `P` uses
explicit bindings and wildcard imports, as do ordinary types and annotations.

In a public self-type, `SelfType` carries the expected class through Boolean type
combinations and the heads of applications and selections. An unbound capitalized
identifier gets the usual namespace lookup. As soon as the class definition is
available, `selfTypeNamespaces` supplies it directly to `classNamespaces`, the
nominal case of expected-type lookup. This needs no synthetic instance or type
application. The type interpreter ignores namespace probes and validates the
declarations that the lookup supplies.

The probe is not a value, wherever it arrives: as a value, or as the view of a type
variable that it reached. `ShapeObserver` dispatches observed shapes to distinct value
and probe callback types, preserving the original shape and marks without a wrapper.
`listenInstanceViews`, `listenTermViews`, `listenReceiver`, and `listenClass` use it to
hide probes from value consumers and deliver them to the chains that pass them on.
`listenInstanceFlow` and type-view hosts retain both kinds of flow, as their consumers
can need either. `inferTypeArguments` records an observation before following either endpoint,
then observes probes reaching a declared type, directly or as the view of a type variable.
A probe stands for a value of the whole required type, whose namespaces `typeNamespaces`
discovers. The same observation key governs structural constraints and namespace discovery;
there is no separate relation table that could discard a later argument's namespace.
A constructor pattern's head instead observes the values that reach its scrutinee
(`scrutineeNamespaces`, in `matchShapePat`), before the views of declared types erase
the declarations that these types name. `valueNamespaces` follows the types of declared
values, including the values that reach their type parameters, and the classes of
instances. Record patterns read the fields of their input with the member lookups of
selections, at a site that the elaborator records.

Interned type references include local alias annotations and the identities of their
arguments. Ordinary types carry no namespace annotation and serve directly as view and
constraint keys. There is no parallel observation graph. Thus `Box[FirstAlias[X]]` and
`Box[SecondAlias[X]]` retain different argument references without attaching the argument's
namespaces to `Box` itself. Projecting a field exposes that argument's annotated type.
Diagnostic locations do not participate in interning. Per-use interpretations of synthesized
nodes preserve diagnostic witnesses and operand order, and must have the same child types
as the interned source.

Expanding an alias with a companion or declaring namespace prepends its identity to a local
`TypeNamespaces` priority list. The first occurrence of an alias is enough: for a fixed
name and lexical scope, trying it again cannot discover a different provider. Repeated
`Identity[Identity[A]]` forwarding therefore reaches the same annotated reference. Aliases
with no namespaces add no metadata. Eager argument reduction remains necessary for the
current recursive cache scheme, so suspended alias applications cannot accumulate in its
substitution environments. The interner stores child references without diagnostic payloads
and imports each shared reference once into the consuming unit.

`typeNamespaces` follows the type graph using the ordinary `reduceType` application rules.
It first tries the type's local alias priorities, then its head constructor, body, or inferred
values. Each class or alias contributes the first of its own namespaces (its companion,
then its declaring module) that provides an accessible member (`firstProvider`). Required
types constrain probes; provided type parameters additionally observe incoming values.

Boolean components that survive normalization contribute independently. An annotation on
a Boolean formula distributes its priorities over the surviving atoms when the formula is
combined again. Distinct annotated atoms remain distinct; recursive normalization needs no
separate merge of namespace observations. Discarded components contribute no namespaces:
`Any | A` has the namespace behavior of `Any`, and `A | (A & B)` has that of `A`.
`ImplicitNamespaces.consulted` decides each namespace once per reference: it is pending
until defined, then missing the name, inaccessible, selected through a path from
`AccessPath.valuePath` (whose paths carry the same `Capture`s as written references),
or found late.

`settleUnboundReferences` runs before interface exposure and block completion, and takes
the references of the current block from `accessSites`. It lets capitalized references
without namespaces fall back to their wildcard imports in source order, then diagnoses
missing and ambiguous names. Namespaces revealed afterwards are reported against the
settled candidates and never change them; `AccessPath.reachable` checks their paths
without building them. `LeadingDotSelections.mls` and the `ImplicitNamespace*.mls` files
in `slop/` cover these rules.
