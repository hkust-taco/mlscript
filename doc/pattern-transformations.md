NOTE: This document was written by Codex and has not been deeply reviewed;
it is not meant to be official documentation and
is in fact likely to contain parts that are unintelligible to readers who lack sufficient context.


# Pattern transformations

The [language reference](reference.md#when-transformations-run) specifies
when a transformation can run. This note explains how to check an implementation
against that rule. The code links below point to the
[pattern compilers](../hkmc2/shared/src/main/scala/hkmc2/semantics/ups/).

## What counts as one evaluation?

Consider an application of a pattern to one input. Follow the position of
each transformation through the pattern and the corresponding part of the
input. A single position can have several consumers. If a guard needs the
output and the caller requests it too, compute it once and reuse the value.
The same rule covers two aliases, a binding and a tuple element, and any
copies of the success continuation created during compilation.

Two occurrences of `P` in `[P, P]` occupy different positions even on
`[v, v]`. The same holds for the operands of `P & P`. Each can require one
evaluation. Equal values alone say nothing about whether the transformations
or their captured environments agree. Equivalent applications can share work.
A recursive descent, another fixed-point step or a fresh call can create
another occurrence even at the same source location.

| Consumer | When the value is needed |
| --- | --- |
| Guard, chained pattern or fixed-point step | Before testing or matching the output, even if the test fails |
| Binding read by an enclosing transformation | When that enclosing computation needs the binding |
| Field used only to build a successful result | After the enclosing match succeeds and a consumer requests that result |
| Skipped alternative or rejected field's unused output | Never |

For example, in `[1 => f(), 0]` on `[1, 1]`, the first test succeeds but
the second fails. Nothing needs the value of `f()`. Conversely, in
`(P as x where x == 0)` the guard needs the value of `P` even if it rejects.
Moving every transformation to the end of a match would break the guard.
Evaluating every successful field immediately does needless work and can
throw or diverge in the first example.

## Which binding does a guard read?

In `([x, _] where x > 0) | ([_, x] where x > 0)`, the guards read
different elements. On `[0, 2]` the first guard fails and the second
succeeds. A transformation around the whole disjunction should see `2`.
Sharing a symbol between those two sites can cause the second guard to
reuse the first site's value.

Each written alias owns a symbol. For each name common to both arms,
[`Pattern.Join`](../hkmc2/shared/src/main/scala/hkmc2/semantics/Pattern.scala)
retains the two incoming bindings. A guard resolves names in the pattern
it guards. An inner guard sees the corresponding site and an outer guard
sees the join. This also keeps the shapes inferred for one arm out of the
other arm's guard.

`SplitCompiler` forwards the successful arm's value under the joined symbol.
`Instantiator` maps the contributing sites to a common output field before
specialization flattens alternatives. Neither operation needs to rerun a
transformation. The [guard tests](../hkmc2/shared/src/test/mlscript/ucs/patterns/GuardedPatternBindings.mls)
cover both positions and nested joins.

## Where the implementations share work

* [SplitCompiler](../hkmc2/shared/src/main/scala/hkmc2/semantics/ups/SplitCompiler.scala)
  passes outputs and bindings to success continuations. `LazyScrut.toLet`
  can omit construction of an unused result while generating a split.
  Named matches can also call a worker that returns a suspended output.
  The public `unapply` forces that output before returning `MatchSuccess`.
* [Instantiator](../hkmc2/shared/src/main/scala/hkmc2/semantics/ups/Instantiator.scala)
  memoizes a definition and its instantiated pattern arguments. This keeps
  recursive references finite. It does not cache a result for any runtime
  input.
* [Compiler](../hkmc2/shared/src/main/scala/hkmc2/semantics/ups/Compiler.scala)
  deduplicates patterns into labels and reuses a matcher function for a set
  of labels and a result mode. At runtime, a field matcher can return one result for several
  references to the same label on the same field. `MatchOnly` returns
  success flags. Small sets of eager Boolean results fit in one integer.
  `Full` and `Once` suspend outputs so computing field results ahead of
  a choice cannot run an unchosen transformation. `Once` omits the cache
  when the caller requests the result at most once and no alias shares
  it. A repeated request for the same field, as in `Box(P) & Box(P)`,
  needs a shared result even after the compiler merges the two labels.
  `Eager` passes values directly between matchers. A direct match can
  run the winning transformation when the next operation reads its result.
  Field matchers can run before that choice, so the compiler checks the
  whole pattern graph for literal transformations and construction of
  tuples or plain immutable data without user initialization. The worker
  suspends the final value once at its boundary.
* [FixedPointCompiler](../hkmc2/shared/src/main/scala/hkmc2/semantics/ups/FixedPointCompiler.scala)
  consumes each winning step immediately. A simple step can return its
  transformed value directly. A private failure marker keeps every user
  value available as a result, including `false`, `null` and functions.
  At `@compile P(Q)`, a local self-recursive `P` can supply the machine
  through its method when the definition meets the same compilation
  requirements. The caller matches `Q` against the normal form and
  returns the result of `Q`. An opt-out on `P` or one of its steps
  keeps the explicit specialization at the call site.

Both matchers finish the inner choice before checking an enclosing guard.
In `([x, _] | [_, x]) where x > 0` on `[0, 2]`, the first arm binds
`x` to `0`. The guard rejects the match. Moving the guard into each arm
would let the second arm succeed with `x` bound to `2`.

In an ordinary split, normalization fills an open end with the next
alternative. Putting the guard at that open end would let its failure
retry the choice. For a guarded pattern containing a choice, `SplitCompiler`
finishes the inner split with the winning bindings and any requested
outputs, then checks the guard outside it. A prefix match can also pass
on the unconsumed suffix. Without an inner choice the guard can run
directly in the success continuation.

A compiled guard calls a matcher for the entire guarded pattern.
A Boolean caller can require a value-producing matcher for the guard's
bindings. For example, in `[x, 1 => f()] where x > 0` a Boolean match
needs the value of `x` but only a test of the second element. The
compiler keeps aliases read by the guard and requests Boolean matchers
for unused transformations. It caches these separately from matchers
that return bindings and outputs. The [compiled guard tests](../hkmc2/shared/src/test/mlscript/slop/CompiledPatternGuards.mls)
exercise both modes inside one matcher.

Keeping one matcher per label set and mode limits code growth. To preserve that
sharing, distinguish computing structural tests from requesting the output
of a successful test. Any deferred computation must retain the correct
input and captured bindings and reuse its value for every consumer of that
occurrence. A cache keyed solely by input identity would conflate different
transformations. A cache keyed solely by a pattern label would conflate
different inputs across fields, calls or iterations.

## Deciding whether to rebuild a result

The [reference](reference.md#when-a-pattern-rebuilds-its-result) puts the
decision at the constructor, tuple or record in the source. Consider two
ways to use the same parameter.

```mlscript
pattern Nullable(pattern P) = null | P
pattern Boxed(pattern P) = Cell(P)
```

`Nullable(_)` returns its input on every successful path. It forwards the
result of `P` directly on the second path. In `Boxed`, the `Cell` pattern
has to produce a value from a field that `P` may transform. It therefore
rebuilds a `Cell` even for `Boxed(_)`. An enclosing pattern must use that
result. Reusing the original enclosing object could restore a subclass
of `Cell` or fields that the inner match dropped.

* `PatternAnalysis.preservesOriginalScrutinee` follows named definitions and
  their arguments. When it enters a structure, its fields start with no
  assumptions about the enclosing definition's parameters. Arguments
  supplied within those fields can still establish preservation, as in
  `Pair(Nullable(_), _)`.
* `Instantiator` records the source decision on each structured pattern.
  The decision participates in matcher equality and survives simplification
  and head specialization. `Compiler.completeComponents` uses that decision
  even when all the specialized field matchers return their inputs.
* `NewResolver.listenPreservation` follows the same rule as pattern heads
  resolve. The result determines whether member lookup sees the input or
  the constructed output. See the [class, record and lazy tuple regressions](../hkmc2/shared/src/test/mlscript/slop/PatternOutputShapes.mls).

The new resolver enables compiled matching by default inside a named
pattern's synthetic `unapply`. A top-level match calls that method unless
it requests specialization with `@compile`. Use `@naiveMatching` on a definition
to retain the ordinary matcher. Separate
compilation means the generated method may receive a pattern object whose
implementation its compiler has never seen. A decision at the definition
works both there and at a specialized call site. It requires no runtime
preservation flag on pattern objects or extra argument through forwarding
calls. The cost is that even a wildcard argument can cause reconstruction
and loss of fields.

A parameterless tree fold can use the direct matcher when a single
alternative recurses on the children of a constructor. For example, in
`Add(Fold as l, Fold as r) => l + r` each child supplies a suspended
result to the parent. If the right child fails, the parent discards
the left result without forcing it. A recursive arm can also match
nonrecursive fields directly, as in `Cons(h, Sum as t) => h + t`.
A local function handles direct recursive calls. It returns the output
thunk on success and `false` on failure, so each parent can check the
result without unpacking a `MatchSuccess`. A successful transformation
can itself return `false` when the parent forces the thunk. Calls through
a different receiver use that receiver's matcher.

The remaining alternatives must qualify for direct matching on their
own. Competing recursive alternatives need the multi-matcher to avoid
visiting the same child repeatedly after a failure. See the [fold tests](../hkmc2/shared/src/test/mlscript/slop/CompiledBindingMerges.mls)
and the [comparison with `@naiveMatching` folds](../hkmc2/shared/src/test/mlscript/slop/RecursiveFoldMatchers.mls).

A named pattern definition such as `pattern Argument = Box(Value)`
can test a small local predicate such as `pattern Value = Abs | Lit`
directly in its matcher. An ordinary `if x is Value` calls
`Value.unapply`. A string prefix match calls `unapplyStringPrefix`
to get the remaining string.

The compiler allows up to four tests per predicate, however the
alternatives are grouped. A literal, class, object or wildcard counts
as one. A numeric range needs three tests for the domain and the two
bounds. A character range also checks the string length. These tests
preserve the input and bind no variables. The matcher finishes a choice
before entering the caller, so even when two arms match, a failing
guard in the caller runs only once. Calls through an instance keep
their receiver, and direct calls to `unapply` keep their public
result objects. See the [predicate tests](../hkmc2/shared/src/test/mlscript/slop/UnboxedPatternPredicates.mls).

The JavaScript matcher can reuse an immutable data class instance after
computing all the field outputs. It checks the exact prototype so that a
subclass never replaces a reconstructed base instance. It uses `Object.is`
for each field, which compares objects by reference and distinguishes the
two signs of zero. This optimization applies to plain data classes with no
additional initialization. It includes constructors of an algebraic data
type when their base data class adds no state or initialization.
The [rewrite tests](../hkmc2/shared/src/test/mlscript/slop/CompiledPatternReuse.mls)
check that a traversal can share entire unchanged branches.

### Possible type-level extension

A future type for a pattern parameter could guarantee that every successful
match preserves its input. The type checker would verify the guarantee at
each call, including calls that forward a parameter. With that evidence the
resolver and both matchers could keep the original input of `Cell(P)` and
expose its subclass members. An unconstrained parameter would keep the
current rule. Equal input and output types alone give no such guarantee.
A transformation can return a different value of the same type. Comparing
object identities after a match also cannot establish a guarantee about
every successful input.

## Observing allocation sharing

The [identity tests](../hkmc2/shared/src/test/mlscript/ups/transformation/PatternIdentity.mls)
check the values separately from the implementation's allocation choices.
The [mutable-cell regression](../hkmc2/shared/src/test/mlscript/slop/PatternAllocationSharing.mls)
makes sharing visible by mutating a result **after** the match.

```mlscript
open annotations.{ compile, naiveMatching }

data class Box(value)
class Cell() {
  mut val n = 0
}
pattern Allocate = _ => Cell()
@naiveMatching pattern Ordinary = Box(Allocate) & Box(Allocate)
pattern Twice = Box(Allocate) & Box(Allocate)
pattern Separate = Box(_ => Cell()) & Box(_ => Cell())
pattern Positions = [Allocate, Allocate]

fun observe(a: Cell, b: Cell) = {
  set a.n = 42
  [a.n, b.n]
}

if Box(1) is Ordinary as [Box(a), Box(b)] then observe(a, b)
if Box(1) is Twice as [Box(a), Box(b)] then observe(a, b)
if Box(1) is @compile Separate as [Box(a), Box(b)] then observe(a, b)
if [1, 1] is @compile Positions as [a, b] then observe(a, b)
```

On the JS backend the four results were `[42, 0]`, `[42, 42]`, `[42, 0]`
and `[42, 0]`. Compiled `Twice` reads one field result twice. In `Separate`
the two source terms have distinct identities. In `Positions` the same
generated function runs on different tuple elements. These observations
are implementation-defined. Before mutation every cell must contain zero.

## Regression checks and limitations

The [evaluation tests](../hkmc2/shared/src/test/mlscript/slop/CompiledPatternEffects.mls)
use counters as instrumentation. Programs cannot rely on effects in
transformations. The partial `Zero.apply` example detects premature
evaluation without a counter. The `:fixme` cases cover extraction arguments
that discard outputs. Forcing an entire extraction tuple can evaluate a
component that no argument needs.

The [tuple spread tests](../hkmc2/shared/src/test/mlscript/ups/examples/TupleSpread.mls)
exercise another distinction. `matchComponents` gives the middle pattern
one slice. A binding can consume its output directly. Rebuilding the tuple
places that same output in a spread with the source spread kind. The old
Boolean palindrome avoids rebuilding the tuple, which explains why it can
run despite its ill-typed spread. `GuardedPalindrome` keeps its result
iterable on every successful path.
