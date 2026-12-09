NOTE: This document was written by Codex Astra and has not been deeply reviewed;
it is not meant to be official documentation and
is in fact likely to contain parts that are unintelligible to readers who lack sufficient context.


# New-resolution suite migration

## Scope and results

At `2115b42e9`, **59 of 1,088 discovered worksheets start in legacy mode and
have a test body**. One more, `ElabScratch`, has no body. Of the other 1,028,
nine switch to legacy mode for comparison. The counts follow `:.` and `:..`
through directory configurations. They exclude the 51 archived files in
`ucs/staging/` and six benchmark worksheets that exit before their bodies.

**176 of 177 compilation fixtures use 0.3.x.** The exception is
[`apps/parsing/Lexer`](../hkmc2/shared/src/test/mlscript-compile/apps/parsing/Lexer.mls).
Even with its wildcard opens updated, `Token.space`, `Token.symbol`, and
`Token.error` return functions where the lexer needs tokens. The calls rely on
insertion of the trailing contextual argument for `LineLookupTable`.
[`newres/LexerMigration`](../hkmc2/shared/src/test/mlscript/newres/LexerMigration.mls)
isolates this behavior. Quasiquotes and CSP, InvalML, all seven `flows` examples,
`apps/parsing/ParseRule`, and `nofib/sorting` have been ported.

The worksheet inventory below uses paths relative to
[`mlscript/`](../hkmc2/shared/src/test/mlscript), omitting `.mls`.
In a disposable checkout of `56f03ffef`, all 59 passed in their original
configuration. The inventory is unchanged at `2115b42e9`.
Of these, 58 were tried under ordinary 0.3.x with their existing test commands
and expectations. The remaining file supplies a deliberately legacy import.
Only four passed the version change alone, and **all four changed what their
golden output showed**. No trial supplied an explicit `using` argument.

Setting aside the explicit-argument worksheet, eleven contextual-resolution
worksheets, and the legacy import fixture leaves **46 worksheets**. Four have
tested source translations, two pass after changing a diagnostic expectation,
four pass with changed failure coverage, and the remaining 36 are grouped by
blocker below.

## Why two lifter worksheets remain

Fourteen of the 16 files in [`lifter/`](../hkmc2/shared/src/test/mlscript/lifter)
already import both the parent language setting with `:..` and the local test
settings with `:.`. The local [`.mls`](../hkmc2/shared/src/test/mlscript/lifter/.mls)
enables only `:lift` and `:js`. Adding the parent import to the two remaining
files exposes different issues. **Both have fixture-only ports.** With the
following edits, all 16 passed together under 0.3.x.

| Worksheet | What the trial established |
| --- | --- |
| [`lifter/EffectHandlers`](../hkmc2/shared/src/test/mlscript/lifter/EffectHandlers.mls) | `h.perform(x)` selects from the declared interface of `Eff`. Give the empty class the declaration `abstract class Eff with` followed by `fun perform(x: Int): Int`. The existing handler returns 7 and every golden line is unchanged. |
| [`lifter/ClassInFun`](../hkmc2/shared/src/test/mlscript/lifter/ClassInFun.mls) | Annotate the exposed `perform(): Any` and the callback `test(f: Function)`. The mutability examples compare local and top-level classes at runtime. They add an undeclared field `b` and attempt writes to a declared `val a` on mutable and frozen objects. Use computed access for those operations, e.g. `set c.("b") = "hi"`, `c.("b")`, and `set d.("a") = 0`. Keep ordinary reads of `a`. All runtime expectations pass. Review the changed IR and the existing variadic-class `:todo`, which now fails during resolution. |

`AnonClasses` and `PrivateMutableFields` are already migrated. Once both
remaining files move, the local configuration can import the parent and the
individual files can drop their redundant parent imports.
[`backlog/Lifter`](../hkmc2/shared/src/test/mlscript/backlog/Lifter.mls) is a
separate worksheet whose `:ignore` needs review.

## Other fixture changes verified in isolation

| Worksheet | What is needed |
| --- | --- |
| [`std/LazyFingerTreeTest`](../hkmc2/shared/src/test/mlscript/std/LazyFingerTreeTest.mls) | Use `open LazyFingerTree.{ * }` and qualify the calls to `LazyFingerTree.equals`. With the wildcard change alone, equal views and splices compare false. With the intended equality function, every original golden line matches, including the `materialize()` cases. |
| `backlog/NewWith` | Give `Foo` an annotated, open `foo` member and mark the anonymous subclasses’ overrides. The positive and negative tests pass. Invalid bases now fail during resolution, which changes their diagnostics. |
| `ups/Future` | The block declaring `class Id(name: Test)` after the pattern definition no longer raises its expected failure. Removing that block’s `:fixme` makes the suite pass. Check what type behavior the example should establish before retiring the expectation. |
| `tailrec/Annots` | Modernize the wildcard open. The remaining difference is a warning that `@tailcall test` has no effect on a bare getter reference. Expecting the warning passes. Decide whether this case should support tail calls before changing its expectation. |

Four more worksheets pass on opt-in alone. Each needs a block-by-block review
before accepting its rewritten output.

| Worksheet | Why a passing run is insufficient |
| --- | --- |
| `backlog/Lifter` | The first nested-class example now produces the expected 3. Later ignored cases change which class-instantiation errors they exercise. |
| `backlog/ToTriage` | `:ignore` masks changes to arity, member-access, and runtime errors. |
| `block-staging/Functions` | Tolerated failures move between resolution, staging, and runtime. Some operations never reach the staging pass being tested. |
| `ups/regex/Separation` | The negative block reaches a resolution error and cannot execute. Its old runtime diagnostic came from calling the pattern value. |

## Remaining worksheets by primary blocker

A row names the observed obstacle to keeping the test’s intent. Some worksheets
exercise more than one feature. A changed negative expectation requires checking
the language rule before updating the golden. The
[language reference](reference.md#resolution-interfaces) and
[resolver design notes](new-resolution-design.md) describe the current contracts.

| Blocker | Worksheets | Evidence or next step |
| --- | --- | --- |
| Module types, forwarding, and legacy module checks | `OverloadedModulesInSignatures`, `basics/BadModuleUses`, `basics/CyclicModuleForwarders`, `basics/ModuleMethods`, `codegen/Modules`, `codegen/NoModuleCheck`, `codegen/SelfReferences` | The cyclic forwarders return unrelated nominal module types. Other cases expect errors for passing modules as values, binding `this`, or selecting through a module. Calling `None()` is rejected before runtime. Separate intended 0.3.x behavior from missing validation. |
| Constructors, projections, and extra argument lists | `basics/MultiParamListClasses`, `basics/ValMemberSymbols`, `codegen/NestedClasses` | Over-applying a constructor is caught earlier. The simulated curried constructor writes undeclared fields. The projected `A::x` lacks a callable interface. Conversely, a known class alias in `new c(123)` succeeds where the test expects an error. |
| Method binding, receiver calls, and privacy | `codegen/ModuleMethods`, `codegen/ObjectMethodDebinding`, `codegen/PrivateMembers`, `codegen/ThisCalls`, `codegen/ThisCallVariations` | Some receiver calls succeed where rejection or a debinding exception was expected. Other cases select `.call` on an unknown receiver or fail the privacy check before reaching the runtime test. Preserve the binding and privacy assertions individually. |
| Open names and operators | `basics/OpenIn`, `codegen/BadOpen`, `codegen/OpenWildcard` | The scoped `StrOps.{~}` calls select the unary builtin. Opening a missing member changes where the diagnostic appears. Competing wildcard imports of `None` are ambiguous. Updating wildcard spelling alone cannot preserve the original checks. |
| Invalid applications caught during resolution | `basics/PrefixOps`, `codegen/RandomStuff` | Calling a numeric prefix result or calling the integer returned by a getter fails before the expected runtime behavior. |
| Staging and first-class function transformation | `block-staging/StageSymbols`, `block-staging/SymbolRenaming`, `codegen/FirstClassFunctionTransform` | `new x().call(2)`, selection of `.call` on an unknown parameter, and calls through unannotated exported callbacks can fail before the transformation. The first-class worksheet also has a rejected placeholder and changed diagnostic expectations. |
| Handler operation and resumption interfaces | `codegen/ScopedBlocksAndHandlers`, `handlers/TailResumptiveHandlers`, `slop/TailResumptiveHandlers` | Some cases declare no operation on the handler base. Others call the resumption result or select `.read()` from it. Supplying an operation signature alone does not describe all of those results. See `newres/HandlerResults` for an abortive result. |
| Generator input and resume arity | `codegen/Generators` | The exported printing helper has an unannotated iterator parameter. The declared iterator interface also rejects `test.next(123)`. Zero-argument `.next()` on a generator result already works in `newres/GeneratorResults`. |
| Assignment diagnostic crashes | `basics/BadAssignments` | `set globalThis = 0` throws a compiler exception while lowering the invalid assignment. Produce the intended diagnostic before porting the negative test. |
| Pattern transformation results | `ups/examples/Computation`, `ups/examples/ListPredicates`, `ups/transformation/PatternIdentity`, `ups/transformation/TermIdentity` | A range capture lacks a receiver for `.toString()`. Other transformed results lose the target of `.length` or nested `.value`. The identity worksheets need to execute their allocation and sharing checks. |
| Recursive interfaces and callable patterns | `ups/examples/EvaluationContext2`, `ups/examples/HindleyMilner`, `ups/syntax/InterestingPatterns` | Recursive `freeVars.union` and substitution results lack member interfaces. `InterestingPatterns` uses the pattern `TreeDepth` as a function. |
| Configuration directive coverage | `codegen/ConfigDirective` | Early blocks access `x.call()` or apply an unannotated callback. Port those separately from the later blocks that deliberately exercise language presets and resolver switches. |

### Contextual resolution and explicit arguments

Set aside **`ctx/ExplicitlySpec`** for the branch implementing explicit
`using` arguments. The following eleven worksheets also depend on contextual
resolution, even when their call sites contain no explicit argument.

- `basics/CompanionModules_Classes`, `ctx/ClassCtxParams`, `ctx/EtaExpansion`,
  `ctx/ForwardTypeClassUses`, `ctx/NestedUsingInstances`, `ctx/Summon`, and
  `ctx/TypeClasses` need automatic argument insertion or instance lookup.
  For example, a forward call returns a function where the test expects
  `"ok"`. `CompanionModules_Classes` also warns on partial construction.
- `basics/BadTypeClasses`, `ctx/CascadingTypeClasses`, and
  `ctx/TrickyResolution` change expected diagnostics for invalid or ambiguous
  contextual calls. `ctx/SymbolResolution` inspects the resolved symbol after
  implicit application and also over-applies `R.foo()()()`.

### Deliberate legacy coverage

Keep `slop/strictres/ForeignOperationBase` in 0.2.x while
`slop/strictres/ForeignOperationOverrides` tests importing a base compiled
without new-resolver exposure information. Porting the producer removes the
condition the consumer checks.

Nine worksheets start in 0.3.x and explicitly disable new resolution later.
They are `basics/NewlineOps`, `slop/BuiltinErasedSignatures`,
`slop/ImmutableConstructorAndPatternParameters`, `slop/ImmutableParameters`,
`slop/PlainFields`, `slop/PrivateValAssignments`, `slop/UnsafeFieldAssignments`,
`slop/syntax/OperatorArguments`, and `slop/syntax/PrefixLambdas`. Retire
the legacy comparison blocks when removing the resolver.

## Related coverage already in 0.3.x

`newres/CtxSens`, `ValCtxSens`, `Projections`, `RecursiveEnvironment`,
`SpreadCalls`, `ScopePaths`, `InheritedTypeArguments`, `InterfaceExposure`,
and `RecursiveGetters` exercise capture identity, recursive results, and
exposed interfaces. `newres/MutationFlow` covers mutation. The host array
declarations in [the Prelude](../hkmc2/shared/src/test/mlscript/decls/Prelude.mls)
also have precision gaps. `concat` and `Array.from` return `Array[Any]`,
`reduce` requires an initial accumulator, and the `splice` signature does
not distinguish the optional deletion count from inserted elements.
`newres/MutableArrays` exercises the `splice` case.
