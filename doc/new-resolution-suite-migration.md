NOTE: This document was written by Codex Astra and has not been deeply reviewed;
it is not meant to be official documentation and
is in fact likely to contain parts that are unintelligible to readers who lack sufficient context.


# New-resolution suite migration

## Suite inventory

**27 of 1,091 tracked worksheets start in legacy mode.** Ten other worksheets
start in 0.3.x and explicitly switch to legacy resolution for comparison.
The counts follow `:.` and `:..` through directory configurations. They exclude
the archived `ucs/staging/` files and benchmark worksheets that exit before
their bodies. Worksheet paths below are relative to
[mlscript](../hkmc2/shared/src/test/mlscript) and omit the `.mls` extension.

| Reason a worksheet starts in legacy mode | Count |
| --- | ---: |
| Interface, fixture, or design blockers listed below | 12 |
| Implicit contextual arguments or instance lookup | 12 |
| Explicit `using` arguments | 1 |
| Deliberate legacy coverage (module-check switch or cross-version import) | 2 |

**One of 177 compilation fixtures uses 0.2.x.** In `apps/parsing/Lexer`,
`Token.space`, `Token.symbol`, and `Token.error` take a trailing contextual
`LineLookupTable` argument. In 0.3.x those calls return functions where the
lexer requires tokens. [Lexer](../hkmc2/shared/src/test/mlscript-compile/apps/parsing/Lexer.mls)
and [LexerMigration](../hkmc2/shared/src/test/mlscript/newres/LexerMigration.mls)
show the application and its minimal reproduction.

## Failing tests by primary blocker

A regression here means that a valid operation loses information required to
compile it. An intended rejection follows an existing 0.3.x rule. An open case
needs a contract or a language decision. A worksheet can contain all three.
The classifications below identify the first independent failure. A later
“code cannot be run” diagnostic can be a consequence of that failure.

| Primary blocker and worksheets | Classification and evidence |
| --- | --- |
| Explicit module annotations — `OverloadedModulesInSignatures` | **Regression.** With both a class and a module named `ClsMod`, `fun f: module ClsMod = ClsMod` checks the module value against the *class* type. The same mistake checks `module TypMod` against the type alias `Int`. The separate `TrmMod` example already has a rejected declaration. |
| Legacy module restrictions — `basics/BadModuleUses`, `basics/ModuleMethods` | **Intended for ordinary values, open for explicit markers.** JavaScript 0.3.x supports returning a module, storing it and passing it to a function. The suites also expect a malformed result such as `module null` or a parameter marked `module` without a suitable declared type to fail. Those checks require a decision about what the explicit marker guarantees. The first-class module fixture distinguishes frontend behavior from a Wasm backend restriction. [FailedImportFixture](../hkmc2/shared/src/test/mlscript/slop/wasm/FailedImportFixture.mls) |
| Explicit JavaScript receivers — `codegen/PrivateMembers`, `codegen/ThisCallVariations` | **Intended privacy and parameter checks; missing library interface.** An enclosing class can read its private member through `id(this)`; external `f.x` fails during resolution. A detached private method can run with a compatible receiver in JavaScript, but a known function has no declared `.call`. The custom operators additionally call `f.call` on an unannotated exported parameter. |
| Generator input — `codegen/Generators` | **Library contract gap.** The current `Iterator[T]` declares zero-argument `next()`. In this fixture, `test.next(123)` sends 123 through `yield*` and expects `{value: 123, done: true}`. Annotating the printing helper alone leaves that call invalid. [GeneratorResults](../hkmc2/shared/src/test/mlscript/newres/GeneratorResults.mls) |
| Resumptive handler result — `handlers/TailResumptiveHandlers` | **Known resolver limitation.** Declaring the base operation as `perform(x: Int): Int` gets the ordinary calls, aborts and arithmetic through resolution. One case returns the continuation itself from the handler and calls the result of the whole `handle`. The resolver publishes an unknown result for a user handler; the operation's declared result describes a different expression. [HandlerResults](../hkmc2/shared/src/test/mlscript/newres/HandlerResults.mls) |
| Transformed pattern outputs — `ups/transformation/PatternIdentity`, `ups/transformation/TermIdentity` | **Regression in resolving valid matches.** The matcher can produce two rebuilt boxes; resolution loses the output fields before `a.value.value` or the counter checks run. The legacy ordinary matcher demonstrates the expected identity and effect order. The existing compiled-matcher sharing failures are separate and must remain observable. |
| Range capture — `ups/examples/Computation` | **Open range contract and missing library member.** `(0 ..= 59) as minute` supplies no receiver interface for `minute.toString()`. The matcher emits two comparisons; its JavaScript comparisons can coerce the input. Integer endpoints alone do not prove that the matched value is an integer. The declared `Str` interface also lacks `padStart`. |
| Recursive examples — `ups/examples/EvaluationContext2`, `ups/examples/HindleyMilner` | **Intended interface checks, with separate fixture and resolver gaps.** Giving the recursive `freeVars` getters their `Set[Ident]` and `Set[Str]` results resolves the reported `union` failures. In the evaluator, `body: Term` then exposes a call to `subst`, which the worksheet never defines. In Hindley–Milner, annotating `Subst.compose(that: Subst)` and `generalize(typ: Type)` clears those receiver failures; the higher-order `P.unapply`, transformed `Unify` result and contextual `Gen` calls remain distinct problems. |

### Proposed changes for the remaining ports

- **Module annotations.** Carry the explicit module interpretation from each written parameter or result annotation into type resolution, including across imports. Select the module side of a class/module or alias/module pair there. Test the plain type, the marked type and a same-named term independently. Decide whether `module` also restricts the supplied value and which malformed annotations warrant a diagnostic before replacing the old module checks.
- **JavaScript interfaces.** Give `Function.call` a receiver followed by the underlying function's arguments and preserve its return type, alongside `bind` and `apply`. Test it on a detached method with both a valid receiver and a receiver that fails the JavaScript private-brand check. For generators, model the yielded value, completion value and value sent on resumption separately. Preserve the zero-argument iterator interface for existing consumers and test both calls to `next` through `yield*`. These are public prelude changes. [Prelude](../hkmc2/shared/src/test/mlscript/decls/Prelude.mls)
- **Handler results.** Track the value accepted by a resumption, the result of the resumed computation, and the answers a handler clause can return to the enclosing block. Join normal completion with reachable clause returns at that handler. A callable result needs a valid argument list and evidence that the result is callable on that path. Keep the tests for aborting, returning the continuation and calling it later. [Handler implementation](../hkmc2/shared/src/main/scala/hkmc2/semantics/NewResolver.scala)
- **Pattern outputs.** Give named patterns an output interface that recursive uses can subscribe to. Conjunction produces both outputs; a constructor pattern that transforms a field must describe the rebuilt object's field. Reuse summaries per declaration and type context to bound recursive analysis. Runtime matcher sharing needs a separate criterion: independent transform occurrences must execute independently, including when two uses substitute the same pattern argument. Keep the allocation-identity and counter assertions for ordinary and compiled matches. [PatternIdentity](../hkmc2/shared/src/test/mlscript/ups/transformation/PatternIdentity.mls) and [TermIdentity](../hkmc2/shared/src/test/mlscript/ups/transformation/TermIdentity.mls)
- **Ranges and recursive fixtures.** Decide whether range patterns guarantee an input type. Such a guarantee needs a corresponding runtime guard in each matcher. If the time example specifically requires numbers, express that requirement in its pattern and declare the JavaScript `Str.padStart` signature. Implement capture-avoiding substitution for the evaluator and exercise a beta reduction. Give the Hindley–Milner helpers their domain types, then test the independent pattern-output and contextual-resolution dependencies.

### Coverage under 0.3.x

- `basics/BadAssignments` checks the diagnostic for assigning to `globalThis`. `ups/examples/ListPredicates` executes the higher-order pattern argument `(Num as x) => x.toString().length`. `newres/PatternDefinitionBindings` also checks a forward-declared pattern and rejects an unguarded member read in its argument.
- `basics/OpenIn`, `codegen/BadOpen` and `codegen/OpenWildcard` exercise builtin precedence, missing members and ambiguous wildcard imports. `basics/PrefixOps` and `codegen/RandomStuff` check calls on numeric results during resolution. [Open rules](reference.md#15-modules-imports-and-namespaces)
- `basics/ValMemberSymbols` executes an unbound projection of a callable field. `codegen/NestedClasses` constructs through a known alias and reads an inherited field. `basics/CyclicModuleForwarders` distinguishes unrelated declared result types from a well-typed pair of getters that recurse when called.
- `codegen/Modules`, `codegen/ModuleMethods`, `codegen/ThisCalls`, `codegen/ObjectMethodDebinding` and `codegen/SelfReferences` cover checked module calls, explicit JavaScript receivers, loss of the receiver on a detached method call, and module self identity.
- `block-staging/StageSymbols` instantiates the raw JavaScript constructor retrieved from a staged instruction. `block-staging/SymbolRenaming`, `codegen/ConfigDirective` and `codegen/FirstClassFunctionTransform` give exported helpers their callback interfaces. The transformation distinguishes known tuple slots and fields from a direct call through an unknown dynamic selection.
- `codegen/ScopedBlocksAndHandlers` and `slop/TailResumptiveHandlers` declare the operation interfaces while executing their scope and continuation checks. `ups/syntax/InterestingPatterns` uses the pattern's `apply` method and checks both subtree balance and height in one traversal.

### Contextual resolution and explicit arguments

`ctx/ExplicitlySpec` exercises explicit `using` arguments at the call site.
Twelve further worksheets depend on contextual resolution.

- `basics/CompanionModules_Classes`, `ctx/ClassCtxParams`, `ctx/EtaExpansion`,
  `ctx/ForwardTypeClassUses`, `ctx/NestedUsingInstances`, `ctx/Summon`, and
  `ctx/TypeClasses` need automatic argument insertion or instance lookup.
  For example, a forward call returns a function where the test expects
  `"ok"`. `CompanionModules_Classes` also warns on partial construction.
- `basics/MultiParamListClasses` also tests contextual constructor eta-expansion. Extra argument lists are correctly rejected. Its hand-written constructor writes undeclared fields on `Foo0`; declare those fields before using it to test implicit insertion.
- `basics/BadTypeClasses`, `ctx/CascadingTypeClasses`, and
  `ctx/TrickyResolution` change expected diagnostics for invalid or ambiguous
  contextual calls. `ctx/SymbolResolution` inspects the resolved symbol after
  implicit application and also over-applies `R.foo()()()`.

### Deliberate legacy coverage

`codegen/NoModuleCheck` compares the legacy module-use restriction with the same expressions under `:noModuleCheck`. JavaScript 0.3.x accepts the module values and known constructor alias in both halves.

`slop/strictres/ForeignOperationBase` uses 0.2.x so the 0.3.x consumer
`slop/strictres/ForeignOperationOverrides` imports a base compiled without
new-resolver exposure information.

Ten worksheets explicitly switch between resolver configurations within the same file.
They are `basics/NewlineOps`, `codegen/ConfigDirective`, `slop/BuiltinErasedSignatures`,
`slop/ImmutableConstructorAndPatternParameters`, `slop/ImmutableParameters`,
`slop/PlainFields`, `slop/PrivateValAssignments`, `slop/UnsafeFieldAssignments`,
`slop/syntax/OperatorArguments`, and `slop/syntax/PrefixLambdas`.
