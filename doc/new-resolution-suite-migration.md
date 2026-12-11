NOTE: This document was written by Codex Astra and has not been deeply reviewed;
it is not meant to be official documentation and
is in fact likely to contain parts that are unintelligible to readers who lack sufficient context.


# New-resolution suite migration

## Suite inventory

**77 of 1,090 tracked worksheets start in legacy mode.** Twelve others start
in 0.3.x and switch to legacy resolution for part of the worksheet.
The counts follow `:.` and `:..` through directory configurations. The total
excludes configuration files and the archived `ucs/staging/` worksheets.
The counts describe the worksheet branch against `hkmc2` at `ea0f8030f`.
With the compiler PRs listed below applied together, 20 of 1,092 worksheets
start in legacy mode and 11 switch modes partway through. Only `apps/parsing/Lexer`
starts in legacy mode among the 176 compilation fixtures in that configuration.
Worksheet paths below are relative to [mlscript](../hkmc2/shared/src/test/mlscript) and omit the `.mls` extension.

| Reason a worksheet starts in legacy mode | Count |
| --- | ---: |
| Compiler changes with a separate regression-test port (listed below) | 57 |
| Interface, fixture, or design blockers listed below | 5 |
| Implicit contextual arguments or instance lookup | 12 |
| Explicit `using` arguments | 1 |
| Deliberate legacy coverage (module-check switch or cross-version import) | 2 |

**Three of 175 compilation fixtures use 0.2.x.** The quasiquote fixtures
`CSP` and `QuoteExample1` need stage-aware resolution of quoted applications
and lowering of imported members. In `apps/parsing/Lexer`, calls to
`Token.space`, `Token.symbol`, and `Token.error` return functions where the
lexer expects tokens because their trailing contextual `LineLookupTable`
argument is missing. [Lexer](../hkmc2/shared/src/test/mlscript-compile/apps/parsing/Lexer.mls)
and [LexerMigration](../hkmc2/shared/src/test/mlscript/newres/LexerMigration.mls)

### Worksheets accompanying compiler fixes

| Compiler concern | Worksheets that start in legacy mode | Count |
| --- | --- | ---: |
| Resolved InvalML symbols, imports, regions and references ([#670](https://github.com/hkust-taco/mlscript/pull/670)) | `invalml/` and `slop/InvalMLSharedPrelude` | 47 |
| Lexical singleton identity and forward reads across lifting ([#663](https://github.com/hkust-taco/mlscript/pull/663)) | `backlog/Lifter` | 1 |
| Function-to-class calling convention ([#662](https://github.com/hkust-taco/mlscript/pull/662)) | `codegen/FirstClassFunctionTransform`, `block-staging/StageSymbols` | 2 |
| Higher-order pattern arguments ([#664](https://github.com/hkust-taco/mlscript/pull/664)) | `ups/examples/ListPredicates` | 1 |
| Quotation stages and imported references ([#665](https://github.com/hkust-taco/mlscript/pull/665)) | `codegen/Quasiquotes` | 1 |
| Explicit module types in signatures ([#669](https://github.com/hkust-taco/mlscript/pull/669)) | `OverloadedModulesInSignatures` | 1 |
| Function argument tuples and detached methods ([#667](https://github.com/hkust-taco/mlscript/pull/667)) | `codegen/PrivateMembers`, `codegen/ThisCallVariations` | 2 |
| Call annotations on local getters ([#666](https://github.com/hkust-taco/mlscript/pull/666)) | `tailrec/Annots` | 1 |
| Diagnostic for assigning to a receiver ([#668](https://github.com/hkust-taco/mlscript/pull/668)) | `basics/BadAssignments` | 1 |

## Failing tests by primary blocker

A regression here means that a valid operation loses information required to
compile it. An intended rejection follows an existing 0.3.x rule. An open case
needs a contract or a language decision. A worksheet can contain all three.
The classifications below identify the first independent failure. A later
“code cannot be run” diagnostic can be a consequence of that failure.

| Primary blocker and worksheets | Classification and evidence |
| --- | --- |
| Generator input — `codegen/Generators` | **Library contract gap.** The current `Iterator[T]` declares zero-argument `next()`. In this fixture, `test.next(123)` sends 123 through `yield*` and expects `{value: 123, done: true}`. Annotating the printing helper alone leaves that call invalid. [GeneratorResults](../hkmc2/shared/src/test/mlscript/newres/GeneratorResults.mls) |
| Resumptive handler result — `handlers/TailResumptiveHandlers` | **Known resolver limitation.** Declaring the base operation as `perform(x: Int): Int` gets the ordinary calls, aborts and arithmetic through resolution. One case returns the continuation itself from the handler and calls the result of the whole `handle`. The resolver publishes an unknown result for a user handler; the operation's declared result describes a different expression. [HandlerResults](../hkmc2/shared/src/test/mlscript/newres/HandlerResults.mls) |
| Transformed pattern outputs — `ups/transformation/PatternIdentity`, `ups/transformation/TermIdentity` | **Regression in resolving valid matches.** The matcher can produce two rebuilt boxes; resolution loses the output fields before `a.value.value` or the counter checks run. The legacy ordinary matcher demonstrates the expected identity and effect order. The existing compiled-matcher sharing failures are separate and must remain observable. |
| Range capture — `ups/examples/Computation` | **Open range contract and missing library member.** `(0 ..= 59) as minute` supplies no receiver interface for `minute.toString()`. The matcher emits two comparisons; its JavaScript comparisons can coerce the input. Integer endpoints alone do not prove that the matched value is an integer. The declared `Str` interface also lacks `padStart`. |

### Proposed changes for the remaining ports

- **Generator interface.** Model the yielded value, completion value and value sent on resumption separately. Preserve the zero-argument iterator interface for existing consumers and test both calls to `next` through `yield*`. This requires a public prelude change. [Prelude](../hkmc2/shared/src/test/mlscript/decls/Prelude.mls)
- **Handler results.** Track what a resumption accepts, what invoking it returns, and what each reachable clause returns to the enclosing handler. Combine those answers with normal completion before checking a selection or call on the result. [Issue #657](https://github.com/hkust-taco/mlscript/issues/657)
- **Pattern outputs.** Give named patterns an output interface that recursive uses can subscribe to. Conjunction produces both outputs; a constructor pattern that transforms a field must describe the rebuilt object's field. Reuse summaries per declaration and type context to bound recursive analysis. Runtime matcher sharing needs a separate criterion: independent transform occurrences must execute independently, including when two uses substitute the same pattern argument. Keep the allocation-identity and counter assertions for ordinary and compiled matches. [PatternIdentity](../hkmc2/shared/src/test/mlscript/ups/transformation/PatternIdentity.mls) and [TermIdentity](../hkmc2/shared/src/test/mlscript/ups/transformation/TermIdentity.mls)
- **Ranges.** Decide whether range patterns guarantee an input type. Such a guarantee needs a corresponding runtime guard in each matcher. If the time example specifically requires numbers, express that requirement in its pattern and declare the JavaScript `Str.padStart` signature.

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

`codegen/NoModuleCheck` compares the legacy module-use restriction with the same expressions under `:noModuleCheck`. The worksheet also keeps four legacy diagnostics for invalid or missing module annotations. Whether a marked parameter may omit its type, as in `fun f(module m)`, remains open. JavaScript 0.3.x accepts the ordinary module values and known constructor alias in both halves.

`slop/strictres/ForeignOperationBase` uses 0.2.x so the 0.3.x consumer
`slop/strictres/ForeignOperationOverrides` imports a base compiled without
new-resolver exposure information.

Twelve worksheets explicitly switch between resolver configurations within the same file.
The ten comparison worksheets are `basics/NewlineOps`, `codegen/ConfigDirective`, `slop/BuiltinErasedSignatures`,
`slop/ImmutableConstructorAndPatternParameters`, `slop/ImmutableParameters`,
`slop/PlainFields`, `slop/PrivateValAssignments`, `slop/UnsafeFieldAssignments`,
`slop/syntax/OperatorArguments`, and `slop/syntax/PrefixLambdas`.
`ups/examples/HindleyMilner` switches at the contextual inference section.
`basics/DynamicSelection` switches for the dereference operation.
