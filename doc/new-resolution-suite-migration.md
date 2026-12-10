NOTE: This document was written by Codex Astra and has not been deeply reviewed;
it is not meant to be official documentation and
is in fact likely to contain parts that are unintelligible to readers who lack sufficient context.


# New-resolution suite migration

## Suite inventory

**20 of 1,091 tracked worksheets start in legacy mode.** Eleven others start
in 0.3.x and switch to legacy resolution for part of the worksheet.
The counts follow `:.` and `:..` through directory configurations. The total
excludes configuration files and the archived `ucs/staging/` worksheets.
Worksheet paths below are relative to [mlscript](../hkmc2/shared/src/test/mlscript) and omit the `.mls` extension.

| Reason a worksheet starts in legacy mode | Count |
| --- | ---: |
| Interface, fixture, or design blockers listed below | 5 |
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
| Generator input — `codegen/Generators` | **Library contract gap.** The current `Iterator[T]` declares zero-argument `next()`. In this fixture, `test.next(123)` sends 123 through `yield*` and expects `{value: 123, done: true}`. Annotating the printing helper alone leaves that call invalid. [GeneratorResults](../hkmc2/shared/src/test/mlscript/newres/GeneratorResults.mls) |
| Resumptive handler result — `handlers/TailResumptiveHandlers` | **Known resolver limitation.** Declaring the base operation as `perform(x: Int): Int` gets the ordinary calls, aborts and arithmetic through resolution. One case returns the continuation itself from the handler and calls the result of the whole `handle`. The resolver publishes an unknown result for a user handler; the operation's declared result describes a different expression. [HandlerResults](../hkmc2/shared/src/test/mlscript/newres/HandlerResults.mls) |
| Transformed pattern outputs — `ups/transformation/PatternIdentity`, `ups/transformation/TermIdentity` | **Regression in resolving valid matches.** The matcher can produce two rebuilt boxes; resolution loses the output fields before `a.value.value` or the counter checks run. The legacy ordinary matcher demonstrates the expected identity and effect order. The existing compiled-matcher sharing failures are separate and must remain observable. |
| Range capture — `ups/examples/Computation` | **Open range contract and missing library member.** `(0 ..= 59) as minute` supplies no receiver interface for `minute.toString()`. The matcher emits two comparisons; its JavaScript comparisons can coerce the input. Integer endpoints alone do not prove that the matched value is an integer. The declared `Str` interface also lacks `padStart`. |

### Proposed changes for the remaining ports

- **Generator interface.** Model the yielded value, completion value and value sent on resumption separately. Preserve the zero-argument iterator interface for existing consumers and test both calls to `next` through `yield*`. This requires a public prelude change. [Prelude](../hkmc2/shared/src/test/mlscript/decls/Prelude.mls)
- **Handler results.** Track what a resumption accepts, what invoking it returns, and what each reachable clause returns to the enclosing handler. Combine those answers with normal completion before checking a selection or call on the result. [Issue #657](https://github.com/hkust-taco/mlscript/issues/657)
- **Pattern outputs.** Give named patterns an output interface that recursive uses can subscribe to. Conjunction produces both outputs; a constructor pattern that transforms a field must describe the rebuilt object's field. Reuse summaries per declaration and type context to bound recursive analysis. Runtime matcher sharing needs a separate criterion: independent transform occurrences must execute independently, including when two uses substitute the same pattern argument. Keep the allocation-identity and counter assertions for ordinary and compiled matches. [PatternIdentity](../hkmc2/shared/src/test/mlscript/ups/transformation/PatternIdentity.mls) and [TermIdentity](../hkmc2/shared/src/test/mlscript/ups/transformation/TermIdentity.mls)
- **Ranges.** Decide whether range patterns guarantee an input type. Such a guarantee needs a corresponding runtime guard in each matcher. If the time example specifically requires numbers, express that requirement in its pattern and declare the JavaScript `Str.padStart` signature.

### Coverage under 0.3.x

- In parameter and result annotations, `module ClsMod` selects the module and plain `ClsMod` selects the companion class. The same distinction applies to a module and a type alias, including when the name is imported. The marker on a generic module selects the head of the annotation. Its type arguments use ordinary type lookup. [OverloadedModulesInSignatures](../hkmc2/shared/src/test/mlscript/OverloadedModulesInSignatures.mls)
- `basics/BadModuleUses` and `basics/ModuleMethods` accept passing, storing and returning ordinary module values. They reject using a module as a constructor pattern, instantiating it with `new`, and passing an integer where a particular module is required.
- `codegen/PrivateMembers` checks that an owner can call its private method through `id(this)` and that external access fails during resolution. When its getter returns `Function[[], Int]`, `y.call(f)` invokes the detached method with `f` as JavaScript’s `this` and zero ordinary arguments. `y.apply(new Foo(2), [])` supplies a different receiver and an empty argument tuple. Reading the private field succeeds on either `Foo` instance and fails on a record with a public `x`. For `Function[A, B]`, both methods return `B`. The resolver checks that `call` receives a receiver and that `apply` receives its argument tuple. Checking the exact length of a tuple-typed rest parameter in `call` remains open. `codegen/ThisCallVariations` exercises explicit receivers through different operator precedences. [PrivateMembers](../hkmc2/shared/src/test/mlscript/codegen/PrivateMembers.mls) and [Prelude](../hkmc2/shared/src/test/mlscript/decls/Prelude.mls)
- Named functions, lambdas, arrow types, and partially applied functions and constructors conform to the prelude’s `Function[S, T]`. `S` describes the next argument tuple, including optional, rest, and trailing parameters. Written tuple types and inferred argument tuples share the same positional layout. In `[Str?, ...Array[Int], Bool]`, the final `Bool` is required. Supplying only that element omits the optional slot. Supplying a string or explicit `null` fills it and allows any number of intervening integers. A run of optional elements can be filled from the left. Supplying a tuple through `S` feeds its values to the receiver. `T` describes the result of that application, which can itself be a function. Each use of a generic receiver instantiates its signature. A bare `Function` annotation leaves both positions unknown. [BuiltinFunction](../hkmc2/shared/src/test/mlscript/newres/BuiltinFunction.mls)
- The resolver handles `f.call(receiver, x)` and `f.apply(receiver, [x])` as ordinary method calls. The prelude declares the remaining arguments of `call` as `...args: A` and the packed argument of `apply` as `args: A`. Both methods return `B` from the receiver’s `Function[A, B]` interface. Function-to-class conversion rejects explicit `Function.call` and `Function.apply` because its wrapper uses `call` for ordinary arguments. [Functions](../hkmc2/shared/src/test/mlscript/newres/Functions.mls) and [FirstClassFunctionTransform](../hkmc2/shared/src/test/mlscript/codegen/FirstClassFunctionTransform.mls)
- `ups/examples/EvaluationContext2` exercises beta reduction, including substitution under shadowing and avoidance of variable capture. In `ups/examples/HindleyMilner`, both unifiers and environment generalization run in 0.3.x. The worksheet switches to 0.2.x at `infer`, whose recursive calls depend on automatic insertion of `Gen`.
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

`codegen/NoModuleCheck` compares the legacy module-use restriction with the same expressions under `:noModuleCheck`. The worksheet also keeps four legacy diagnostics for invalid or missing module annotations. In 0.3.x a written module type must name a module. Whether a marked parameter may omit its type, as in `fun f(module m)`, remains open. JavaScript 0.3.x accepts the ordinary module values and known constructor alias in both halves.

`slop/strictres/ForeignOperationBase` uses 0.2.x so the 0.3.x consumer
`slop/strictres/ForeignOperationOverrides` imports a base compiled without
new-resolver exposure information.

Eleven worksheets explicitly switch between resolver configurations within the same file.
The ten comparison worksheets are `basics/NewlineOps`, `codegen/ConfigDirective`, `slop/BuiltinErasedSignatures`,
`slop/ImmutableConstructorAndPatternParameters`, `slop/ImmutableParameters`,
`slop/PlainFields`, `slop/PrivateValAssignments`, `slop/UnsafeFieldAssignments`,
`slop/syntax/OperatorArguments`, and `slop/syntax/PrefixLambdas`.
The eleventh, `ups/examples/HindleyMilner`, switches at the contextual inference section.
