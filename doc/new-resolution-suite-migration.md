NOTE: This document was written by Codex Astra and has not been deeply reviewed;
it is not meant to be official documentation and
is in fact likely to contain parts that are unintelligible to readers who lack sufficient context.


# New-resolution suite migration

## Suite inventory

**53 of 1,087 tracked worksheets start in legacy mode.** Nine other worksheets
start in 0.3.x and explicitly switch to legacy resolution for comparison.
The counts follow `:.` and `:..` through directory configurations. They exclude
the archived `ucs/staging/` files and benchmark worksheets that exit before
their bodies. Worksheet paths below are relative to
[mlscript](../hkmc2/shared/src/test/mlscript) and omit the `.mls` extension.

| Reason a worksheet starts in legacy mode | Count |
| --- | ---: |
| Enabling 0.3.x fails a test expectation | 36 |
| Enabling 0.3.x passes but changes which operation a test exercises | 4 |
| Implicit contextual arguments or instance lookup | 11 |
| Explicit `using` arguments | 1 |
| Legacy producer for a cross-version import test | 1 |

**One of 177 compilation fixtures uses 0.2.x.** In `apps/parsing/Lexer`,
`Token.space`, `Token.symbol`, and `Token.error` take a trailing contextual
`LineLookupTable` argument. In 0.3.x those calls return functions where the
lexer requires tokens. [Lexer](../hkmc2/shared/src/test/mlscript-compile/apps/parsing/Lexer.mls)
and [LexerMigration](../hkmc2/shared/src/test/mlscript/newres/LexerMigration.mls)
show the application and its minimal reproduction.

## Passing tests with different behavior in 0.3.x

| Worksheet | What changes when it uses 0.3.x |
| --- | --- |
| `backlog/Lifter` | The nested-class example returns the expected 3. Later ignored cases fail when resolving the base class, before they exercise instantiation at runtime. |
| `backlog/ToTriage` | `:ignore` masks differences in arity, member-access, and runtime errors. |
| `block-staging/Functions` | Some `:fixme` blocks fail during resolution before they reach the staging operation under test. |
| `ups/regex/Separation` | The negative block expects an error from calling a pattern at runtime. Resolution rejects the call first. |

## Failing tests by primary blocker

The [language reference](reference.md#resolution-interfaces) and
[resolver design notes](new-resolution-design.md) describe the rules behind
these diagnostics.

| Blocker | Worksheets | Behavior in 0.3.x |
| --- | --- | --- |
| Module types, forwarding, and legacy module checks | `OverloadedModulesInSignatures`, `basics/BadModuleUses`, `basics/CyclicModuleForwarders`, `basics/ModuleMethods`, `codegen/Modules`, `codegen/NoModuleCheck`, `codegen/SelfReferences` | The cyclic forwarders return unrelated nominal module types. Other cases expect errors for passing modules as values, binding `this`, or selecting through a module. Resolution rejects the module call `None()` before runtime. |
| Constructors, projections, and extra argument lists | `basics/MultiParamListClasses`, `basics/ValMemberSymbols`, `codegen/NestedClasses` | Resolution rejects extra constructor argument lists. The simulated curried constructor writes undeclared fields. The projected `A::x` lacks a callable interface. A known class alias in `new c(123)` succeeds where the test expects an error. |
| Method binding, receiver calls, and privacy | `codegen/ModuleMethods`, `codegen/ObjectMethodDebinding`, `codegen/PrivateMembers`, `codegen/ThisCalls`, `codegen/ThisCallVariations` | Some receiver calls succeed where the worksheet expects rejection or a debinding exception. Other cases select `.call` on an unknown receiver or fail the privacy check before reaching the runtime test. |
| Open names and operators | `basics/OpenIn`, `codegen/BadOpen`, `codegen/OpenWildcard` | The scoped `StrOps.{~}` calls select the unary builtin. Opening a missing member changes where the diagnostic appears. Competing wildcard imports of `None` are ambiguous. |
| Invalid applications caught during resolution | `basics/PrefixOps`, `codegen/RandomStuff` | Calling a numeric prefix result or calling the integer returned by a getter fails before the expected runtime behavior. |
| Staging and first-class function transformation | `block-staging/StageSymbols`, `block-staging/SymbolRenaming`, `codegen/FirstClassFunctionTransform` | `new x().call(2)`, selection of `.call` on an unknown parameter, and calls through unannotated exported callbacks can fail before the transformation. The first-class worksheet also uses a placeholder in an unsupported position. |
| Handler operation and resumption interfaces | `codegen/ScopedBlocksAndHandlers`, `handlers/TailResumptiveHandlers`, `slop/TailResumptiveHandlers` | Some cases declare no operation on the handler base. Others call the resumption result or select `.read()` from it. Supplying an operation signature alone does not describe all of those results. See `newres/HandlerResults` for an abortive result. |
| Generator input and resume arity | `codegen/Generators` | The exported printing helper has an unannotated iterator parameter. The declared iterator interface also rejects `test.next(123)`. `newres/GeneratorResults` covers the zero-argument `.next()` interface. |
| Assignment diagnostic crashes | `basics/BadAssignments` | `set globalThis = 0` throws a compiler exception while lowering the invalid assignment. |
| Pattern transformation results | `ups/examples/Computation`, `ups/examples/ListPredicates`, `ups/transformation/PatternIdentity`, `ups/transformation/TermIdentity` | A range capture lacks a receiver for `.toString()`. Other transformed results lose the target of `.length` or nested `.value`. The identity worksheets need to execute their allocation and sharing checks. |
| Recursive interfaces and callable patterns | `ups/examples/EvaluationContext2`, `ups/examples/HindleyMilner`, `ups/syntax/InterestingPatterns` | Recursive `freeVars.union` and substitution results lack member interfaces. `InterestingPatterns` uses the pattern `TreeDepth` as a function. |
| Configuration directive coverage | `codegen/ConfigDirective` | Early blocks access `x.call()` or apply an unannotated callback. Later blocks deliberately exercise language presets and resolver switches. |

### Contextual resolution and explicit arguments

`ctx/ExplicitlySpec` exercises explicit `using` arguments at the call site.
Eleven further worksheets depend on contextual resolution.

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

`slop/strictres/ForeignOperationBase` uses 0.2.x so the 0.3.x consumer
`slop/strictres/ForeignOperationOverrides` imports a base compiled without
new-resolver exposure information.

Nine worksheets explicitly compare both resolvers within the same file.
They are `basics/NewlineOps`, `slop/BuiltinErasedSignatures`,
`slop/ImmutableConstructorAndPatternParameters`, `slop/ImmutableParameters`,
`slop/PlainFields`, `slop/PrivateValAssignments`, `slop/UnsafeFieldAssignments`,
`slop/syntax/OperatorArguments`, and `slop/syntax/PrefixLambdas`.
