NOTE: This document was written by Codex Astra and has not been deeply reviewed;
it is not meant to be official documentation and
is in fact likely to contain parts that are unintelligible to readers who lack sufficient context.


# Compilation profiles and fingerprinted options

**Status** — The compiler selects a backend, function representation,
instrumentation level and optimization preset for each source graph.
All current language versions use ABI 1.

This design lets a JavaScript application and a Wasm application import the
same `Counter.mls` without either build overwriting the other's output. It
also lets two JavaScript applications use that library with different
effect handler instrumentation or optimization presets.

**Within one program, every chain of source imports leading to a given file
must reach the same compilation unit and runtime module instance.** The compiler
needs one set of symbols for the file. The running program needs one set of
classes, one copy of mutable module state and one execution of the initializer.

[`CompilerCtx`](../hkmc2/shared/src/main/scala/hkmc2/CompilerCtx.scala)
keeps session defaults fixed. Each entry point selects a **compilation
profile** before elaborating its dependencies. [Source imports](../hkmc2/shared/src/main/scala/hkmc2/semantics/Importer.scala)
pass that profile through the graph. Roots in the same session can share
a profile. A worksheet runs individual blocks against precompiled support
modules. Use ordinary compilation units to select a profile for a program.


## What goes in a profile?

The fingerprinted options are the small set of choices that can require
distinct builds of unchanged source in the same session. Some enforce a
common calling convention. Others let a root request a particular build of
its libraries even when the alternatives could safely link together.

| Fingerprinted option | Rule for source imports |
| --- | --- |
| Binary compatibility version | Target the binary interface selected by the root. |
| Backend | Inherit JS or Wasm. An explicit target constrains the file to that backend. |
| Instrumentation | Inherit the root's requirements for ordinary definitions. The three levels are ordinary compilation, effect handlers, and handlers with stack safety. |
| Function representation (`funcToCls`) | Inherit the root's choice. A conflicting explicit setting is an import error. |
| Optimization preset | Start each file with the root's preset. The file may override it locally. |

### Source and binary versions

Each file's `#lang` determines how to interpret its source. Before 1.0 a
patch can play the role of a minor release. For example,
[0.3.2 changes underscore and application syntax](../hkmc2/shared/src/main/scala/hkmc2/Config.scala)
relative to 0.3.1. Keep the exact source version for elaboration and
diagnostics, including the distinction between a numbered patch, `x` and
a missing `#lang`. An importer's version never changes those choices.

Give the generated code an independent **binary compatibility version**
(ABI version). Start with one ABI for all supported source versions,
including files without `#lang`. For example,
[Parser.mls](../hkmc2/shared/src/test/mlscript-compile/apps/parsing/Parser.mls)
(0.3.x) imports [Lexer.mls](../hkmc2/shared/src/test/mlscript-compile/apps/parsing/Lexer.mls)
(0.2.x). Both import the same `Predef.mls` (0.3.x). The three files can
share an ABI and the program must load `Predef` only once.

The root selects the target ABI, initially the compiler's sole supported
version. Bump it when a change such as a new data layout or calling
convention makes separately generated modules incompatible under otherwise
identical profiles. If a compiler cannot emit a dependency for the requested
ABI, diagnose the import. A source syntax change alone has no effect on
the ABI.

### Calls across files

Consider a library function that computes `f() + 1`. If the callback `f`
suspends, the library function must resume at the addition. It needs
instrumentation even if the library never defines a handler. Stack safety
likewise requires checks in the intervening frames.

The [function-to-class transformation](../hkmc2/shared/src/main/scala/hkmc2/codegen/FirstClassFunctionTransformer.scala)
gives escaping functions a generated class and a `call` method. Request one
representation for the whole source graph, including `import dyn` dependencies.
Compiling the same library separately can produce both variants.

JavaScript modules can also exchange callbacks through literal `.mjs` imports.
An indirect unbound call supplies `null` before the source arguments, as in
`f.call(null, 2, 3)`. A call through a field supplies the receiver used for
the lookup. The generated method accepts the same receiver slot as
`Function.prototype.call`. Without it a native callback would consume the
first argument as its receiver. The [JS wrapper](../hkmc2/shared/src/test/mlscript-compile/RuntimeJS.mjs)
also forwards ordinary JS calls to the generated method. The wrapper
keeps `Function.prototype` and stores `call` on the function itself.
Native `bind` copies the prototype, so invoking a bound function through
`.call` respects its bound receiver and arguments. This supports
[callbacks in both directions](../hkmc2/shared/src/test/mlscript/slop/CallbackConventions.mls)
and [structural methods](../hkmc2/shared/src/test/mlscript/slop/strictres/FirstClassStructuralMethods.mls).

A file may enable additional instrumentation locally, as
[WithHandlerDebug.mls](../hkmc2/shared/src/test/mlscript-compile/slop/WithHandlerDebug.mls)
does when [ImportedCaptures.mls](../hkmc2/shared/src/test/mlscript/slop/ImportedCaptures.mls)
imports it. This gives no guarantee that a suspension can cross callers
outside the file. Only the root can require instrumentation along the
whole call chain. A file-wide directive disabling required instrumentation
conflicts with that requirement.

The numeric stack limit belongs to the file starting a stack-safe computation.
[Handler lowering](../hkmc2/shared/src/main/scala/hkmc2/codegen/HandlerLowering.scala)
passes it to `runStackSafe` at top level. Functions along the way call
`checkDepth()` and use the active limit. Two roots with different limits can
therefore share the same instrumented library.

### Opting out with `sync`

[Runtime.mls](../hkmc2/shared/src/test/mlscript-compile/Runtime.mls) itself
implements the suspension protocol. For example, `runStackSafe` uses
`set … in` to install and restore the stack limit and depth while it runs
and resumes a callback. The [elaborator](../hkmc2/shared/src/main/scala/hkmc2/semantics/Elaborator.scala)
[rejects backtracking assignments](../hkmc2/shared/src/test/mlscript/handlers/SetInHandlers.mls)
in bodies that may receive automatic handler instrumentation.

Use `sync` on a function definition or its separate signature to opt the
body out of automatic handler instrumentation. For example, the runtime declares
`sync fun runStackSafe(limit: Int, f: () -> Any) = …`.
Elaboration and handler lowering agree on the exemption. Lifting preserves
it and the optimizer can inline the lowered body. Nested definitions
have their own instrumentation, including mandatory lowering for `@async`.
A function cannot be both `sync` and `@async`. Other definitions and imports
keep their profile.

With stack safety enabled, skipping the depth check on the `sync` frame
alone would let a check in `f` suspend through the addition in `f() + 1`.
Handler lowering masks the active stack handler for the duration of a
`sync` call and restores both the depth and the handler on return or throw.
Deep recursion within the call can exhaust the host stack. Primitives in
`Runtime.mls` manage the stack handler themselves. In particular, `checkDepth`
must see the caller's handler and `runStackSafe` installs its own.

A `sync` frame must keep user effects from escaping or manage suspension
itself. If `f` performs an effect that escapes the frame, resuming the
continuation skips the addition. The compiler does not verify this
obligation. Tracking suspension in the effect system is separate work.

### Local choices

Keep individual optimization settings, `noFreeze`, `checkCasts`,
`sanityChecks` and language checking options local to each file. Tracing
and compiler dumps stay outside the profile too.

Keep `EffectHandlers.debug`, `optTailResumptiveHandlers` and
`checkInstantiateEffect` local while they preserve the shared calling
convention. Skipping module constructor instrumentation
(`doNotInstrumentTopLevelModCtor`) requires the same care as an exempt
body. `softLifterError` is a debugging aid and cannot establish that a
build is safe.

Each file can turn off definition lifting with `liftDefns: None`. The
[pipeline](../hkmc2/shared/src/main/scala/hkmc2/codegen/CompilationPipeline.scala)
currently relies on lifted nested definitions to compute saved locals and
resumption calls. A simple [callback frame](../hkmc2/shared/src/test/mlscript-compile/slop/ProfileCallback.mls)
can suspend with lifting disabled. The compiler diagnoses a nested function
or class where handler lowering needs the lifter.

Linking and [cross-unit inlining](cross-unit-inlining.md) have different
requirements. The [inliner](../hkmc2/shared/src/main/scala/hkmc2/codegen/BlockSimplifier.scala)
checks both the backend and `noFreeze`. An invalid import can reach the
inliner during error recovery, so it must reject bodies from a different
backend even after reporting the conflict. A library can return
mutable objects to a caller that normally freezes new objects. Moving the
allocation into the caller would change its meaning. Inlining a `sync`
body preserves its exemption because handler lowering has already run.


## Selecting a build

1. Compute a file's **standalone profile** from the session defaults and its
   own top-level directives. A file compiled on its own defaults to JS when
   no target is specified. Retain which options the file explicitly sets.
   An omitted target and an explicit `#config(target: JS)` have different
   meanings when a Wasm program imports the file.
2. For a normal compilation request, use the root's standalone profile for
   the entire source graph. Resolve each import relative to the importing
   source, then request the resolved source under that profile. Aliases,
   selected imports and namespace imports all use the same artifact.
3. Check explicit constraints before using the dependency. A Wasm request
   for a JS-only file, a conflicting `funcToCls` directive or a file-wide
   opt-out from required instrumentation produces a diagnostic pointing to
   the conflicting directive. Report conflicts even for unused imports.
   Never silently fall back to another build.
4. Derive the file's effective configuration from the session defaults,
   the profile and the file's own directives. Use it consistently from
   elaboration through emission. Pass the original profile unchanged to
   dependencies. In particular, preserve the identity of the optimization
   preset separately from the individual settings it initializes.

### A diamond with different optimization settings

Use the two [optimizer presets](../hkmc2/shared/src/main/scala/hkmc2/Config.scala)
`Optimizer.FastOpt` and `Optimizer.NoOpt`. Suppose `Main` uses the default
`FastOpt`, `A` sets `#config(noOpt: true)` and the other files specify no
preset. Omit `noOpt` to keep the current settings. The compiler rejects
`noOpt: false` because it would be unclear whether to restore `FastOpt`
or preserve earlier overrides.

```text
        Main (FastOpt)
         /         \
    A (NoOpt)        B
         \         /
           Counter
```

Compiling `Main` gives `A` its requested `NoOpt` and gives both `B` and
`Counter` the root's `FastOpt`. If `A` passed its local preset down, the two
branches could load separate counters. The existing [Wasm diamond](../hkmc2/shared/src/test/mlscript-compile/wasm/modules/diamond/Main.mls)
shows why sharing matters. Both branches increment one counter and must
recognize `Counter.Cell` instances created by the other branch.

When `A` is the root, its directive selects `NoOpt` for the whole graph,
including `Counter`.
Although `A` uses the same local settings in both builds, its emitted
import points to a different `Counter`. The cache key must therefore
include the inherited profile even for files that override the preset.
A threshold such as `#config(inlining: 5)` only tunes the file that sets it.

A JS host loading the standalone outputs of `A` and `B` would therefore
load two copies of `Counter`. The sharing guarantee covers one profile.
To share state and nominal classes across entry points, compile them with
one common profile, for example through a root that imports both.


## Output paths and loading

Reserve each file's usual output path for its standalone profile. By default
this is beside the source. Any request with that profile uses the same path,
even if the first request comes through an import. Put other variants under
`.mls-build/<profile>/` in the package's output directory.

Suppose this package builds in place and `lib/Counter.mls` defaults to JS
and `FastOpt`.
The following paths show the two builds of `A` and the variants of
`Counter` they use, alongside builds for JS with handlers and for Wasm.
Here `abi1` denotes the initial binary compatibility version.

```text
A.mls
A.mjs
lib/Counter.mls
lib/Counter.mjs
.mls-build/
  abi1_js_noopt/lib/Counter.mjs
  abi1_js_fastopt/A.mjs
  abi1_js_handlers_fastopt/lib/Counter.mjs
  abi1_js_ftc_fastopt/lib/Counter.mjs
  abi1_wasm_fastopt/lib/Counter.mjs
  abi1_wasm_fastopt/lib/Counter.wat
```

The standalone `A.mjs` imports `./.mls-build/abi1_js_noopt/lib/Counter.mjs`.
In the diamond, `.mls-build/abi1_js_fastopt/A.mjs` imports `../../lib/Counter.mjs`.
The Wasm loader also uses the `.mjs` extension, so separating only the WAT
files would let a Wasm build overwrite the JS implementation.

The [module resolver](../hkmc2/shared/src/main/scala/hkmc2/ModuleResolver.scala)
can relocate each source's standalone output. For `Runtime.mls` and
`Term.mls`, the host can supply default deployment paths through
`MLsCompiler.Paths`. For outputs within the session's base directory,
mirror the path relative to that directory under each profile. For an
output outside that tree, put `.mls-build` in the output's own parent
directory. Assign distinct standalone paths to different packages sharing
one deployment root.

Determine this mapping from the resolved file independently of the entry
point. For example, the six `..` segments in
[BaseEffects.mls](../hkmc2/shared/src/test/mlscript-compile/handlers-bench/BaseEffects.mls)
help locate `Predef.mls`. They never enter the mirrored path. A library
deployed outside the session's base directory uses its own output directory.

The directory name encodes the ABI, backend, optional `handlers` or
`stacksafe` component, `ftc` when conversion is enabled, and `fastopt` or
`noopt`. A file that fixes its own
preset can still need variants because its dependencies may differ.
The linker checks output ownership within a graph before emission.
Both backends protect the Wasm host loader and system module from
unrelated writers.

Each variant has one canonical module URL. The compilation unit records
its path so ordinary imports, private imports introduced by inlining, Wasm
loaders and output writers all agree. Emit relative URLs from the deployed
module's directory.

Quotations also need the reverse mapping.
[Lowering](../hkmc2/shared/src/main/scala/hkmc2/codegen/Lowering.scala)
records the path from the deployed module to the original `.mls` file for
both same-file and cross-file references. [`Term`](../hkmc2/shared/src/test/mlscript-compile/Term.mls)
resolves that path against the file named by `import.meta.url`. The
[round-trip test](../hkmc2/shared/src/test/mlscript/slop/ProfileQuote.mls)
checks the regenerated source imports.

Make a JS request emit its required source dependencies, as
[Wasm compilation](wasm-modules.md) already does. Include namespace imports
even when they introduce only a dynamic binding. A cache hit must restore
missing outputs. A failed build must leave other profiles' outputs intact.
Explicit `.mjs` and `.js` imports continue to name host modules. They do
not request a variant of a similarly named MLscript source.


### Dynamic bindings to MLscript sources

The JS runtime needs to load some MLscript libraries without first
elaborating them. For example, `Runtime.mls` needs `Iter.mls`,
but [Iter.mls](../hkmc2/shared/src/test/mlscript-compile/Iter.mls)
needs the runtime's symbols. A literal `.mjs` path can load the standalone
library even when the application imports a variant. The two copies then
disagree on the identity of `Iter.IterableBase`. The runtime's
`Tuple.isArrayLike` can reject an iterable created by the application.

Write `import dyn "./Iter.mls"` to bind an MLscript source dynamically
in a JS module. An alias can follow the path. The binding has the same dynamic lookup
and static ES module import as a literal `.mjs` binding. It does not
introduce a promise or defer module initialization.

1. Resolve the source and record the binding on the importing artifact.
   The compiler needs neither the target's symbols nor its inline bodies.
   Once elaboration finishes, link the source under the importing profile
   even when a standalone `.mjs` already exists.
2. Queue the target for emission. Finish the importing unit without waiting
   for that queue. Visit each source and profile once per build, including
   on cache hits that need to restore outputs. Check conflicts and report
   any errors before declaring the whole build successful.
3. Keep the existing cycle diagnostic for imports that need each other's
   symbols. A cycle through a dynamic binding can finish elaboration, but
   module initializers must still avoid reading uninitialized exports.
   For example, a helper that initializes before `Runtime` is ready cannot
   call `Runtime.checkDepth` during initialization.

`Runtime.mls` and [`Predef.mls`](../hkmc2/shared/src/test/mlscript-compile/Predef.mls)
use this form for their MLscript helpers, including `Predef`'s reference
to `Term`, which imports `Predef` back. `RuntimeJS.mjs` remains a literal
JS import.


## Compiler support files

All units linked together must agree on the identity of Prelude and runtime
symbols. In particular, an inlined body must refer to the same builtins as
its caller.

For JS, compile `Runtime.mls` under the program's profile, with the local
exemptions described above. Resolve the compiler's implicit imports of
`Runtime` and `Term` to the same URLs as explicit source imports. Obtain
symbols, inline bodies and private export names from the exact build that
will supply those bindings at runtime.

Converted modules obtain the wrapper superclass directly from `RuntimeJS.mjs`.
The JS engine evaluates a class's `extends` expression immediately, including
when the class belongs to `Runtime.mls` itself or a dependency that initializes
before it. Reading `Runtime.Callable` at that point could access an uninitialized
ES module binding.

Wasm uses a separate JS host and a generated system module.

* Build [`RuntimeWasm.mls`](../hkmc2/shared/src/test/mlscript-compile/RuntimeWasm.mls)
  once with its own JS configuration. Every generated Wasm loader imports
  that same default `RuntimeWasm.mjs`. Application authors need no explicit
  import. The host's JS dependencies follow its own profile. Elaborating
  `Runtime.mls` for the Wasm system module does not require deploying the
  JS runtime's helpers as Wasm modules. The loader passes the runtime and
  module paths, entry points, dependencies and export descriptors as data.
  None of these profile options requires a different JS host library.
* [`WatBuilder`](../hkmc2/shared/src/main/scala/hkmc2/codegen/wasm/text/WatBuilder.scala)
  generates the system module `RuntimeWasm.wat`. It provides intrinsics, the Unit
  singleton and the exception tag. The JS host caches its initialization
  promise by canonical WAT URL. Keep one URL for the shared system module
  while its interface and implementation agree across profiles. A future
  incompatible system module can have its own URL without requiring a new
  build of the JS host.


## Cache ownership and validation

Within a session the cache keys each ordinary artifact by **(normalized
source path, compilation profile)**. Each path has a stable lock and a
map of variants. The first request determines the standalone profile from
the parsed directives, even when it comes from an importer. This lets later
standalone requests reuse that build without parsing it again. The session
shares one filesystem, resolver, set of compiler paths and set of defaults.
The Prelude has one symbol identity across the session.

Each variant owns its elaboration state and optimized IR.
Syntax trees retain symbols, and the inliner reads the latest definitions
published on those symbols. [Resolution](../hkmc2/shared/src/main/scala/hkmc2/semantics/NewResolver.scala)
also currently consults the backend when approximating built-in operator
results. Removing that dependency is separate work.

The profile selects which artifacts can coexist. Freshness checks decide
whether a cached artifact remains valid. Preserve checks for the source,
Prelude identity, transitive dependencies, import resolution decisions and
deployed paths. Editing a local inlining threshold should invalidate the
affected builds and their importers without creating a new profile directory.

### Regression cases

* Compile JS and Wasm roots against the same portable library in both orders.
  Run both outputs, rebuild the library standalone and verify that all
  callers continue to load the intended modules.
* Compile `Parser.mls` and `Lexer.mls` in the same profile. Check that each
  uses its own source language and that both share one `Predef`. Omitting
  `#lang` must preserve the usual diagnostics without selecting another ABI.
* Exercise the diamond above with mutable state and nominal class checks.
  Include a private reference exposed by cross-unit inlining. Compare the
  two standalone entry points with a root that imports both.
* Link two files with different `noFreeze` settings in one profile. Verify
  that an imported allocation keeps the defining file's freezing policy
  with cross-unit inlining enabled.
* Suspend and resume a callback across an unannotated library frame with
  lifting disabled locally. Check that a `sync` runtime primitive restores
  the stack limit and that ordinary instrumented bodies retain the diagnostic
  for `set … in`.
* Under a non-default JS profile, import `Iter.mls` directly and pass the
  [result of `Iter.mapping`](../hkmc2/shared/src/test/mlscript/std/IterTest.mls)
  to `Runtime.Tuple.isArrayLike`. Check that it returns `true` both with
  and without standalone outputs present. Include the cycle between
  `Predef` and `Term`.
* Exercise a local handler opt-in and a conflicting file-wide opt-out. Check
  incompatible directives at the import and verify that an explicit JS host
  import keeps its deployed path.
* Relocate a dependency outside the application's tree. Round-trip a
  quotation with both same-file and cross-file references through a
  non-standalone build and check the regenerated source imports.
* Exercise concurrent requests for equal and unequal profiles in the cache
  tests. Check symbol sharing within a profile, isolation across profiles,
  invalidation after dependency changes and restoration of deleted outputs.
