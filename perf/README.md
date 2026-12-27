# Performance tracking

The `Performance` workflow (`.github/workflows/perf.yml`) measures the compiler on a dedicated
self-hosted macOS runner, on every push to `hkmc2` and on PRs. Results of `hkmc2` are published to
https://hkust-taco.github.io/mlscript-perf/dev/bench/.

After each run on a PR, the `Performance of PRs` workflow (`.github/workflows/perf-pr.yml`) publishes
a dashboard of the run at `https://hkust-taco.github.io/mlscript-perf/pr/<PR>/<commit>/` and posts
a comment summarizing the changes from the base of the merge that GitHub tested.
`https://hkust-taco.github.io/mlscript-perf/pr/<PR>/` shows every measured commit of the PR.
These pages are kept after the PR is closed, as a record of how its commits performed.

The worker records the first parent of the checked-out merge in `pr-base.json`. The pull
request event's base SHA can predate changes already in that merge. The worker checks
that the merge has two parents and that the second matches the event's PR head before
comparing. The measurement step also checks the checkout against `GITHUB_SHA` before
and after the benchmark and saves it in `checkout.sha`. The publisher looks up that
merge on GitHub and verifies both parents against the recorded baseline and the
workflow run's PR head. A mismatch stops publication. The PR can change targets or
`hkmc2` can advance while the job runs.
The worker and publisher use each available series through the tested commit. If only some
series have been published, the worker keeps their matching measurements and fills in the
missing ones.
For an unpublished base, such as another branch in a stack, the worker runs the suite once
on that checkout with the same harness and sampling plan, saves the measurements in
`pr-base.json`, and reuses the build for rechecks. If the publisher cannot recover the
tested baseline, it publishes the PR's measurements without attributing any changes to the PR.

A metric name alone cannot identify a workload. For example, adding a case to the pattern
suite changes the geometric mean even when the input sizes and metric name stay the same.
Each measurement records a fingerprint of the source paths and contents, including imports
and generated pattern variants. Timing and memory fingerprints also cover the measurement
step, its warm-up and sampling window, and the relevant Scala or Node driver. The worker
builds both compilers with the same Scala measurement drivers. Pattern runs
include the selected sizes, workload groups and scoring function. Changing only the pattern
driver therefore leaves compilation and byte counts reusable.

Before looking for regressions, the worker runs only steps with missing or incompatible
metrics on the base compiler. It stages the current inputs, uses the initial sampling plan,
and shares steps such as JVM warm time and allocation. The compiler supplies its own implicit
Prelude. Each new value travels with the current result in the benchmark's `extra` field,
pinned to the SHA of the base. Failed measurements leave a gap in comparisons and geometric
means. The original chart points remain visible. The time, memory and size indices chain
comparable changes across source revisions.

Historical timing and memory results without fingerprints cannot establish that the inputs
match a tagged measurement. The first comparison against an untagged base therefore needs
a fresh baseline. After publication, matching steps reuse those tagged measurements.

The publisher checks the live target branch on each publication attempt. If the tip
differs from the tested base, the PR comment, job summary and dashboard flag the
difference and show both commits. If the lookup fails, the publisher logs the failure
and omits the warning. The comparison and any rechecks remain tied to the tested base.

Pushes to `hkmc2` check for regressions even if the PR had no performance run.
Before selecting up to five time or memory regressions to recheck, the worker skips metrics the
performance bot already marked as reproduced slowdowns on the merged PR's final
commit. Earlier commits, unconfirmed changes and speedups on the PR never suppress
a regression check. If the lookup fails, the worker checks all eligible metrics
up to the same limit. It uses the same noise filter and alternating pairs as for PRs.
Speedups consume no recheck time on pushes. Size increases over 10% trigger direct
alerts unless the final PR report already flagged the same increase.
A failed check produces a workflow warning and leaves dashboard publication independent.

For a confirmed regression, a separate GitHub-hosted job comments on the merged PR
whose merge commit matches the push tip, mentioning its author and @LPTK. If there
is no unique match, it opens one issue for the commit. Before posting, it checks
again for PR confirmations that arrived during measurement. Retries check for the bot's
marker before posting. Skipped or superseded runs, and pushes of several commits,
can leave more than one change between the two measurements. The report states
whether the baseline is the parent of the measured commit. For longer ranges it
lists up to 20 commits on the first-parent line of `hkmc2`. If that line misses
the baseline or GitHub fails to return a later comparison page, the report uses
the full commit count from the first page. That page must establish ancestry
before the job can send an alert.
Manual runs never send notifications.

## What is measured

Two sample applications, each compiled with all the modules it imports (standard library included):

- `parsing`: the parsing app (`apps/parsing`), driven by `hkmc2Perf/bench/ParsingBench.mls`,
  which lexes and parses 1,600 declarations.
- `nofib`: a few nofib programs (`boyer`, `clausify`, `lambda`, `life`, `cse`),
  driven by `hkmc2Perf/bench/NofibBench.mls`.

After each invocation the Node driver checks the sequence of 1,600 top-level parse
trees or all five nofib results against their individual test outputs. These checks
run outside the timer. A wrong result fails the measurement.

For each application:

| Measurement | Meaning |
|---|---|
| `compile / JVM cold (process)` | Wall time of a fresh JVM that compiles the app once, startup included |
| `compile / JVM cold` | The compilation alone, in that fresh JVM |
| `compile / JVM warm (40 warm-ups)` | Median time for compilations 41–50, pooled across the JVMs for this application |
| `compile / JVM allocated (40 warm-ups)` | Bytes allocated by the compiler thread during the same compilations |
| `compile / JVM warm`, `JVM allocated` | The original time and allocation series for compilations 4–11 in those same JVMs |
| `compile / JVM retained heap`, `JS retained heap` | Heap held by the compiler context of a compilation, after GC, excluding what a first compilation initializes |
| `compile / JS cold`, `JS warm` | The same with the Scala.js build of the compiler, under Node.js |
| `... peak RSS` | Peak resident memory of the process (median when several processes run) |
| `JS output size` | Total bytes in the emitted driver and its transitive MLscript imports |
| `run / JS` | Median time of the app's `run()` in the JVM compiler's emitted JavaScript, after warm-up runs |

The Scala.js compiler measures application compilation on an isolated copy of its inputs.
This keeps the JVM compiler's output, including the shared runtime, intact for all execution
benchmarks regardless of which compilation steps a recheck selects.

For JS retained heap, Node runs GC before and after an event-loop turn at each sampling
point. The warm-up context can survive several collections in a single turn. Subtracting
that heap from the heap with the measured context alive can hide nearly the entire context.

And a worksheet session, which is what a live environment such as Recho keeps in memory:
the Prelude, `Runtime`, `Predef` and a few standard modules, loaded in one compiler context by
compiling `hkmc2Perf/bench/Worksheet.mls`.

| Measurement | Meaning |
|---|---|
| `worksheet / JS retained heap` | JS heap after GC, minus that of an empty Node.js process: the compiler's code and the session |
| `worksheet / JS session heap` | The session alone, excluding the compiler's code |
| `worksheet / JS retained RSS` | Resident memory over an empty Node.js process |
| `worksheet / JVM retained heap` | JVM heap after GC retained by the session |

Times are medians. The warm JVM charts show the compilation numbers for each window,
with the headline window first. Use the `parsing` and `nofib` checkboxes above the charts
to isolate an application across time, memory and output size. The axes and tooltips follow the visible
series. The summary and regression checks always include both applications.

Each point's tooltip includes the sample range when available.
**Warm samples (min–max)** draws bars from the smallest to the largest sample contributing
to each warm compilation time or JVM allocation median. Clearing the checkbox restores the
median-only view. These bars describe the observed spread within a run. Compilations in one
process share JVM state, so the bars cannot establish confidence in a difference between commits.

## JavaScript output size

The worker counts uncompressed bytes in the `.mjs` files emitted by the warm JVM step.
It reads the file sizes after the compilation timer stops, using the exact source list
passed to that step. Each application includes its imports once. The finger tree stress
test counts only its fixture. Each recursive pattern mode counts its own generated modules.
The typical and stress string suites each count their two emitted modules.
The worksheet measures a live session and has no output size metric.

The dashboard shows a separate size index and charts for the applications, finger tree,
recursive patterns and string matching. Chart axes use decimal kB and MB. Hover for exact byte counts.
The Actions summary and `size.md` list each workload's modules from largest to smallest.
`raw.json` stores the counts by workload and relative output path in `js_bytes`.
Each workload, including each pattern mode, contributes one total to the size geometric
mean and regression checks. Individual files help diagnose a change without counting
the same bytes twice in the size index.

Byte counts are deterministic for a fixed compiler and inputs. The worker fingerprints
each workload's relative source paths and contents, including imports and the generated
pattern variants. It stores this fingerprint in the benchmark's `extra` field. Matching
inputs reuse the published size without a baseline build or any rechecks.

When the inputs differ, the worker counts the output of the fresh JVM timing step if
available. For remaining size comparisons it runs the baseline JVM compiler on an isolated
copy of the changed workloads, even if their raw size changes are small. As in the baseline
worktree, the compiler finds the baseline's Prelude and runtime sources there, which it reads
without an import, unless a workload imports them. Shared modules compile once in the batch.
If the compiler rejects the batch, the worker retries each
workload separately in a clean directory so valid counts survive.
The worker records the comparison count and exact base SHA alongside the
fingerprint in `size.json`. The dashboard keeps the original historical points and uses
the new count for comparisons against that SHA. If the baseline compiler cannot compile
the new sources, the report omits those comparisons and keeps the other metrics.

The size index multiplies these comparisons from one commit to the next, so it tracks the
compiler across changes of the benchmark sources. A workload contributes no change at a
commit whose comparison the report omits. The charts show the byte counts as emitted, so
a chart can step where the index stays level.

## Finger tree stress test

The Finger tree charts track compilation of
[`FingerTreeList_StressTest.mls`](../hkmc2/shared/src/test/mlscript-compile/FingerTreeList_StressTest.mls).
The fixture omits function signatures so the resolver must infer the tuple layouts flowing
between `toNodes` and `concatMiddle`. The library used by `parsing` and `nofib` gives these
helpers explicit signatures.

The harness passes only this file to the JVM compiler. Each compilation resolves its imports
in a fresh context. The same compilations (41–50) supply both elapsed time and allocation
for `finger-tree-stress`. PRs use one JVM and pushes to `hkmc2` use two. Time, allocation and
output size count toward their respective geometric means and regression checks. A time or
allocation recheck costs one JVM per revision per pair. There are no separate cold, retained heap, Scala.js
or execution runs for this fixture.

## String matching

The Strings charts track named MLscript patterns under the compiler's default strategy.
The [fixtures](../hkmc2Perf/bench/strings) use the same source on both revisions. The
[Node driver](run-strings.mjs) calls predicates, whole-value `unapply` methods and
`unapplyStringPrefix` methods. It checks the returned values, including the exact
unconsumed suffix, before timing and after every batch.

| Suite | Runtime metric | Cases |
|---|---|---|
| Typical | Recognition | Identifiers and signed decimals with optional fractions and exponents. Inputs include short and long tokens, early failures and late failures. |
| Typical | Values | Extract the resource and ID from an API route and transform a version string into three fields. |
| Typical | Prefix | Scan an identifier, choose between overlapping operators and parse a transformed version before a release suffix. On `===`, the prefix accepts `==` while the whole match needs all three characters. |
| Stress | Ambiguous rejection | Match runs of 8 or 18 letters split into singles and pairs. A wrong final delimiter can force a backtracking matcher to try a Fibonacci number of splits. Keep the lengths bounded. |
| Stress | Long remainder | Read a fixed HTTP version header before 64 or 8,192 untouched code units. This exposes scans of the remaining input. |
| Stress | Recursive values | Count 32 or 512 letters with one transformation per recursive level. Returning a scalar isolates unwinding from output growth. |
| Stress | Lookahead | Test the ninth bit followed by 32 or 512 bits, including a wrong ninth bit and an invalid last unit. A reverse scanner can need to remember nine bits. Keep the position fixed to bound the number of states. |

Each suite has its own JVM compilation time, allocation and **JS output size**.
The warm JVM step uses compilations 41–50, in one JVM for a PR and two on `hkmc2`.
The byte totals include the generated pattern objects, both matching methods and
any embedded automata. They exclude the shared runtime and the hand-written driver.
`size.md` and `raw.json` break each total down by module. Separate totals let a change
to stress-case code size register even when the typical modules are much larger.

Each suite runs in three fresh Node processes. During ten warm-up batches the driver
increases repetitions for fast cases, then times nine batches at the final count.
Each case contributes its median microseconds per match. Each group contributes the
geometric mean of its cases, and the dashboard shows the median across processes.
`strings.md` lists the individual cases. `string_runs_us` in `raw.json` holds the
batch samples. The execution fingerprint includes the runtime, driver, groups and
scoring function, so a driver-only change can reuse compilation and size results.

## Recursive patterns

The Patterns charts use hand-written recursive MLscript functions as the baseline
for ordinary and compiled patterns. Each [benchmark module](../hkmc2/shared/src/test/mlscript-compile/patterns)
starts with shared data types and input builders, followed by a `Recursive` module
and the pattern implementation. The harness stages three versions with the same
entry points, so compilation times cover only the selected implementation and shared code.
The main compilation tests build these modules with both implementations together.
[PatternBenchmarks.mls](../hkmc2/shared/src/test/mlscript/slop/PatternBenchmarks.mls)
checks them on small inputs during the regular test suite.

- **recursive** lifts the functions from `Recursive` into the enclosing module. They
  use direct recursion and constructor tests. The list traversal fuses map and filter,
  and the tree rewrite shares unchanged branches.
- **ordinary** removes the match annotations and `@refocus`, then marks every pattern definition
  with `@naiveMatching` on compilers that support it.
- **compiled** keeps explicit `@compile` at each match site. Both evaluators,
  list fusion, the two NIER variants and the precedence parser require `@refocus`
  so losing the context stack fails compilation.
  The shift-reduce parser uses a flat loop with its own explicit stack. When testing
  a baseline whose prelude predates `@refocus`, the harness keeps the head's annotations.
  If the baseline rejects them, the report omits that comparison.

| Workload | Input of size n | Result checked |
|---|---|---|
| CBV and CBN | n nested applications of a lambda that adds one to its integer argument | Both evaluators return n |
| List fusion | Map increment and filter zero over n items | Every retained value in order and the end of the list |
| Tree parity | Two balanced trees of n leaves, with mutually recursive even and odd patterns | One match and one rejection |
| Tree rewrites | n leaves with zero, one or n edits (unchanged, sparse, dense) | Each zero becomes one and other leaves keep their value |
| Guarded tuples | n ordered pairs alternating between the two arms of a distance pattern | Individual absolute differences and their sum |
| Search planning | Five queries over balanced filters of n nested documents, including a combination of two filters and an unsupported predicate | Bitmap index, range probes, either index or a scan |
| File scheduling | Four plans built from batches of n operations, with transactions, parallel reads and two conflicting violations | Read-only or commit mode, or the first rejected path and reason |
| Nested bindings | Balanced invoice tree of n lines, each with a nested quantity and price | Sum of units times price in cents |
| Shift-reduce parser | n identifiers in a flat sum or a right-nested parenthesized sum | Operators, association and identifier order |
| NIER parser | The same sums, with either a single-letter range or the recursive identifier grammar | The same complete trees as the shift-reduce parser |
| Precedence parser | n operands in a disjunction of pricing rules, four per clause | Every clause tree and the left-associated chain joining them |

The [search planner](../hkmc2/shared/src/test/mlscript-compile/patterns/Search.mls) recognizes
conjunctive and disjunctive normal forms at every document boundary. Each
index must support the entire query. The recursive implementation tracks
the enclosing Boolean operators and intersects the usable indexes as it
returns. The [file scheduler](../hkmc2/shared/src/test/mlscript-compile/patterns/FilePlan.mls)
threads permissions down the tree and combines decisions in source order.
Its patterns describe read-only batches and the first violation separately.
The runner times each application on its whole set of inputs and checks
every decision outside the timed loop.

[ShiftReduce](../hkmc2/shared/src/test/mlscript-compile/patterns/ShiftReduce.mls)
keeps separate stacks for pending work and unread tokens. Each transition is local.
[NIER](../hkmc2/shared/src/test/mlscript-compile/patterns/Nier26.mls) rewrites the
token stack directly. On a nested sum, ordinary matching repeatedly walks the
enclosing parentheses. Refocusing keeps that context between steps. Both NIER
variants receive the same one-letter names. `letters` tests a character range and
`ident` accepts one or more lowercase letters.

The [precedence parser](../hkmc2/shared/src/test/mlscript-compile/patterns/Precedence.mls)
consumes a stack of tokens. Each reduction uses one operator of lookahead
to decide whether to shift or reduce. It supports identifiers, integers,
grouping, single-argument calls, unary `-` and `!`, and 14 binary operators.
Exponentiation associates to the right and binds tighter than unary minus.
The recursive baseline uses precedence climbing. Both implementations share
the operator table, so the runner spells out the expected trees independently.

Each mode contributes a JVM compilation time for all modules together (compilations
41–50) and a JavaScript running time for sizes 4, 32 and 256. The chart for size
8,192 compares recursive functions with compiled patterns. This bounds the cost of
the superlinear ordinary matchers. All eight timings participate in the usual
regression checks. The worker also counts the emitted JavaScript bytes for each mode.

When a PR changes the workload mix under the same metric name, the worker
measures the affected steps on the base compiler before comparing results.
The initial comparison and paired rechecks use the PR's workloads and scoring
on both revisions. A runtime recheck compiles the needed modes once per revision
and runs only the flagged groups. “Reproduced” confirms the direction and the
threshold described below, without requiring the original percentage to recur.

Each runtime metric uses three fresh Node processes. All implementations check the same
expected outputs, including every list element and every node of the output trees.
Input construction and result checks fall outside the timed batches.
Each process warms up for ten batches and measures nine
per case and size. The batch sizes are 512, 64, 8 and 1 invocations respectively.
Within each process the score is the geometric mean of median times per invocation,
giving equal weight to each size and to each workload, including each edit density.
The two ShiftReduce cases each receive half a workload's weight and the four NIER
cases each receive a quarter. The dashboard shows
the median of the three scores. The Actions job summary and `patterns.md` show the aggregate
times and per-case breakdown. Parenthesized ratios divide each pattern time by the
recursive time, so 2× means twice the time. The final column divides ordinary time by
compiled time to show the speedup from pattern compilation. `pattern_runs_us` in
`raw.json` retains the individual batch measurements in microseconds per invocation.

### Application measurements

With the compiler at `7b6a07ef94` and Node 26.13.0, the local PR harness
reported these median times in µs per set of queries or plans. The ordinary
series stops at 256 for all workloads.

| Application | Size | Recursive | Ordinary | Compiled |
|---|---:|---:|---:|---:|
| Search planning | 256 | 73.7 | 1,163.1 | 109.0 |
| File scheduling | 256 | 29.6 | 96.4 | 33.8 |
| Search planning | 8,192 | 2,473.3 | — | 3,558.8 |
| File scheduling | 8,192 | 989.1 | — | 1,097.3 |

The warm JVM took 142 ms for the seven recursive modules, 194 ms for
ordinary patterns and 865 ms for compiled patterns. Code size grew most
for file scheduling. That module emitted 5.9 KB of JavaScript for the
recursive version, 33 KB for ordinary patterns and 535 KB for compiled
patterns, including the named pattern definitions and the specialized
match site.

### Generated matcher size

The file scheduler above emitted 90 top-level matcher functions (356 KB)
and 1,037 lifted lambda functions (90 KB) at `fa89f0ac13`. The generated
module also includes the public pattern objects, adapters and declarations.
In `Batch(Mutation as error, _) => error`, each local `error` gave the
recursive field matcher a different key. Different combinations of
wildcards and recursive calls multiplied those variants again.

These are cumulative measurements of the same compiled module, in bytes
of unminified JavaScript. Both the pattern definitions and the explicit
`@compile` site remain in the source.

| Change | FilePlan bytes |
|---|---:|
| Before | 534,599 |
| Forward an existing binding when a transformation returns it | 419,995 |
| Bind field aliases in the caller when this preserves independent tests | 174,180 |
| Read wildcards and bare variables directly from known constructor fields | 83,246 |
| Skip freezing private successes | 83,064 |

The resulting 19 matcher functions and 123 lifted lambdas account for
47 KB and 12 KB respectively. The compiler also uses Boolean field tests
in the search planner and shares eligible fixed-point machines with the
named definition in the evaluator, list fusion and shift-reduce parser.

For the JVM comparison, each revision ran in its own JVM with a 2 GB
heap. Each compiled the same seven modules 40 times to warm up. The
measurement alternated revisions for 20 more compilations each, reversing
the order every round. Times and allocated bytes are medians. The sizes
sum all seven generated modules.

| Compiler | JavaScript | Warm compile | Allocated per compile |
|---|---:|---:|---:|
| Base `c1348ea9c4` | 520 KB | 414 ms | 1.23 GB |
| Before `fa89f0ac13` | 970 KB | 850 ms | 2.46 GB |
| After `c2211e7789` | 430 KB | 413 ms | 1.18 GB |

For runtime, a local version of the benchmark runner alternated the two
builds within each workload to reduce the effect of varying machine load.
Each of three fresh Node processes ran 15 warm-up and 29 measured batches
per case and build. These are the median aggregate times in µs, using
the dashboard weights.

| Node | Sizes | Before | After |
|---|---|---:|---:|
| 26.13.0 | 4, 32, 256 | 2.079 | 1.946 |
| 26.13.0 | 8,192 | 535.3 | 503.1 |
| 22.11.0 | 4, 32, 256 | 2.224 | 2.040 |
| 22.11.0 | 8,192 | 569.4 | 527.5 |

At size 8,192 on Node 26, search planning went from 3,509 to 2,086 µs
and file scheduling from 1,083 to 912 µs. Reusing the machine adds a
method call and a private result wrapper. The smallest call-by-value
case went from 0.644 to 0.674 µs on Node 26 and from 0.701 to 0.682 µs
on Node 22.

### Sharing the matcher between a definition and a call

At `45737c0069` the explicit `@compile Schedule` in the file scheduler
added 18,550 bytes over calling the compiled definition. Both generated
the same four-function traversal, including the combined tests for
`Reads` and each possible error. A bare call that needs a suspended
result can use the definition's private worker. Predicates and eager
rewrites keep their direct return convention.

| Unminified FilePlan JavaScript | `45737c0069` | `7ac561eac3` |
|---|---:|---:|
| Matcher bodies | 47,318 | 24,285 |
| Lifted lambdas | 12,206 | 7,107 |
| Five pattern objects and method adapters | 8,901 | 8,874 |
| Exports | 8,211 | 4,797 |
| Data classes, declarations and other code | 6,428 | 5,697 |
| Total bytes | 83,064 | 50,760 |

The named entry can also share a function with recursive calls that use
the same result convention. Passing a single suspended binding directly
to its transformation removes intermediate records and their wrapper
functions. The final scheduler and search planner each emit identical
JavaScript with or without the explicit annotation. The scheduler has
14 matcher functions left. Four traverse the plan for `Schedule` and ten
serve the other public patterns, including specializations for single
and repeated reads. The 5,929-byte recursive module exposes only the
combined traversal and its entry point.

Using the alternating JVM and Node procedures above, the seven modules
went from 430,211 to 358,050 bytes. Warm JVM compilation took 448 ms
before and 382 ms after, allocating 1.196 GB and 1.010 GB respectively.
The aggregate JS times on Node 22 and 26 changed by less than 2% in
either size group. Four-element file plans took about 26% less time.
A separate check of 8,192-element file plans took about 1% more time
on both versions across eight processes each, rotating the order and
timing 120 batches after 45 warm-ups.

### Matcher allocation experiments

To time default `unapply`, replace `is @compile` with `is` at the benchmark
match sites and leave the definitions unannotated. The dashboard keeps
explicit `@compile` for comparisons with revisions that predate the default.

The following local measurements used Node 26.13.0 on the five earlier
modules, before adding search planning and file scheduling. Each entry is
the median of five fresh processes with ten warm-up batches and nine timed
batches each. The three variants rotated between runs. The baseline used the compiler at
`c1348ea9c4` with the expanded benchmark suite. Times are in microseconds per
invocation. Machine load and JavaScript engine versions affect the numbers.

| Workload | Baseline `@compile` | Optimized `@compile` | Default `unapply` |
|---|---:|---:|---:|
| Combined score, sizes 4, 32 and 256 | 12.18 | 2.90 | 3.08 |
| Combined score, size 8,192 | 3,342 | 722 | 775 |
| Call by value, size 8,192 | 7,749 | 1,624 | 1,652 |
| Call by name, size 8,192 | 5,515 | 829 | 830 |
| List fusion, size 8,192 | 7,750 | 1,260 | 1,260 |
| Tree parity, size 8,192 | 1,057 | 287 | 284 |
| Unchanged tree, size 8,192 | 1,464 | 672 | 676 |
| Sparse rewrite, size 8,192 | 1,157 | 663 | 669 |
| Dense rewrite, size 8,192 | 1,169 | 993 | 997 |
| Guarded tuples, size 8,192 | 2,208 | 145 | 261 |
| Flat parser, size 8,192 | 22,141 | 1,270 | 1,282 |
| Nested parser, size 8,192 | 51,829 | 2,288 | 2,295 |

The five generated JavaScript modules totaled about 250 KB at baseline,
322 KB with explicit expansion and 264 KB with default `unapply`. Explicit
expansion can generate a specialized matcher at the call site in addition
to the compiled method on the pattern.

Separate experiments varied the storage in intermediate versions of the
generated JavaScript. For the 8,192-leaf parity test, records, pairs, a
preallocated array and an object pool took 361, 379, 376 and 384 µs
respectively. Packing eager Boolean results into one integer avoided the
allocation. A subsequent comparison of compiler-generated matchers took
312 µs with packing and 373 µs with records across seven alternating runs.

For fixed-point machines the shared array reserved 8,192 frames. Each call
saved the stack pointer and restored it on return or exception, clearing
references as it popped frames. Both array variants passed tests for nested
calls, exceptions and growth beyond the reserved capacity. A compact variant
recovered children from the saved parent. On inputs of size 8,192 it improved
CBV from 2,174 to 2,039 µs and CBN from 1,147 to 1,121 µs but slowed list
fusion from 1,634 to 1,707 µs. Keeping all the fields in the array slowed
all three. The compiler keeps local linked frames to avoid global storage
and repeated field reads.

### Single-use and eager outputs

A follow-up compared the same pattern benchmarks before (`ef4417b2c0`)
and after (`2f1f755842`) removing unnecessary output caches and thunks.
The recursive column uses the hand-written functions. Both default columns
use compiled `unapply`. Times are in µs per invocation, with the same Node
version and batch counts as above, rotating all five variants across five
fresh processes each.

| Workload | Recursive | `@compile` before | `@compile` after | Default before | Default after |
|---|---:|---:|---:|---:|---:|
| Combined score, sizes 4, 32 and 256 | 1.13 | 2.87 | 2.06 | 3.11 | 2.38 |
| Combined score, size 8,192 | 258.2 | 724.1 | 471.1 | 760.5 | 546.3 |
| Call by value, size 8,192 | 685.0 | 1,625.1 | 1,716.3 | 1,662.6 | 1,707.5 |
| Call by name, size 8,192 | 654.8 | 822.4 | 836.9 | 826.8 | 829.7 |
| List fusion, size 8,192 | 274.4 | 1,257.0 | 1,321.1 | 1,262.2 | 1,274.7 |
| Unchanged tree, size 8,192 | 68.3 | 655.7 | 178.2 | 671.6 | 180.8 |
| Sparse rewrite, size 8,192 | 68.0 | 653.5 | 177.7 | 679.0 | 178.0 |
| Dense rewrite, size 8,192 | 410.9 | 1,033.6 | 563.9 | 855.4 | 563.2 |
| Guarded tuples, size 8,192 | 61.7 | 151.5 | 65.9 | 256.7 | 255.0 |

On the unchanged tree, the earlier matcher cached a result at each of
16,383 nodes and read each value once. The eager matcher passes values
directly between nodes. The guarded tuple match can also run its winning
transformation at the explicit match site. A named worker must allow its
caller to discard the result, so it keeps that transformation suspended.

The fixed-point timings varied across runs. In separate measurements of
one workload per process, call by value and call by name were within 1%
of their earlier times and list fusion took about 2% longer. These checks
used six processes per variant with 40 warm-up and 45 timed batches each.

### Direct recursive calls

At `b930dee650`, each recursive matcher called a lambda through a captured
variable. At `af185120c4`, the compiler emits local functions. Lifting
passes the captured values as arguments, so the generated JavaScript can
call the matcher directly. The five `@compile` modules shrank from 299 KB
to 292 KB.

The table uses the same five-process comparison on Node 26.13.0 as above.
Times are in µs per invocation. The individual cases use inputs of size 8,192.

| Workload | Recursive | `@compile` before | `@compile` after | Default before | Default after |
|---|---:|---:|---:|---:|---:|
| Combined score, sizes 4, 32 and 256 | 1.13 | 2.06 | 1.81 | 2.38 | 2.11 |
| Combined score, size 8,192 | 257.7 | 468.9 | 414.0 | 538.4 | 477.1 |
| Tree parity | 197.8 | 284.0 | 189.8 | 284.7 | 189.8 |
| Unchanged tree | 68.2 | 178.5 | 138.7 | 179.6 | 137.6 |
| Sparse rewrite | 68.3 | 177.0 | 138.5 | 178.1 | 138.8 |
| Dense rewrite | 412.5 | 561.6 | 523.7 | 552.5 | 521.8 |
| Call by value | 683.0 | 1,768.1 | 1,547.8 | 1,626.6 | 1,542.2 |
| Call by name | 659.7 | 896.4 | 814.8 | 840.6 | 767.2 |
| List fusion | 274.1 | 1,273.3 | 1,265.4 | 1,275.0 | 1,286.5 |
| Flat parser | 1,258.1 | 1,282.8 | 1,281.7 | 1,277.3 | 1,285.3 |
| Nested parser | 2,408.2 | 2,286.7 | 2,297.7 | 2,294.4 | 2,295.3 |
| Guarded tuples | 61.8 | 65.2 | 68.6 | 250.1 | 249.8 |

Parity and the tree rewrites make a recursive call for each child. The
compiled rewrite also propagates match failure and checks the exact class
before reusing a node. The hand-written rewrite assumes a well-formed
tree. The guarded tuple function has no recursion and its `@compile` body
was identical in both versions.

### Cost of unchanged tree rewrites

The following experiment isolates the traversal of an unchanged tree of
8,192 leaves. Times are µs per traversal, taking the median of seven
fresh processes per variant in rotating order. Each process warmed up for
24 batches and measured 27 batches of eight traversals. The runner checked
root identity after each batch.

| Generated JavaScript | Node 26.13.0 | Node 22.11.0 |
|---|---:|---:|
| Before (`b9e2f86b6e`) | 139.4 | 154.2 |
| Remove wrappers on internal calls | 130.5 | 147.1 |
| Also skip failure tests on guaranteed, total fields (`7b6a07ef94`) | 123.3 | 134.2 |
| Hand-written recursion | 68.3 | 72.3 |

For attribution, the next variants edit the earlier JavaScript directly.
All omit helper wrappers. These shortcuts rely on the specific benchmark
input and would give wrong results on other inputs.

| Additional checks removed | Node 26.13.0 | Node 22.11.0 |
|---|---:|---:|
| All field failures | 120.3 | 130.9 |
| Exact prototypes | 80.7 | 99.5 |
| Both | 70.1 | 87.9 |

On Node 26 the exact-class test cost about 50 µs and failure propagation
about 10 µs. The compiler can prove that the leaf pattern `0 => 1 | _`
always succeeds. Either child of a fork could fail to match, so the
parent checks their results.

Checking `input.constructor` after skipping the leaf failure test took
89.4 µs on Node 26. However, `Object.create(Leaf(2))` inherits both the
payload and the constructor from a leaf. Only the immediate prototype
distinguishes it from a plain leaf in these tests. Returning the input
would preserve the extra prototype layer, and returning a subclass
instance could also preserve fields the rewrite should drop.
The [object reuse tests](../hkmc2/shared/src/test/mlscript/slop/CompiledPatternReuse.mls)
cover both cases.

## JVM warm-up

Each warm JVM compiles one application 50 times, with a fresh compiler context each time.
In a [worker experiment](https://github.com/hkust-taco/mlscript/actions/runs/49457329370)
both applications compiled about 4% more slowly at iterations 13–16 than at 41–50.
PRs measure the final ten compilations of one JVM per application. Pushes to `hkmc2` and
full local runs use two JVMs per application and pool the 20 samples. The extra process
reduces the variability of a baseline that many PRs share.

For `parsing` and `nofib`, the harness also records compilations 4–11 for comparison with
historical results. The charts and detailed tables show both windows. Time and allocation
for compilations 4–11 never trigger regression checks or contribute to geometric means.
The JVM headline compares the later window only when both runs measured it.
The `--quick` smoke test keeps one warm-up and two measured compilations.

Inspect `jvm_times_ms` in `raw.json` for all timings, including warm-ups, grouped by application and
then by JVM in execution order. Check whether times still fall towards the end of each process
before treating a small change as a difference in sustained compilation speed.

### Comparing two revisions

For a small or cumulative change below the alert threshold, run **Performance** manually on the
branch under investigation and set `jvm_baseline` to the full SHA of an ancestor. Leave the field
empty for the usual benchmark. The comparison runs only the JVM compiler. It writes a job summary
and `jvm-comparison.json` in the `perf-results` artifact and skips dashboard publication.

For each application the runner starts four pairs of JVMs, one per revision in each pair, reversing
the order on alternate pairs. The table shows each pair's relative change in median compilation
time and the median of those four changes, separately for each window. A positive value means the
head was slower. Check consistency across pairs and both orders. A change confined to the early
window may reflect warm-up. Both revisions compile the head's application sources and imports.
The runner stops if those imports resolve to different inputs on the baseline.

To run locally after `npm ci`, use `python3 perf/compare_jvm.py <full-ancestor-sha>`. As with
automatic confirmation, the script builds the baseline in a dedicated `../perf-base` worktree.

## Noise

Peak RSS depends on when the garbage collectors of the JVM and of V8 run and grow their heaps, so
it varies by 10-40% between runs of the same code. For example, the peak RSS of running the nofib
app alternates between about 219 MB and 313 MB. RSS metrics are therefore shown but never flagged,
and are left out of the geometric means. The allocated and retained heap metrics track the memory
use of the compiler without that noise.

PR comments and dashboards flag changes **over 5% for time and memory** and **over 10% for JS output size**
in either direction. The larger size threshold leaves room for code growth from optimizations such as
inlining. Smaller changes remain visible in the detailed tables. Size flags bypass both the
historical noise filter and alternating measurements. They appear in a separate PR table.
For published baselines a timing or memory value must also lie outside its range over the
last 20 `hkmc2` commits through the base. Only points with the same unit and input fingerprint
contribute. A metric that varies by 10% between comparable runs is thus flagged only when
it leaves that range (see `compare.significant`). When the window holds no matching value
besides the baseline, the worker uses the 5% threshold alone to select rechecks. Reports name the
range rule only if it filtered some metric, and count the metrics left to the threshold alone
(see `compare.noise_coverage`). The same confirmation rules apply.

When a PR's run flags timing or memory changes, `perf/confirm.py` uses the tested base in a worktree
next to the repository (`../perf-base`, kept between jobs so that sbt compiles incrementally),
and repeats only the steps behind the five largest flags. Each pair measures
both revisions, reversing their order in the next pair to reduce the effect of drift.
Confirmation requires four pairs, a difference of more than 5% between the medians, and
every head sample strictly beyond every base sample in the original direction.

The same steps can confirm additional changes. For example, rechecking JVM allocation
also measures compilation time. The PR comment lists a timing change separately if all
four pairs confirm it, even when the initial difference was below 5% or within the recent
range. Only the selected flags determine which steps run and how long they continue.
The same rule applies to regression checks on `hkmc2`, which exclude speedups and
regressions already confirmed on the PR.

After two pairs (base, head, head, base), a tie or overlap between the two sets of samples
already rules out confirmation, as does separation in the opposite direction. The worker
stops checking that metric and reports the two-pair estimate. A small difference alone
does not trigger an early stop because two more pairs can move the medians across 5%.
The manual JVM comparison always runs all four pairs.

Each JVM step uses one fresh JVM per revision per pair, with all 50 compilations for the
warm step. For a cold-only JS compilation check, each of the three Node processes exits
after its first compilation. If the application also needs warm JS timings, those same
processes run all four compilations. The worker checks which measurements each application
needs again after the first two pairs. Worksheet measurements run separately by platform.
For a published baseline, the build skips Scala.js linking unless a selected step loads the Scala.js compiler.

## Running it locally

From the repository root, install the Node dependencies with `npm ci`. The benchmark compiles
each application's source dependencies, including the MLscript sources of generated imports
such as `Term.mjs`, before Node loads the emitted application. A clean checkout is sufficient.

```
python3 perf/bench.py --build          # full run with the hkmc2 sampling counts
python3 perf/bench.py --build --quick  # few iterations, to check that everything works
```

Results go to `perf/results/` (`time.json`, `memory.json`, `size.json`, `patterns.md`, `strings.md`, `size.md` and every sample in `raw.json`).
`python3 perf/compare.py perf/results` compares them with the dashboard, and
`python3 perf/confirm.py --results perf/results` refreshes changed or missing baseline metrics,
then measures flagged time and memory metrics again (see above).
`python3 -m unittest discover -s perf` tests the scripts (the benchmark test needs a build).
`node --test perf/test_dashboard.mjs` tests the comparisons shown on PR dashboards.
Before uploading a full run, CI runs `python3 perf/verify.py perf/results` to check the
medians and ranges against raw samples, pattern and string scores against their batches,
JVM timing windows against the complete curves,
and the sample counts, source fingerprints and output module totals against the suite.

## Setting up the runner

On the Mac that runs the measurements:

1. Install Python 3 (`xcode-select --install`). The workflow installs the JDK, sbt and Node.js itself.
2. In the repository's *Settings → Actions → Runners → New self-hosted runner*, pick macOS and follow
   the steps. When `config.sh` asks for labels, add `perf`. Then install it as a service, so that it
   starts on login: `./svc.sh install && ./svc.sh start`.
3. Keep the machine steady: plugged in, Low Power Mode off, no sleep on power
   (`sudo pmset -c sleep 0 disksleep 0`), and no other heavy work while it measures. The workflow
   also runs under `caffeinate`.

Only one runner should carry the `perf` label, so that all the results come from the same machine.

## Security

Before registering the runner, select "Require approval for all external contributors" in
*Settings → Actions → General*. A fork PR can change workflow files, including which jobs target
the Mac. Review those changes before approving any fork workflow run on this repository.

The performance workflow runs same-repository PRs on every push. To measure a fork PR, review the
code that will execute on the Mac and add the `perf` label. After a new push, review the new
commit and reapply the label to measure it.

The `pull_request` runs of fork PRs get no secrets and a read-only token, so they neither publish
nor comment. `perf-pr.yml` does both for every PR: as a `workflow_run` workflow, it runs the version
of the workflow and of `perf/` on `hkmc2` with this repository's credentials, and takes only the
results artifact from the PR's run, which `perf/pr_page.py` validates and handles as data.
The publisher uses GitHub's PR association for the run. When GitHub omits it for a fork, the
publisher checks the source branch, the PR dates and the measured commit. If several PRs could
have triggered the run, publication stops and the measurement artifact remains available.

## Setting up the dashboard

1. Create the public repository `hkust-taco/mlscript-perf` with a `gh-pages` branch, and enable
   GitHub Pages on that branch (*Settings → Pages*).
2. Create a fine-grained personal access token with *Contents: read and write* on that repository
   only, and save it in `hkust-taco/mlscript` as the Actions secret `PERF_DASHBOARD_TOKEN`.

The first push to `hkmc2` after that creates the dashboard. A manual run of the workflow on `hkmc2`
(*Actions → Performance → Run workflow*) also publishes a point.

## The dashboard page

`perf/dashboard/index.html` is the dashboard: a static page that reads the `data.js` that
github-action-benchmark maintains next to it, and shows a summary of the latest changes, then one
chart per metric with both sample applications. The y axes start at 0, so that changes appear in
proportion to the values; the *Zoomed* toggle fits them to the range of the values instead. Each run on `hkmc2` copies it to
`dev/bench/index.html` on the `gh-pages` branch of `mlscript-perf`. The pages of PRs use the same
file, as it is on `hkmc2`, with the PR's commits drawn dashed on a shaded band. The charts start
with the history through the tested base or the single base point measured in the job. A change
to the page shows on the pages of PRs once it is merged.

To try a change to it locally, put it next to a `data.js` (for example the one at
https://hkust-taco.github.io/mlscript-perf/dev/bench/data.js) and open it in a browser.
