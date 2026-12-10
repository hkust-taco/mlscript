# Performance tracking

The `Performance` workflow (`.github/workflows/perf.yml`) measures the compiler on a dedicated
self-hosted macOS runner, on every push to `hkmc2` and on PRs. Results of `hkmc2` are published to
https://hkust-taco.github.io/mlscript-perf/dev/bench/, and each PR gets a comment (and a job summary)
comparing it with the latest `hkmc2` results.

## What is measured

Two sample applications, each compiled with all the modules it imports (standard library included):

- `parsing`: the parsing app (`apps/parsing`), driven by `hkmc2Perf/bench/ParsingBench.mls`,
  which lexes and parses 1,600 declarations.
- `nofib`: a few nofib programs (`boyer`, `clausify`, `lambda`, `life`, `cse`),
  driven by `hkmc2Perf/bench/NofibBench.mls`.

For each application:

| Measurement | Meaning |
|---|---|
| `compile / JVM cold (process)` | Wall time of a fresh JVM that compiles the app once, startup included |
| `compile / JVM cold` | The compilation alone, in that fresh JVM |
| `compile / JVM warm` | Median compilation time after warm-up compilations, each in a fresh compiler context |
| `compile / JS cold`, `JS warm` | The same with the Scala.js build of the compiler, under Node.js |
| `... peak RSS` | Peak resident memory of the process |
| `run / JS` | Median time of the app's `run()` in the emitted JavaScript, after warm-up runs |

And a worksheet session, which is what a live environment such as Recho keeps in memory:
the Prelude, `Runtime`, `Predef` and a few standard modules, loaded in one compiler context by
compiling `hkmc2Perf/bench/Worksheet.mls`.

| Measurement | Meaning |
|---|---|
| `worksheet / JS retained heap` | JS heap after GC, minus that of an empty Node.js process: the compiler's code and the session |
| `worksheet / JS session heap` | The session alone, excluding the compiler's code |
| `worksheet / JS retained RSS` | Resident memory over an empty Node.js process |
| `worksheet / JVM retained heap` | JVM heap after GC retained by the session |

Times are medians; the dashboard shows the range of the samples in each point's tooltip.

## Running it locally

From the repository root, install the Node dependencies with `npm ci`. The benchmark compiles
each application's source dependencies, including the MLscript sources of generated imports
such as `Term.mjs`, before Node loads the emitted application. A clean checkout is sufficient.

```
python3 perf/bench.py --build          # full run, about 10 minutes
python3 perf/bench.py --build --quick  # few iterations, to check that everything works
```

Results go to `perf/results/` (`time.json`, `memory.json` and every sample in `raw.json`).
`python3 perf/compare.py perf/results` compares them with the dashboard.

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
chart per metric with both sample applications. Each run on `hkmc2` copies it to
`dev/bench/index.html` on the `gh-pages` branch of `mlscript-perf`.

To try a change to it locally, put it next to a `data.js` (for example the one at
https://hkust-taco.github.io/mlscript-perf/dev/bench/data.js) and open it in a browser.
