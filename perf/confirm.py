#!/usr/bin/env python3
"""Measures flagged metrics again, alternating with the comparison baseline.

    python3 perf/confirm.py --results perf/results [--base-dir <dir>] [--rounds 4]
        [--pr-base <sha> | --regressions-only]

With --pr-base, use the exact base of the tested merge, measuring it if the dashboard lacks
time or memory results. Otherwise use the latest complete hkmc2 results. The worker builds the baseline
in a Git worktree at <base-dir> if needed. It repeats the measurements flagged by compare.py
on both checkouts in alternating order (base, head, then head, base, ...) with this harness.
It writes the samples to <results>/confirm.json, which perf/pr_page.py reports in the PR comment.
JS sizes use one comparison. If the inputs changed, compile them once with the baseline
compiler and pin those byte counts to its commit in size.json.
With --regressions-only, used on pushes to hkmc2, it measures again only the flagged slowdowns
and increases in memory, except the metrics named by the PR_CONFIRMATIONS environment variable (a
JSON list from `perf/report_main.py --pr-confirmations`), which the merged PR's report already
confirmed. It fails if no baseline is published, and does nothing if the baseline is the
checked-out commit itself; `perf/report_main.py --results` then reports the reproduced regressions.

Interleaving both sides in the same job reduces the effects of drift in machine conditions
between measurements, especially when the dashboard baseline comes from a different day.
"""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import tempfile

import bench
import compare
import patterns

# Locks the baseline worktree, and identifies it as the one this script may reset and clean.
REASON = "MLscript performance baseline"
# An even number of pairs balances which revision runs first.
PAIRS = 4


def git(*args):
    proc = subprocess.run(["git", "-C", bench.ROOT, *args], capture_output=True, text=True)
    if proc.returncode:
        # The job log shows only the exit status of a CalledProcessError, not Git's explanation.
        bench.log(proc.stderr.rstrip())
        proc.check_returncode()
    return proc.stdout


def is_legacy_baseline(directory, records):
    """Whether `directory` is a baseline worktree created by the first version of this script,
    which registered it unlocked and linked its `node_modules` to this checkout's. The runner
    keeps such a worktree between jobs; `checkout_base` locks it so that it can be reused."""
    fields = [set(record.split("\0")) for record in records]
    registered = any({f"worktree {directory}", "detached"} <= f and not any(x.startswith("locked") for x in f)
                     for f in fields)
    link = directory / "node_modules"
    return (registered and link.is_symlink()
            and os.readlink(link) == os.path.join(bench.ROOT, "node_modules"))


def checkout_base(sha, directory):
    """A worktree of this repository at `sha`, kept between jobs so that sbt compiles incrementally."""
    directory = Path(directory).resolve()
    present = subprocess.run(["git", "-C", bench.ROOT, "cat-file", "-e", sha + "^{commit}"], capture_output=True)
    if present.returncode:
        # CI checks out a shallow clone. A depth-limited fetch in a developer's full clone
        # would hide the baseline's parents there as well as in the benchmark worktree.
        depth = ["--depth=1"] if git("rev-parse", "--is-shallow-repository").strip() == "true" else []
        git("fetch", "--no-tags", *depth, "origin", sha)
    # The lock identifies checkouts created for this cache. Only that detached worktree can
    # discard generated files when switching baselines. Git refuses to add one over an occupied path.
    records = git("worktree", "list", "--porcelain", "-z").split("\0\0")
    if is_legacy_baseline(directory, records):
        git("worktree", "lock", "--reason", REASON, directory)
        records = git("worktree", "list", "--porcelain", "-z").split("\0\0")
    owned = any({f"worktree {directory}", "detached", f"locked {REASON}"}
                <= set(record.split("\0")) for record in records)
    if owned:
        # The cache directory may have been moved or replaced since Git registered it.
        location = git("-C", directory, "rev-parse", "--path-format=absolute", "--show-toplevel", "--git-common-dir")
        common = git("rev-parse", "--path-format=absolute", "--git-common-dir")
        # A different linked checkout of the same repository shares the common directory.
        lock = Path(git("-C", directory, "rev-parse", "--path-format=absolute", "--git-path", "locked").rstrip("\n"))
        if (location != f"{directory}\n{common}" or directory == Path(bench.ROOT).resolve()
                or not lock.is_file() or lock.read_text().rstrip("\n") != REASON):
            raise SystemExit(f"Baseline worktree no longer matches its registration: {directory}")
        subprocess.run(["git", "-C", directory, "checkout", "--force", "--detach", sha], check=True)
        subprocess.run(["git", "-C", directory, "clean", "-ffdq", "-e", "target/", "-e", "node_modules"], check=True)
    else:
        git("worktree", "add", "--detach", "--lock", "--reason", REASON, directory, sha)


def install_base_dependencies(directory):
    """Install the baseline commit's Node dependencies before building and measuring it."""
    modules = Path(directory, "node_modules")
    if modules.is_symlink():
        # npm ci removes the contents of node_modules. A reused cache can link to the head checkout.
        modules.unlink()
    subprocess.run(["npm", "ci"], cwd=directory, check=True, stdout=sys.stderr)


def build_base(sha, directory, *, scala_js):
    """Prepare the baseline checkout for measurements with the current harness."""
    checkout_base(sha, directory)
    install_base_dependencies(directory)
    bench.build(directory, scala_js=scala_js)
    return bench.Checkout(directory)


def pr_baseline(data, sha, directory, results_dir):
    """Pin the tested base for publication even when no metrics warrant a recheck.
    Return its comparison history and any checkout already built for this run."""
    history = compare.history_at(data, sha)
    checkout = None
    record = {"sha": sha}
    # The publisher can detect a changed target even if measuring the base fails.
    path = Path(results_dir, "pr-base.json")
    path.write_text(json.dumps(record))
    if history is None:
        bench.log(f"No complete dashboard results for PR base {sha[:8]}. Measuring it here.")
        checkout = build_base(sha, directory, scala_js=True)
        measured = bench.measure(checkout, bench.iterations(False))
        record["results"] = measured.series()
        path.write_text(json.dumps(record))
        history = compare.measured_history({"id": sha}, record["results"])
    return history, checkout


def recheck_plan(results, data, *, regressions_only, confirmed):
    """Return the flags, baseline commit, candidates for confirmation (including incidental
    measurements) and the baseline values used for the direct size comparison."""
    base, commit = compare.baseline(data, results)
    ranges = compare.noise_ranges(data, commit)
    candidates = {}
    flags = []
    for metric, _, change, flagged in compare.changes(results, base, ranges):
        name = metric["name"]
        if not compare.confirmable(name, change) or name in confirmed or (regressions_only and change < 0):
            continue
        candidates[name] = (change, metric["unit"])
        if flagged:
            flags.append(name)
    flags.sort(key=lambda name: -abs(candidates[name][0]))
    return flags[:compare.MAX_FLAGS], commit, candidates, base


def compile_sizes(baseline, changed):
    """Compile the current inputs of all changed workloads once with the baseline JVM.
    Stage sources separately so neither checkout's runtime benchmarks can pick up these outputs."""
    workloads = {app: bench.step_files(bench.ROOT, step, app) for step, app, _ in bench.steps()
                 if step is bench.jvm_warm and bench.size_name(app) in changed}
    files = list(dict.fromkeys(f for sources in workloads.values() for f in sources))
    support = ["hkmc2/shared/src/test/mlscript/decls/Prelude.mls", "hkmc2/shared/src/test/mlscript-compile/Runtime.mls"]
    with tempfile.TemporaryDirectory() as root:
        for path in bench.source_files(files + support, bench.ROOT):
            if Path(path).is_absolute() or ".." in Path(path).parts:
                raise ValueError(f"Benchmark source outside checkout: {path}")
            dest = Path(root, path)
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(Path(bench.ROOT, path), dest)
        bench.Checkout(root).measure(baseline.java + ["compile", "1"] + files)
        measured = bench.Results()
        for app, sources in workloads.items():
            measured.js_output(root, app, sources)
        return {b["name"]: b for b in measured.size}


def iterations():
    """Use one fresh JVM per step and revision in each pair, with the full warm-up."""
    return dict(bench.iterations(False), jvm_warm_procs=1, jvm_cold=1, jvm_retain=1, jvm_worksheet=1)


def selected_steps(names):
    """Select each step once per application and keep only the iterations its metrics need."""
    wanted = set(names)
    n = iterations()
    plan = []
    for step, app, metrics in bench.steps():
        selected = wanted.intersection(metrics)
        if selected:
            cold_only = step is bench.js_compile and selected == {f"{app} / compile / JS cold"}
            plan.append((step, app, dict(n, js_compile=1) if cold_only else n))
    return plan


def alternating_runs(plan, checkouts, pairs):
    """Yield each side and its results for a range of zero-based pairs, alternating the order."""
    if pairs.start == 0:
        # Prepare emitted modules only once, even if the execution benchmark continues past pair two.
        modes = {app for step, app, _ in plan if step in (bench.run_patterns, bench.run_large_patterns)}
        if modes:
            # Unlike a full run, a runtime-only recheck may start without the MLscript runtime.
            for side, c in checkouts.items():
                files = bench.closure(["hkmc2/shared/src/test/mlscript-compile/Runtime.mls"], c.root)
                for mode in sorted(modes):
                    files.extend(patterns.prepare(c.root, mode))
                try:
                    c.measure(c.java + ["compile", "1"] + files)
                except SystemExit as e:
                    # Both sides compile this checkout's pattern sources, which may use syntax that the
                    # baseline's compiler predates. The compiler writes every module, including those
                    # that report errors. Discard them so that the runs of that side fail and each round
                    # leaves out its samples, without abandoning the other flagged metrics.
                    bench.log(f"  Compiling the pattern workloads failed on {side}: {e}")
                    for mode in modes:
                        shutil.rmtree(Path(c.root, patterns.directory(mode)), ignore_errors=True)
        for step, app, _ in plan:
            if step is bench.run:
                for c in checkouts.values():
                    c.measure(c.java + ["compile", "1"] + bench.closure([bench.APPS[app]], c.root))
    sides = list(checkouts)
    for i in pairs:
        for side in (sides if i % 2 == 0 else sides[::-1]):
            bench.log(f"Round {i + 1}: {side}")
            results = bench.Results()
            for step, app, n in plan:
                try:
                    bench.run_step(checkouts[side], results, step, app, n)
                except SystemExit as e:
                    # The baseline's compiler may predate a measurement mode of this harness.
                    bench.log(f"  {step.__name__} failed on {side}: {e}")
            yield side, results


def measure_again(flags, candidates, checkouts, rounds):
    """Collect round medians for the selected flags and any other changes they confirm.
    Only the selected flags can start a step or keep it running after the first two pairs."""
    def entry(name):
        return {"name": name, "unit": candidates[name][1], "base": [], "head": []}

    pending = {name: entry(name) for name in flags}
    incidental = {}
    stopped = []
    for pairs in (range(min(2, rounds)), range(2, rounds)):
        if not pairs or not pending:
            break
        # Several flags can share a step. If only a cold JS flag remains
        # after the first two pairs, the next pairs can skip warm compilations.
        for side, results in alternating_runs(selected_steps(pending), checkouts, pairs):
            for name, values in results.samples.items():
                if name in pending:
                    metric = pending[name]
                elif name in candidates and name not in flags:
                    if name not in incidental:
                        incidental[name] = entry(name)
                    metric = incidental[name]
                else:
                    continue
                metric[side].append(statistics.median(values))

        # Later pairs can move the median across the threshold, but can never undo
        # a tie or a crossing between the two sets of round medians.
        for name, metric in list(pending.items()):
            if len(metric["base"]) != pairs.stop or len(metric["head"]) != pairs.stop:
                del pending[name]
            elif pairs.stop < rounds and not compare.separated(metric, candidates[name][0]):
                metric["stopped_early"] = True
                stopped.append(pending.pop(name))
    # A shared step can stop or drop some measurements midway through the run.
    extra = [m for name, m in incidental.items() if len(m["base"]) == len(m["head"]) == rounds
             and compare.remeasured(m, candidates[name][0])[1]]
    return stopped + list(pending.values()) + extra


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--results", required=True)
    ap.add_argument("--base-dir", default=os.path.join(os.path.dirname(bench.ROOT), "perf-base"))
    ap.add_argument("--rounds", type=int, default=PAIRS)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--regressions-only", action="store_true",
                      help="On hkmc2 pushes, spend the recheck budget only on regressions.")
    mode.add_argument("--pr-base", help="Full base SHA from the pull request event.")
    args = ap.parse_args()
    if not 1 <= args.rounds <= 100:
        ap.error("--rounds must be between 1 and 100")
    if args.pr_base is not None and not re.fullmatch("[0-9a-f]{40}", args.pr_base):
        ap.error("--pr-base must be a full commit SHA")

    results = compare.load_results(args.results)
    confirmed = set(json.loads(os.environ.get("PR_CONFIRMATIONS") or "[]")) if args.regressions_only else set()
    if confirmed:
        bench.log("Already confirmed on the PR: " + ", ".join(sorted(confirmed)))
    data = compare.fetch_data()
    baseline = None
    if args.pr_base:
        data, baseline = pr_baseline(data, args.pr_base, args.base_dir, args.results)
    flags, commit, candidates, base = recheck_plan(results, data,
                                                  regressions_only=args.regressions_only, confirmed=confirmed)
    if args.regressions_only and not commit:
        raise SystemExit("No published baseline available for the hkmc2 regression check.")
    if args.regressions_only and commit["id"] == git("rev-parse", "HEAD").strip():
        bench.log("The dashboard already includes this commit.")
        return

    changed = {name for name, value in base.items() if value is None and compare.js_size(name)}
    if baseline is None and (flags or changed):
        # The run step uses JavaScript emitted by the JVM compiler. Only steps that
        # load the Scala.js compiler under Node need its linked bundle.
        scala_js = any(step in (bench.js_compile, bench.js_retain, bench.js_worksheet)
                       for step, _, _ in selected_steps(flags))
        baseline = build_base(commit["id"], args.base_dir, scala_js=scala_js)
    if changed:
        bench.log("Compiling changed benchmark sources with the baseline: " + ", ".join(sorted(changed)))
        try:
            measured = compile_sizes(baseline, changed)
        except SystemExit as e:
            # The baseline compiler may predate the syntax used by a new workload.
            # Leave the mismatched inputs incomparable and continue the timing checks.
            bench.log(f"::warning::Cannot compare sizes for changed inputs: {e}")
        else:
            for b in results["size"]:
                if b["name"] in changed:
                    old = measured[b["name"]]
                    if old["extra"] != b["extra"].partition(" ")[0]:
                        raise SystemExit(f"Benchmark sources changed during measurement: {b['name']}")
                    base[b["name"]] = old["value"]
                    b["extra"] = f"{old['extra']} {commit['id']}:{old['value']}"
            Path(args.results, "size.json").write_text(json.dumps(results["size"], indent=2))

    def save(metrics):
        with open(os.path.join(args.results, "confirm.json"), "w") as f:
            json.dump({"base": commit["id"], "rounds": args.rounds, "metrics": metrics}, f, indent=2)

    sizes = []
    if args.regressions_only:
        # Preserve direct push alerts even if a later timing recheck fails.
        sizes = [{"name": b["name"], "unit": "B", "base": [old], "head": [b["value"]]}
                 for b, old, change, flagged in compare.changes({"size": results.get("size", [])}, base, {})
                 if flagged and change > 0 and b["name"] not in confirmed]
        if sizes:
            save(sizes)
    if not flags:
        bench.log("No timing or memory changes need rechecking.")
        return
    bench.log(f"Measuring again, alternating with {commit['id'][:8]}: {', '.join(flags)}")
    checkouts = {"base": baseline, "head": bench.Checkout()}
    metrics = measure_again(flags, candidates, checkouts, args.rounds)
    save(metrics + sizes)
    for m in metrics:
        change, confirmed = compare.remeasured(m, candidates[m["name"]][0])
        bench.log(f"  {m['name']}: {change:+.1%} after {len(m['base'])} pairs "
                  f"({'reproduced' if confirmed else 'not reproduced'})")


if __name__ == "__main__":
    main()
