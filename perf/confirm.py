#!/usr/bin/env python3
"""Measures flagged metrics again, alternating with the comparison baseline.

    python3 perf/confirm.py --results perf/results [--base-dir <dir>] [--rounds 4]
        [--pr-head <sha> | --pr-base <sha> | --regressions-only]

With --pr-head, verify the checked-out merge and compare against its first parent.
Use --pr-base to supply a known base directly. Both modes refresh missing or changed
measurements with this run's inputs. Otherwise use the latest complete hkmc2 results.
The worker builds the baseline in a Git worktree at <base-dir> if needed. It repeats
the measurements flagged by compare.py on both checkouts in alternating order
(base, head, then head, base, ...) with this harness.
It writes the samples to <results>/confirm.json, which perf/pr_page.py reports in the PR comment.
Pin fresh values to the baseline commit in each results file. JS sizes use one comparison,
reusing the output of the JVM timing step whenever possible.
With --regressions-only, used on pushes to hkmc2, it measures again only the flagged slowdowns
and memory increases, except the metrics named by the PR_CONFIRMATIONS environment variable (a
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
import statistics
import subprocess
import sys
import tempfile

import bench
import compare

# Locks the baseline worktree, and identifies it as the one this script may reset and clean.
REASON = "MLscript performance baseline"
# An even number of pairs balances which revision runs first.
PAIRS = 4
RUN_STEPS = (bench.run, bench.run_patterns, bench.run_large_patterns, bench.run_strings)


def git(*args):
    proc = subprocess.run(["git", "-C", bench.ROOT, *args], capture_output=True, text=True)
    if proc.returncode:
        # The job log shows only the exit status of a CalledProcessError, not Git's explanation.
        bench.log(proc.stderr.rstrip())
        proc.check_returncode()
    return proc.stdout


def tested_base(pr_head):
    """Return the target commit of the checked-out PR merge, or stop if the merge doesn't match."""
    # The PR event's base SHA can be the branch point, many commits behind the tested merge.
    # A depth-one checkout hides HEAD^1 from revision traversal but retains the parent headers.
    header = git("cat-file", "commit", "HEAD").partition("\n\n")[0]
    parents = [line.removeprefix("parent ") for line in header.splitlines() if line.startswith("parent ")]
    if len(parents) != 2 or parents[1] != pr_head:
        raise SystemExit(f"Expected a two-parent merge of PR head {pr_head}, found parents {parents}")
    return parents[0]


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
    # Even if only the JVM is needed initially, a flag can trigger linking later.
    bench.copy_inputs(bench.ROOT, directory, [bench.PERF_CORE, bench.PERF_JVM, bench.PERF_JS])
    bench.build(directory, scala_js=scala_js)
    return bench.Checkout(directory)


def needs_js(plan):
    """Only steps loading the Scala.js compiler need its linked bundle."""
    return any(step in (bench.js_compile, bench.js_retain, bench.js_worksheet) for step, _, _ in plan)


def stage_plan(checkout, plan):
    """Prepare all source dependencies needed by this selection of measurements."""
    files = [f for step, app, _ in plan for f in bench.workload_files(step, app)]
    bench.stage_inputs(checkout.root, files)


def refresh(checkout, plan):
    """Measure missing baseline steps with the initial run's sampling plan. The dedicated
    worktree keeps these inputs for alternating rechecks until checkout_base resets it."""
    stage_plan(checkout, plan)
    measured = bench.Results()
    emitted = set()
    failed = set()
    runtime_ready = False
    for step, app, n in plan:
        try:
            if step in RUN_STEPS:
                if app in failed:
                    continue
                if app not in emitted:
                    compile_for_run(checkout, app)
                    emitted.add(app)
                elif not runtime_ready:
                    # Only application compilations include the runtime.
                    checkout.measure(checkout.java + ["compile", "1"] + bench.closure([bench.RUNTIME], checkout.root))
                runtime_ready = True
            sources = bench.run_step(checkout, measured, step, app, n)
            if step is bench.jvm_warm:
                measured.js_output(checkout.root, app, sources)
                emitted.add(app)
                if app in bench.APPS:
                    runtime_ready = True
        except SystemExit as e:
            # The base compiler may predate the syntax of one workload. Other workloads
            # remain comparable. Never execute the partial output of a failed compilation.
            if step not in RUN_STEPS or app not in emitted:
                failed.add(app)
            bench.log(f"::warning::Skipping baseline for {app or 'worksheet'} / {step.__name__}: {e}")
    return {b["name"]: b for series in measured.series().values() for b in series}


def update_baseline(results, data, args):
    """Reuse matching published values and pin replacements to this exact base.
    A completely unpublished base travels with the results as a separate comparison point."""
    if args.pr_base:
        path = Path(args.results, "pr-base.json")
        # The publisher can detect a changed target even if measuring the base fails.
        path.write_text(json.dumps({"sha": args.pr_base}))
        data = compare.history_at(data, args.pr_base)
    base, commit = compare.baseline(data, results)
    if commit is None and not args.pr_base:
        return data, None, False
    sha = args.pr_base or commit["id"]
    changed = {b["name"] for series in results.values() for b in series if base.get(b["name"]) is None}
    if not changed:
        return data, None, False

    bench.log(f"Measuring changed or missing metrics at {sha[:8]}: " + ", ".join(sorted(changed)))
    plan = selected_steps(changed, initial=True)
    linked = needs_js(plan)
    checkout = build_base(sha, args.base_dir, scala_js=linked)
    measured = refresh(checkout, plan) if plan else {}
    # A compiler-specific pattern variant can have the same behaviour but different
    # annotations. Count bytes only for the exact sources that produced the head output.
    sizes = {b["name"] for b in results.get("size", []) if b["name"] in changed
             and (b["name"] not in measured or not compare.compatible(measured[b["name"]], b))}
    for name in sizes:
        measured.pop(name, None)
    if sizes:
        try:
            measured.update(compile_sizes(checkout, sizes))
        except SystemExit as e:
            bench.log(f"::warning::Cannot compare sizes for changed inputs: {e}")

    local = {}
    for kind, series in results.items():
        local[kind] = []
        for b in series:
            name = b["name"]
            old = measured.get(name)
            if name not in changed or not old or old["unit"] != b["unit"]:
                continue
            tag = compare.workload(b)
            if kind == "size" and compare.workload(old) != tag:
                raise SystemExit(f"Benchmark sources changed during measurement: {name}")
            if commit is None:
                local[kind].append(dict(old, extra=tag))
            elif tag:
                # Keep descriptions after the tag and pinned value in the dashboard's extra field.
                description = b["extra"].partition(" ")[2]
                b["extra"] = f"{tag} {sha}:{old['value']} {description}".rstrip()
        if commit is not None:
            Path(args.results, kind + ".json").write_text(json.dumps(series, indent=2))
    if commit is None:
        path.write_text(json.dumps({"sha": sha, "results": local}))
        data = compare.measured_history({"id": sha}, local)
    return data, checkout, linked


def recheck_plan(results, data, *, regressions_only, confirmed):
    """Return the flags, baseline commit, candidates for confirmation (including incidental
    measurements) and the baseline values used for the direct size comparison."""
    base, commit = compare.baseline(data, results)
    ranges = compare.noise_ranges(data, commit, results)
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
    """Compile the current inputs in one batch with the baseline JVM when possible.
    Stage sources separately so neither checkout's runtime benchmarks can pick up these outputs.
    The copy holds the files that the baseline worktree would hold for these workloads after
    `refresh` staged them, so sizes and timings come from the same compiler inputs."""
    workloads = {app: bench.step_files(bench.ROOT, step, app) for step, app, _ in bench.steps()
                 if step is bench.jvm_warm and bench.size_name(app) in changed}
    files = list(dict.fromkeys(f for sources in workloads.values() for f in sources))
    with tempfile.TemporaryDirectory() as root:
        # The compiler reads the Prelude and the runtime even when no workload imports them.
        # The baseline compiler gets its own: it can reject the declarations of a later
        # revision, which would cost every size comparison of this run. The current sources
        # come second, so a workload that imports the runtime compiles the current one.
        bench.copy_inputs(baseline.root, root, [bench.PRELUDE, bench.RUNTIME])
        bench.copy_inputs(bench.ROOT, root, files)
        try:
            bench.Checkout(root).measure(baseline.java + ["compile", "1"] + files)
        except SystemExit:
            if len(workloads) < 2:
                raise
            # PerfCore can emit files even for modules that reported errors. Retry each
            # workload in its own clean directory so only rejected workloads lose a count.
            counts = {}
            for app in workloads:
                try:
                    counts.update(compile_sizes(baseline, {bench.size_name(app)}))
                except SystemExit as e:
                    bench.log(f"::warning::Cannot compare JS size for {app}: {e}")
            return counts
        measured = bench.Results()
        for app, sources in workloads.items():
            measured.js_output(root, app, sources)
        return {b["name"]: b for b in measured.size}


def iterations():
    """Use one fresh JVM per step and revision in each pair, with the full warm-up."""
    return dict(bench.iterations(False), jvm_warm_procs=1, jvm_cold=1, jvm_retain=1, jvm_worksheet=1)


def selected_steps(names, *, initial):
    """Select each step once per application and keep only the iterations its metrics need."""
    wanted = set(names)
    n = bench.iterations(False) if initial else iterations()
    plan = []
    for step, app, metrics in bench.steps():
        selected = wanted.intersection(metrics)
        if selected:
            cold_only = step is bench.js_compile and selected == {f"{app} / compile / JS cold"}
            plan.append((step, app, dict(n, js_compile=1) if cold_only else n))
    return plan


def compile_for_run(checkout, app):
    """Emit one runtime workload when its compilation was not part of the run."""
    files = bench.step_files(checkout.root, bench.jvm_warm, app)
    if app not in bench.APPS:
        files = bench.closure([bench.RUNTIME], checkout.root) + files
    checkout.measure(checkout.java + ["compile", "1"] + files)


def alternating_runs(plan, checkouts, pairs):
    """Yield each side and its results for a range of zero-based pairs, alternating the order."""
    failed = set()
    if pairs.start == 0:
        # Prepare emitted modules only once, even if the execution benchmark continues past pair two.
        apps = {app for step, app, _ in plan if step in RUN_STEPS}
        for app in sorted(apps):
            for side, checkout in checkouts.items():
                try:
                    compile_for_run(checkout, app)
                except SystemExit as e:
                    # The compiler writes modules even when it reports errors. Never execute those
                    # files or abandon other workloads when an older compiler rejects new syntax.
                    bench.log(f"  Compiling {app} failed on {side}: {e}")
                    failed.add((side, app))
    sides = list(checkouts)
    for i in pairs:
        for side in (sides if i % 2 == 0 else sides[::-1]):
            bench.log(f"Round {i + 1}: {side}")
            results = bench.Results()
            for step, app, n in plan:
                if (side, app) in failed and step in RUN_STEPS:
                    continue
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

    # Rechecks can reuse a published value without a refresh. They can also share
    # just some workloads with a refresh. Stage every selected input in either case.
    stage_plan(checkouts["base"], selected_steps(flags, initial=False))
    pending = {name: entry(name) for name in flags}
    incidental = {}
    stopped = []
    for pairs in (range(min(2, rounds)), range(2, rounds)):
        if not pairs or not pending:
            break
        # Several flags can share a step. If only a cold JS flag remains
        # after the first two pairs, the next pairs can skip warm compilations.
        for side, results in alternating_runs(selected_steps(pending, initial=False), checkouts, pairs):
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

        # Later pairs can move the median across 5%, but can never undo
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
    mode.add_argument("--pr-head", help="Full PR head SHA expected as the second parent of the tested merge.")
    mode.add_argument("--pr-base", help="Explicit base commit SHA for a local comparison.")
    args = ap.parse_args()
    if not 1 <= args.rounds <= 100:
        ap.error("--rounds must be between 1 and 100")
    if args.pr_head is not None:
        args.pr_base = tested_base(args.pr_head)
    if args.pr_base is not None and not re.fullmatch("[0-9a-f]{40}", args.pr_base):
        ap.error("--pr-base must be a full commit SHA")

    results = compare.load_results(args.results)
    confirmed = set(json.loads(os.environ.get("PR_CONFIRMATIONS") or "[]")) if args.regressions_only else set()
    if confirmed:
        bench.log("Already confirmed on the PR: " + ", ".join(sorted(confirmed)))
    data = compare.fetch_data()
    if args.regressions_only:
        _, latest = compare.baseline(data, results)
        if not latest:
            raise SystemExit("No published baseline available for the hkmc2 regression check.")
        if latest["id"] == git("rev-parse", "HEAD").strip():
            bench.log("The dashboard already includes this commit.")
            return
    data, baseline, linked = update_baseline(results, data, args)
    flags, commit, candidates, base = recheck_plan(results, data,
                                                  regressions_only=args.regressions_only, confirmed=confirmed)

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
    scala_js = needs_js(selected_steps(flags, initial=False))
    if baseline is None:
        baseline = build_base(commit["id"], args.base_dir, scala_js=scala_js)
    elif scala_js and not linked:
        bench.build(baseline.root, scala_js=True)
    checkouts = {"base": baseline, "head": bench.Checkout()}
    metrics = measure_again(flags, candidates, checkouts, args.rounds)
    save(metrics + sizes)
    for m in metrics:
        change, confirmed = compare.remeasured(m, candidates[m["name"]][0])
        bench.log(f"  {m['name']}: {change:+.1%} after {len(m['base'])} pairs "
                  f"({'reproduced' if confirmed else 'not reproduced'})")


if __name__ == "__main__":
    main()
