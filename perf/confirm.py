#!/usr/bin/env python3
"""Measures the flagged metrics of a PR's run again, alternating with the hkmc2 baseline.

    python3 perf/confirm.py --results perf/results [--base-dir <dir>] [--rounds 4]

Compares the results that bench.py wrote in <results> with the latest hkmc2 results on the
dashboard, with the rule of compare.py. If some metrics are flagged, it checks out the baseline
commit in a Git worktree at <base-dir>, builds it, and measures those metrics again on both
checkouts, in alternating order (base, head, then head, base, ...), with this checkout's harness.
It writes the samples to <results>/confirm.json, which perf/pr_page.py reports in the PR comment.

The baseline was measured on another day, possibly in a different state of the machine (thermal
state, background activity, OS updates). Measuring both sides in the same job, interleaved, cancels
most of that drift, so a change that this does not reproduce is noise.
"""

import argparse
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys

import bench
import compare

# Locks the baseline worktree, and identifies it as the one this script may reset and clean.
REASON = "MLscript performance baseline"
# The PR comment lists at most this many flagged metrics, so only those are measured again.
MAX_METRICS = 5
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


def flagged_metrics(results, data):
    """The signed changes of the flagged metrics of `results` (the largest MAX_METRICS changes),
    the baseline commit, and the units of those metrics."""
    base, commit = compare.baseline(data)
    ranges = compare.noise_ranges(data, commit)
    big = sorted((c for c in compare.changes(results, base, ranges) if c[3]), key=lambda c: -abs(c[2]))
    return {c[0]["name"]: c[2] for c in big[:MAX_METRICS]}, commit, {c[0]["name"]: c[0]["unit"] for c in big}


def selected_steps(names):
    """Select each measurement once, even if several of its metrics were flagged."""
    wanted = set(names)
    return [(step, app) for step, app, metrics in bench.steps() if not wanted.isdisjoint(metrics)]


def alternating_runs(plan, checkouts, rounds):
    """Yield each side and its results, reversing the checkout order after each pair."""
    # Each round supplies an independent JVM for each selected JVM measurement.
    # Preserve the full warm-up in that process and the ordinary Node sample counts.
    n = dict(bench.iterations(False), jvm_warm_procs=1, jvm_cold=1, jvm_retain=1, jvm_worksheet=1)
    for app in {app for step, app in plan if step is bench.run}:
        # The emitted modules that the `run` step executes are written by a compilation.
        for c in checkouts.values():
            c.measure(c.java + ["compile", "1"] + bench.closure([bench.APPS[app]], c.root))
    sides = list(checkouts)
    for i in range(rounds):
        for side in (sides if i % 2 == 0 else sides[::-1]):
            bench.log(f"Round {i + 1} of {rounds}: {side}")
            results = bench.Results()
            for step, app in plan:
                try:
                    bench.run_step(checkouts[side], results, step, app, n)
                except SystemExit as e:
                    # The baseline's compiler may predate a measurement mode of this harness.
                    bench.log(f"  {step.__name__} failed on {side}: {e}")
            yield side, results


def measure_again(names, plan, checkouts, rounds):
    """Collect the median of each round for each requested metric and checkout."""
    samples = {side: {name: [] for name in names} for side in checkouts}
    for side, results in alternating_runs(plan, checkouts, rounds):
        for name in names:
            if name in results.samples:
                samples[side][name].append(statistics.median(results.samples[name]))
    return samples


def complete_metrics(names, units, samples, rounds):
    """The entries of confirm.json: the metrics of `names` measured in every round on both sides.
    A metric whose step failed in some round has fewer samples, which would weaken the requirement
    of compare.remeasured that every head sample lie on the same side of every base sample."""
    return [{"name": name, "unit": units[name], "base": samples["base"][name], "head": samples["head"][name]}
            for name in names if len(samples["base"][name]) == len(samples["head"][name]) == rounds]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--results", required=True)
    ap.add_argument("--base-dir", default=os.path.join(os.path.dirname(bench.ROOT), "perf-base"))
    ap.add_argument("--rounds", type=int, default=PAIRS)
    args = ap.parse_args()

    results = compare.load_results(args.results)
    changes, commit, units = flagged_metrics(results, compare.fetch_data())
    if not changes:
        bench.log("No metric is flagged; nothing to measure again.")
        return
    bench.log(f"Measuring again, alternating with hkmc2 at {commit['id'][:8]}: {', '.join(changes)}")

    checkout_base(commit["id"], args.base_dir)
    install_base_dependencies(args.base_dir)
    plan = selected_steps(changes)
    # The run step uses JavaScript emitted by the JVM compiler. Only steps that
    # load the Scala.js compiler under Node need its linked bundle.
    scala_js = any(step in (bench.js_compile, bench.js_retain, bench.js_worksheet) for step, _ in plan)
    bench.build(args.base_dir, scala_js=scala_js)
    checkouts = {"base": bench.Checkout(args.base_dir), "head": bench.Checkout()}
    samples = measure_again(changes, plan, checkouts, args.rounds)
    metrics = complete_metrics(changes, units, samples, args.rounds)
    with open(os.path.join(args.results, "confirm.json"), "w") as f:
        json.dump({"base": commit["id"], "rounds": args.rounds, "metrics": metrics}, f, indent=2)
    for m in metrics:
        change, confirmed = compare.remeasured(m, changes[m["name"]])
        bench.log(f"  {m['name']}: {change:+.1%} ({'reproduced' if confirmed else 'not reproduced'})")


if __name__ == "__main__":
    main()
