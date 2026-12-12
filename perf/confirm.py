#!/usr/bin/env python3
"""Measures the flagged metrics of a PR's run again, alternating with the hkmc2 baseline.

    python3 perf/confirm.py --results perf/results [--base-dir <dir>] [--rounds 5]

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
import statistics
import subprocess

import bench
import compare

# The PR comment lists at most this many flagged metrics, so only those are measured again.
MAX_METRICS = 5


def git(*args):
    return subprocess.run(["git", "-C", bench.ROOT, *args], check=True, capture_output=True, text=True).stdout


def checkout_base(sha, directory):
    """A worktree of this repository at `sha`, kept between jobs so that sbt compiles incrementally."""
    git("fetch", "--no-tags", "--depth=1", "origin", sha)
    valid = subprocess.run(["git", "-C", directory, "rev-parse", "--is-inside-work-tree"],
                           capture_output=True).returncode == 0 if os.path.isdir(directory) else False
    if valid:
        subprocess.run(["git", "-C", directory, "checkout", "--force", "--detach", sha], check=True)
        subprocess.run(["git", "-C", directory, "clean", "-ffdq", "-e", "target/", "-e", "node_modules"], check=True)
    else:
        # A worktree whose repository was cloned again since it was created cannot be reused.
        if os.path.exists(directory):
            subprocess.run(["rm", "-rf", directory], check=True)
        git("worktree", "prune")
        git("worktree", "add", "--detach", directory, sha)
    modules = os.path.join(directory, "node_modules")
    if not os.path.exists(modules):
        os.symlink(os.path.join(bench.ROOT, "node_modules"), modules)


def flagged_metrics(results, data):
    """The names of the flagged metrics of `results` (the largest MAX_METRICS changes),
    the baseline commit, and the units of those metrics."""
    base, commit = compare.baseline(data)
    ranges = compare.noise_ranges(data, commit)
    big = sorted((c for c in compare.changes(results, base, ranges) if c[3]), key=lambda c: -abs(c[2]))
    return [c[0]["name"] for c in big[:MAX_METRICS]], commit, {c[0]["name"]: c[0]["unit"] for c in big}


def measure_again(names, checkouts, rounds, n):
    """`{side: {name: [median of each round]}}` for the metrics `names`, measured on each checkout
    of `checkouts` (`{side: bench.Checkout}`), alternating their order from one round to the next."""
    plan = [(step, app) for step, app, metrics in bench.steps() if set(metrics) & set(names)]
    samples = {side: {name: [] for name in names} for side in checkouts}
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
    ap.add_argument("--rounds", type=int, default=5)
    args = ap.parse_args()

    results = compare.load_results(args.results)
    names, commit, units = flagged_metrics(results, compare.fetch_data())
    if not names:
        bench.log("No metric is flagged; nothing to measure again.")
        return
    bench.log(f"Measuring again, alternating with hkmc2 at {commit['id'][:8]}: {', '.join(names)}")

    checkout_base(commit["id"], args.base_dir)
    bench.build(args.base_dir)
    samples = measure_again(names, {"base": bench.Checkout(args.base_dir), "head": bench.Checkout()},
                            args.rounds, bench.iterations(False))
    metrics = complete_metrics(names, units, samples, args.rounds)
    with open(os.path.join(args.results, "confirm.json"), "w") as f:
        json.dump({"base": commit["id"], "rounds": args.rounds, "metrics": metrics}, f, indent=2)
    for m in metrics:
        change, confirmed = compare.remeasured(m)
        bench.log(f"  {m['name']}: {change:+.1%} ({'reproduced' if confirmed else 'not reproduced'})")


if __name__ == "__main__":
    main()
