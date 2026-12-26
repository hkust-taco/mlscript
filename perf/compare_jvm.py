#!/usr/bin/env python3
"""Compare the JVM compiler with an ancestor on the same machine, independent of alert thresholds."""

import argparse
import json
from pathlib import Path
import re
import statistics
import subprocess
import sys

import bench
import confirm


def stage_applications(base):
    """Give both compilers the same application sources and verify their resolved imports."""
    for app, source in bench.APPS.items():
        bench.copy_inputs(bench.ROOT, base, [source])
        # A .mjs import can resolve to an additional .mls source in an older checkout.
        if bench.source_digest(base, [source]).digest() != bench.source_digest(bench.ROOT, [source]).digest():
            sys.exit(f"Cannot compare {app} with different benchmark inputs")


def measure(checkouts):
    """Keep each JVM's complete time series, including warm-up, in pair order."""
    curves = {}
    for app in bench.APPS:
        curves[app] = {side: [] for side in checkouts}
        plan = [(bench.jvm_warm, app, confirm.iterations())]
        for side, results in confirm.alternating_runs(plan, checkouts, range(confirm.PAIRS)):
            # A skipped run would pair subsequent samples with the wrong partner.
            if app not in results.jvm_times_ms:
                sys.exit(f"Missing JVM measurement for {app} on {side}")
            curves[app][side].append(results.jvm_times_ms[app][0])
    return curves


def report(base, head, curves):
    """Compare adjacent processes within each pair before summarizing across pairs."""
    print(f"## JVM compilation on `{head[:8]}` relative to `{base[:8]}`")
    print("\nEach cell compares the two JVMs in a pair. Positive means slower. "
          "Odd pairs run the baseline first, even pairs run the head first.\n")
    columns = ["Application", "Compilations", "Median change"] + [f"Pair {i + 1}" for i in range(confirm.PAIRS)]
    print("| " + " | ".join(columns) + " |")
    print("|---|" + "---:|" * (len(columns) - 1))
    for app, runs in curves.items():
        for window in (bench.EARLY, bench.LATE):
            changes = [statistics.median(runs["head"][i][window]) / statistics.median(runs["base"][i][window]) - 1
                       for i in range(confirm.PAIRS)]
            cells = [app, f"{window.start + 1}–{window.stop}", f"{statistics.median(changes):+.2%}"]
            print("| " + " | ".join(cells + [f"{d:+.2%}" for d in changes]) + " |")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("base", help="full commit SHA of an ancestor of HEAD")
    ap.add_argument("--base-dir", type=Path, default=Path(bench.ROOT).parent / "perf-base")
    ap.add_argument("--out", type=Path, default=Path("perf/results"))
    args = ap.parse_args()
    # A manual input must not select arbitrary code for the self-hosted runner.
    if not re.fullmatch("[0-9a-f]{40}", args.base):
        ap.error("expected a full lowercase commit SHA")
    try:
        confirm.git("merge-base", "--is-ancestor", args.base, "HEAD")
    except subprocess.CalledProcessError:
        ap.error("the baseline must be an ancestor of HEAD in the local Git history")
    head = confirm.git("rev-parse", "HEAD").strip()
    confirm.checkout_base(args.base, args.base_dir)
    confirm.install_base_dependencies(args.base_dir)
    stage_applications(args.base_dir)
    checkouts = {"base": bench.Checkout(args.base_dir), "head": bench.Checkout()}
    for checkout in checkouts.values():
        bench.build(checkout.root, scala_js=False)
        # Resolve both classpaths before timing so no sbt build separates the first pair.
        _ = checkout.java

    curves = measure(checkouts)
    args.out.mkdir(parents=True, exist_ok=True)
    with (args.out / "jvm-comparison.json").open("w") as f:
        json.dump({"base": args.base, "head": head, "warmup": bench.LATE.start, "jvm_times_ms": curves}, f, indent=2)
    report(args.base, head, curves)


if __name__ == "__main__":
    main()
