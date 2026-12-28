"""Measure named string patterns, keeping typical and stress workloads separate."""

import math
from pathlib import Path
from statistics import geometric_mean, median

RUNNER = Path(__file__).with_name("run-strings.mjs").resolve()
MODULES = {"typical": ("Tokens", "Fields"), "stress": ("Overlap", "Lookahead")}
GROUPS = {
    "typical": {
        "recognition": ("identifier", "decimal"),
        "values": ("route", "version"),
        "prefix": ("token", "operator", "release"),
    },
    "stress": {
        "ambiguous rejection": ("reject8", "reject18"),
        "long remainder": ("suffix64", "suffix8192"),
        "recursive values": ("depth32", "depth512"),
        "lookahead": ("bits32", "bits512"),
    },
}


def files(suite):
    return [f"hkmc2Perf/bench/strings/{name}.mls" for name in MODULES[suite]]


def run_name(suite, group):
    return f"{suite} / strings / run / JS ({group})"


def score(process, groups, batches):
    """Weight each case in its group equally, regardless of its batch size or duration."""
    if process.keys() != {case for cases in groups.values() for case in cases}:
        raise ValueError("Unexpected string matching cases")
    for case, samples in process.items():
        if len(samples) != batches or not all(math.isfinite(x) and x > 0 for x in samples):
            raise ValueError(f"Invalid string matching timings for {case}")
    return {group: geometric_mean(median(process[case]) for case in cases)
            for group, cases in groups.items()}


def measure(c, r, suite, n, node):
    cmd = node + [str(RUNNER), suite, str(n["pattern_warmup"]), str(n["pattern_run"])]
    processes = [c.measure(cmd)[2] for _ in range(n["pattern_procs"])]
    groups = GROUPS[suite]
    scores = [score(process, groups, n["pattern_run"]) for process in processes]
    r.string_runs[suite] = processes
    for group in groups:
        r.add(run_name(suite, group), "us", [p[group] for p in scores],
              "geometric mean of per-case times in microseconds")


def report(r):
    """Expose the individual cases and input sizes behind each dashboard metric."""
    lines = ["## String matching", "",
             "Median microseconds per match. Each group gives equal weight to its cases.", "",
             "| Suite | Group | Group (µs) | Case | Case (µs) |", "|---|---|---:|---|---:|"]
    for suite, processes in r.string_runs.items():
        for group, cases in GROUPS[suite].items():
            aggregate = median(r.samples[run_name(suite, group)])
            for case in cases:
                time = median(median(p[case]) for p in processes)
                lines.append(f"| {suite} | {group} | {aggregate:.3f} | {case} | {time:.3f} |")
    return "\n".join(lines) + "\n"
