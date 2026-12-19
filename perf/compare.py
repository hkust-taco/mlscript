#!/usr/bin/env python3
"""Compares benchmark results with the latest results of hkmc2 on the dashboard.

    python3 perf/compare.py <results dir>   prints a Markdown table comparing the results in
                                            <results dir> with the published hkmc2 results

The functions here are shared with perf/pr_page.py, which publishes the results of PRs.
"""

import json
import math
import os
import re
import statistics
import sys
import urllib.request

PAGES_URL = "https://hkust-taco.github.io/mlscript-perf/"
DASHBOARD_URL = PAGES_URL + "dev/bench/"
DATA_URL = DASHBOARD_URL + "data.js"
# A change is flagged only if it is larger than this, relative to the baseline, and the new value
# also lies outside the range of the metric over the last NOISE_WINDOW hkmc2 commits. Some metrics
# vary much more than others between runs of the same code: the peak RSS of a Node.js process, for
# example, alternates between two levels depending on when V8 grows its heap. The range of recent
# hkmc2 results is a measure of that variation for each metric.
THRESHOLD = 0.05
NOISE_WINDOW = 20
# The worker schedules rechecks for the same flags that lead the PR comment.
MAX_FLAGS = 5


def informational(name):
    """Whether a metric is shown without ever being flagged or counted in the geometric means.
    RSS depends on garbage collection. The unsuffixed JVM time and allocation series cover
    compilations 4–11, while the same processes are warming up for the 41–50 measurements."""
    return "RSS" in name or re.search(r"(?:^| / )compile / JVM (?:warm|allocated)$", name) is not None


def confirmable(name, change):
    """A recheck needs a nonzero initial change to establish the direction to reproduce."""
    return bool(change) and not informational(name)


def parse_data(text):
    """The object that github-action-benchmark assigns to `window.BENCHMARK_DATA` in data.js."""
    return json.loads(text[text.index("{"):].rstrip().rstrip(";"))


def fetch_data():
    try:
        with urllib.request.urlopen(DATA_URL, timeout=30) as resp:
            return parse_data(resp.read().decode())
    except Exception as e:  # The dashboard may not exist yet.
        print(f"Could not fetch the published results: {e}", file=sys.stderr)
        return None


def history_at(data, sha):
    """Restrict both dashboard series to the PR's base. A partial publication is a cache miss."""
    entries = {}
    for key in ("Time", "Memory"):
        series = (data or {}).get("entries", {}).get(key, [])
        for i in reversed(range(len(series))):
            if series[i]["commit"]["id"] == sha:
                entries[key] = series[:i + 1]
                break
        else:
            return None
    return {"entries": entries}


def measured_history(commit, results):
    """A single comparison point for an unpublished base measured alongside the PR.
    Unrelated hkmc2 history cannot establish a noise range for this branch."""
    return {"entries": {key: [{"commit": {**commit, "measured": True}, "benches": results[kind]}]
                        for key, kind in (("Time", "time"), ("Memory", "memory"))}}


def baseline(data):
    """Time and memory results of the latest commit with both measurements, and that commit.

    Returns `({}, None)` when there is no such commit."""
    if not data:
        return {}, None
    # Time and Memory are published by separate steps. Either history can be ahead of the other.
    entries = data["entries"]
    memory_by_commit = {e["commit"]["id"]: e for e in entries.get("Memory", [])}
    for timing in reversed(entries.get("Time", [])):
        commit = timing["commit"]
        memory = memory_by_commit.get(commit["id"])
        if memory is not None:
            return {b["name"]: b["value"] for e in (timing, memory) for b in e["benches"]}, commit
    return {}, None


def noise_ranges(data, commit):
    """`{name: (min, max)}` of every metric over the last NOISE_WINDOW hkmc2 commits up to `commit`."""
    ranges = {}
    if not data or not commit or commit.get("measured"):
        return ranges
    for series in data["entries"].values():
        ids = [e["commit"]["id"] for e in series]
        if commit["id"] not in ids:
            continue
        end = ids.index(commit["id"]) + 1
        for entry in series[max(0, end - NOISE_WINDOW):end]:
            for b in entry["benches"]:
                lo, hi = ranges.get(b["name"], (b["value"], b["value"]))
                ranges[b["name"]] = (min(lo, b["value"]), max(hi, b["value"]))
    return ranges


def exceeds_threshold(change):
    # Decimal samples exactly 5% apart can round to a ratio slightly beyond the boundary.
    return abs(change) > THRESHOLD + sys.float_info.epsilon


def significant(name, value, old, noise_range):
    """Whether `value` differs from the baseline value `old` by more than THRESHOLD and lies
    outside `noise_range`, the recent range of the metric on hkmc2 (if known)."""
    if not old or informational(name):
        return False
    change = (value - old) / old
    if not exceeds_threshold(change):
        return False
    lo, hi = noise_range or (old, old)
    return value > hi if change > 0 else value < lo


def separated(entry, original_change):
    """Whether every head sample lies strictly beyond every baseline sample in the flagged direction."""
    base, head = entry["base"], entry["head"]
    return min(head) > max(base) if original_change > 0 else max(head) < min(base)


def remeasured(entry, original_change):
    """The change measured by perf/confirm.py for one metric, from the median of the alternating
    base and head samples, and whether it is confirmed: larger than THRESHOLD, and with every head
    sample on the side of every base sample indicated by the original change."""
    base, head = entry["base"], entry["head"]
    old = statistics.median(base)
    change = statistics.median(head) / old - 1 if old else 0.0
    return change, exceeds_threshold(change) and separated(entry, original_change)


def load_results(results_dir):
    """The `time.json` and `memory.json` written by bench.py, as `{"time": [...], "memory": [...]}`."""
    results = {}
    for kind in ("time", "memory"):
        with open(os.path.join(results_dir, f"{kind}.json")) as f:
            results[kind] = json.load(f)
    return results


def changes(results, base, ranges):
    """`(bench, old value or None, relative change or None, flagged)` for every bench of `results`,
    where `ranges` are the noise ranges of the baseline (see `noise_ranges`)."""
    for kind in ("time", "memory"):
        for bench in results[kind]:
            name = bench["name"]
            old = base.get(name)
            change = (bench["value"] - old) / old if old else None
            yield bench, old, change, significant(name, bench["value"], old, ranges.get(name))


def mark(change, flagged):
    if not flagged:
        return ""
    return " ⚠️" if change > 0 else " 🚀"


def geomean_changes(results, base):
    """The geometric mean of the ratios new/old of the time benches and of the memory benches
    (except the informational ones), as relative changes, or None for a kind without any bench to compare."""
    means = {}
    for kind in ("time", "memory"):
        logs = [math.log(b["value"] / base[b["name"]]) for b in results[kind]
                if base.get(b["name"]) and b["value"] > 0 and not informational(b["name"])]
        means[kind] = math.exp(sum(logs) / len(logs)) - 1 if logs else None
    return means


EXCLUSIONS = "RSS and JVM compilations 4–11"


def criterion(commit):
    """State the flagging rule for the available history."""
    text = f"by more than {THRESHOLD:.0%}"
    if not commit.get("measured"):
        text += f" and beyond its range over the last {NOISE_WINDOW} `hkmc2` commits"
    return text


def table(results, base, commit, ranges):
    """A Markdown comparison of every bench of `results` with `base`, the results of `commit`."""
    lines = []
    if commit:
        lines.append(f"Compared with [`{commit['id'][:8]}`]({commit['url']}). Lower is better. "
                     f"A metric is marked if it changed {criterion(commit)}. "
                     f"Change flags and geometric means exclude {EXCLUSIONS}.")
    else:
        lines.append("No baseline results are available for comparison.")
    lines += ["", "| Benchmark | Baseline | This run | Change |", "|---|---:|---:|---:|"]
    for bench, old, change, flagged in changes(results, base, ranges):
        name, value, unit = bench["name"], bench["value"], bench["unit"]
        if change is not None:
            lines.append(f"| {name} | {old:.1f} {unit} | {value:.1f} {unit} | {change:+.1%}{mark(change, flagged)} |")
        else:
            lines.append(f"| {name} | | {value:.1f} {unit} | |")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    data = fetch_data()
    base, commit = baseline(data)
    sys.stdout.write(table(load_results(sys.argv[1]), base, commit, noise_ranges(data, commit)))
