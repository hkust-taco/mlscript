#!/usr/bin/env python3
"""Compares benchmark results with the latest results of hkmc2 on the dashboard.

    python3 perf/compare.py <results dir>   prints a Markdown table comparing the results in
                                            <results dir> with the published hkmc2 results

The functions here are shared with perf/pr_page.py, which publishes the results of PRs.
"""

import json
import math
import os
import sys
import urllib.request

PAGES_URL = "https://hkust-taco.github.io/mlscript-perf/"
DASHBOARD_URL = PAGES_URL + "dev/bench/"
DATA_URL = DASHBOARD_URL + "data.js"
# Changes smaller than this are within the usual noise of the machine.
THRESHOLD = 0.05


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


def baseline(data):
    """Time and memory results of the latest hkmc2 commit with both publications, and that commit.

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


def load_results(results_dir):
    """The `time.json` and `memory.json` written by bench.py, as `{"time": [...], "memory": [...]}`."""
    results = {}
    for kind in ("time", "memory"):
        with open(os.path.join(results_dir, f"{kind}.json")) as f:
            results[kind] = json.load(f)
    return results


def changes(results, base):
    """`(bench, old value or None, relative change or None)` for every bench of `results`."""
    for kind in ("time", "memory"):
        for bench in results[kind]:
            old = base.get(bench["name"])
            yield bench, old, (bench["value"] - old) / old if old else None


def mark(change):
    return " ⚠️" if change > THRESHOLD else (" 🚀" if change < -THRESHOLD else "")


def geomean_changes(results, base):
    """The geometric mean of the ratios new/old of the time benches and of the memory benches,
    as relative changes, or None for a kind without any bench to compare."""
    means = {}
    for kind in ("time", "memory"):
        logs = [math.log(b["value"] / base[b["name"]]) for b in results[kind]
                if base.get(b["name"]) and b["value"] > 0]
        means[kind] = math.exp(sum(logs) / len(logs)) - 1 if logs else None
    return means


def table(results, base, commit):
    """A Markdown comparison of every bench of `results` with `base`, the results of `commit`."""
    lines = []
    if commit:
        lines.append(f"Compared with [`{commit['id'][:8]}`]({commit['url']}), the latest `hkmc2` commit "
                     f"with time and memory results. Lower is better. Changes over {THRESHOLD:.0%} are marked.")
    else:
        lines.append("No `hkmc2` results are available to compare with.")
    lines += ["", "| Benchmark | hkmc2 | This run | Change |", "|---|---:|---:|---:|"]
    for bench, old, change in changes(results, base):
        name, value, unit = bench["name"], bench["value"], bench["unit"]
        if change is not None:
            lines.append(f"| {name} | {old:.1f} {unit} | {value:.1f} {unit} | {change:+.1%}{mark(change)} |")
        else:
            lines.append(f"| {name} | | {value:.1f} {unit} | |")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    data = fetch_data()
    base, commit = baseline(data)
    sys.stdout.write(table(load_results(sys.argv[1]), base, commit))
