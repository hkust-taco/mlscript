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
KINDS = ("time", "memory", "size")
JS_SIZE = "JS output size"
# Time and memory changes must exceed the threshold relative to the baseline and also
# lie outside the range of the metric over the last NOISE_WINDOW hkmc2 commits. Some metrics
# vary much more than others between runs of the same code: the peak RSS of a Node.js process, for
# example, alternates between two levels depending on when V8 grows its heap. The range of recent
# hkmc2 results is a measure of that variation for each metric.
THRESHOLD = 0.05
SIZE_THRESHOLD = 0.10
NOISE_WINDOW = 20
# Only timing and memory flags consume recheck slots.
MAX_FLAGS = 5
# An even number of pairs balances which revision runs first.
PAIRS = 4


def js_size(name):
    return name.endswith(" / " + JS_SIZE)


def informational(name):
    """Whether a metric is shown without ever being flagged or counted in the geometric means.
    RSS depends on garbage collection. The unsuffixed JVM time and allocation series cover
    compilations 4–11, while the same processes are warming up for the 41–50 measurements."""
    return "RSS" in name or re.search(r"(?:^| / )compile / JVM (?:warm|allocated)$", name) is not None


def confirmable(name, change):
    """Only noisy metrics with a direction to reproduce need a recheck."""
    return bool(change) and not informational(name) and not js_size(name)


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
    """Pin each available series to the tested SHA. A partial publication can supply
    its published metrics without borrowing the missing series from another commit."""
    entries = {}
    for kind in KINDS:
        key = kind.title()
        series = (data or {}).get("entries", {}).get(key, [])
        for i in reversed(range(len(series))):
            if series[i]["commit"]["id"] == sha:
                entries[key] = series[:i + 1]
                break
    if not entries:
        return None
    commit = next(iter(entries.values()))[-1]["commit"]
    for key in ("Time", "Memory"):
        entries.setdefault(key, [{"commit": commit, "benches": []}])
    return {"entries": entries}


def measured_history(commit, results):
    """A single comparison point for an unpublished base measured alongside the PR.
    Unrelated hkmc2 history cannot establish a noise range for this branch."""
    return {"entries": {kind.title(): [{"commit": {**commit, "measured": True}, "benches": results[kind]}]
                        for kind in KINDS if kind in results}}


def workload(bench):
    """A stable input ID precedes any pinned baseline and human-readable description.
    Untagged historical time and memory points are comparable only to one another."""
    tag = bench.get("extra", "").partition(" ")[0]
    return tag if tag.startswith("sha256:") or js_size(bench["name"]) else ""


def compatible(old, bench):
    return old.get("unit") == bench.get("unit") and workload(old) == workload(bench)


def replacement(bench, sha):
    """Accept a fresh value only for the exact compiler revision that produced it."""
    rest = bench.get("extra", "").partition(" ")[2]
    commit, _, value = rest.partition(" ")[0].partition(":")
    if workload(bench) and commit == sha:
        if js_size(bench["name"]):
            return int(value) if re.fullmatch(r"[0-9]{1,16}", value) else None
        if re.fullmatch(r"[0-9]{1,16}(?:\.[0-9]{1,8})?", value):
            return float(value)
    return None


def matching_values(entry, current):
    """Use the published measurement on matching inputs or a pinned replacement."""
    previous = {b["name"]: b for b in entry["benches"]}
    values = {}
    for bench in current:
        name = bench["name"]
        old = previous.get(name)
        # A partial publication may finish between measurement and publication of
        # the PR. Keep the value the worker used to decide which flags to recheck.
        fresh = replacement(bench, entry["commit"]["id"])
        values[name] = old["value"] if fresh is None and old and compatible(old, bench) else fresh
    return values


def baseline(data, results):
    """Measurements of the latest commit with both time and memory results, and that commit.

    Returns `({}, None)` when there is no such commit."""
    if not data:
        return {}, None
    # Publications can finish separately. Never borrow size from a different commit.
    entries = data["entries"]
    memory_by_commit = {e["commit"]["id"]: e for e in entries.get("Memory", [])}
    size_by_commit = {e["commit"]["id"]: e for e in entries.get("Size", [])}
    for timing in reversed(entries.get("Time", [])):
        commit = timing["commit"]
        memory = memory_by_commit.get(commit["id"])
        if memory is not None:
            size = size_by_commit.get(commit["id"], {"commit": commit, "benches": []})
            values = {}
            for kind, entry in (("time", timing), ("memory", memory), ("size", size)):
                values.update(matching_values(entry, results.get(kind, [])))
            return values, commit
    return {}, None


def noise_ranges(data, commit, results):
    """Min and max on matching inputs within the last NOISE_WINDOW commits through the base.
    Fresh baseline values describe one comparison and never extend the historical range."""
    ranges = {}
    if not data or not commit or commit.get("measured"):
        return ranges
    for kind in ("time", "memory"):
        current = {b["name"]: b for b in results.get(kind, [])}
        series = data["entries"].get(kind.title(), [])
        ids = [e["commit"]["id"] for e in series]
        if commit["id"] not in ids:
            continue
        end = ids.index(commit["id"]) + 1
        for entry in series[max(0, end - NOISE_WINDOW):end]:
            for b in entry["benches"]:
                if b["name"] not in current or not compatible(b, current[b["name"]]):
                    continue
                lo, hi = ranges.get(b["name"], (b["value"], b["value"]))
                ranges[b["name"]] = (min(lo, b["value"]), max(hi, b["value"]))
    return ranges


def exceeds_threshold(change, threshold):
    # Decimal samples at the threshold can round to a ratio slightly beyond the boundary.
    return abs(change) > threshold + sys.float_info.epsilon


def significant(name, value, old, noise_range):
    """Flag changes beyond the threshold. Only time and memory also need to leave the
    recent range of the metric on hkmc2 (if known)."""
    if not old or informational(name):
        return False
    change = (value - old) / old
    if js_size(name):
        return exceeds_threshold(change, SIZE_THRESHOLD)
    if not exceeds_threshold(change, THRESHOLD):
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
    return change, exceeds_threshold(change, THRESHOLD) and separated(entry, original_change)


def load_results(results_dir):
    """Read the metric series written by bench.py, including runs that predate size tracking."""
    results = {}
    for kind in KINDS:
        path = os.path.join(results_dir, f"{kind}.json")
        if kind == "size" and not os.path.exists(path):
            continue
        with open(path) as f:
            results[kind] = json.load(f)
    return results


def changes(results, base, ranges):
    """`(bench, old value or None, relative change or None, flagged)` for every bench of `results`,
    where `ranges` are the noise ranges of the baseline (see `noise_ranges`)."""
    for kind in KINDS:
        for bench in results.get(kind, []):
            name = bench["name"]
            old = base.get(name)
            change = (bench["value"] - old) / old if old else None
            yield bench, old, change, significant(name, bench["value"], old, ranges.get(name))


def mark(change, flagged):
    if not flagged:
        return ""
    return " ⚠️" if change > 0 else " 🚀"


def geomean_changes(results, base):
    """The geometric mean of the ratios new/old for each measurement kind
    (except the informational ones), as relative changes, or None for a kind without any bench to compare."""
    means = {}
    for kind in KINDS:
        logs = [math.log(b["value"] / base[b["name"]]) for b in results.get(kind, [])
                if base.get(b["name"]) and b["value"] > 0 and not informational(b["name"])]
        means[kind] = math.exp(sum(logs) / len(logs)) - 1 if logs else None
    return means


EXCLUSIONS = "RSS and JVM compilations 4–11"


def display(value, unit, digits):
    if unit == "B":
        return f"{value:,.0f} B"
    if unit == "us" and value < 1:
        digits = max(digits, 3)
    return f"{value:.{digits}f} {unit}"


def noise_coverage(results, base, ranges):
    """`(filtered, compared)`: `compared` counts the time and memory metrics that `significant`
    can flag against `base`, and `filtered` those whose noise range holds a value besides the baseline.

    A range reduced to the baseline value rejects no change that exceeds the threshold. A metric
    has such a range when the noise window holds no other measurement on matching inputs, as
    after a change to the sources of its workload, or when `ranges` is empty for a base
    measured alongside the PR."""
    filtered = compared = 0
    for kind in ("time", "memory"):
        for bench in results.get(kind, []):
            name = bench["name"]
            old = base.get(name)
            if old and not informational(name):
                compared += 1
                lo, hi = ranges.get(name) or (old, old)
                filtered += lo != old or hi != old
    return filtered, compared


def criterion(results, base, ranges):
    """State the timing and memory rule that applied to this comparison. The clause about
    noise ranges appears only when a range filtered some metric (see `noise_coverage`)."""
    text = f"by more than {THRESHOLD:.0%}"
    if noise_coverage(results, base, ranges)[0]:
        text += f" and beyond its range on matching inputs in the last {NOISE_WINDOW} `hkmc2` commits"
    return text


def comparison_notes(results, base, commit, ranges):
    """Explain comparisons that cannot use the original historical point or its noise range."""
    sizes = results.get("size", [])
    notes = []
    metrics = results.get("time", []) + results.get("memory", [])
    if any(replacement(b, commit["id"]) is not None for b in metrics):
        notes.append("The worker measured changed or missing time and memory metrics on the base compiler "
                     "using the current inputs. Noise ranges include only matching inputs.")
    filtered, compared = noise_coverage(results, base, ranges)
    # A base measured alongside the PR has no history to consult. Its reports say so themselves.
    if filtered < compared and not commit.get("measured"):
        subject = (f"{compared - filtered} of the {compared} time and memory metrics" if filtered
                   else "every time and memory metric")
        notes.append(f"For {subject} compared, the last {NOISE_WINDOW} `hkmc2` commits hold no value on matching "
                     f"inputs besides the baseline, so the {THRESHOLD:.0%} threshold alone applies.")
    if any(base.get(b["name"]) is None for b in metrics):
        notes.append("Time and memory metrics without a matching baseline are excluded from the comparison.")
    if any(replacement(b, commit["id"]) is not None for b in sizes):
        notes.append("For changed benchmarks, the worker measured baseline sizes by compiling this run's sources once.")
    if any(b["name"] in base and base[b["name"]] is None for b in sizes):
        notes.append("Some inputs changed and have no matching baseline. Their sizes are excluded from the comparison.")
    return notes


def table(results, base, commit, ranges):
    """A Markdown comparison of every bench of `results` with `base`, the results of `commit`."""
    lines = []
    if commit:
        lines.append(f"Compared with [`{commit['id'][:8]}`]({commit['url']}). Lower is better. "
                     f"Time and memory metrics are marked if they changed {criterion(results, base, ranges)}. "
                     f"JS output sizes are marked for changes over {SIZE_THRESHOLD:.0%}. "
                     f"Change flags and geometric means exclude {EXCLUSIONS}.")
        lines.extend(comparison_notes(results, base, commit, ranges))
    else:
        lines.append("No baseline results are available for comparison.")
    lines += ["", "| Benchmark | Baseline | This run | Change |", "|---|---:|---:|---:|"]
    for bench, old, change, flagged in changes(results, base, ranges):
        name, value, unit = bench["name"], bench["value"], bench["unit"]
        current = display(value, unit, 1)
        if change is not None:
            lines.append(f"| {name} | {display(old, unit, 1)} | {current} | {change:+.1%}{mark(change, flagged)} |")
        else:
            lines.append(f"| {name} | | {current} | |")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    data = fetch_data()
    results = load_results(sys.argv[1])
    base, commit = baseline(data, results)
    sys.stdout.write(table(results, base, commit, noise_ranges(data, commit, results)))
