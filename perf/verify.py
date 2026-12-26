"""Check a complete CI artifact against its individual samples before uploading it."""

import json
import math
from pathlib import Path
from statistics import median
import sys

import bench
import compare
import patterns
import pr_page
import strings


def check_batches(step, app, names, raw, n):
    """Recompute each process score from its component cases before pooling processes."""
    if step in (bench.run_patterns, bench.run_large_patterns):
        name, = names
        sizes = patterns.SHARED if step is bench.run_patterns else patterns.LARGE
        processes = raw["pattern_runs_us"][name]
        if raw["samples"][name] != [patterns.score(p, sizes, n["pattern_run"]) for p in processes]:
            raise ValueError(f"Wrong pattern scores for {name}")
    elif step is bench.run_strings:
        groups = strings.GROUPS[app]
        scores = [strings.score(p, groups, n["pattern_run"]) for p in raw["string_runs_us"][app]]
        for group in groups:
            name = strings.run_name(app, group)
            if raw["samples"][name] != [p[group] for p in scores]:
                raise ValueError(f"Wrong string scores for {name}")


def sample_count(step, name, n):
    """Number of samples that contribute to a full CI median, including pooled processes."""
    if step is bench.jvm_warm:
        window = 1 if "RSS" in name else 8 if compare.informational(name) else 10
        return n["jvm_warm_procs"] * window
    if step is bench.js_compile:
        return n["js_procs"] * (n["js_compile"] - 1 if name.endswith("JS warm") else 1)
    if step is bench.run:
        return n["run_procs"] * (1 if "RSS" in name else n["run"])
    if step in (bench.run_patterns, bench.run_large_patterns, bench.run_strings):
        return n["pattern_procs"]
    return n[step.__name__]


def verify(results, raw):
    """Check the saved report against the full sampling plan and the current workload inputs."""
    n = bench.iterations(False)
    if raw["meta"]["iterations"] != n:
        raise ValueError("Expected the full CI sampling plan")
    samples = raw["samples"]
    metrics = {}
    for series in pr_page.validate(results).values():
        for metric in series:
            name, unit = metric["name"], metric["unit"]
            metrics[name] = metric
            values = samples[name]
            if not values or not all(math.isfinite(x) and x > 0 for x in values):
                raise ValueError(f"Invalid samples for {name}")
            digits = 3 if unit == "us" else 2
            if metric["value"] != round(median(values), digits):
                raise ValueError(f"Reported median disagrees with raw samples for {name}")
            bounds = f"{round(min(values), digits)} .. {round(max(values), digits)}" if len(values) > 1 else None
            if metric.get("range") != bounds:
                raise ValueError(f"Reported range disagrees with raw samples for {name}")

    expected = set()
    for step, app, names in bench.steps():
        tag = bench.workload_id(step, app, n)
        check_batches(step, app, names, raw, n)
        for name in names:
            expected.add(name)
            if step in (bench.run_patterns, bench.run_large_patterns, bench.run_strings):
                unit = "us"
            else:
                unit = "MB" if "RSS" in name or "heap" in name or "allocated" in name else "ms"
            if metrics[name]["unit"] != unit:
                raise ValueError(f"Wrong unit for {name}")
            if len(samples[name]) != sample_count(step, name, n) or compare.workload(metrics[name]) != tag:
                raise ValueError(f"Wrong sample count or workload for {name}")
        if step is not bench.jvm_warm:
            continue
        # Independently check the documented windows against the complete JVM curves.
        curves = raw["jvm_times_ms"][app]
        if len(curves) != n["jvm_warm_procs"] or any(len(curve) != 50 for curve in curves):
            raise ValueError(f"Incomplete JVM timing curves for {app}")
        for name in names:
            if "JVM warm" in name and "RSS" not in name:
                window = slice(3, 11) if name.endswith("JVM warm") else slice(40, 50)
                if samples[name] != [t for curve in curves for t in curve[window]]:
                    raise ValueError(f"Wrong JVM window for {name}")
        name = bench.size_name(app)
        expected.add(name)
        files = bench.step_files(bench.ROOT, step, app)
        modules = {str(Path(f).with_suffix(".mjs")) for f in files}
        sizes = raw["js_bytes"][app]
        if (modules != sizes.keys() or samples[name] != [sum(sizes.values())]
                or compare.workload(metrics[name]) != "sha256:" + bench.source_digest(bench.ROOT, files).hexdigest()):
            raise ValueError(f"Wrong modules, byte total or workload for {name}")

    if expected != metrics.keys() or expected != samples.keys():
        raise ValueError("The reported metrics do not match the CI suite")


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    verify(compare.load_results(directory), json.loads((directory / "raw.json").read_text()))
