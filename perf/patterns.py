"""Compare ordinary and compiled patterns with hand-written recursive functions."""

import math
from pathlib import Path
from statistics import geometric_mean, median
from textwrap import dedent, indent

PRELUDE = Path("hkmc2/shared/src/test/mlscript/decls/Prelude.mls")
SOURCES = Path("hkmc2/shared/src/test/mlscript-compile/patterns")
GENERATED = Path("hkmc2Perf/bench/patterns/generated")
MODES = ("recursive", "ordinary", "compiled")
# The ordinary evaluators repeatedly walk the enclosing term after each step.
LARGE_MODES = ("recursive", "compiled")
SHARED = ("4", "32", "256")
LARGE = ("8192",)
PARSERS = (
    ("flat", "nested"),
    ("nier-letters-flat", "nier-letters-nested", "nier-ident-flat", "nier-ident-nested"),
)
OTHERS = ("cbv", "cbn", "fusion", "parity", "unchanged", "sparse", "dense", "distance",
          "search", "files", "invoice", "precedence")
MODULES = {"Evaluator": 2, "Fusion": 1, "Parity": 1, "ShiftReduce": 1, "Nier26": 2, "Precedence": 1,
           "Rewrite": 2, "Search": 1, "FilePlan": 1, "Invoice": 1}
CASES = OTHERS + tuple(case for parser in PARSERS for case in parser)
RUNNER = Path(__file__).with_name("run-patterns.mjs").resolve()


def directory(mode):
    return GENERATED / mode


def prepare(root, mode):
    """Stage equivalent workloads, including on revisions before compiled unapply."""
    target = directory(mode)
    (Path(root) / target).mkdir(parents=True, exist_ok=True)
    prelude = Path(root) / PRELUDE
    # Both revisions run the PR's sources. Their compilers may predate
    # either annotation, and only the compiled variant requires refocusing.
    annotations = prelude.read_text() if prelude.exists() else ""
    files = []
    for module, matches in MODULES.items():
        name = module + ".mls"
        source = (Path(__file__).resolve().parent.parent / SOURCES / name).read_text()
        # Keep types and input builders in every run, but only charge each
        # variant for its own code. Lift Recursive's functions to the same
        # module scope as the pattern entry points.
        shared, implementations = source.split("  module Recursive {\n")
        recursive, body = implementations.split("\n  }\n", 1)
        if source.count("@compile") != matches or body.count(" is @compile ") != matches:
            raise ValueError(f"Expected {matches} annotated matches in {name}")
        if mode != "compiled" or "object refocus" not in annotations:
            body = body.replace("@annotations.refocus ", "")
        if mode == "recursive":
            body = indent(dedent(recursive), "  ") + "\n}\n"
        elif mode == "ordinary":
            body = body.replace(" is @compile ", " is ")
            if "object naiveMatching" in annotations:
                body = body.replace("  pattern ", "  @annotations.naiveMatching pattern ")
        (Path(root) / target / name).write_text(shared + body.lstrip("\n"))
        files.append(str(target / name))
    return files


def run_name(mode, sizes):
    label = sizes[0] if len(sizes) == 1 else f"{sizes[0]} to {sizes[-1]}"
    return f"{mode} / patterns / run / JS ({label})"


def score(process, sizes, batches):
    """Geometric mean in microseconds, weighting each size and each workload equally."""
    if process.keys() != set(sizes):
        raise ValueError("Unexpected pattern input sizes")
    values = []
    for size in sizes:
        cases = process[size]
        if cases.keys() != set(CASES):
            raise ValueError(f"Unexpected pattern cases at size {size}")
        for samples in cases.values():
            if len(samples) != batches or not all(math.isfinite(x) and x > 0 for x in samples):
                raise ValueError(f"Invalid pattern timings at size {size}")
        # Give each parser one vote across its input shapes and lexical variants.
        values.extend(median(cases[name]) for name in OTHERS)
        for parser in PARSERS:
            values.append(geometric_mean(median(cases[name]) for name in parser))
    return geometric_mean(values)


def measure(c, r, mode, sizes, n, node):
    name = run_name(mode, sizes)
    cmd = node + [str(RUNNER), str(directory(mode)), str(n["pattern_warmup"]), str(n["pattern_run"]), *sizes]
    processes = [c.measure(cmd)[2] for _ in range(n["pattern_procs"])]
    r.pattern_runs[name] = processes
    r.add(name, "us", [score(p, sizes, n["pattern_run"]) for p in processes],
          "geometric mean of per-workload times in microseconds")


def report(r):
    """A per-case breakdown of the dashboard aggregates for the Actions job summary."""
    lines = ["## Recursive patterns", "",
             "Recursive functions are the baseline. Parentheses show time divided by recursive time.",
             "The last column gives the speedup from compiling ordinary patterns.", ""]

    def row(times, unit):
        recursive, ordinary, compiled = times["recursive"], times.get("ordinary"), times["compiled"]

        def cell(value):
            if value is None:
                return "—"
            return f"{value:.3f}{unit} ({value / recursive:.2f}×)"
        speedup = "—" if ordinary is None else f"{ordinary / compiled:.2f}×"
        return f"{recursive:.3f}{unit} | {cell(ordinary)} | {cell(compiled)} | {speedup} |"

    columns = "Recursive | Ordinary | Compiled | Ordinary / compiled |"
    lines += ["| Metric | " + columns, "|---|---:|---:|---:|---:|"]
    aggregates = {}
    for entry in r.time:
        mode, _, metric = entry["name"].partition(" / patterns / ")
        if metric:
            unit = " µs" if entry["unit"] == "us" else " ms"
            aggregates.setdefault((metric, unit), {})[mode] = median(r.samples[entry["name"]])
    for (metric, unit), times in aggregates.items():
        lines.append(f"| {metric} | " + row(times, unit))

    lines += ["", "Times in microseconds per invocation.", "",
              "| Workload | Size | " + columns, "|---|---:|---:|---:|---:|---:|"]
    for sizes, modes in ((SHARED, MODES), (LARGE, LARGE_MODES)):
        runs = {mode: r.pattern_runs[run_name(mode, sizes)] for mode in modes}
        for size in sizes:
            for case in CASES:
                times = {mode: median(median(p[size][case]) for p in processes) for mode, processes in runs.items()}
                lines.append(f"| {case} | {size} | " + row(times, ""))
    return "\n".join(lines) + "\n"
