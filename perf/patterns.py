"""Build and summarize equivalent ordinary and compiled recursive pattern workloads."""

import math
from pathlib import Path
from statistics import geometric_mean, median

PRELUDE = Path("hkmc2/shared/src/test/mlscript/decls/Prelude.mls")
SOURCES = Path("hkmc2Perf/bench/patterns")
MODES = ("ordinary", "compiled")
SHARED = ("4", "32", "256")
LARGE = ("8192",)
PARSERS = ("flat", "nested")
OTHERS = ("cbv", "cbn", "fusion", "parity", "unchanged", "sparse", "dense", "distance")
CASES = OTHERS + PARSERS
RUNNER = Path(__file__).with_name("run-patterns.mjs").resolve()


def directory(mode):
    return SOURCES / "generated" / mode


def prepare(root, mode):
    """Stage equivalent workloads, including on revisions before compiled unapply."""
    target = directory(mode)
    (Path(root) / target).mkdir(parents=True, exist_ok=True)
    prelude = Path(root) / PRELUDE
    # PR comparisons run this harness against both compiler revisions. Older
    # compilers already generate ordinary unapply and lack the opt-out.
    opt_out = mode == "ordinary" and prelude.exists() and "object naiveMatching" in prelude.read_text()
    files = []
    for module, matches in (("Evaluator", 2), ("Fusion", 1), ("Parity", 1), ("ShiftReduce", 1), ("Rewrite", 2)):
        name = module + ".mls"
        source = (Path(__file__).resolve().parent.parent / SOURCES / name).read_text()
        ordinary = source.replace(" is @compile ", " is ")
        if source.count("@compile") != matches or "@compile" in ordinary:
            raise ValueError(f"Expected {matches} annotated matches in {name}")
        if opt_out:
            ordinary = ordinary.replace("  pattern ", "  @annotations.naiveMatching pattern ")
        (Path(root) / target / name).write_text(ordinary if mode == "ordinary" else source)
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
        # The two input shapes together have the weight of one parser.
        values.extend(median(cases[name]) for name in OTHERS)
        values.append(geometric_mean(median(cases[name]) for name in PARSERS))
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
    lines = ["## Recursive patterns", "", "| Metric | Median |", "|---|---:|"]
    for entry in r.time:
        if " / patterns / " in entry["name"]:
            unit = "µs" if entry["unit"] == "us" else entry["unit"]
            lines.append(f"| {entry['name']} | {entry['value']} {unit} |")

    def value(mode, sizes, size, case):
        processes = r.pattern_runs[run_name(mode, sizes)]
        return median(median(p[size][case]) for p in processes)

    lines += ["", "Times in microseconds per invocation. Speedup is ordinary time divided by compiled time.", "",
              "| Workload | Size | Ordinary | Compiled | Speedup |", "|---|---:|---:|---:|---:|"]
    for sizes in (SHARED, LARGE):
        for size in sizes:
            for case in CASES:
                compiled = value("compiled", sizes, size, case)
                row = f"| {case} | {size} |"
                if sizes == SHARED:
                    ordinary = value("ordinary", sizes, size, case)
                    lines.append(f"{row} {ordinary:.3f} | {compiled:.3f} | {ordinary / compiled:.2f}× |")
                else:
                    lines.append(f"{row} — | {compiled:.3f} | — |")
    return "\n".join(lines) + "\n"
