#!/usr/bin/env python3
"""Measures compiler and program performance and the size of the emitted JavaScript.

Run from the repository root:

    python3 perf/bench.py [--build] [--quick] [--out perf/results]

It writes, in the output directory:
  - time.json, memory.json and size.json, in the format of github-action-benchmark ("customSmallerIsBetter"),
  - raw.json, with every sample, for inspection.

See perf/README.md for what each measurement means. perf/confirm.py reuses the steps defined here
to measure some metrics again, alternately on this checkout and on another one.
"""

import argparse
import hashlib
import inspect
import json
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

import compare
import patterns
import strings

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
# Relative to the checkout being measured, which for perf/confirm.py may not be ROOT.
JS_BUNDLE = "hkmc2Perf/js/target/scala-3.8.4/hkmc2perf-opt/Perf.mjs"
# Always this checkout's harness, so that both sides of a comparison are measured the same way.
RUN_JS = os.path.join(ROOT, "perf", "run-js.mjs")

# These drivers belong to the measurement procedure, even though sbt builds them
# together with the compiler under test.
PERF_CORE = "hkmc2Perf/shared/src/main/scala/hkmc2/perf/PerfCore.scala"
PERF_JVM = "hkmc2Perf/jvm/src/main/scala/hkmc2/perf/PerfMain.scala"
PERF_JS = "hkmc2Perf/js/src/main/scala/hkmc2/perf/PerfJS.scala"

# The sample applications: a driver module whose `run()` the execution benchmark calls.
APPS = {
    "parsing": "hkmc2Perf/bench/ParsingBench.mls",
    "nofib": "hkmc2Perf/bench/NofibBench.mls",
}

# Compile these modules directly. Passing the full application closure would also
# time code generation for the standard library and dilute the resolver workload.
COMPILE_ONLY = {
    "finger-tree-stress": "hkmc2/shared/src/test/mlscript-compile/FingerTreeList_StressTest.mls",
}

# The compiler reads these two files even when no source imports them. The Prelude declares
# what one compiler revision builds in, so the workload fingerprints leave it out. The
# fingerprints include the runtime for the workloads that import or execute it.
PRELUDE = "hkmc2/shared/src/test/mlscript/decls/Prelude.mls"
RUNTIME = "hkmc2/shared/src/test/mlscript-compile/Runtime.mls"
WORKSHEET = "hkmc2Perf/bench/Worksheet.mls"

MB = 1024 * 1024

# The old series covers compilations 4-11, while the JVM is often still warming up.
# Derive it from the same processes so a change of window cannot look like a speedup.
EARLY = slice(3, 11)
LATE = slice(40, 50)
LATE_SUFFIX = f" ({LATE.start} warm-ups)"

# The Scala.js compiler recurses deeply; Node's default stack is too small for it.
# 4000 KB stays within the default 8 MB stack of the main thread on macOS and Linux.
NODE = ["node", "--stack-size=4000"]


def log(*args):
    print(*args, file=sys.stderr, flush=True)


def maxrss_bytes(ru):
    # ru_maxrss is in bytes on macOS and in kilobytes on Linux.
    return ru.ru_maxrss if sys.platform == "darwin" else ru.ru_maxrss * 1024


def iterations(quick):
    # Many PRs compare against the same hkmc2 baseline. Spend the extra JVM there
    # and use independent paired measurements to confirm flags on a PR.
    pr = os.environ.get("GITHUB_EVENT_NAME") == "pull_request"
    return dict(
        jvm_cold=1 if quick else 3,      # fresh JVM processes, each compiling the app once
        jvm_warm_procs=1 if quick or pr else 2,
        jvm_warm=2 if quick else LATE.stop - LATE.start,
        warmup=1 if quick else LATE.start,
        jvm_retain=1 if quick else 2,
        js_retain=1 if quick else 2,
        js_procs=1 if quick else 3,      # Node.js processes, each compiling the app repeatedly
        js_compile=2 if quick else 4,    # compilations in each; the first one is the cold one
        run_procs=1 if quick else 5,     # Node.js processes running the emitted code
        run_warmup=1 if quick else 3,
        run=2 if quick else 10,
        pattern_procs=1 if quick else 3,
        pattern_warmup=1 if quick else 10,
        pattern_run=2 if quick else 9,
        jvm_worksheet=1 if quick else 3,
        js_worksheet=1 if quick else 3,
    )


def java_major():
    out = subprocess.run(["java", "-version"], capture_output=True, text=True).stderr
    m = re.search(r'version "(\d+)', out)
    return int(m.group(1)) if m else 0


def build(root, *, scala_js):
    tasks = ["hkmc2PerfJVM/compile"]
    if scala_js:
        tasks.append("hkmc2PerfJS/fullLinkJS")
    log(f"Building {' and '.join(tasks)} in {root}...")
    subprocess.run(["sbt", "-batch", *tasks], cwd=root, check=True, stdout=sys.stderr)


# Terminal control sequences, such as the `ESC[0J` that some sbt launchers print on stdout to clear
# their progress display even when stdout is not a terminal.
ANSI_ESCAPE = re.compile(r"\x1b\[[0-?]*[ -/]*[@-~]")


def jvm_classpath(root=ROOT):
    out = subprocess.run(
        ["sbt", "-batch", "-error", "-Dsbt.supershell=false", "-Dsbt.color=false",
         "export hkmc2PerfJVM/Runtime/fullClasspath"],
        cwd=root, check=True, capture_output=True, text=True).stdout
    lines = [ANSI_ESCAPE.sub("", line).strip() for line in out.splitlines()]
    lines = [line for line in lines if line]
    if not lines:
        sys.exit("sbt printed no classpath for hkmc2PerfJVM")
    return lines[-1]


class Checkout:
    """A built checkout of the compiler, whose processes run from its root."""

    def __init__(self, root=ROOT):
        self.root = os.path.abspath(root)
        self._java = None

    @property
    def java(self):
        if self._java is None:
            java = ["java", "-Xss8M", "-Xmx4G"]
            if java_major() >= 24:
                java.append("--sun-misc-unsafe-memory-access=allow")
            self._java = java + ["-cp", jvm_classpath(self.root), "hkmc2.perf.PerfMain"]
        return self._java

    @property
    def js_bundle(self):
        return os.path.join(self.root, JS_BUNDLE)

    def measure(self, cmd):
        """Runs `cmd` from the root. Returns its wall time in ms, its peak RSS in bytes,
        and the JSON object on the last line of its standard output."""
        out_path = os.path.join(ROOT, "perf", ".out.txt")
        err_path = os.path.join(ROOT, "perf", ".err.txt")
        with open(out_path, "w") as out_f, open(err_path, "w") as err_f:
            start = time.perf_counter()
            proc = subprocess.Popen(cmd, cwd=self.root, stdout=out_f, stderr=err_f)
            _, status, ru = os.wait4(proc.pid, 0)
            wall = (time.perf_counter() - start) * 1000
        proc.returncode = os.waitstatus_to_exitcode(status)
        out = Path(out_path).read_text()
        err = Path(err_path).read_text()
        os.remove(out_path)
        os.remove(err_path)
        if proc.returncode != 0:
            log(out[-4000:])
            log(err[-4000:])
            raise SystemExit(f"command failed with exit code {proc.returncode}: {' '.join(cmd)}")
        last = [line for line in out.splitlines() if line.startswith("{")][-1]
        return wall, maxrss_bytes(ru), json.loads(last)


def source_files(files, root):
    """Collect the benchmark sources, resolving imports of emitted JS to their MLscript
    inputs and including hand-written JS imports as leaves for isolated compilations."""
    seen, stack = set(), list(files)
    while stack:
        f = os.path.normpath(stack.pop())
        if f in seen:
            continue
        seen.add(f)
        with open(os.path.join(root, f)) as src:
            text = src.read()
        for m in re.finditer(r'^\s*import\s+"((?:\.|std/)[^"]+\.m(?:ls|js))"', text, re.M):
            name = m.group(1)
            # A std/ import resolves from the library root even in a staged benchmark.
            base = os.path.dirname(RUNTIME if name.startswith("std/") else f)
            path = os.path.normpath(os.path.join(base, name.removeprefix("std/")))
            dep = str(Path(path).with_suffix(".mls"))
            if os.path.exists(os.path.join(root, dep)):
                stack.append(dep)
            elif path.endswith(".mjs"):
                seen.add(path)
    return sorted(seen)


def copy_inputs(source, root, files):
    """Stage `files` of the checkout at `source`, including imports, under the benchmark root `root`."""
    for path in source_files(files, source):
        dest = Path(root, path)
        if Path(path).is_absolute() or not dest.resolve().is_relative_to(Path(root).resolve()):
            raise ValueError(f"Benchmark source outside checkout: {path}")
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(Path(source, path), dest)


def stage_inputs(root, files):
    """Copy the current inputs into a baseline checkout and verify the resolved source set."""
    copy_inputs(ROOT, root, files)
    # A .mjs import can resolve to an additional .mls source in an older checkout.
    if source_digest(root, files).digest() != source_digest(ROOT, files).digest():
        sys.exit("Cannot compare revisions with different benchmark inputs")


def closure(files, root=ROOT):
    """The MLscript sources that `files` import, transitively, including themselves.
    An import of a `.mjs` file counts when the `.mls` file it is compiled from exists."""
    return [f for f in source_files(files, root) if f.endswith(".mls")]


def source_digest(root, files):
    """Fingerprint imports and generated pattern variants by relative path and contents."""
    digest = hashlib.sha256()
    for path in source_files(files, root):
        digest.update(path.encode() + b"\0")
        digest.update(hashlib.sha256(Path(root, path).read_bytes()).digest())
    return digest


class Results:
    """The metrics of a run: `add` records the samples of a metric under its name."""

    def __init__(self):
        self.time, self.memory, self.size = [], [], []
        self.samples = {}
        self.js_bytes = {}
        self.jvm_times_ms = {}
        self.pattern_runs = {}
        self.string_runs = {}

    def series(self):
        return {"time": self.time, "memory": self.memory, "size": self.size}

    def add(self, name, unit, samples, extra=""):
        value = statistics.median(samples)
        # A 0.01 µs step can exceed the entire regression threshold for
        # short matches. Preserve nanosecond precision in the published data.
        digits = 3 if unit == "us" else 2
        entry = {"name": name, "unit": unit, "value": round(value, digits)}
        if len(samples) > 1:
            entry["range"] = f"{round(min(samples), digits)} .. {round(max(samples), digits)}"
        if extra:
            entry["extra"] = extra
        series = {"ms": self.time, "us": self.time, "MB": self.memory, "B": self.size}
        series[unit].append(entry)
        self.samples[name] = samples
        log(f"  {name}: {entry['value']} {unit}")

    def ms(self, name, samples, extra=""):
        self.add(name, "ms", samples, extra)

    def mb(self, name, samples, extra=""):
        self.add(name, "MB", [s / MB for s in samples], extra)

    def js_output(self, root, app, files):
        """Count exactly the modules in this JVM compilation, outside the timed region.
        Other applications and older runs can leave unrelated modules in the same directories."""
        root = Path(root)
        modules = (Path(f).with_suffix(".mjs") for f in files)
        sizes = {str(m): (root / m).stat().st_size for m in modules}
        self.js_bytes[app] = sizes
        self.add(size_name(app), "B", [sum(sizes.values())], "sha256:" + source_digest(root, files).hexdigest())

    def size_report(self):
        """Show which modules account for each total in the measurement job summary."""
        lines = ["## JavaScript output", "", "Uncompressed bytes emitted by the JVM compiler.", "",
                 "| Workload | Modules | Bytes |", "|---|---:|---:|"]
        for app, sizes in self.js_bytes.items():
            lines.append(f"| {workload_name(app)} | {len(sizes)} | {sum(sizes.values()):,} |")
        lines += ["", "<details><summary>Modules by size within each workload</summary>", "",
                  "| Workload | Module | Bytes |", "|---|---|---:|"]
        for app, sizes in self.js_bytes.items():
            for path, size in sorted(sizes.items(), key=lambda item: -item[1]):
                lines.append(f"| {workload_name(app)} | `{Path(path).name}` | {size:,} |")
        return "\n".join(lines + ["", "</details>", ""])


def workload_name(app):
    if app in patterns.MODES:
        return f"{app} / patterns"
    if app in strings.MODULES:
        return f"{app} / strings"
    return app


def size_name(app):
    return f"{workload_name(app)} / {compare.JS_SIZE}"


# Each step measures some metrics of an application (or of the worksheet, with app None) and
# lists the names of those metrics, without the application's prefix, so that perf/confirm.py
# can run only the steps of the metrics it re-measures.

def jvm_cold(c, r, app, files, n):
    """A fresh JVM per compilation, as a user running the compiler once."""
    walls, compiles, rss = [], [], []
    for _ in range(n["jvm_cold"]):
        wall, peak, res = c.measure(c.java + ["compile", "1"] + files)
        walls.append(wall)
        compiles.append(res["times_ms"][0])
        rss.append(peak)
    r.ms(f"{app} / compile / JVM cold (process)", walls, "fresh JVM, including startup")
    r.ms(f"{app} / compile / JVM cold", compiles, "first compilation in a fresh JVM")
    r.mb(f"{app} / compile / JVM cold peak RSS", rss)


def jvm_warm(c, r, app, files, n):
    """Repeated compilations in one JVM, each in a fresh compiler context, in several JVMs."""
    times, allocated, rss = [], [], []
    count = n["warmup"] + n["jvm_warm"]
    for _ in range(n["jvm_warm_procs"]):
        _, peak, res = c.measure(c.java + ["compile", str(count)] + files)
        if len(res["times_ms"]) != count:
            raise ValueError(f"Expected {count} compilations for {app}")
        times.append(res["times_ms"])
        # Older versions of PerfMain, measured as a baseline by perf/confirm.py, do not report it.
        if "allocated_bytes" in res:
            if len(res["allocated_bytes"]) != count:
                raise ValueError(f"Expected {count} allocation samples for {app}")
            allocated.append(res["allocated_bytes"])
        rss.append(peak)
    r.jvm_times_ms[app] = times

    if app in patterns.MODES:
        suffix = LATE_SUFFIX if n["warmup"] == LATE.start else ""
        r.ms(f"{app} / patterns / compile / JVM warm{suffix}",
             [t for process in times for t in process[n["warmup"]:]], "all recursive pattern modules")
        return

    name = workload_name(app)

    def report(window, suffix):
        # Slice each JVM separately before pooling. The allocation samples correspond
        # to the same compilations as the time samples.
        r.ms(f"{name} / compile / JVM warm{suffix}", [t for process in times for t in process[window]],
             f"after {window.start} warm-up compilations")
        if len(allocated) == len(times):
            r.mb(f"{name} / compile / JVM allocated{suffix}", [b for process in allocated for b in process[window]],
                 f"bytes allocated after {window.start} warm-up compilations")

    full = n["warmup"] == LATE.start and count == LATE.stop
    if full and app in APPS:
        report(EARLY, "")
    report(slice(n["warmup"], count), LATE_SUFFIX if full else "")
    if app in APPS:
        r.mb(f"{app} / compile / JVM warm peak RSS", rss)


def jvm_retain(c, r, app, files, n):
    heap = [c.measure(c.java + ["retain"] + files)[2]["retained_heap_bytes"] for _ in range(n["jvm_retain"])]
    r.mb(f"{app} / compile / JVM retained heap", heap, "heap held by a compilation's context, after GC")


def measure_js_compiler(checkout, files, cmd, count):
    """Measure the Scala.js compiler on a private copy of the application's inputs."""
    # Both compilers write .mjs next to their inputs, including the shared runtime.
    # A JS compilation between the JVM build and a run would change which compiler's
    # output we time depending on the other steps selected for a recheck.
    with tempfile.TemporaryDirectory() as root:
        copy_inputs(checkout.root, root, [PRELUDE, RUNTIME, *files])
        isolated = Checkout(root)
        for _ in range(count):
            yield isolated.measure(cmd)


def js_compile(c, r, app, files, n):
    """The Scala.js compiler under Node.js, as used by in-browser tools."""
    cold, warm, rss = [], [], []
    cmd = NODE + [RUN_JS, "compile", c.js_bundle, str(n["js_compile"])] + files
    for _, peak, res in measure_js_compiler(c, files, cmd, n["js_procs"]):
        cold += res["times_ms"][:1]
        warm += res["times_ms"][1:]
        rss.append(peak)
    r.ms(f"{app} / compile / JS cold", cold, "first compilation after loading the compiler")
    # Cold-only confirmation exits after the first compilation. Its peak RSS
    # would cover a shorter workload than the published memory measurement.
    if warm:
        r.ms(f"{app} / compile / JS warm", warm)
        r.mb(f"{app} / compile / JS peak RSS", rss)


def js_retain(c, r, app, files, n):
    cmd = NODE + ["--expose-gc", RUN_JS, "retain", c.js_bundle] + files
    heap = [res["retained_heap_bytes"] for _, _, res in measure_js_compiler(c, files, cmd, n["js_retain"])]
    r.mb(f"{app} / compile / JS retained heap", heap, "heap held by a compilation's context, after GC")


def run(c, r, app, files, n):
    """Run the JavaScript emitted by the JVM compiler, including its compiled dependencies."""
    module = os.path.splitext(APPS[app])[0] + ".mjs"
    times, rss = [], []
    for _ in range(n["run_procs"]):
        _, peak, res = c.measure(NODE + [RUN_JS, "run", module, app, str(n["run_warmup"]), str(n["run"])])
        times += res["times_ms"]
        rss.append(peak)
    r.ms(f"{app} / run / JS", times, f"after {n['run_warmup']} warm-up runs")
    r.mb(f"{app} / run / peak RSS", rss)


def run_patterns(c, r, app, files, n):
    patterns.measure(c, r, app, patterns.SHARED, n, NODE)


def run_large_patterns(c, r, app, files, n):
    patterns.measure(c, r, app, patterns.LARGE, n, NODE)


def run_strings(c, r, app, files, n):
    strings.measure(c, r, app, n, NODE)


def jvm_worksheet(c, r, app, files, n):
    """Measure JVM session load time and memory after loading the Prelude, Predef and a few modules."""
    jvm_time, jvm_heap, jvm_rss = [], [], []
    for _ in range(n["jvm_worksheet"]):
        _, peak, res = c.measure(c.java + ["worksheet"])
        jvm_time.append(res["time_ms"])
        jvm_heap.append(res["session_heap_bytes"])
        jvm_rss.append(peak)
    r.ms("worksheet / load / JVM", jvm_time)
    r.mb("worksheet / JVM retained heap", jvm_heap, "heap after GC, minus the heap before loading")
    r.mb("worksheet / JVM peak RSS", jvm_rss)


def js_worksheet(c, r, app, files, n):
    """Measure Scala.js session load time and memory, including the compiler in Node.js."""
    js_time, js_heap, js_session_heap, js_rss, js_peak = [], [], [], [], []
    for _ in range(n["js_worksheet"]):
        _, peak, res = c.measure(NODE + ["--expose-gc", RUN_JS, "worksheet", c.js_bundle])
        js_time.append(res["load_ms"] + res["session_ms"])
        js_heap.append(res["worksheet_heap_bytes"])
        js_session_heap.append(res["session_heap_bytes"])
        js_rss.append(res["worksheet_rss_bytes"])
        js_peak.append(peak)
    r.ms("worksheet / load / JS", js_time, "loading the compiler and the session")
    r.mb("worksheet / JS retained heap", js_heap, "compiler code and session, heap after GC")
    r.mb("worksheet / JS session heap", js_session_heap, "session only, excluding the compiler's code")
    r.mb("worksheet / JS retained RSS", js_rss, "RSS increase over an empty Node.js process")
    r.mb("worksheet / JS peak RSS", js_peak)


WARM_METRICS = [f"compile / JVM warm{LATE_SUFFIX}", f"compile / JVM allocated{LATE_SUFFIX}"]

# In the order of a full run: `run` executes the modules written by the compilations before it.
APP_STEPS = [
    (jvm_cold, ["compile / JVM cold (process)", "compile / JVM cold", "compile / JVM cold peak RSS"]),
    (jvm_warm, ["compile / JVM warm", "compile / JVM allocated", "compile / JVM warm peak RSS", *WARM_METRICS]),
    (jvm_retain, ["compile / JVM retained heap"]),
    (js_compile, ["compile / JS cold", "compile / JS warm", "compile / JS peak RSS"]),
    (js_retain, ["compile / JS retained heap"]),
    (run, ["run / JS", "run / peak RSS"]),
]
WORKSHEET_STEPS = [
    (jvm_worksheet, ["worksheet / load / JVM", "worksheet / JVM retained heap", "worksheet / JVM peak RSS"]),
    (js_worksheet, ["worksheet / load / JS", "worksheet / JS retained heap", "worksheet / JS session heap",
                    "worksheet / JS retained RSS", "worksheet / JS peak RSS"]),
]


def steps():
    """Every step of a full run and the time and memory metrics it can recheck."""
    for app in APPS:
        for step, metrics in APP_STEPS:
            yield step, app, [f"{app} / {m}" for m in metrics]
    for step, metrics in WORKSHEET_STEPS:
        yield step, None, metrics
    for app in COMPILE_ONLY:
        yield jvm_warm, app, [f"{app} / {m}" for m in WARM_METRICS]
    for mode in patterns.MODES:
        yield jvm_warm, mode, [f"{mode} / patterns / compile / JVM warm{LATE_SUFFIX}"]
        yield run_patterns, mode, [patterns.run_name(mode, patterns.SHARED)]
        if mode in patterns.LARGE_MODES:
            yield run_large_patterns, mode, [patterns.run_name(mode, patterns.LARGE)]
    for suite, groups in strings.GROUPS.items():
        yield jvm_warm, suite, [f"{workload_name(suite)} / {m}" for m in WARM_METRICS]
        yield run_strings, suite, [strings.run_name(suite, group) for group in groups]


def step_files(root, step, app):
    """Return the relative input paths for one benchmark, staging generated sources as needed."""
    if app in COMPILE_ONLY:
        return [COMPILE_ONLY[app]]
    if app in strings.MODULES:
        return strings.files(app) if step is jvm_warm else []
    if app in patterns.MODES:
        # Generate the same annotations for both compilers. A baseline that rejects the
        # current syntax cannot supply a comparable measurement of this variant.
        return patterns.prepare(root, app, Path(ROOT, PRELUDE)) if step is jvm_warm else []
    return closure([APPS[app]], root) if app else []


def run_step(checkout, results, step, app, n):
    files = step_files(checkout.root, step, app)
    step(checkout, results, app, files, n)
    return files


def workload_files(step, app):
    """List the current workload's inputs even when the step only executes emitted JS."""
    if app is None:
        return [WORKSHEET]
    if step in (run_patterns, run_large_patterns, run_strings):
        return step_files(ROOT, jvm_warm, app) + [RUNTIME]
    return step_files(ROOT, step, app)


def workload_id(step, app, n):
    """Track sources, drivers and aggregation rules separately for each measurement step.
    Compiler revisions and the number of independent samples do not identify the workload."""
    digest = source_digest(ROOT, workload_files(step, app))
    # Keep the warm-up and measured window in the identity. PR and push runs
    # deliberately pool different numbers of independent processes.
    if step in (run_patterns, run_large_patterns, run_strings):
        keys = ("pattern_warmup", "pattern_run")
    else:
        keys = {jvm_warm: ("warmup", "jvm_warm"), js_compile: ("js_compile",),
                run: ("run_warmup", "run")}.get(step, ())
    digest.update(json.dumps([n[k] for k in keys]).encode())
    digest.update(inspect.getsource(step).encode())
    if step in (run, run_patterns, run_large_patterns, run_strings):
        # Older samples can include modules last emitted by the Scala.js compiler.
        digest.update(b"JVM-emitted JS")
    else:
        driver = PERF_JS if step in (js_compile, js_retain, js_worksheet) else PERF_JVM
        harness = Path(__file__).resolve().parent.parent
        for path in (PERF_CORE, driver):
            digest.update((harness / path).read_bytes())
    if step in (run_patterns, run_large_patterns):
        sizes = patterns.SHARED if step is run_patterns else patterns.LARGE
        digest.update(patterns.RUNNER.read_bytes())
        digest.update(json.dumps([sizes, patterns.OTHERS, patterns.PARSERS]).encode())
        digest.update(inspect.getsource(patterns.score).encode())
    elif step is run_strings:
        digest.update(strings.RUNNER.read_bytes())
        digest.update(json.dumps(strings.GROUPS[app]).encode())
        digest.update(inspect.getsource(strings.score).encode())
    elif step in (run, js_compile, js_retain, js_worksheet):
        digest.update(Path(RUN_JS).read_bytes())
    return "sha256:" + digest.hexdigest()


def measure(checkout, n):
    """Run the entire suite on a built checkout using this harness and sampling plan."""
    results = Results()
    current = object()
    for step, app, _ in steps():
        if app != current:
            current = app
            log(app or "worksheet")
        before = len(results.time), len(results.memory)
        files = run_step(checkout, results, step, app, n)
        # The dashboard preserves the custom benchmark's extra string, including the
        # sample description that follows the workload ID.
        tag = workload_id(step, app, n)
        for entry in results.time[before[0]:] + results.memory[before[1]:]:
            entry["extra"] = (tag + " " + entry.get("extra", "")).rstrip()
        if step is jvm_warm:
            results.js_output(checkout.root, app, files)
    return results


def write(results, out, n):
    os.makedirs(out, exist_ok=True)
    meta = {
        "java": subprocess.run(["java", "-version"], capture_output=True, text=True).stderr.splitlines()[0],
        "node": subprocess.run(["node", "--version"], capture_output=True, text=True).stdout.strip(),
        "platform": sys.platform,
        "iterations": n,
    }
    # The runner reuses this directory. Never publish an earlier comparison if the
    # baseline build or the recheck fails during this run.
    Path(out, "confirm.json").unlink(missing_ok=True)
    Path(out, "pr-base.json").unlink(missing_ok=True)
    Path(out, "checkout.sha").unlink(missing_ok=True)
    for kind, entries in results.series().items():
        Path(out, f"{kind}.json").write_text(json.dumps(entries, indent=2))
    Path(out, "size.md").write_text(results.size_report())
    with open(os.path.join(out, "raw.json"), "w") as f:
        json.dump({"meta": meta, "samples": results.samples, "jvm_times_ms": results.jvm_times_ms,
                   "pattern_runs_us": results.pattern_runs, "string_runs_us": results.string_runs,
                   "js_bytes": results.js_bytes}, f, indent=2)
    if results.pattern_runs:
        Path(out, "patterns.md").write_text(patterns.report(results))
    if results.string_runs:
        Path(out, "strings.md").write_text(strings.report(results))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--build", action="store_true", help="build the compilers with sbt first")
    ap.add_argument("--quick", action="store_true", help="few iterations, to check that everything runs")
    ap.add_argument("--out", default="perf/results")
    args = ap.parse_args()

    if args.build:
        build(ROOT, scala_js=True)

    n = iterations(args.quick)
    results = measure(Checkout(), n)

    write(results, os.path.join(ROOT, args.out), n)
    log(f"Results written to {args.out}")


if __name__ == "__main__":
    main()
