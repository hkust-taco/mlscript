#!/usr/bin/env python3
"""Measures the time and memory of the MLscript compiler and of the code it emits.

Run from the repository root:

    python3 perf/bench.py [--build] [--quick] [--out perf/results]

It writes, in the output directory:
  - time.json and memory.json, in the format of github-action-benchmark ("customSmallerIsBetter"),
  - raw.json, with every sample, for inspection.

See perf/README.md for what each measurement means.
"""

import argparse
import json
import os
import re
import statistics
import subprocess
import sys
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
JS_BUNDLE = "hkmc2Perf/js/target/scala-3.8.4/hkmc2perf-opt/Perf.mjs"
RUN_JS = "perf/run-js.mjs"

# The sample applications: a driver module whose `run()` the execution benchmark calls.
APPS = {
    "parsing": "hkmc2Perf/bench/ParsingBench.mls",
    "nofib": "hkmc2Perf/bench/NofibBench.mls",
}

MB = 1024 * 1024

# The Scala.js compiler recurses deeply; Node's default stack is too small for it.
# 4000 KB stays within the default 8 MB stack of the main thread on macOS and Linux.
NODE = ["node", "--stack-size=4000"]


def log(*args):
    print(*args, file=sys.stderr, flush=True)


def maxrss_bytes(ru):
    # ru_maxrss is in bytes on macOS and in kilobytes on Linux.
    return ru.ru_maxrss if sys.platform == "darwin" else ru.ru_maxrss * 1024


def measure(cmd):
    """Runs `cmd` from the repository root. Returns its wall time in ms, its peak RSS in bytes,
    and the JSON object on the last line of its standard output."""
    out_path = os.path.join(ROOT, "perf", ".out.txt")
    err_path = os.path.join(ROOT, "perf", ".err.txt")
    with open(out_path, "w") as out_f, open(err_path, "w") as err_f:
        start = time.perf_counter()
        proc = subprocess.Popen(cmd, cwd=ROOT, stdout=out_f, stderr=err_f)
        _, status, ru = os.wait4(proc.pid, 0)
        wall = (time.perf_counter() - start) * 1000
    proc.returncode = os.waitstatus_to_exitcode(status)
    out = open(out_path).read()
    err = open(err_path).read()
    os.remove(out_path)
    os.remove(err_path)
    if proc.returncode != 0:
        log(out[-4000:])
        log(err[-4000:])
        raise SystemExit(f"command failed with exit code {proc.returncode}: {' '.join(cmd)}")
    last = [line for line in out.splitlines() if line.startswith("{")][-1]
    return wall, maxrss_bytes(ru), json.loads(last)


def closure(files):
    """The MLscript sources that `files` import, transitively, including themselves.
    An import of a `.mjs` file counts when the `.mls` file it is compiled from exists."""
    seen, stack = [], list(files)
    while stack:
        f = os.path.normpath(stack.pop())
        if f in seen:
            continue
        seen.append(f)
        with open(os.path.join(ROOT, f)) as src:
            text = src.read()
        for m in re.finditer(r'^\s*import\s+"(\.[^"]+)\.m(?:ls|js)"', text, re.M):
            dep = os.path.normpath(os.path.join(os.path.dirname(f), m.group(1) + ".mls"))
            if os.path.exists(os.path.join(ROOT, dep)):
                stack.append(dep)
    return sorted(seen)


def java_major():
    out = subprocess.run(["java", "-version"], capture_output=True, text=True).stderr
    m = re.search(r'version "(\d+)', out)
    return int(m.group(1)) if m else 0


def build():
    log("Building the JVM and Scala.js compilers...")
    subprocess.run(
        ["sbt", "-batch", "hkmc2PerfJVM/compile", "hkmc2PerfJS/fullLinkJS"],
        cwd=ROOT, check=True, stdout=sys.stderr)


# Terminal control sequences, such as the `ESC[0J` that some sbt launchers print on stdout to clear
# their progress display even when stdout is not a terminal.
ANSI_ESCAPE = re.compile(r"\x1b\[[0-?]*[ -/]*[@-~]")


def jvm_classpath():
    out = subprocess.run(
        ["sbt", "-batch", "-error", "-Dsbt.supershell=false", "-Dsbt.color=false",
         "export hkmc2PerfJVM/Runtime/fullClasspath"],
        cwd=ROOT, check=True, capture_output=True, text=True).stdout
    lines = [ANSI_ESCAPE.sub("", line).strip() for line in out.splitlines()]
    lines = [line for line in lines if line]
    if not lines:
        sys.exit("sbt printed no classpath for hkmc2PerfJVM")
    return lines[-1]


def median(xs):
    return statistics.median(xs)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--build", action="store_true", help="build the compilers with sbt first")
    ap.add_argument("--quick", action="store_true", help="few iterations, to check that everything runs")
    ap.add_argument("--out", default="perf/results")
    args = ap.parse_args()

    if args.build:
        build()

    q = args.quick
    n = dict(
        jvm_cold=1 if q else 3,      # fresh JVM processes, each compiling the app once
        jvm_warm=2 if q else 8,      # compilations in one JVM; the first `warmup` ones are dropped
        js_compile=2 if q else 4,    # compilations in one Node.js process; the first one is the cold one
        warmup=1 if q else 3,
        run_warmup=1 if q else 3,
        run=2 if q else 10,
        worksheet=1 if q else 3,
    )

    cp = jvm_classpath()
    java = ["java", "-Xss8M", "-Xmx4G"]
    if java_major() >= 24:
        java.append("--sun-misc-unsafe-memory-access=allow")
    java += ["-cp", cp, "hkmc2.perf.PerfMain"]

    time_results, mem_results, raw = [], [], {}

    def add(results, name, unit, samples, extra=""):
        value = median(samples)
        entry = {"name": name, "unit": unit, "value": round(value, 2)}
        if len(samples) > 1:
            entry["range"] = f"{round(min(samples), 2)} .. {round(max(samples), 2)}"
        if extra:
            entry["extra"] = extra
        results.append(entry)
        raw[name] = samples
        log(f"  {name}: {entry['value']} {unit}")

    def ms(name, samples, extra=""):
        add(time_results, name, "ms", samples, extra)

    def mb(name, samples, extra=""):
        add(mem_results, name, "MB", [s / MB for s in samples], extra)

    for app, driver in APPS.items():
        files = closure([driver])
        log(f"{app}: {len(files)} modules")

        # JVM, cold: a fresh JVM per compilation, as a user running the compiler once.
        walls, compiles, rss = [], [], []
        for _ in range(n["jvm_cold"]):
            wall, peak, res = measure(java + ["compile", "1"] + files)
            walls.append(wall)
            compiles.append(res["times_ms"][0])
            rss.append(peak)
        ms(f"{app} / compile / JVM cold (process)", walls, "fresh JVM, including startup")
        ms(f"{app} / compile / JVM cold", compiles, "first compilation in a fresh JVM")
        mb(f"{app} / compile / JVM cold peak RSS", rss)

        # JVM, warm: repeated compilations in one JVM, each in a fresh compiler context.
        _, peak, res = measure(java + ["compile", str(n["warmup"] + n["jvm_warm"])] + files)
        ms(f"{app} / compile / JVM warm", res["times_ms"][n["warmup"]:], f"after {n['warmup']} warm-up compilations")
        mb(f"{app} / compile / JVM warm peak RSS", [peak])

        # Scala.js compiler under Node.js, as used by in-browser tools.
        _, peak, res = measure(NODE + [RUN_JS, "compile", JS_BUNDLE, str(n["js_compile"])] + files)
        ms(f"{app} / compile / JS cold", res["times_ms"][:1], "first compilation after loading the compiler")
        ms(f"{app} / compile / JS warm", res["times_ms"][1:])
        mb(f"{app} / compile / JS peak RSS", [peak])

        # The emitted JavaScript. The modules were written by the compilations above.
        module = os.path.splitext(driver)[0] + ".mjs"
        _, peak, res = measure(NODE + [RUN_JS, "run", module, str(n["run_warmup"]), str(n["run"])])
        ms(f"{app} / run / JS", res["times_ms"], f"after {n['run_warmup']} warm-up runs")
        mb(f"{app} / run / peak RSS", [peak])

    # Worksheet sessions: the memory retained once the Prelude, Predef and a few modules are loaded.
    log("worksheet")
    jvm_time, jvm_heap, jvm_rss = [], [], []
    js_time, js_heap, js_session_heap, js_rss, js_peak = [], [], [], [], []
    for _ in range(n["worksheet"]):
        _, peak, res = measure(java + ["worksheet"])
        jvm_time.append(res["time_ms"])
        jvm_heap.append(res["session_heap_bytes"])
        jvm_rss.append(peak)
        _, peak, res = measure(NODE + ["--expose-gc", RUN_JS, "worksheet", JS_BUNDLE])
        js_time.append(res["load_ms"] + res["session_ms"])
        js_heap.append(res["worksheet_heap_bytes"])
        js_session_heap.append(res["session_heap_bytes"])
        js_rss.append(res["worksheet_rss_bytes"])
        js_peak.append(peak)
    ms("worksheet / load / JVM", jvm_time)
    ms("worksheet / load / JS", js_time, "loading the compiler and the session")
    mb("worksheet / JVM retained heap", jvm_heap, "heap after GC, minus the heap before loading")
    mb("worksheet / JVM peak RSS", jvm_rss)
    mb("worksheet / JS retained heap", js_heap, "compiler code and session, heap after GC")
    mb("worksheet / JS session heap", js_session_heap, "session only, excluding the compiler's code")
    mb("worksheet / JS retained RSS", js_rss, "RSS increase over an empty Node.js process")
    mb("worksheet / JS peak RSS", js_peak)

    out = os.path.join(ROOT, args.out)
    os.makedirs(out, exist_ok=True)
    meta = {
        "java": subprocess.run(["java", "-version"], capture_output=True, text=True).stderr.splitlines()[0],
        "node": subprocess.run(["node", "--version"], capture_output=True, text=True).stdout.strip(),
        "platform": sys.platform,
        "iterations": n,
    }
    with open(os.path.join(out, "time.json"), "w") as f:
        json.dump(time_results, f, indent=2)
    with open(os.path.join(out, "memory.json"), "w") as f:
        json.dump(mem_results, f, indent=2)
    with open(os.path.join(out, "raw.json"), "w") as f:
        json.dump({"meta": meta, "samples": raw}, f, indent=2)
    log(f"Results written to {args.out}")


if __name__ == "__main__":
    main()
