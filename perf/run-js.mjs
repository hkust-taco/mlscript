// Measurements under Node.js, called by `perf/bench.py`.
// Prints one JSON object on the last line of its output.
//
//   node perf/run-js.mjs compile <bundle> <iterations> <file>...
//     Compiles the files `iterations` times with the Scala.js compiler, each time in a fresh context.
//   node --expose-gc perf/run-js.mjs retain <bundle> <file>...
//     The heap retained by the compiler context of a compilation of the files.
//   node --expose-gc perf/run-js.mjs worksheet <bundle>
//     The memory retained by a worksheet session of the Scala.js compiler,
//     including the memory taken by loading the compiler itself.
//   node perf/run-js.mjs run <module.mjs> <warmup> <iterations>
//     Times the `run()` function of a compiled MLscript module.

import { pathToFileURL } from "node:url";
import { resolve } from "node:path";
import { setImmediate } from "node:timers/promises";

function settle() {
  if (typeof globalThis.gc !== "function") throw new Error("run with node --expose-gc");
  for (let i = 0; i < 3; i++) globalThis.gc();
  const { rss, heapUsed, external, arrayBuffers } = process.memoryUsage();
  return { rss, heapUsed, external, arrayBuffers };
}

async function settledHeap() {
  // A GC can leave the warm-up context reachable until the end of the current
  // turn. Collect again on the next turn so the baseline excludes that context.
  settle();
  await setImmediate();
  return settle().heapUsed;
}

const importFile = (file) => import(pathToFileURL(resolve(file)).href);
const now = () => performance.now();

const [mode, target, ...rest] = process.argv.slice(2);
let result;

switch (mode) {
  case "compile": {
    const [iterations, ...files] = rest;
    const perf = await importFile(target);
    const times = Array.from(perf.timeCompile(files, Number(iterations)));
    result = { times_ms: times };
    break;
  }
  case "retain": {
    const perf = await importFile(target);
    // Warm up shared compiler state. Only the second context must survive sampling.
    perf.compileFiles(rest);
    const before = await settledHeap();
    const kept = perf.compileFiles(rest);
    const after = await settledHeap();
    result = { retained_heap_bytes: after - before, kept: kept === undefined ? 0 : 1 };
    break;
  }
  case "worksheet": {
    const baseline = settle();
    let start = now();
    const perf = await importFile(target);
    const loadTime = now() - start;
    const loaded = settle();
    start = now();
    const session = perf.loadWorksheet();
    const sessionTime = now() - start;
    const retained = settle();
    result = {
      load_ms: loadTime,
      session_ms: sessionTime,
      baseline,
      loaded,
      retained,
      // What a worksheet costs on top of an empty Node.js process: the compiler's code and its session.
      worksheet_heap_bytes: retained.heapUsed - baseline.heapUsed,
      worksheet_rss_bytes: retained.rss - baseline.rss,
      session_heap_bytes: retained.heapUsed - loaded.heapUsed,
      session: session === undefined ? 0 : 1,
    };
    break;
  }
  case "run": {
    const [warmup, iterations] = rest.map(Number);
    const mod = (await importFile(target)).default;
    for (let i = 0; i < warmup; i++) mod.run();
    const times = [];
    let keep;
    for (let i = 0; i < iterations; i++) {
      const start = now();
      keep = mod.run();
      times.push(now() - start);
    }
    result = { times_ms: times, keep: keep === undefined ? 0 : 1 };
    break;
  }
  default:
    console.error("usage: run-js.mjs compile|retain|worksheet|run ...");
    process.exit(2);
}

console.log(JSON.stringify(result));
