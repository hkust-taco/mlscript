// node perf/run-strings.mjs <typical|stress> <warmup batches> <measured batches>
// Run in the checkout whose compiler emitted the modules.
import assert from "node:assert/strict";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

const [suite, warmup, measured] = process.argv.slice(2);
const load = async name =>
  (await import(pathToFileURL(resolve("hkmc2Perf/bench/strings", name + ".mjs")))).default;

// Each row supplies one input and its expected result. Keep all results
// observable, including failed matches, without timing the assertions.
function measure(run, rows) {
  const inputs = rows.map(([input]) => input);
  const expected = rows.map(([, output]) => output);
  const outputs = new Array(inputs.length);
  function batch(reps) {
    const start = performance.now();
    for (let i = 0; i < reps; ++i) {
      for (let j = 0; j < inputs.length; ++j) outputs[j] = run(inputs[j]);
    }
    const elapsed = performance.now() - start;
    assert.deepEqual(outputs, expected);
    return elapsed;
  }

  // Backtracking and deterministic scanners can differ by orders of magnitude
  // on the same rejection. Calibrate during warm-up, then freeze the batch size.
  batch(1);
  let reps = 1;
  for (let i = 0; i < Number(warmup); ++i) {
    const elapsed = batch(reps);
    if (elapsed < 1) reps = Math.min(65536, reps * 4);
  }
  return Array.from({length: Number(measured)}, () => batch(reps) * 1000 / (reps * inputs.length));
}

const times = {};
if (suite === "typical") {
  const tokens = await load("Tokens");
  const fields = await load("Fields");
  const long = "item_123".repeat(16);
  times.identifier = measure(s => tokens.identifier(s), [
    ["x", true], ["_index2", true], ["9bad", false], [long, true], [long + "-", false],
  ]);
  times.decimal = measure(s => tokens.decimal(s), [
    ["42", true], ["-12.375e+6", true], ["+0.5E-12", true], ["12.", false], ["3.14e+", false],
  ]);
  times.route = measure(s => fields.Route.unapply(s).output, [
    ["/api/items/42", ["items", "42"]], ["/api/comments/00123", ["comments", "00123"]],
  ]);
  times.version = measure(s => fields.Version.unapply(s).output, [
    ["v1.23.4", ["1", "23", "4"]], ["v12.0.456", ["12", "0", "456"]],
  ]);
  times.token = measure(s => tokens.Identifier.unapplyStringPrefix(s).output, [
    ["a + b", ["a", " + b"]], [long + "(x)", [long, "(x)"]],
  ]);
  assert.equal(tokens.Operator.unapply("===").output, "===");
  times.operator = measure(s => tokens.Operator.unapplyStringPrefix(s).output, [
    ["===x", ["==", "=x"]], ["=y", ["=", "y"]],
  ]);
  times.release = measure(s => fields.Version.unapplyStringPrefix(s).output, [
    ["v1.23.4-rc1", [["1", "23", "4"], "-rc1"]], ["v2.0.0", [["2", "0", "0"], ""]],
  ]);
} else if (suite === "stress") {
  const overlap = await load("Overlap");
  const lookahead = await load("Lookahead");
  // Keep rejection bounded. Increasing the run by one letter can add a
  // Fibonacci number of failed parses on a backtracking implementation.
  for (const n of [8, 18]) {
    const input = "a".repeat(n);
    assert.equal(overlap.terminated(input + "!"), true);
    times["reject" + n] = measure(s => overlap.terminated(s), [[input + "?", false]]);
  }
  for (const n of [64, 8192]) {
    const suffix = "z".repeat(n);
    times["suffix" + n] = measure(s => overlap.Header.unapplyStringPrefix(s).output, [
      ["HTTP/1.1 " + suffix, ["1.1", suffix]], ["HTTP/2.0 " + suffix, ["2.0", suffix]],
    ]);
  }
  for (const n of [32, 512]) {
    times["depth" + n] = measure(s => overlap.Count.unapply(s).output, [["x".repeat(n) + "!", n]]);
    const tail = "01".repeat(n / 2);
    times["bits" + n] = measure(s => lookahead.selected(s), [
      ["000000001" + tail, true], ["111111110" + tail, false], ["000000001" + tail + "2", false],
    ]);
  }
} else {
  throw new Error("Unknown string benchmark suite " + suite);
}
console.log(JSON.stringify(times));
