// Run `sbt ctest` first. Both parsers consume the very same immutable tokens.
// Keep this comparison separate from the CI series until both revisions can
// compile the bounded search. Times are microseconds per complete parse.
import assert from "node:assert/strict";
import parser from "../hkmc2/shared/src/test/mlscript-compile/patterns/Nier26.mjs";
import shift from "../hkmc2/shared/src/test/mlscript-compile/patterns/ShiftReduce.mjs";

// The tree can exceed the call stack of a recursive equality check.
function check(tree, expected) {
  const pending = [[tree, expected]];
  while (pending.length) {
    const [a, b] = pending.pop();
    if (b instanceof shift.Op.class) {
      assert.ok(a instanceof shift.Op.class);
      assert.equal(a.op, b.op);
      pending.push([a.lhs, b.lhs], [a.rhs, b.rhs]);
    } else {
      assert.ok(a instanceof shift.Id.class && b instanceof shift.Id.class);
      assert.equal(a.name, b.name);
    }
  }
}

function compare(n, nested) {
  const state = shift.input(n, nested);
  const expected = shift.parse(state);
  const cases = [
    ["ShiftReduce", () => shift.parse(state)],
    ["NIER letters", () => parser.letters(state.input)],
    ["NIER Ident", () => parser.parse(state.input)],
  ];
  const samples = Object.fromEntries(cases.map(([name]) => [name, []]));
  const repetitions = Math.max(1, Math.ceil(4096 / n));
  for (let batch = 0; batch < 24; ++batch) {
    for (const [name, run] of cases) {
      let result;
      const start = performance.now();
      for (let j = 0; j < repetitions; ++j) result = run();
      const elapsed = performance.now() - start;
      check(result, expected);
      if (batch >= 9) samples[name].push(elapsed * 1000 / repetitions);
    }
    cases.push(cases.shift());
  }
  return Object.fromEntries(Object.entries(samples).map(([name, times]) =>
    [name, times.sort((a, b) => a - b)[7]]));
}

const results = {};
for (const size of [256, 2048, 8192]) {
  results[`flat ${size}`] = compare(size, false);
  results[`nested ${size}`] = compare(size, true);
}
console.log(JSON.stringify(results));
