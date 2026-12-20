// node perf/run-patterns.mjs <module directory> <warmup batches> <measured batches> <sizes...>
// Each invocation measures one implementation in a fresh Node process.
// Check all three against the same expected values outside the timed batches.
import assert from "node:assert/strict";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

const [dir, warmup, measured, ...sizes] = process.argv.slice(2);
const load = async name => (await import(pathToFileURL(resolve(dir, name + ".mjs")))).default;
const evaluator = await load("Evaluator");
const fusion = await load("Fusion");
const parser = await load("ShiftReduce");
const parity = await load("Parity");
const rewrite = await load("Rewrite");

function checkItems(n, list) {
  for (let i = n - 1; i >= 0; --i) {
    if (i % 4 === 0) continue;
    assert.ok(list instanceof fusion.Cons.class);
    assert.ok(list.head instanceof fusion.Item.class);
    assert.equal(list.head.value, i % 4);
    list = list.tail;
  }
  assert.equal(list, fusion.Nil);
}

const identifier = i => String.fromCharCode(97 + i % 26);

// The same n operands in a+b+c and a+(b+(c)). Build tokens and inspect the
// resulting spine iteratively so the harness doesn't limit the parser's depth.
function tokens(n, nested) {
  const { End } = parser;
  let input = End;
  const push = t => { input = parser.More(t, input); };
  if (nested) for (let i = 1; i < n; ++i) push(")");
  for (let i = n - 1; i >= 0; --i) {
    push(identifier(i));
    if (i && nested) push("(");
    if (i) push("+");
  }
  return parser.State(End, input);
}

function checkParse(n, nested, tree) {
  for (let i = 1; i < n; ++i) {
    assert.ok(tree instanceof parser.Op.class);
    assert.equal(tree.op, "+");
    const leaf = nested ? tree.lhs : tree.rhs;
    assert.ok(leaf instanceof parser.Id.class);
    assert.equal(leaf.name, identifier(nested ? i - 1 : n - i));
    tree = nested ? tree.rhs : tree.lhs;
  }
  assert.ok(tree instanceof parser.Id.class);
  assert.equal(tree.name, identifier(nested ? n - 1 : 0));
}

// The two equal subtrees contribute an even number of A's in total.
// Only the root determines the expected result.
function tree(n, odd) {
  if (n === 1) return odd ? parity.A : parity.B;
  return parity.Node(tree(n / 2, !odd), odd ? parity.A : parity.B, tree(n / 2, !odd));
}

// Distribute edits from the left. Build distinct subtrees even when their
// leaves agree, and check every output without requiring allocation sharing.
function rewriteTree(n, edits) {
  if (n === 1) return rewrite.Leaf(edits ? 0 : 2);
  return rewrite.Fork(rewriteTree(n / 2, Math.min(n / 2, edits)), rewriteTree(n / 2, Math.max(0, edits - n / 2)));
}

function checkRewrite(input, output) {
  if (input instanceof rewrite.Leaf.class) {
    assert.ok(output instanceof rewrite.Leaf.class);
    assert.equal(output.value, input.value || 1);
  } else {
    assert.ok(output instanceof rewrite.Fork.class);
    checkRewrite(input.left, output.left);
    checkRewrite(input.right, output.right);
  }
}

function measure(repetitions, run, check) {
  check(run());
  const samples = [];
  for (let i = 0; i < Number(warmup) + Number(measured); ++i) {
    let result;
    const start = performance.now();
    for (let j = 0; j < repetitions; ++j) result = run();
    const elapsed = performance.now() - start;
    check(result);
    if (i >= Number(warmup)) samples.push(elapsed * 1000 / repetitions);
  }
  return samples;
}

const result = {};
for (const size of sizes) {
  const n = Number(size);
  // Amortize timer overhead on tiny inputs. Large inputs need only one invocation.
  const reps = Math.max(1, 2048 / n);
  const term = evaluator.input(n), list = fusion.input(n);
  const flat = tokens(n, false), nested = tokens(n, true);
  const odd = tree(n, true), even = tree(n, false);
  const normalize = edits => {
    const t = rewriteTree(n, edits);
    return measure(reps, () => rewrite.normalize(t), out => checkRewrite(t, out));
  };
  const pairs = Array.from({ length: n }, (_, i) => i % 2 ? [i, i + 1] : [i + 1, i]);
  // Check individual answers too. Errors can cancel out in a sum.
  for (const pair of pairs) assert.equal(rewrite.distance(pair), Math.abs(pair[0] - pair[1]));
  assert.equal(parity.odd(odd), true);
  assert.equal(parity.odd(even), false);
  const checkInt = v => assert.equal(v, n);
  result[size] = {
    unchanged: normalize(0),
    sparse: normalize(1),
    dense: normalize(n),
    distance: measure(reps, () => {
      let sum = 0;
      for (const pair of pairs) sum += rewrite.distance(pair);
      return sum;
    }, checkInt),
    cbv: measure(reps, () => evaluator.cbv(term), checkInt),
    cbn: measure(reps, () => evaluator.cbn(term), checkInt),
    fusion: measure(reps, () => fusion.run(list), xs => checkItems(n, xs)),
    flat: measure(reps, () => parser.parse(flat), t => checkParse(n, false, t)),
    nested: measure(reps, () => parser.parse(nested), t => checkParse(n, true, t)),
    parity: measure(reps, () => Number(parity.odd(odd)) - Number(parity.odd(even)),
      difference => assert.equal(difference, 1)),
  };
}
console.log(JSON.stringify(result));
