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
const nier = await load("Nier26");
const precedence = await load("Precedence");
const parity = await load("Parity");
const rewrite = await load("Rewrite");
const search = await load("Search");
const files = await load("FilePlan");
const invoice = await load("Invoice");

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

// Inspect the spine iteratively so the checker does not limit parser depth.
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

// A disjunction of pricing rules. Each clause has four operands, so the
// operand count stays comparable with the other parsers. Spell out the
// expected trees independently of both parsers and their precedence table.
function pricingRules(n) {
  const { Word, Id, Num, Call, Unary, Binary } = precedence;
  assert.equal(n % 4, 0);
  const tokens = [], clauses = [];
  for (let i = 0; i < n / 4; ++i) {
    if (i) tokens.push("||");
    switch (i % 4) {
      case 0:
        tokens.push("!", Word("blocked"), "&&", Word("net"), "(", Word("price"), "-", i, ")", "<=", Word("cap"));
        clauses.push(Binary(Unary("!", Id("blocked")), "&&",
          Binary(Call("net", Binary(Id("price"), "-", Num(i))), "<=", Id("cap"))));
        break;
      case 1:
        tokens.push("-", Word("rate"), "**", 2, "**", 3, "<", "-", i);
        clauses.push(Binary(Unary("-", Binary(Id("rate"), "**", Binary(Num(2), "**", Num(3)))),
          "<", Unary("-", Num(i))));
        break;
      case 2:
        tokens.push(Word("total"), "-", Word("tax"), "-", i, "!=", 0);
        clauses.push(Binary(Binary(Binary(Id("total"), "-", Id("tax")), "-", Num(i)), "!=", Num(0)));
        break;
      case 3:
        tokens.push("(", Word("units"), "+", i, ")", "*", Word("price"), ">", Word("limit"));
        clauses.push(Binary(Binary(Binary(Id("units"), "+", Num(i)), "*", Id("price")), ">", Id("limit")));
        break;
    }
  }
  const input = precedence.input(tokens);
  function check(tree) {
    // The || spine can exceed the call stack of a recursive equality check.
    for (let i = clauses.length - 1; i > 0; --i) {
      assert.ok(tree instanceof Binary.class);
      assert.equal(tree.op, "||");
      assert.deepEqual(tree.rhs, clauses[i]);
      tree = tree.lhs;
    }
    assert.deepEqual(tree, clauses[0]);
  }
  return { input, check };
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

// Balanced batches keep the call depth logarithmic in every implementation.
// The CI sizes are powers of two. Give each leaf its own payload.
function balanced(n, join, leaf, start = 0) {
  if (n === 1) return leaf(start);
  return join(balanced(n / 2, join, leaf, start), balanced(n / 2, join, leaf, start + n / 2));
}

// The backend must cover the outer filter and every nested document. Force
// the planner to inspect the last document before it can rule out an index.
function searchWorkload(n) {
  const { Both, Either, Eq, Between, Nested, Exists, Not, Regex } = search;
  const price = i => Between("price", i, i + 50);
  const available = i => i % 2 ? Eq("warehouse", i) : Not(Exists("sold"));
  const listing = i => Either(price(i), available(i));
  const offer = i => Both(price(i), available(i));
  const bitmap = balanced(n, Both, i => Nested("offers", i === n - 1
    ? Both(listing(i), listing(i + 1)) : listing(i)));
  const probes = balanced(n, Either, i => Nested("offers", i === n - 1
    ? Either(offer(i), offer(i + 1)) : offer(i)));
  const portable = balanced(n, Both, i => Nested("offers", offer(i)));
  const mixed = Both(bitmap, probes);
  const unsupported = Both(portable, Not(Regex("sku", "^used-")));
  return [bitmap, probes, portable, mixed, unsupported];
}

function fileWorkload(n) {
  const { Batch, Read, Write, Copy, Delete, Transaction, Parallel } = files;
  const path = i => `assets/${i}.css`;
  const reads = balanced(n, Batch, i => Parallel(Read(path(i))));
  const deploy = balanced(n, Batch, i => {
    const target = path(i);
    switch (i % 4) {
      case 0: return Transaction(Batch(Copy(target, target + ".old"), Delete(target)));
      case 1: return Write(target, "body {}");
      case 2: return Parallel(Read(target));
      case 3: return Transaction(Delete(target));
    }
  });
  const badCopy = Transaction(Parallel(Copy("tmp", path(n))));
  const badDelete = Delete(path(n + 1));
  // Two violations in opposite orders test both the selected path and reason.
  return [reads, deploy, Batch(deploy, Batch(badCopy, badDelete)), Batch(reads, Batch(badDelete, badCopy))];
}

function checkSchedule(n, [reads, deploy, copy, del]) {
  assert.equal(reads, "reads");
  assert.equal(deploy, "commit");
  assert.ok(copy instanceof files.Denied.class);
  assert.equal(copy.path, `assets/${n}.css`);
  assert.equal(copy.reason, "parallel");
  assert.ok(del instanceof files.Denied.class);
  assert.equal(del.path, `assets/${n + 1}.css`);
  assert.equal(del.reason, "unlocked");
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
  const queries = searchWorkload(n), plans = fileWorkload(n);
  const flat = parser.input(n, false), nested = parser.input(n, true);
  const rules = pricingRules(n);
  // Both grammars share the exact token lists, AST constructors and checks.
  const sums = (run, isNested) => measure(reps, run, t => checkParse(n, isNested, t));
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
  let cents = 0;
  const bill = balanced(n, invoice.Batch, i => {
    const units = 1 + i % 7, price = 100 + i % 31;
    cents += units * price;
    return invoice.Line(invoice.Quantity(units), invoice.Price(price));
  });
  const checkInt = v => assert.equal(v, n);
  result[size] = {
    search: measure(reps, () => queries.map(q => search.plan(q)),
      results => assert.deepEqual(results, ["bitmap", "probes", "either", "scan", "scan"])),
    files: measure(reps, () => plans.map(p => files.schedule(p)), results => checkSchedule(n, results)),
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
    flat: sums(() => parser.parse(flat), false),
    nested: sums(() => parser.parse(nested), true),
    "nier-letters-flat": sums(() => nier.letters(flat.input), false),
    "nier-letters-nested": sums(() => nier.letters(nested.input), true),
    "nier-ident-flat": sums(() => nier.parse(flat.input), false),
    "nier-ident-nested": sums(() => nier.parse(nested.input), true),
    precedence: measure(reps, () => precedence.parse(rules.input), rules.check),
    invoice: measure(reps, () => invoice.total(bill), value => assert.equal(value, cents)),
    parity: measure(reps, () => Number(parity.odd(odd)) - Number(parity.odd(even)),
      difference => assert.equal(difference, 1)),
  };
}
console.log(JSON.stringify(result));
