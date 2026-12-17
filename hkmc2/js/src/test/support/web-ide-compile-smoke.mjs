// Exercise the compiled worker and the same Scala.js bundle the browser loads.
// Both deployment workflows run this after copying the optimized compiler.
import assert from "node:assert/strict";
import { std } from "../../../../shared/src/test/mlscript-packages/web-ide/build/MLscript.mjs";

globalThis.self = new EventTarget();
await import("../../../../shared/src/test/mlscript-packages/web-ide/compiler/worker.mjs");

// Deleted MLscript sources can leave ignored outputs behind in a developer checkout.
// RuntimeJS is the only handwritten JavaScript file in the bundled library.
const library = Object.fromEntries(std.files);
assert.ok(Object.hasOwn(library, "/std/RuntimeJS.mjs"));
for (const path of Object.keys(library)) {
  if (path.endsWith(".mjs") && path !== "/std/RuntimeJS.mjs") {
    assert.ok(Object.hasOwn(library, path.replace(/\.mjs$/, ".mls")), `Orphaned output: ${path}`);
  }
}

function compile(id, files) {
  const allFiles = { ...library, "/std/Prelude.mls": std.prelude, ...files };
  const payload = { id, allFiles, filePaths: ["/app/Root.mls"] };
  return new Promise(resolve => {
    self.postMessage = resolve;
    self.dispatchEvent(new MessageEvent("message", { data: { type: "compile", payload } }));
  });
}

const files = {
  "/app/Root.mls": `#lang(0.3.x)
/*
import "./Unrelated.mls"
*/
val sample = """
import "./Unrelated.mls"
"""
import /* actual */ "./Helper.mls" as H
import "./Helper.mls/*" as Helpers
import "./Data.js".{ abc }
fun Root() = H() + Helpers.'default() + abc
`,
  "/app/Helper.mls": '#lang(0.3.x)\nimport /* transitive */ "../lib/Leaf.mls"\nfun Helper() = Leaf()',
  "/lib/Leaf.mls": "#lang(0.3.x)\nfun Leaf() = 20",
  "/app/Data.js": "export const abc = 2;",
  "/app/Unrelated.mls": "#lang(0.3.x)\nval Unrelated = noSuchVariable",
};
const ok = await compile(1, files);
assert.equal(ok.type, "compile-success", ok.message);
assert.deepEqual(ok.result.diagnostics, []);
assert.deepEqual(ok.result.targetPaths, ["/app/Root.mls", "/app/Helper.mls", "/lib/Leaf.mls"]);
assert.deepEqual(ok.result.compiledFiles, ok.result.targetPaths);
assert.deepEqual(Object.keys(ok.changes).sort(), ["/app/Helper.mjs", "/app/Root.mjs", "/lib/Leaf.mjs"]);

// A cached import must not hide diagnostics from the first request that built it.
const broken = await compile(2, { ...files, "/lib/Leaf.mls": "#lang(0.3.x)\nfun Leaf() = undefinedName" });
assert.equal(broken.type, "compile-success", broken.message);
assert(broken.result.diagnostics.some(group =>
  group.diagnostics.some(error => error.mainMessage.includes("undefinedName"))));

const missing = await compile(3, { "/app/Root.mls": '#lang(0.3.x)\nimport "./Missing.mls"' });
assert.equal(missing.type, "compile-success", missing.message);
assert.deepEqual(missing.result.targetPaths, ["/app/Root.mls"]);
assert(missing.result.diagnostics.length > 0);

// Each target can replay the same imported diagnostics. The two occurrences in Leaf
// have the same text but different source locations, and both must reach Problems once.
const diamond = await compile(4, {
  "/app/Root.mls": '#lang(0.3.x)\nimport "./Left.mls"\nimport "./Right.mls"\nval Root = [Left, Right]',
  "/app/Left.mls": '#lang(0.3.x)\nimport "./Leaf.mls"\nval Left = Leaf',
  "/app/Right.mls": '#lang(0.3.x)\nimport "./Leaf.mls"\nval Right = Leaf',
  "/app/Leaf.mls": "#lang(0.3.x)\nfun Leaf() = [missingName, missingName]",
});
assert.equal(diamond.type, "compile-success", diamond.message);
const leafErrors = diamond.result.diagnostics.flatMap(group => group.diagnostics)
  .filter(diagnostic => diagnostic.mainMessage.includes("missingName"));
assert.equal(leafErrors.length, 2);
assert.ok(leafErrors.every(d => d.origin === "/app/Leaf.mls"));
assert.notEqual(leafErrors[0].allMessages[0].location.start, leafErrors[1].allMessages[0].location.start);

// Leaf's own compilation adds an export error to its name error. The prelude is
// implicit, so no target of its own will supply its diagnostic.
const implicit = await compile(5, {
  "/app/Root.mls": '#lang(0.3.x)\nimport "./Leaf.mls"\nval Root = 1',
  "/app/Leaf.mls": "#lang(0.3.x)\nval Leaf = missingName",
  "/std/Prelude.mls": std.prelude + "\nval extra = missingPreludeName\n",
});
assert.equal(implicit.type, "compile-success", implicit.message);
assert.deepEqual(implicit.result.targetPaths, ["/app/Root.mls", "/app/Leaf.mls"]);
assert.deepEqual(implicit.result.diagnostics.flatMap(group => group.diagnostics.map(d => d.mainMessage)), [
  "Name not found: missingPreludeName",
  "Name not found: missingName",
  "No definition found in scope for member 'Leaf'",
]);

// The welcome program imports Predef from the same virtual library that the browser loads.
const welcome = await compile(6, {
  "/app/Root.mls": '#lang(0.3.x)\nimport "../std/Predef.mls"\nopen Predef.{ print }\nprint of "Welcome to MLscript Web IDE!"',
});
assert.equal(welcome.type, "compile-success", welcome.message);
assert.deepEqual(welcome.result.diagnostics, []);
assert.deepEqual(welcome.result.compiledFiles, ["/app/Root.mls", "/std/Predef.mls"]);
console.log("Web IDE compiler worker smoke passed");
