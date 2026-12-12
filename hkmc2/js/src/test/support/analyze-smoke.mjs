import assert from "node:assert/strict";
import { compiler, files, writes } from "./compiler-host.mjs";

files.set(
  "/some-file.mls",
  [
    'import "/std/Stack.mls"',
    "",
    "module OutlineSmoke with",
    "  class Box with",
    "    fun get() = 1",
    "",
    "  object Tools with",
    "    fun identity(x) = x",
    "",
    "  fun top(x) = x",
    "",
  ].join("\n"),
);

const result = compiler.analyze("/some-file.mls");

assert.equal(result.schema, "mlscript.symbol-tree");
assert.equal(result.version, 1);
assert.equal(result.rootFile, "/some-file.mls");
assert.ok(result.root);
assert.equal(result.root.kind, "file");
assert.ok(Array.isArray(result.root.children));
assert.ok(Array.isArray(result.diagnostics));

const moduleNode = result.root.children.find((node) => node.name === "OutlineSmoke");
assert.ok(moduleNode, "expected root module node");
assert.equal(moduleNode.kind, "module");

const boxNode = moduleNode.children.find((node) => node.name === "Box");
assert.ok(boxNode, "expected nested class node");
assert.equal(boxNode.kind, "class");
assert.ok(boxNode.children.some((node) => node.name === "get" && node.kind === "function"));

const toolsNode = moduleNode.children.find((node) => node.name === "Tools");
assert.ok(toolsNode, "expected nested object node");
assert.equal(toolsNode.kind, "object");
assert.ok(toolsNode.children.some((node) => node.name === "identity" && node.kind === "function"));
assert.ok(moduleNode.children.some((node) => node.name === "top" && node.kind === "function"));

assert.equal(files.has("/some-file.mjs"), false);
assert.deepEqual(writes.filter((filePath) => filePath.endsWith(".mjs")), []);

// Analysis must report the physical dependency without the namespace marker.
// Compiling a separate consumer also checks the import kinds recovered from
// inlined code across compilation units in the browser's virtual filesystem.
files.set("/Foo.js", "export default 17; export const value = 42;");
files.set("/Library.mls", `#lang(0.3.x)
import "./Foo.js/*" as F
import "./Foo.js" { value as item }
import "./Foo.js" as alias
module Library with
  fun namespace() = F
  fun named() = item
  fun ordinary() = alias
`);
files.set("/Consumer.mls", `#lang(0.3.x)
import "./Library.mls" as L
val Consumer = [L.namespace(), L.named(), L.ordinary()]
`);

const analysis = compiler.analyze("/Library.mls");
assert.deepEqual(analysis.diagnostics, []);
assert.deepEqual(analysis.dependencies.map(({ file, kind }) => [file, kind]), [
  ["/Foo.js", "namespace"],
  ["/Foo.js", "named"],
  ["/Foo.js", "default"],
]);
assert.equal(files.has("/Library.mjs"), false);
const compiled = compiler.compile("/Consumer.mls");
assert.deepEqual(compiled.diagnostics, []);
assert.equal(compiled.compiled, true);
const emitted = files.get("/Consumer.mjs");
assert.ok(emitted.includes('import * as F from "./Foo.js";'));
assert.ok(emitted.includes('import { value as item } from "./Foo.js";'));
assert.ok(emitted.includes('import alias from "./Foo.js";'));

console.log("analyze and compile smoke passed");
