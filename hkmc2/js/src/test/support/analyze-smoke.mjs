import assert from "node:assert/strict";
import { compiler, files, reads, setFile, writes } from "./compiler-host.mjs";

setFile(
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

// An explicit debug destination receives elaboration output even when analysis emits no module.
setFile("/Traced.mls", `#lang(0.3.x)
#dbg(showElaboratedTerm: true, out: File("Trace.log"))
val Traced = 42
`);
const traced = compiler.analyze("/Traced.mls");
assert.deepEqual(traced.diagnostics, []);
assert.match(files.get("/Trace.log"), /Elaborated term/);
assert.equal(files.has("/Traced.mjs"), false);

// Analysis must report the physical dependency without the namespace marker.
// Compiling a separate consumer also checks the import kinds recovered from
// inlined code across compilation units in the browser's virtual filesystem.
setFile("/Foo.js", "export default 17; export const value = 42;");
setFile("/Library.mls", `#lang(0.3.x)
import "./Foo.js/*" as F
import "./Foo.js" { value as item }
import "./Foo.js" as alias
module Library with
  fun namespace() = F
  fun named() = item
  fun ordinary() = alias
`);
setFile("/Consumer.mls", `#lang(0.3.x)
import "./Library.mls" as L
val Consumer = [L.namespace(), L.named(), L.ordinary()]
`);

const messages = result => result.diagnostics.flatMap(group =>
  group.diagnostics.map(diagnostic => [group.path, diagnostic.kind, diagnostic.mainMessage]));
// A member selection whose braces follow the path without a dot is a deprecated spelling.
const deprecatedSelection =
  ["/Library.mls", "warning", "Selective 'import' without a dot is deprecated; add '.' after this path."];

const analysis = compiler.analyze("/Library.mls");
assert.deepEqual(messages(analysis), [deprecatedSelection]);
// Each import statement is one dependency, located at the statement.
// A selection such as `{ value as item }` reads members of the module that its statement loads,
// and adds no dependency.
assert.deepEqual(analysis.dependencies.map(({ file, range }) => [file, range.startLine]), [
  ["/Foo.js", 2],
  ["/Foo.js", 3],
  ["/Foo.js", 4],
]);
assert.deepEqual(Object.keys(analysis.dependencies[0]).sort(), ["file", "range"]);
assert.equal(files.has("/Library.mjs"), false);
const compiled = compiler.compile("/Consumer.mls");
assert.deepEqual(messages(compiled), [deprecatedSelection]);
assert.equal(compiled.compiled, true);
const emitted = files.get("/Consumer.mjs");
// The three imports share one binding of the module namespace. Each use of `item` and of `alias`
// selects the default export from it, since `Foo.js` has one, and `item` is that export's `value` member.
assert.deepEqual(emitted.match(/^import .* from "\.\/Foo\.js";$/gm), ['import * as F from "./Foo.js";']);
assert.match(emitted, /= F;$/m);
assert.match(emitted, /= \("default" in F \? F\.default : F\)\.value;$/m);
assert.match(emitted, /= \("default" in F \? F\.default : F\);$/m);

// A imports B, B imports C twice, and C imports A. The analysis of A elaborates B and then C,
// whose import of A closes the cycle: C reports the error and binds A to a placeholder.
// Both imports of C in B must refer to the one artifact that this request builds for C.
setFile("/A.mls", '#lang(0.3.x)\nimport "./B.mls"\nval A = B\n');
setFile("/B.mls", '#lang(0.3.x)\nimport "./C.mls"\nimport "./C.mls" as AlsoC\nval B = [C, AlsoC]\n');
setFile("/C.mls", '#lang(0.3.x)\nimport "./A.mls"\nval C = A\n');
const cycle = compiler.analyze("/A.mls");
assert.deepEqual(messages(cycle), [
  ["/C.mls", "error", "Circular imports of `mls` files are not yet supported"],
]);
const [closingImport, ...chain] = cycle.diagnostics[0].diagnostics[0].allMessages;
const { file, start, end } = closingImport.location;
assert.equal(file, "/C.mls");
assert.equal(files.get(file).slice(start, end), 'import "./A.mls"');
assert.deepEqual(chain.map(note => note.messageBits.map(bit => bit.text).join("").trim()), [
  "importing /A.mls", "importing /B.mls", "importing /C.mls", "importing /A.mls",
]);
assert.equal(reads.filter(path => path === "/C.mls").length, 1);

// Editing only B removes the cycle. Neither C nor its import A has changed, so no timestamp makes the
// artifact of C out of date. This compilation must still build C again to link its import of A.
setFile("/B.mls", "#lang(0.3.x)\nval B = 42\n");
const repaired = compiler.compile("/C.mls");
assert.deepEqual(repaired.diagnostics, []);
assert.match(files.get("/C.mjs"), /from "\.\/A\.mjs";/);

console.log("analyze and compile smoke passed");
