import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const repoRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../../../../..");
const scalaVersion = fs.readFileSync(path.join(repoRoot, "build.sbt"), "utf8").match(/val scala3Version = "([^"]+)"/)[1];
const modulePath = process.argv[2] ?? path.join(repoRoot, `hkmc2/js/target/scala-${scalaVersion}/hkmc2-fastopt/MLscript.mjs`);
const compilePath = path.join(repoRoot, "hkmc2/shared/src/test/mlscript-compile");
const preludePath = path.join(repoRoot, "hkmc2/shared/src/test/mlscript/decls/Prelude.mls");

const { BrowserCompiler, DummyFileSystem, Paths } = await import(path.toNamespacedPath(modulePath));

const files = new Map();
const writes = [];

for (const fileName of fs.readdirSync(compilePath)) {
  if (fileName.endsWith(".mls") || fileName.endsWith(".mjs")) {
    files.set(`/std/${fileName}`, fs.readFileSync(path.join(compilePath, fileName), "utf8"));
  }
}

files.set("/std/Prelude.mls", fs.readFileSync(preludePath, "utf8"));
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

const virtualFs = {
  read(filePath) {
    if (!files.has(filePath)) {
      throw new Error(`File not found: ${filePath}`);
    }
    return files.get(filePath);
  },
  write(filePath, content) {
    writes.push(filePath);
    files.set(filePath, content);
  },
  exists(filePath) {
    return files.has(filePath);
  },
  getLastChangedTimestamp(filePath) {
    if (!files.has(filePath)) {
      throw new Error(`File not found: ${filePath}`);
    }
    return 0;
  },
};

const compiler = new BrowserCompiler(
  new DummyFileSystem(virtualFs),
  new Paths("/std/Prelude.mls", "/std/Runtime.mjs", "/std/Runtime.mls", "/std/Term.mjs", "/std"),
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

// The worker must report the physical dependency without the namespace marker.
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
// Each import statement is one dependency, located at the statement.
assert.deepEqual(analysis.dependencies.map(({ file, range }) => [file, range.startLine]), [
  ["/Foo.js", 2],
  ["/Foo.js", 3],
  ["/Foo.js", 4],
]);
assert.deepEqual(Object.keys(analysis.dependencies[0]).sort(), ["file", "range"]);
assert.equal(files.has("/Library.mjs"), false);
const compiled = compiler.compile("/Consumer.mls");
assert.deepEqual(compiled.diagnostics, []);
assert.equal(compiled.compiled, true);
const emitted = files.get("/Consumer.mjs");
assert.ok(emitted.includes('import * as F from "./Foo.js";'));
assert.ok(emitted.includes('import { value as item } from "./Foo.js";'));
assert.ok(emitted.includes('import alias from "./Foo.js";'));

console.log("analyze and compile smoke passed");
