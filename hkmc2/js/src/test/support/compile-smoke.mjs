import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import {
  BrowserCompiler, DummyFileSystem, InMemoryFileSystem, compiler, failNextWrite, files, paths, reads, setFile,
  virtualFs, writes,
} from "./compiler-host.mjs";

const messages = result =>
  result.diagnostics.flatMap(group => group.diagnostics.map(diagnostic => diagnostic.mainMessage));
const readCount = filePath => reads.filter(read => read === filePath).length;

setFile("/Main.mls", '#lang(0.3.x)\nimport "std/Example.mls"\nval Main = Example.inc(41)\n');
const result = compiler.compile("/Main.mls");
assert.deepEqual(result.diagnostics, []);
assert.equal(result.compiled, true);
assert.ok(writes.includes("/Main.mjs"));
assert.match(files.get("/Main.mjs"), /export default Main/);

// Compiling the renderer must fit the host's default JS stack, even on a cold build.
const renderer = compiler.compile("/std/Rendering.mls");
assert.deepEqual(renderer.diagnostics, []);
assert.equal(renderer.compiled, true);

// Synchronous spread callbacks can exhaust the JavaScript stack even
// when the JVM resolves this parser with its larger stack.
const parser = new URL("../../../../shared/src/test/mlscript-compile/slop/FunctionParser.mls", import.meta.url);
setFile("/FunctionParser.mls", readFileSync(parser, "utf8"));
const parsed = compiler.compile("/FunctionParser.mls");
assert.deepEqual(parsed.diagnostics, []);
assert.equal(parsed.compiled, true);

setFile("/Broken.mls", "#lang(0.3.x)\nval Broken = missingName\n");
assert.ok(compiler.compile("/Broken.mls").diagnostics.length > 0);
setFile("/Clean.mls", "#lang(0.3.x)\nval Clean = 1\n");
assert.deepEqual(compiler.compile("/Clean.mls").diagnostics, []);

// One compiler instance is one session: later requests reuse the sources that earlier ones elaborated.
for (const shared of ["/std/Prelude.mls", "/std/Runtime.mls", "/std/Example.mls"]) {
  assert.equal(readCount(shared), 1, shared);
}

// A wrapper class per suspension point overflows the JS compiler's default stack
// when the runtime needs both stack checks and function conversion.
const clients = new URL("../../../../shared/src/test/mlscript-compile/slop/", import.meta.url);
for (const name of ["ProfileCallback.mls", "StackClient.mls", "ConvertedStackClient.mls"]) {
  setFile("/std/slop/" + name, readFileSync(new URL(name, clients), "utf8"));
}
const converted = compiler.compile("/std/slop/ConvertedStackClient.mls");
assert.deepEqual(converted.diagnostics, []);
assert.equal(converted.compiled, true);

// A source whose timestamp has increased is compiled again, and so are its importers.
setFile("/Dependency.mls", "#lang(0.3.x)\nfun Dependency() = 1\n");
setFile("/Importer.mls", '#lang(0.3.x)\nimport "./Dependency.mls"\nfun Importer() = Dependency()\n');
assert.deepEqual(compiler.compile("/Importer.mls").diagnostics, []);
assert.deepEqual(compiler.compile("/Importer.mls").diagnostics, []);
assert.equal(readCount("/Dependency.mls"), 1);
setFile("/Dependency.mls", "#lang(0.3.x)\nfun Dependency() = missingAfterEdit\n");
assert.ok(messages(compiler.compile("/Importer.mls")).some(message => message.includes("missingAfterEdit")));
assert.equal(readCount("/Dependency.mls"), 2);

// An error thrown by a host callback reaches the caller of `compile`, and the diagnostics
// that the failed request had collected do not leak into an unrelated request.
setFile("/Failing.mls", "#lang(0.3.x)\nval Failing = missingBeforeFailure\n");
const storageFull = new Error("storage is full");
failNextWrite(storageFull);
assert.throws(() => compiler.compile("/Failing.mls"), error => error === storageFull);
assert.deepEqual(compiler.compile("/Clean.mls").diagnostics, []);
// The failed request leaves the source it elaborated in the cache. A new request for
// that source reuses it and reports its diagnostics, which the host never received.
const retried = compiler.compile("/Failing.mls");
// The cached error precedes the diagnostic that code generation raises again for the export.
assert.deepEqual(messages(retried), [
  "Name not found: missingBeforeFailure",
  "No definition found in scope for member 'Failing'",
]);
assert.equal(readCount("/Failing.mls"), 1);
// Analysis reads the requested file afresh and stops before code generation.
assert.deepEqual(messages(compiler.analyze("/Failing.mls")), ["Name not found: missingBeforeFailure"]);
assert.equal(readCount("/Failing.mls"), 2);

// A host can compile another source synchronously when the first output arrives.
// Each caller must receive only its own diagnostics, even while the other call is in progress.
setFile("/Outer.mls", "#lang(0.3.x)\nval Outer = missingOuter\n");
setFile("/Inner.mls", "#lang(0.3.x)\nval Inner = missingInner\n");
let inner;
const nested = new BrowserCompiler(new DummyFileSystem({
  ...virtualFs,
  write(filePath, content) {
    virtualFs.write(filePath, content);
    if (filePath === "/Outer.mjs") {
      inner = nested.compile("/Inner.mls");
    }
  },
}), paths);
const outer = nested.compile("/Outer.mls");
assert.deepEqual(inner.diagnostics.map(group => group.path), ["/Inner.mls"]);
assert.deepEqual(outer.diagnostics.map(group => group.path), ["/Outer.mls"]);

// The compiler accepts any of its file systems. A host without storage of its own
// can let the compiler keep the files in memory and read the output back from there.
const memory = InMemoryFileSystem([...files].filter(([filePath]) => filePath.startsWith("/std/")));
memory.write("/Stored.mls", '#lang(0.3.x)\nimport "std/Example.mls"\nval Stored = Example.inc(41)\n');
const stored = new BrowserCompiler(memory, paths).compile("/Stored.mls");
assert.deepEqual(stored.diagnostics, []);
assert.equal(stored.compiled, true);
assert.match(memory.read("/Stored.mjs"), /export default Stored/);

// The host can supply a malformed prelude. Bootstrapping must stop before reading
// any imported source, and a later request can use the repaired prelude.
const preludePath = "/std/Prelude.mls";
const prelude = files.get(preludePath);
setFile("/std/Bootstrap.mls", "#lang(0.3.x)\nval Bootstrap = 1\n");
setFile(preludePath, prelude + '\nimport "./Bootstrap.mls"\n');
assert.throws(() => compiler.compile("/Clean.mls"));
assert.equal(readCount("/std/Bootstrap.mls"), 0);
setFile(preludePath, prelude);
assert.deepEqual(compiler.compile("/Clean.mls").diagnostics, []);

// An editor can change the runtime after elaboration but before WASM emission.
// Finish linking with the definitions already used by this request. The next request
// must pick up the edit and explain why the module can no longer be compiled.
const runtimePath = "/std/Runtime.mls";
const runtime = files.get(runtimePath);
setFile("/Snapshot.mls", `#lang(0.3.x)
#config(target: Wasm)
#dbg(showElaboratedTerm: true, out: File("Snapshot.log"))
fun Snapshot() = ()
`);
const editing = new BrowserCompiler(new DummyFileSystem({
  ...virtualFs,
  write(filePath, content) {
    virtualFs.write(filePath, content);
    if (filePath === "/Snapshot.log" && files.get(runtimePath) === runtime) {
      setFile(runtimePath, runtime + "\nfun brokenRuntime() = missingRuntimeName\n");
    }
  },
}), paths);
const snapshot = editing.compile("/Snapshot.mls");
assert.equal(snapshot.compiled, true);
assert.deepEqual(snapshot.diagnostics, []);
assert.ok(files.has("/Snapshot.wat"));
const edited = editing.compile("/Snapshot.mls");
assert.equal(edited.compiled, false);
assert.deepEqual(messages(edited), ["Name not found: missingRuntimeName"]);
assert.equal(edited.diagnostics[0].path, runtimePath);
setFile(runtimePath, runtime);

console.log("compile smoke passed");
