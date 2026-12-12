// Run against the emitted IDE modules. A controlled worker lets a test deliver
// an earlier project's reply after a new project's compile has already started.
import assert from "node:assert/strict";
import fs from "../../../../shared/src/test/mlscript-packages/web-ide/filesystem/fs.mjs";
import JS from "../../../../shared/src/test/mlscript-packages/web-ide/common/JS.mjs";
import Zip from "../../../../shared/src/test/mlscript-packages/web-ide/common/Zip.mjs";

const requests = [];
const statuses = [];
globalThis.document = {
  dispatchEvent(event) {
    if (event.type === "compilation-status-change") statuses.push(event.detail.status);
  },
};
globalThis.Worker = class extends EventTarget {
  postMessage(request) {
    requests.push(request.payload);
  }
};
const { default: compiler } = await import("../../../../shared/src/test/mlscript-packages/web-ide/compiler/index.mjs");

function compile() {
  const pending = compiler.compile(["/main.mls"], fs.getAllFiles(undefined));
  const { id } = requests.shift();
  return {
    pending,
    finish(output) {
      compiler.compilerWorker.dispatchEvent(new MessageEvent("message", { data: {
        type: "compile-success", id,
        result: { diagnostics: [], compiledFiles: ["/main.mls"], targetPaths: ["/main.mls"] },
        changes: { "/main.mjs": output },
      } }));
    },
  };
}

fs.write("/main.mls", "first");
const first = compile();
fs.resetAll();
fs.write("/main.mls", "second");
fs.write("/lib.mls", "old library");
const second = compile();
first.finish("stale output");
assert.equal(await first.pending, null);
assert.equal(fs.pathExists("/main.mjs"), false);
second.finish("current output");
assert.deepEqual((await second.pending).result, []);
assert.deepEqual((await second.pending).targetPaths, ["/main.mls"]);
assert.equal(fs.read("/main.mjs"), "current output");
assert(compiler.currentOutputs.has("/main.mls"));

fs.write("/lib.mls", "new library");
assert(!compiler.currentOutputs.has("/main.mls"), "importers can contain inlined dependencies");
const edited = compile();
fs.write("/main.mls", "edited during compilation");
edited.finish("superseded output");
assert.equal(await edited.pending, null);
assert.equal(fs.read("/main.mjs"), "current output");
assert.equal(statuses.at(-1), "idle");

assert.equal(JS.escapeHtml(`a&b "<file>" 'name'`), "a&amp;b &quot;&lt;file&gt;&quot; &#39;name&#39;");

const entries = [
  { path: "manifest.json", content: "{}" },
  { path: "例.mls", content: "\ufeffval answer = 42" },
];
const bytes = Zip.build(entries);
assert.deepEqual(Zip.parse(bytes), entries);
assert.throws(() => Zip.parse(bytes.slice(0, 53)), /ZIP end record/);
const damaged = bytes.slice();
damaged[30 + entries[0].path.length] ^= 1;
assert.throws(() => Zip.parse(damaged), /Damaged ZIP entry/);

globalThis.self = new EventTarget();
const { default: analysis } = await import("../../../../shared/src/test/mlscript-packages/web-ide/analysis/worker.mjs");
const sources = { "/a.mls": "", "/b.mls": "", "/c.mls": "", "/other.mls": "" };
analysis.setFiles(sources);
function indexFile(path, ...dependencies) {
  analysis.saveSymbolRecord(path, { root: null, dependencies: dependencies.map(file => ({ file })) });
}
indexFile("/a.mls", "/b.mls", "/c.mls");
indexFile("/b.mls", "/c.mls");
indexFile("/c.mls", "/a.mls");
indexFile("/other.mls");
assert.deepEqual(analysis.impactedIndexPaths([{ path: "/c.mls" }]).sort(), ["/a.mls", "/b.mls", "/c.mls"]);

// Both snapshots assign timestamp zero. Only a fresh compiler can distinguish
// imports that have the same path in these two projects.
const backend = {
  Paths: class {},
  DummyFileSystem: class {},
  BrowserCompiler: class {
    constructor() { this.cached = analysis.readVirtualFile("/a.mls"); }
    analyze() { return { rootFile: this.cached }; }
  },
};
assert.equal(analysis.runBackendAnalyzePath(backend, 1, "/a.mls").rootFile, "");
analysis.setFiles({ "/a.mls": "new project" });
assert.equal(analysis.runBackendAnalyzePath(backend, 2, "/a.mls").rootFile, "new project");
