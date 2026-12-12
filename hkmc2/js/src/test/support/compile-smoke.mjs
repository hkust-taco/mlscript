import assert from "node:assert/strict";
import { compiler, files, writes } from "./compiler-host.mjs";

files.set("/Main.mls", '#lang(0.3.x)\nimport "std/Example.mls"\nval Main = Example.inc(41)\n');
const result = compiler.compile("/Main.mls");
assert.deepEqual(result.diagnostics, []);
assert.equal(result.compiled, true);
assert.ok(writes.includes("/Main.mjs"));
assert.match(files.get("/Main.mjs"), /export default Main/);

files.set("/Broken.mls", "#lang(0.3.x)\nval Broken = missingName\n");
assert.ok(compiler.compile("/Broken.mls").diagnostics.length > 0);
files.set("/Clean.mls", "#lang(0.3.x)\nval Clean = 1\n");
assert.deepEqual(compiler.compile("/Clean.mls").diagnostics, []);
console.log("compile smoke passed");
