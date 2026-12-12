import RuntimeWasm from "../RuntimeWasm.mjs";
const loaded = await RuntimeWasm.loadModule(import.meta.url, { runtime: { path: "../RuntimeWasmCore.wat", entry: "entry" },
  wat: "./Box.wat", entry: "entry", pages: 0,
  dependencies: [], export: { kind: "function", name: "Box_ctor", optionalParams: [], boxedParams: [0], result: null, constructor: null } }, { importModule: url => import(url), apply: (fn, receiver, args) => ({ value: Reflect.apply(fn, receiver, args) }) });
export const wasmExports = loaded.wasmExports;
export default loaded.defaultExport;
