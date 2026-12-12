import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const repoRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../../../../..");
const scalaVersion = fs.readFileSync(path.join(repoRoot, "build.sbt"), "utf8").match(/val scala3Version = "([^"]+)"/)[1];
const modulePath = process.argv[2] ?? path.join(repoRoot, `hkmc2/js/target/scala-${scalaVersion}/hkmc2-fastopt/MLscript.mjs`);
const compilePath = path.join(repoRoot, "hkmc2/shared/src/test/mlscript-compile");
const preludePath = path.join(repoRoot, "hkmc2/shared/src/test/mlscript/decls/Prelude.mls");

const { BrowserCompiler, DummyFileSystem, Paths } = await import(path.toNamespacedPath(modulePath));

export const files = new Map();
export const writes = [];

for (const fileName of fs.readdirSync(compilePath)) {
  if (fileName.endsWith(".mls") || fileName.endsWith(".mjs")) {
    files.set(`/std/${fileName}`, fs.readFileSync(path.join(compilePath, fileName), "utf8"));
  }
}

files.set("/std/Prelude.mls", fs.readFileSync(preludePath, "utf8"));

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

export const compiler = new BrowserCompiler(
  new DummyFileSystem(virtualFs),
  new Paths("/std/Prelude.mls", "/std/Runtime.mjs", "/std/Runtime.mls", "/std/Term.mjs", "/std"),
);
