import fs from "node:fs";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const repoRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../../../../..");
const scalaVersion = fs.readFileSync(path.join(repoRoot, "build.sbt"), "utf8").match(/val scala3Version = "([^"]+)"/)[1];
const modulePath = process.argv[2] ?? path.join(repoRoot, `hkmc2/js/target/scala-${scalaVersion}/hkmc2-fastopt/MLscript.mjs`);
const compilePath = path.join(repoRoot, "hkmc2/shared/src/test/mlscript-compile");
const preludePath = path.join(repoRoot, "hkmc2/shared/src/test/mlscript/decls/Prelude.mls");

// A Windows path is not a valid module specifier, but its file URL is.
export const { BrowserCompiler, DummyFileSystem, InMemoryFileSystem, Paths } = await import(pathToFileURL(modulePath).href);

export const files = new Map();
export const writes = [];
export const reads = [];

// The compiler reuses a cached source unless its timestamp has increased,
// so each change to a path gives it a larger one.
const versions = new Map();
let failingWrite = null;

/** Create or replace a file as the host's user would, outside of any compilation request. */
export function setFile(filePath, content) {
  files.set(filePath, content);
  versions.set(filePath, (versions.get(filePath) ?? 0) + 1);
}

/** Make the compiler's next write fail once with the given error, as a full storage would. */
export function failNextWrite(error) {
  failingWrite = error;
}

for (const fileName of fs.readdirSync(compilePath)) {
  if (fileName.endsWith(".mls") || fileName.endsWith(".mjs")) {
    setFile(`/std/${fileName}`, fs.readFileSync(path.join(compilePath, fileName), "utf8"));
  }
}

setFile("/std/Prelude.mls", fs.readFileSync(preludePath, "utf8"));

export const virtualFs = {
  read(filePath) {
    if (!files.has(filePath)) {
      throw new Error(`File not found: ${filePath}`);
    }
    reads.push(filePath);
    return files.get(filePath);
  },
  write(filePath, content) {
    if (failingWrite !== null) {
      const error = failingWrite;
      failingWrite = null;
      throw error;
    }
    writes.push(filePath);
    setFile(filePath, content);
  },
  exists(filePath) {
    return files.has(filePath);
  },
  getLastChangedTimestamp(filePath) {
    if (!files.has(filePath)) {
      throw new Error(`File not found: ${filePath}`);
    }
    return versions.get(filePath);
  },
};

export const paths = new Paths("/std/Prelude.mls", "/std/Runtime.mjs", "/std/Runtime.mls", "/std/Term.mjs", "/std");

export const compiler = new BrowserCompiler(new DummyFileSystem(virtualFs), paths);
