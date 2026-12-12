# MLscript package tests

Run `sbt hkmc2PackagesTest/test` from the repository root. The runner compiles
each direct child of this directory that has a `manifest.json`. Each package
has its own compiler session. Its sources emit JavaScript beside the source
files. The runner recreates the package's `vendors/` directory on each build.

## Manifest

The [import-discovery fixture](import-discovery/manifest.json) declares a
package name, entry file (`main`), module name and optional `vendors`.
The runner compiles all package sources. Each vendor specifies a visible
import prefix, a source path relative to the manifest and a list of initial
files or glob patterns relative to that path.

## How imports reach the output

The compiler parses each selected source to discover transitive imports.
Relative imports resolve next to their source. Prefixes use the manifest
of the package containing that source. A nested package can therefore use
its own vendor prefixes. Each reachable source compiles once under
`vendors/<prefix>/`, and generated imports point to that shared copy.

The build also includes the runtime and quotation support from `std/`.
It copies static `.js` and `.mjs` files from declared roots, excluding
generated outputs with corresponding MLscript sources and nested `vendors/`
directories. It does not scan JavaScript for dependencies.

In the fixture, the manifest selects only `slop/VendorImports.mls`. The
package can import `std/Example.mls` because that selected source imports
it. Import-like text in comments and strings contributes no dependencies.
