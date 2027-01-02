# MLscript package tests

Run `sbt hkmc2PackagesTest/test` from the repository root. The runner compiles
each direct child of this directory that has a `manifest.json`. Each package
has its own compiler session. Its sources emit JavaScript beside the source
files. The runner recreates the package's `vendors/` directory on each build.

## Manifest

The [import-discovery fixture](import-discovery/manifest.json) declares a
package name (`name`), an entry file (`main`), a top-level symbol defined by that
file (`moduleName`) and optional `vendors`. The runner uses the name in test
reports. The entry must be an existing `.mls` source inside the package and
outside its generated `vendors/` directory. Its declared symbol can differ
from the filename. The runner checks each manifest, including those of
dependencies, and compiles all sources of the package under test.

Each vendor specifies a visible import prefix, a source path relative to the
manifest and a list of files or glob patterns relative to that path.
The runner checks that every literal file exists, including those listed in
dependency manifests. Only the package under test uses its lists to select
initial sources for compilation. A prefix must name a single root within
a manifest. Separate manifests may reuse a prefix if the files
they deploy have distinct targets. Prefixes must stay inside `vendors/`,
and file selections and prefixed imports must stay inside their vendor root.

## How imports reach the output

The compiler parses each selected source to discover transitive imports.
Relative imports resolve next to their source, with or without a leading
`./`. Prefixes use the manifest of the package containing that source.
A nested package can therefore use its own vendor prefixes. A missing file
under a declared prefix cannot fall back to a same-named local file or npm
module. Use `./` to select a local file explicitly. Each reachable
source compiles once under `vendors/<prefix>/`, and generated imports point
to that shared copy. A source and its generated `.mjs` both point to the same
output. Every local file import must have a deployment path inside the package,
including imports from the package's own sources. Host modules and URLs keep
their original specifiers.

The build also includes the runtime and quotation support from `std/`.
It copies static `.js` and `.mjs` files from declared roots without scanning
JavaScript for dependencies. Globs and asset discovery skip an `.mjs` file
when a sibling `.mls` source has the same basename. This keeps the selection
independent of earlier builds. Both scans skip `vendors/` at the vendor root
and in nested directories containing a `manifest.json`. Other directories
named `vendors/` can hold ordinary source files or assets.

The build fails if a manifest lists a file that does not exist, if two
vendored files would be written to the same path, as when two packages
give one prefix to different directories that both contain a file of that
name, or if a manifest gives the `std/` prefix to a directory other than
the standard library.

## Fixtures

In `import-discovery`, the manifest selects only `slop/VendorImports.mls`.
The package can import `std/Example.mls` because that selected source imports
it. Import-like text in comments and strings contributes no dependencies.

`nested-packages` vendors `nested-packages-library`, a package with its own
manifest. The library imports a sibling source by a path without `./`,
a JavaScript file, and a source of `nested-packages-dependency` through a
prefix that only the library's manifest declares.
