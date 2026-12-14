# API docs

The reference of `import Lanes`, of the soundness theorems (`import Lanes.Proofs`), of the test kit
(`import Lanes.Testing`) and of the services with their test kits: every module and declaration with
its docstring and a link to its source, and for each module the `Lanes` page lists, an overview of
what it gives, when to use it, and what it replaces, built with [doc-gen4](https://github.com/leanprover/doc-gen4). Before writing
a helper, search them.

They are published at <https://tacitresearch.github.io/lanes/Lanes.html>, rebuilt on each push to
main (`.github/workflows/docs.yml`). The `Lanes` page indexes the areas, and a module's page is
its name with dots as slashes: `Lanes.Db.DbM` is at
<https://tacitresearch.github.io/lanes/Lanes/Db/DbM.html>.

This directory is a Lake package of its own, so the library and its manifest do not depend on
doc-gen4. It requires Lanes from this clone and doc-gen4 at the tag of the toolchain in
`lean-toolchain`. From the clone, once Lanes builds (`lake build`), the targets CI builds:

```bash
cd docs/api && lake build +Lanes.Proofs:docs +Lanes.Testing:docs +Lanes.Services:docs \
  +Lanes.Services.Sqlite:docs +Lanes.Services.Postgres.Testing:docs +Lanes.Services.S3.Testing:docs \
  +Lanes.Lib.Encoding.CsvSound:docs +Lanes.Web.Http.WebSocketSound:docs \
  +Lanes.Web.Http.WebSocketSessionSound:docs +Lanes.Web.Html.SanitizeSound:docs \
  +Lanes.Testing.FindSound:docs +Lanes.Testing.FindMigrationSound:docs
```

The last six are soundness modules that none of the first six imports. A module no target
reaches has no page, so a new module that `Lanes.Proofs`, `Lanes.Testing` or `Lanes.Services`
does not import is added here and in the workflow.

The pages are in `docs/api/.lake/build/doc`. Serve them to read them
(`python3 -m http.server -d docs/api/.lake/build/doc`): the search reads files that a browser
does not load from `file://`. CI builds them on every push to main and every pull request that
changes `Lanes/` (`.github/workflows/docs.yml`), as the artifact `api-docs`.

`+M:docs` documents the module `M` and what it imports, and Lean's `Init`, `Std`, `Lean` and
`Lake`, which doc-gen4 always documents; `+Lanes:docs` is the API alone. The first build takes
about ten minutes, most of it Lean's own modules; after it, about a minute: the modules that
changed and the pages.

Lanes requires no package, so Lake fetches only doc-gen4 and its dependencies, into
`docs/api/.lake/packages`. Never run `lake update` here. When the toolchain changes, write
`docs/api/lake-manifest.json` again: `lanes`, doc-gen4 at the new tag, then doc-gen4's own
dependencies from its manifest at that tag.
