Fixes #n
<!-- First line: "Fixes #n" for an issue this PR finishes (GitHub closes it on merge), or "Part of #n" for an open issue it does one step of (CONTRIBUTING.md). -->

## What and why

<!-- One paragraph. Note any design principles from AGENTS.md that shaped a non-obvious choice. -->

## Checklist

- [ ] The spec came first and is model-checked, or no spec changed.
- [ ] Every new definition is proved, or tested, or listed in `TRUSTED.md`; lint passes.
- [ ] The claims and limits of the area in `docs/CLAIMS.md`, or a `known-limit` issue, if what works changed.
- [ ] `lake build --wfail`, `lake test`, `lake exe lanesCheck` and `lake exe lanes lint` pass after merging `main`.
