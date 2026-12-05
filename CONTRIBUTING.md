# Contributing to Lanes

Lanes is a framework for verified software in Lean 4: pure `SERIALIZABLE` transactions over typed
tables, pure transition systems, a proved per-core runtime, a model checker, proofs, and adapters.

## Build and check

`AGENTS.md` is the rules file, for people and agents alike: how to build, the checks to run
before a change is done, the design principles, the code and proof conventions, and the layout of
the repository. Read it first; this file does not repeat it. A clone needs elan and a C compiler
(`README.md`).

## How a change is made

- Work is trunk-based: `main` is the only long-lived branch. Make one branch per change, from
  `main`, and open a pull request from it.
- Open work is a parent issue per area (such as "Known limits: …") with one small issue per item
  as its sub-issue. When the last sub-issue closes, the parent closes too
  (`.github/workflows/close-parents.yml`).
- Every pull request belongs to an issue, and its description's first line names it: `Fixes #n`
  (or `Closes #n`, `Resolves #n`) for an issue the pull request finishes, so that GitHub closes it
  on merge; several as `Fixes #1, Fixes #2`, since GitHub closes only an issue with its own
  keyword. `Part of #n` is for an open issue of which the pull request does one step. The check `PR issue` (`scripts/pr_issue.py`) fails
  otherwise. A change with no issue gets one first.
- A pull request merges through the merge queue once the `build` check passes. `build` passes
  only when every CI job before it passed: the build with warnings as errors, lint, the tests,
  the model checks, the oracles (`oracles/README.md`), and the applications' jobs.
- Before asking for review, merge `main` into the branch and run the checks again (`AGENTS.md`,
  "Parallel Branches & Docs").
- What works and what is claimed of it is in `docs/CLAIMS.md`, with the evidence; a limit
  that can be fixed is an issue labelled `known-limit`. A change updates either in the same pull
  request.
- A vendor's service (a client, its model, its oracle) goes in `Lanes/Services/<Name>/`, with a
  README that names each and says whether it is checked (model plus oracle) or a client only
  (`Lanes/Services/README.md`). It is a Lake package of its own only when it brings a heavy
  dependency or needs its own release cadence.
- Note any design principles from `AGENTS.md` that shaped a non-obvious choice in the pull request
  description.

## What is reviewed by a person

A theorem says that code meets its spec, not that the spec says what was meant. So a person
reviews what proofs cannot: specs, trusted code (`TRUSTED.md`), the C, CI and infrastructure.
`.github/CODEOWNERS` names who. The rest is evidenced by proofs, model checks and
tests, which CI runs; a reviewer reads those for what they claim, not line by line.

## Agents

Contributions written by agents are welcome under the same rules and the same checks; most of
Lanes was written that way. The person who opens the pull request, or on whose behalf an agent
opens it, answers for it, and its specs and trusted code are reviewed by a person like any
other.

## Reporting

Bugs and proposals: the issue forms. Vulnerabilities, and theorems whose statement does not
mean what their docs say: privately, as `SECURITY.md` says. Conduct: `CODE_OF_CONDUCT.md`.
