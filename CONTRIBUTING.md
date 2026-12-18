# Contributing to Lanes

Lanes is a framework for verified software in Lean 4: pure `SERIALIZABLE` transactions over typed
tables, pure transition systems, a proved per-core runtime, a model checker, proofs, and adapters.

## Build and check

`AGENTS.md` lists the build, test, lint, and reachability commands that gate every change;
`docs/ARCHITECTURE.md` and `docs/APP_LAYOUT.md` describe the architecture and layout. A clone needs
elan and compilers for C and C++17 (`README.md`).

## Mutants

Two scripts break the code on purpose and require a check to notice; both run nightly and on a
pull request labelled `mutants` (`.github/workflows/mutants.yml`), and `--help` of each says how
to run it by hand.

- `scripts/mutants.py` changes trusted code, which a test must fail on, and the code under the
  library's theorems, which it only reports.
- `scripts/app_mutants.py` changes an example application's commands, and its proofs must stop
  building: `lanesReach --app` asks that a command has a gated theorem, and this asks that the
  theorem says something. A change to an example's commands or theorems adds or updates its
  mutants in the same pull request. A mutant that only the tests kill is either given a theorem
  or listed in the script's `TESTED` with the reason no theorem is asked; one nothing kills is a
  theorem or a test to write.

Beside them, `scripts/app_extensions.py` does the inverse: it adds a harmless endpoint to each
sub-router of an example and a harmless command to its command type, and every proof must still
build. A proof that counts endpoints or commands (`rcases h with rfl | rfl | rfl`), or reads one by
its place in a list, fails it: such a proof is written over every endpoint (`SubRouter.mem_mount`)
or with a case that closes a command that reads and writes nothing.

## Canonical forms

Two checks keep application code on the library's one way of doing a thing.

- `lanes lint`'s `superseded` reads application code (`examples/`, and every downstream project)
  for the hand-rolled forms `LanesCli/Superseded.lean` lists, and names the helper that replaces
  each. A library change that adds a helper replacing a hand-rolled form adds its row there, with
  a test that fires and a near miss that does not, in the same pull request.
- `proof-unfolds-library` (`Lanes/Proof/UnfoldsLibrary.lean`) is an error in an application's
  proofs (`Proofs.…`) at `unfold`, `delta`, `rw` or a `simp` with a library definition, and names
  the lemmas to use. Where none says what the proof needs, add the lemma to the library;
  `unfoldExempt` is the short list, each entry with its reason, of definitions meant to be
  unfolded.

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
- Before asking for review, merge `main` into the branch and run the checks again (`AGENTS.md`).
- What works and what is claimed of it is in `TRUST.md`, with the evidence; a limit
  that can be fixed is an issue labelled `known-limit`. A change updates either in the same pull
  request.
- A vendor's service (a client, its model, its oracle) goes in `Lanes/Services/<Name>/`, with a
  README that names each and says whether it is checked (model plus oracle) or a client only
  (`Lanes/Services/README.md`). It is a Lake package of its own only when it brings a heavy
  dependency or needs its own release cadence.
- Note any non-obvious design or trade-off choices in the pull request description.

## What is reviewed by a person

A theorem says that code meets its spec, not that the spec says what was meant. So a person
reviews what proofs cannot: specs, unproved code (`TRUST.md`), the C, CI and infrastructure.
`.github/CODEOWNERS` names who. The rest is evidenced by proofs, model checks and
tests, which CI runs; a reviewer reads those for what they claim, not line by line.

## Agents

Contributions written by agents are welcome under the same rules and the same checks; most of
Lanes was written that way. The person who opens the pull request, or on whose behalf an agent
opens it, answers for it, and its specs and unproved code are reviewed by a person like any
other.

## Reporting

Bugs and proposals: the issue forms. Vulnerabilities, and theorems whose statement does not
mean what their docs say: privately, as `SECURITY.md` says. Conduct: `CODE_OF_CONDUCT.md`.
