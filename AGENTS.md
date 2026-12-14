# Working on Lanes

Lanes is a web framework, typed database layer, and verified runtime in Lean 4 (`README.md`,
`TRUST.md`; fixable limits carry the `known-limit` issue label). Rules enforced
mechanically by types, `lanes lint`, and `lanesReach` are omitted here.

## Build & Checks

```bash
lake build --wfail                         # library, warnings as errors
lake test                                  # pure + live runtime tests (~2 min; scripts/with-postgres lake test adds PG)
lake exe lanesCheck                        # model checks, random runs, scale checks (~20 s; run once, not in a loop)
lake exe lanes lint                        # static checks + generated counts (--fix updates TRUST.md & README.md)
lake exe lanesReach --names                # verify backticked dotted names in docs (~1 s)
lake exe lanesReach --app examples/<name>  # proved-runs, unproved-writes, write-bypass, unkept-migration, unwitnessed-command, undocumented-gate, stale-receipt, and stale-env-example gate on a built example (--receipt --write updates its SPEC.md)
python3 scripts/app_mutants.py [example]   # mutate an example's commands: its proofs must stop building (~5 min, ~3 with --jobs 4; run after changing an example's app code or theorems)
python3 -m unittest discover -s scripts -p 'test_*.py'  # tests of scripts/ (~4 s): each mutant is an exact source line of an example, so an edited line needs its entry in scripts/app_mutants.py updated
scripts/lean-goals --daemon FILE LINE[:COL] # millisecond LSP diagnostics & proof goals (--reopen after import edits, --stop)
```

- **Before calling a task done:** Run `lake build --wfail`, `lake test`, `lake exe lanesCheck`,
  `lake exe lanes lint`, `lake exe lanesReach --names`, and the tests of `scripts/`. When core APIs
  change, also build and test every package in `examples/*` (plus
  `lake exe lanesReach --app examples/<name>`; a plain `lake test` skips a test whose server or
  command is not there, so for the PostgreSQL tests run
  `LANES_REQUIRE=postgres ../../scripts/with-postgres lake test`) **and** build `bench/` (`lake build --wfail` in
  `bench/`). Run `lake exe lanes lint --fix` to update
  `TRUST.md` line counts — never edit them or `.lake/build` by hand.
- **Templates, oracles, & HTTP tests:** After editing the `lanes new` project templates, run
  `lake build lanes`, regenerate `examples/counter` (`lake exe lanes new counter --dir examples/counter --lanes-path ../..`,
  restoring `lake-manifest.json`), and build, test, and run `lanesReach --app examples/counter`.
  When its receipt changed, write it (`--receipt --write`) and copy it back into the template:
  `sed -e 's/Counter/{{Name}}/g' -e 's/counter/{{name}}/g' examples/counter/SPEC.md > LanesCli/templates/app/SPEC.md.tmpl`.
  Check protocol/model changes against the external reference oracles (`lake exe lanesOracle`).
  Test front ends via the in-memory loopback harness and live servers via the typed HTTP client —
  never hand-craft raw HTTP strings.

## PR & CI Workflow

1. **Create a GitHub issue *first*:** Line 1 of every PR description must start with `Closes #n`,
   `Fixes #n`, or `Part of #n` (multiple as `Fixes #1, Fixes #2`).
2. **Declare renamed or replaced axiom gates:** List any renamed or replaced `#print axioms` gate
   from `main` under a `## Gates replaced` heading in the PR description.
3. **Sync docs in the same commit:** Update `TRUST.md`, `known-limit` issues, `README.md`,
   and affected `docs/*.md` (checking code snippets, types, and argument orders; current state only).
4. **Wait for green CI:** Watch `gh pr checks` until every required CI job passes before finishing
   (and merge via the `main` merge queue when asked to land). Use one branch/worktree per change off
   `main`.

## Design & Architecture Principles

- **Functional core, imperative shell:** Write and model-check a small spec before implementing.
  Pure total logic decides and returns effects as data; thin IO adapters and event loops only
  perform. Parse wire bytes into typed requests once at the edge ("parse, don't validate") and
  decide no policy in IO.
- **Essential state durable, losable state in memory, crash-only recovery:** Specs and tables hold
  only what the problem requires. Process memory holds only state you can lose (caches, pools,
  watches, rate limits, socket state); anything durable, shared across replicas, or mentioned by an
  invariant lives in the database (one atomic `SERIALIZABLE` transaction, with external side
  effects written to an outbox row in the same transaction) or authenticated client tokens. Every
  boot starts cold.
- **Tiger Style — illegal states unrepresentable & everything bounded:** Use sum types carrying
  their own data and subtypes/`Fin` instead of boolean flags, sentinel strings for `Option`, or
  positional tuples/tables. Pass one typed config record at startup. Bound every queue, map, retry,
  and batch in its type or config with explicit limit behaviour (`503`/refuse/shed). Outbound calls
  carry an id, deadline, and endpoint idempotency or explicit repeat semantics.
- **Deep modules, one canonical way, every line earns its place:** Weigh library reach against
  code, proofs, unproved lines, and conceptual load (always consider the zero-line option; rewrite
  old code rather than layering workarounds). Delete replaced APIs and move their theorems in the
  same PR — never leave two parallel ways to write the same thing, and **every new database,
  router, or model combinator must ship with its weakest-precondition simp lemmas and soundness
  theorems**. A library feature no example uses is not thereby dead: judge it by its reach
  downstream, not by example coverage.

## Silent Lean Traps & Proof Discipline

- **Lean traps:** Keep pure core functions total (`termination_by`) with one top-level `match` and
  `Except`/sum-type errors failing closed. Scoped HTML syntax requires `<tag>` with **no space**
  after `<` (`a < b` is comparison). In `do` blocks, `(← action)` inside `a || b` / `a && b`
  executes **eagerly** before short-circuiting — bind first whenever the right side has effects.
- **Prove mechanically, search first:** Run bounded counterexample search and model checking on
  small instances before proving — refuting a false invariant takes milliseconds, while debugging a
  stuck proof wastes turns. Split invariants with >3 clauses into named `def`s, discharge
  transaction goals via weakest-precondition tactics rather than unfolding internals by hand, and
  extract helper lemmas past ~30 tactic lines.
- **Two semantic traps linters cannot catch:** (1) *Spec weaker than its prose claim* — omitting a
  table from an isolation invariant, proving only return values instead of post-state, or proving
  safety without a positive behavioural theorem/witness (deleting the working line must break a
  gated theorem or test). (2) *Model kinder than reality* — keep faults/crashes on, admit
  unsolicited/error external replies, and test at and one past bounds.
