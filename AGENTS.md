# Working on Lanes

Lanes is a web framework, typed database layer, and verified runtime in Lean 4 (`README.md`,
`docs/ARCHITECTURE.md`, `docs/CLAIMS.md`, `TRUSTED.md`; fixable limits carry the `known-limit`
issue label). Rules enforced mechanically by types, `lanes lint` (`LanesCli/Lint.lean`,
`LanesCli/Layers.lean`), and `lanesReach` (`LanesReach/Graph.lean`) are omitted here.

## Build & Checks

```bash
lake build --wfail                         # library, warnings as errors
lake test                                  # pure + live runtime tests (~2 min; scripts/with-postgres lake test adds PG)
lake exe lanesCheck                        # model checks, random runs, scale checks (~20 s; run once, not in a loop)
lake exe lanes lint                        # static checks + generated counts (--fix updates TRUSTED.md & README.md)
lake exe lanesReach --names                # verify backticked dotted names in docs (~1 s)
lake exe lanesReach --app examples/<name>  # proved-runs, unproved-spec, and write-bypass gate on a built example
scripts/lean-goals --daemon FILE LINE[:COL] # millisecond LSP diagnostics & proof goals (--reopen after import edits, --stop)
```

- **Before calling a task done:** Run `lake build --wfail`, `lake test`, `lake exe lanesCheck`,
  `lake exe lanes lint`, and `lake exe lanesReach --names`. When core APIs change, also build and
  test every package in `examples/*` (plus `lake exe lanesReach --app examples/<name>`) **and**
  build `bench/` (`lake build --wfail` in `bench/`). Run `lake exe lanes lint --fix` to update
  `TRUSTED.md` line counts — never edit them or `.lake/build` by hand.
- **Templates, oracles, & HTTP tests:** After editing `LanesCli/templates/`, run `lake build lanes`,
  regenerate `examples/counter` (`lake exe lanes new counter --dir examples/counter --lanes-path ../..`,
  restoring `lake-manifest.json`), and build/test/`lanesReach --app examples/counter`. Check
  protocol/model changes against `oracles/README.md` (`lake exe lanesOracle`, `oracles/*/run.sh`).
  Test front ends via `Http.Loopback` and live servers via `Http.Client.fetch` — never hand-craft
  raw HTTP strings.

## PR & CI Workflow

1. **Create a GitHub issue *first*:** Line 1 of every PR description must start with `Closes #n`,
   `Fixes #n`, or `Part of #n` (`scripts/pr_issue.py`; multiple as `Fixes #1, Fixes #2`).
2. **Declare renamed or replaced axiom gates:** List any renamed or replaced `#print axioms` gate
   from `main` under a `## Gates replaced` heading in the PR description (`scripts/gates_kept.py`).
3. **Sync docs in the same commit:** Update `docs/CLAIMS.md`, `known-limit` issues, `README.md`,
   and affected `docs/*.md` (checking code snippets, types, and argument orders; current state only).
4. **Wait for green CI:** Watch `gh pr checks` until every required CI job passes before finishing
   (and merge via the `main` merge queue when asked to land). Use one branch/worktree per change off
   `main`.

## Design & Architecture Principles

- **Functional core, imperative shell:** Write and model-check a small spec before implementing.
  Pure total logic (`DbM`, `Router`, `step`) decides and returns effects as data; thin IO adapters
  and per-core loops only perform. Parse wire bytes into typed requests once at the edge ("parse,
  don't validate") and decide no policy in IO.
- **Essential state durable, losable state in memory, crash-only recovery:** Specs and tables hold
  only what the problem requires. Process memory holds only state you can lose (caches, pools,
  watches, rate limits, socket state); anything durable, shared across replicas, or mentioned by an
  invariant lives in the database (one atomic `SERIALIZABLE` `TxnM` transaction, with external side
  effects written to an outbox row in the same transaction) or authenticated client tokens. Every
  boot starts cold.
- **Tiger Style — illegal states unrepresentable & everything bounded:** Use sum types carrying
  their own data and subtypes/`Fin` instead of boolean flags, sentinel strings for `Option`, or
  positional tuples/tables. Pass one `structure Config` at startup. Bound every queue, map, retry,
  and batch in its type or `Config` with explicit limit behaviour (`503`/refuse/shed). Outbound
  calls carry an id, deadline, and endpoint idempotency or explicit repeat semantics.
- **Deep modules, one canonical way, every line earns its place:** Weigh library reach against
  code, proofs, trusted lines, and conceptual load (always consider the zero-line option; rewrite
  old code rather than layering workarounds). Delete replaced APIs and move their theorems in the
  same PR — never leave two parallel ways to write the same thing, and **every new `DbM`, router,
  or model combinator must ship with its `@[db_wp_simps]` or `*Sound` proof lemmas**.

## Silent Lean Traps & Proof Discipline

- **Lean traps:** Keep `DbM`, `Router`, and `step` functions total (`termination_by`) with one
  top-level `match` and `Except`/sum-type errors failing closed. Scoped HTML
  (`open scoped Lanes.Html`) requires `<tag>` with **no space** after `<` (`a < b` is comparison);
  keep views and `main` on `import Lanes`. In `do` blocks, `(← action)` inside `a || b` / `a && b`
  executes **eagerly** before short-circuiting — bind first whenever the right side has effects.
- **Prove mechanically, search first:** Run `Find.Db` / `Find.Migration` (`lake exe check find`)
  and `Check.search` / `Check.live` on small bounds before proving. Split invariants with >3 clauses
  into named `def`s, discharge `QueryM`/`TxnM` goals with `db_wp` (`@[db_wp_simps]`), and lift via
  `App.Spec.invariant_sql`, extracting helper lemmas past ~30 tactic lines.
- **Two semantic traps linters cannot catch:** (1) *Spec weaker than its prose claim* — omitting a
  table from an isolation invariant, proving only return values instead of post-state, or proving
  safety without a positive behavioural theorem/witness (deleting the working line must break a
  gated theorem or test). (2) *Model kinder than reality* — keep faults/crashes on, admit
  unsolicited/error external replies, and test at and one past bounds.
