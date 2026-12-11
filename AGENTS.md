# Working on Lanes

Lanes is a web framework, typed database layer, and verified runtime in Lean 4 (`README.md`,
`docs/ARCHITECTURE.md`, `docs/CLAIMS.md`, `TRUSTED.md`; fixable limits carry the `known-limit`
issue label). Rules enforced mechanically by types, `lanes lint` (`LanesCli/Lint.lean`,
`LanesCli/Layers.lean`), and `lanesReach` (`LanesReach/Graph.lean`) are not restated here — this
file covers workflow gates, design principles, non-obvious Lean/Lanes idioms, and proof discipline.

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
  `lake exe lanes lint`, and `lake exe lanesReach --names`. Whenever core APIs change, also build
  and test **every** package in `examples/*` (plus `lake exe lanesReach --app examples/<name>`)
  **and** build `bench/` (`lake build --wfail` in `bench/`). Never hand-edit line counts in
  `TRUSTED.md` or the rounded total in `README.md`; run `lake exe lanes lint --fix`.
- **After editing `LanesCli/templates/`:** (1) `lake build lanes`, (2) move `examples/counter`
  aside, run `lake exe lanes new counter --dir examples/counter --lanes-path ../..`, and restore
  its `lake-manifest.json`, (3) build, test, and run `lake exe lanesReach --app examples/counter`.
- **Test needs & bounds:** Missing tools/servers return `Testing.skip name need`; `LANES_REQUIRE`
  (comma-separated `Testing.Need` names or `all`) fails on required skips. Every blocking test sets
  its own deadline. Keep PR model checks small and complete (`Report.ok`; hitting a bound exits `2`,
  and `Report.passed` is only for checks named as bounded), while large/scale bounds live in
  `LanesTests/Large.lean` and `LanesTests/Bounds.lean` (`scripts/bounds.py` rejects unnamed bounds).
  Never move an over-budget check solely to nightly — shrink the PR version instead.
- **Lake cache, oracles, & HTTP tests:** Never edit `.lake/build` in place (hard-linked across
  checkouts; clean rebuild: remove `.lake/build` and run `LAKE_CACHE_DIR= lake build`). Update
  `lean-toolchain` in its own PR. Compare protocol/model changes via
  `lake exe lanesOracle --cases 100000` and `oracles/{moto,postgres,redis}/run.sh` (`--record`
  updates golden traces; `oracles/README.md`). Drive front ends purely via `Http.Loopback` and live
  processes via `Http.Client.fetch` — never hand-craft raw HTTP strings.
- **What `lanesReach` does not catch:** Dead branches inside a reached function, definitions named
  only in a reached function's type, proving a lesser helper when two run, an app theorem citing an
  unserved library definition, or prose whose identifier still exists after its behaviour changed.
  Advisory library sweep: `lake exe lanesReach --library [--unused | --public-roots]`, `--why`,
  `--subjects`.

## PR & CI Workflow

1. **Create a GitHub issue *first*:** Every PR starts line 1 of its description with `Closes #n`,
   `Fixes #n`, or `Part of #n` (`scripts/pr_issue.py` rejects PRs without an existing issue; list
   multiple as `Fixes #1, Fixes #2`).
2. **Declare renamed or replaced axiom gates:** Never drop a `#print axioms` gate from the base
   branch unless its old full name is listed under a `## Gates replaced` heading in the PR
   description (`scripts/gates_kept.py`).
3. **Sync docs in the same commit:** Update `docs/CLAIMS.md`, `known-limit` issues, `README.md`,
   and affected `docs/*.md` (checking code snippets, types, and argument orders!) in the same
   commit as code changes. Describe current state only (single source of truth, backticked paths).
4. **Wait for green CI before finishing:** After pushing or updating a PR, watch `gh pr checks`
   until every required CI job passes (and merge via the `main` merge queue when asked to land). Do
   not stop while CI is pending or failing. Use one git worktree per branch off `main` (stacked PRs
   via `gh stack rebase` only for 2–3 dependent layers; merge `main` rather than rebasing after a
   merge).

## Design & Architecture Principles

- **Settled decisions (reopen only with new evidence):** Process memory is volatile and deployment
  is stateless (`docs/DEPLOY.md`, `docs/LIVE.md`); instances share only the database; per-core
  event loops own sockets, gates, and pool connections on one thread while offloading blocking work;
  application logic is pure total `SERIALIZABLE` `DbM` transactions and pure `step` machines.
- **Functional core, imperative shell:** Write and model-check a small spec before implementing.
  Pure logic (`DbM`, `Router`, `step`) decides and returns effects as data; thin IO adapters and
  per-core loops only perform. Adapters parse wire bytes into typed requests once at the edge
  ("parse, don't validate") and decide no policy in IO. Bind C only for OS, timing, and crypto,
  keeping a Lean reference beside each binding.
- **Essential state in the DB, losable state in memory, crash-only recovery:** Specs, tables, and
  component state hold only what the problem requires (caches/indexes carry a theorem tying them to
  their source). Memory holds only state you can lose (caches, pools, watches, rate limits, socket
  state); anything durable, shared across replicas, or mentioned by an invariant updates in one
  atomic `TxnM` transaction with external side effects written to an outbox row in the same
  transaction. Every boot starts cold from durable rows.
- **Tiger Style — illegal states unrepresentable & everything bounded:** Use sum types carrying
  their own data (`Cores.Phase`, `Auth.Source`) and subtypes/`Fin` instead of boolean flags, magic
  `0`/`1` numbers, sentinel `""` for `Option`, unnamed 3+-tuples (`Auth.Verified`), or positional
  `Fin` pairing (`App.BoundWorker`). Pass one `structure Config` at startup. Bound every queue,
  map, retry, and batch in its type or `Config` with explicit limit behaviour (`503`/refuse/shed).
  Outbound calls carry an id, deadline, and endpoint idempotency or explicit repeat semantics.
- **Deep modules, one canonical way, every line earns its place:** Weigh library reach against
  code, proofs, trusted lines, and conceptual load (keep universal protocols and sharp primitives;
  leave vendor SaaS SDKs and large stdlib clones out; always consider the zero-line option; rewrite
  old code rather than layering workarounds). Delete replaced APIs and move their theorems in the
  same PR — never leave two parallel ways to write the same thing, and **every new `DbM`, router,
  or model combinator must ship with its `@[db_wp_simps]` or `*Sound` proof lemmas**. Derive
  `schema`, `liveTables` (`live table`), and Day-1 DDL (`Migration.ofSchema`) from the single
  `lanes_data schema` declaration; default uninhabited required adapters via `Empty.elim`.
- **Four structural review checks:** (1) Every type parameter has ≥2 production instances. (2) Every
  free monad has one interpreter, or a theorem tying its interpreters together. (3) Every model
  event is used by a theorem. (4) Every IO `Ref` or queue is a losable cache or `known-limit` issue.

## Code & Style

- **Inside `DbM`, `Router`, & `step`:** Total by default (structural recursion or `termination_by`),
  one top-level `match` with short per-constructor handlers (keep functions under ~70 lines),
  returning `Except` or a sum type and failing closed at boundaries.
- **Lean specifics:** Library files use `module`, `public import`, and `@[expose] public section`
  (mark definitions referencing private helpers `@[no_expose]`). Define schemas with
  `lanes_data schema` / `abbrev` so typeclass resolution sees `TableMap` fields. Scoped HTML
  (`open scoped Lanes.Html`) requires `<tag>` with **no space** after `<` (`a < b` is comparison);
  keep views and `main` on `import Lanes` so external tokens cannot collide. In `do` blocks,
  `(← action)` inside `a || b` / `a && b` executes unconditionally — bind first when
  short-circuiting matters. Keep hot single-thread state in an `IO.Ref` via `modifyGet`, and
  destructure state pairs by pattern (`let (a, b) := f x`), never `.1`/`.2` projections.
- **`lanes_data`:** Use only when deriving `ToJson, FromJson` (always paired; generates
  `LawfulJson`, `NonNullJson`, and `PlainJson` for `Jobs.Payload.json`; omits `null` fields),
  `Enum`, field-wise `LawfulBEq`, or `table` / `live table` (key fields first, columns in
  `Int64`/`ByteArray`/`String`/`Bool`/`Option`; `Lanes/Db/Columns.lean`). Unsupported: dependent
  fields, `extends`, indexed families, and derived JSON on recursive types.
- **Naming & comments:** Name things by what they are (never `Typed`/`New`/`Raw`/`2`), let
  namespaces carry context (`Postgres.Database`, not `PostgresDatabase`), `UpperCamelCase`
  types/`Prop`s, `lowerCamelCase` values, `snake_case` theorems (`subject_property`), suffixes `?`
  (`Option`), `_ms`/`_s`/`_bytes`, `_max`/`_min`, and `M` only on monad types/lifts (never on `DbM`
  actions or `Prop`s). Canonical terms: **command** (`Cmd` in `App.Spec`), **transaction** (`TxnM`)
  / **query** (`QueryM`), **store** (interface) vs **database** (engine), **route** vs **endpoint**,
  `Preserves` vs `Migration.Keeps`. Keep code bare: only a 1-line `/-! -/` module header,
  1-sentence invariant docstrings, and 1-line comments for upstream quirks, ordering hazards, or
  untyped measurement rules.

## Proofs & Verification

- **Search & model-check before proving:** Run `Find.Db` / `Find.Migration` (`lake exe check find`)
  and `Check.search` / `Check.live` on small bounds first (`Model.Refines.of_map`, `Model.FairRun`,
  `Model.LeadsTo`). Split invariants with >3 clauses into named `def`s.
- **Tactics & shared lemmas:** Discharge `QueryM`/`TxnM` goals with `DbM.wp_sound` / `db_wp`
  (`@[db_wp_simps]`) and lift via `App.Spec.invariant_sql`. Reuse `Lanes/Proof/List/`,
  `Lanes/Proof/{Utf8,ByteArray}.lean`, and `Lanes/Model/{Spec,Rpc}.lean`; extract helper lemmas past
  ~30 tactic lines.
- **Four places bugs hide beside passing proofs:** (1) Theorem weaker than its prose claim or
  incomplete invariant omitting a table (conclude about post-state, pair safety claims with
  positive behavioral theorems/witnesses, mentally or via `scripts/mutants.py` verify that deleting
  the working line breaks a gated theorem/test). (2) Model kinder than reality (keep faults/crashes
  on; admit unsolicited/error service replies; test at and one past bounds). (3) Non-exhaustive
  seams. (4) Unmeasured resource bounds.
