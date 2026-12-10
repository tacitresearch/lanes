# Working on Lanes

Lanes is a web framework, typed database layer, and verified runtime in Lean 4 (`README.md`,
`docs/ARCHITECTURE.md`, `docs/CLAIMS.md`, `TRUSTED.md`; fixable limits carry the `known-limit`
issue label). Rules enforced mechanically by types, `lanes lint` (`LanesCli/Lint.lean`,
`LanesCli/Layers.lean`), and `lanesReach` (`LanesReach/Graph.lean`) are not repeated here — this
file holds only commands, non-obvious Lean/Lanes idioms, and judgment calls automated checks cannot
decide.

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

- Run `lake build --wfail`, `lake test`, `lake exe lanesCheck`, `lake exe lanes lint`, and
  `lake exe lanesReach --names` (plus `lanesReach --app` on any touched example) before finishing.
  Never hand-edit line counts in `TRUSTED.md` or the rounded total in `README.md`; run
  `lake exe lanes lint --fix`.
- **Test needs & bounds:** Missing tools/servers return `Testing.skip name need`; `LANES_REQUIRE`
  (comma-separated `Testing.Need` names or `all`) fails on required skips. Every blocking test sets
  its own deadline. Keep PR model checks small and complete (`Report.ok`; hitting a bound exits `2`,
  and `Report.passed` is only for checks named as bounded), while large/scale bounds live in
  `LanesTests/Large.lean` and `LanesTests/Bounds.lean` (`scripts/bounds.py` rejects unnamed bounds).
  Never move an over-budget check solely to nightly — shrink the PR version instead.
- **Lake cache & templates:** Never edit `.lake/build` in place (hard-linked across checkouts; clean
  rebuild: remove `.lake/build` and run `LAKE_CACHE_DIR= lake build`). Declare every `include_str`
  target via `input_file`/`input_dir` in `lakefile.lean`. Update `lean-toolchain` in its own PR.
  After editing `LanesCli/templates/`: (1) `lake build lanes`, (2) move `examples/counter` aside,
  run `lake exe lanes new counter --dir examples/counter --lanes-path ../..`, and restore its
  `lake-manifest.json`, (3) build, test, and `lanesReach --app examples/counter`.
- **Oracles & front-end tests:** Compare protocol/model changes via
  `lake exe lanesOracle --cases 100000` and `oracles/{moto,postgres,redis}/run.sh` (`--record`
  updates golden traces; `oracles/README.md`). Test front ends purely via `Http.Loopback` and live
  processes via `Http.Client.fetch` — never hand-craft raw HTTP strings.
- **What `lanesReach` does not catch:** Dead branches inside a reached function, definitions named
  only in a reached function's type, proving a lesser helper when two run, an app theorem citing an
  unserved library definition, or prose whose identifier still exists after its behaviour changed.
  Advisory library sweep: `lake exe lanesReach --library [--unused | --public-roots]`, `--why`,
  `--subjects`.

## Design & Architecture Principles

- **Settled decisions (reopen only with new evidence):** Process memory is volatile and deployment
  is stateless (`docs/DEPLOY.md`, `docs/LIVE.md`); instances share only the database; per-core
  event loops own sockets, gates, and pool connections on one thread while offloading blocking work;
  application logic is pure total `SERIALIZABLE` `DbM` transactions and pure `step` machines.
- **Essential state in the DB, losable state in memory:** Tables, specs, and component state hold
  only what the problem requires (caches/indexes carry a theorem tying them to their source).
  Memory holds only state you can lose (caches, pools, watches, rate limits, socket state); anything
  durable, shared across replicas, or mentioned by an invariant lives in one atomic `TxnM`
  transaction with external side effects written to an outbox row in the same transaction. Every
  boot is crash-only from durable rows.
- **Pure core decides, thin IO shell performs:** Write and model-check a small spec before
  implementing. Keep values apart from identity and decision apart from IO: adapters turn wire bytes
  into typed data once at the edge ("parse, don't validate") and perform effects without deciding
  policy. Bind C only for OS, timing, and crypto, with a Lean reference beside each binding.
- **Explicit bounds, options, & end-to-end ids:** Pass one `structure Config` at startup (no global
  or env lookups in logic). Bound every queue, map, retry, and batch in its type or `Config` with
  specified limit behaviour (`503`/refuse/shed). Outbound requests carry an id and deadline, with
  idempotency or explicit repeat semantics at the endpoints.
- **Weigh reach against total cost:** Judge every library addition by what it enables against its
  code, proofs, trusted lines, and conceptual load (keep universal protocols and sharp primitives;
  leave vendor SaaS SDKs and large stdlib clones out). Always consider the zero-line option, and
  rewrite old code to fit the right design rather than layering workarounds or twin replacements.
- **Four structural review checks:** (1) Every type parameter has ≥2 production instances. (2) Every
  free monad has one interpreter, or a theorem tying its interpreters together. (3) Every model
  event is used by a theorem. (4) Every IO `Ref` or queue is a losable cache or `known-limit` issue.

## Code & Style

- **Types & APIs:** Make illegal states unrepresentable with sum types (`Cores.Phase`,
  `Auth.Source`) and subtypes/`Fin` — never boolean flags, magic `0`/`1` numbers, sentinel `""` for
  `Option`, unnamed 3+-tuples (`Auth.Verified`), or positional `Fin` pairing (`App.BoundWorker`).
  Derive `schema`, `liveTables` (`live table`), and Day-1 DDL (`Migration.ofSchema`) from the single
  `lanes_data schema` (`abbrev` so typeclass resolution sees `TableMap` fields) rather than
  restating them. Default uninhabited required adapters via `Empty.elim`, never `pure .unknown`.
- **Inside `DbM`, `Router`, & `step`:** Total by default (structural recursion or `termination_by`),
  one top-level `match` with short per-constructor handlers (keep functions under ~70 lines),
  returning `Except` or a sum type and failing closed at boundaries (`assert!` only at untrusted
  adapter edges).
- **Lean specifics:** Library modules start with `module`, `public import`, and
  `@[expose] public section` (mark definitions referencing private helpers `@[no_expose]`). Scoped
  HTML (`open scoped Lanes.Html`) requires `<tag>` with **no space** after `<` (`a < b` is
  comparison); keep views and `main` on `import Lanes` so external tokens cannot collide. In `do`
  blocks, `(← action)` inside `a || b` / `a && b` executes unconditionally — bind first when
  short-circuiting matters. Keep hot single-thread state in an `IO.Ref` via `modifyGet`, and
  destructure state pairs by pattern (`let (a, b) := f x`), never `.1`/`.2` projections.
- **`lanes_data`:** Use only when deriving `ToJson, FromJson` (always paired; generates
  `LawfulJson`, `NonNullJson`, and `PlainJson` for `Jobs.Payload.json`; omits `null` fields),
  `Enum`, field-wise `LawfulBEq`, or `table` / `live table` (key fields first, columns in
  `Int64`/`ByteArray`/`String`/`Bool`/`Option`; `Lanes/Db/Columns.lean`). Does not support dependent
  fields, `extends`, indexed families, or derived JSON on recursive types.
- **Naming & comments:** Name things by what they are (never `Typed`/`New`/`Raw`/`2`), let
  namespaces carry context (`Postgres.Database`, not `PostgresDatabase`), `UpperCamelCase`
  types/`Prop`s, `lowerCamelCase` values, `snake_case` theorems (`subject_property`), suffixes `?`
  (`Option`), `_ms`/`_s`/`_bytes`, `_max`/`_min`, and `M` only on monad types/lifts (never on `DbM`
  actions or `Prop`s). Canonical terms: **command** (`Cmd` in `App.Spec`), **transaction** (`TxnM`)
  / **query** (`QueryM`), **store** (interface) vs **database** (engine), **route** vs **endpoint**,
  `Preserves` vs `Migration.Keeps`. Keep code bare: keep only a 1-line `/-! -/` module header,
  1-sentence invariant docstrings, and 1-line comments for upstream quirks, ordering hazards, or
  untyped measurement rules.

## Proofs & Verification

- **Search & model-check before proving:** Run `Find.Db` / `Find.Migration` (`lake exe check find`)
  and `Check.search` / `Check.live` on small bounds first, pairing every `always` invariant with a
  `sometimes` reachability witness (`Model.Refines.of_map`, `Model.FairRun`, `Model.LeadsTo`). Split
  invariants with >3 clauses into named `def`s.
- **Tactics & shared lemmas:** Discharge `QueryM`/`TxnM` goals with `DbM.wp_sound` / `db_wp`
  (`@[db_wp_simps]`) and lift via `App.Spec.invariant_sql`. Reuse `Lanes/Proof/List/`,
  `Lanes/Proof/{Utf8,ByteArray}.lean`, and `Lanes/Model/{Spec,Rpc}.lean`; extract helper lemmas past
  ~30 tactic lines.
- **Four places bugs hide beside passing proofs:** (1) Theorem statement weaker than its prose claim
  (conclude about post-state, pair negative claims with positive witnesses, mentally or via
  `scripts/mutants.py` check that deleting the working line breaks a gated theorem/test). (2) Model
  kinder than reality (keep faults/crashes on; admit unsolicited/error service replies; test at and
  one past bounds). (3) Non-exhaustive seams. (4) Unmeasured resource bounds.
- **Branches, gates, & docs:** Use one git worktree per branch off `main` (stacked PRs via
  `gh stack rebase` only for 2–3 dependent layers; start PR bodies with `Fixes #n` or `Part of #n`;
  merge `main` rather than rebasing after a merge). Delete replaced code and move its theorems in
  the same PR; list any intentionally replaced `#print axioms` gate under `Gates replaced`
  (`scripts/gates_kept.py`). Update `docs/CLAIMS.md`, `known-limit` issues, and current-state docs
  in the same commit as code changes (single source of truth, exact backticked paths, crisp bullets).
