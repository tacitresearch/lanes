# counter

A [Lanes](https://github.com/tacitresearch/lanes) application built on the v0.1 stack (`DbM`,
`lanes_data schema`, `EffectRouter`, and on-loop `App.serveEffect`).

```bash
lake build --wfail
lake test                                    # Find.Typed, EffectRouter.Loopback, proofs, Memory & SQLite
LANES_POSTGRES=127.0.0.1:5432 lake test      # also runs PostgreSQL + 2-instance stateless live test
lake test -- --json                          # JSON report
lake exe check find                          # typed counterexample search alone
lake exe counter --memory 8080              # run in memory (ephemeral)
DATABASE_URL=sqlite:app.db lake exe counter 8080            # run on SQLite
PGHOST=... PGUSER=... PGDATABASE=... lake exe counter 8080  # run on PostgreSQL
```

Given neither `--memory` nor a database (`DATABASE_URL` or `PG*`), the application refuses to start.

## Architecture

- **`Counter/Domain.lean`**: typed tables (`lanes_data structure`), schema (`lanes_data schema CounterDb`),
  schema-generated PostgreSQL and SQLite DDL (`CounterDb.postgresDdl` / `CounterDb.sqliteDdl`),
  typed domain errors (`CounterError`), pure `QueryME` / `TxnME` operations (`readCount`,
  `incrementTxn`), and the `Within` invariant. Pure: no IO, no HTTP/HTML, no theorems.
- **`Counter/Web.lean`**: typed `EffectRouter` (`TypedRoute`, `SubRouter`, `AuthScheme`), HTML
  views with `Form.form`, `Hx.*`, and a live region (`Hx.liveRegion` / `data-lanes-live`), served
  directly on per-core event loops via `Http.App.serveEffect` over any `EffectBackend`.
- **`Main.lean`**: reads environment config once (`Environment.load`), verifies `CounterDb.schema`
  before listening, and wires `--memory`, `sqlite:`, or PostgreSQL (`effectBackendTxnME`) with
  `/readyz`, `/healthz`, `/metrics`, and `/_lanes/live`.
- **`Proofs/Domain.lean` & `Proofs/Axioms.lean`**: `db_wp` preservation (`preserves`),
  what SQL commits keeps the invariant (`op_runViaSql_preserves` via `DbM.run_of_runViaSql_ok`), all-runs
  store preservation (`within_always`), and `EffectRouterSound` security proofs
  (`router_enforces_csrf`, `router_method_not_allowed`), gated on Lean's three standard axioms.
- **`Tests/Main.lean`**: `Find.Typed` counterexample search, pure `EffectRouter.Loopback` tests,
  proof axiom gate build, and live `App.serveEffect` tests on Memory, SQLite, and PostgreSQL
  (including a 2-instance stateless live query test sharing only PostgreSQL and `Live.Options.keys`).

## Rules for agents

- Follow the Lanes package `AGENTS.md` (Design & Architecture Principles, Code & Style, Proofs &
  Verification).
- Keep serving code (`Counter/`, `Main.lean`) on `import Lanes` (plus service clients in
  `Main.lean` only). Put proofs in `Proofs/` (`import Lanes.Proofs`) and tests in `Tests/`
  (`import Lanes.Testing`) so the serving binary links zero verification or test modules.
- Search for counterexamples (`lake exe check find`) before proving; never leave `sorry` or
  unlisted trusted code (`TRUSTED.md`).
- Run `lake build --wfail && lake test && lake exe lanes lint` before calling a task done.
