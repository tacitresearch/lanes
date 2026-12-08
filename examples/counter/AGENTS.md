# counter

A [Lanes](https://github.com/tacitresearch/lanes) application built on the v0.1 stack (`DbM`,
`lanes_data schema`, `DbRouter`, and on-loop `Site.serve`).

```bash
lake build --wfail
lake test                                    # model check, Find.Typed, Loopback, proofs, Memory & SQLite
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
  typed domain errors (`CounterError`), pure `QueryM` / `TxnM` operations (`readCount`,
  `incrementTxn`), the commands the store runs (`Cmd`, `cmdHandler`), and the `Within` invariant.
  Pure: no IO, no HTTP/HTML, no theorems.
- **`Counter/Web.lean`**: typed `DbRouter` (`TypedRoute`, `DbSubRouter`, `AuthScheme`) whose
  routes issue `Cmd`s, HTML views with `<form route={...}>`, `Hx.*`, and a live region
  (`live={...}` / `data-lanes-live`), served directly on per-core event loops via `Http.Site.serve`
  over any `Db.Store`.
- **`Main.lean`**: calls `Lanes.App.run` on `spec` (everything the application writes with),
  with independent `Postgres.App.backend` and `Sqlite.App.backend`, reading environment config
  once (`Environment.load`), verifying `CounterDb.schema` before listening, and wiring `/readyz`,
  `/healthz`, `/metrics`, and `/_lanes/live`.
- **`Proofs/Domain.lean` & `Proofs/Axioms.lean`**: the application as `Check.Service.model` runs
  it (`service`: requests through `Web.router`), the model check's `properties`, and the theorems:
  `cmd_preserves` (`db_wp`), `within_always` (every state of `service`), `within_sql_always`
  (every SQL run of every transaction of `spec`, `App.Spec.invariant_sql`), and
  `Web.router_enforces_csrf`, gated on Lean's three standard axioms. A route can only write
  through `cmdHandler`, and the application only through `spec`, so what is proved is what runs.
- **`Tests/Main.lean`**: the model check of `service` with faults, `Find.Typed` counterexample
  search, pure `Http.Loopback` tests, proof axiom gate build, and live `Site.serve`
  tests on Memory, SQLite, and PostgreSQL (including a 2-instance stateless live query test
  sharing only PostgreSQL and `Live.Options.keys`).

## Rules for agents

- Follow the Lanes package `AGENTS.md` (Design & Architecture Principles, Code & Style, Proofs &
  Verification).
- Keep serving code (`Counter/`, `Main.lean`) on `import Lanes` (plus service clients in
  `Main.lean` only). Put proofs in `Proofs/` (`import Lanes.Proofs`) and tests in `Tests/`
  (`import Lanes.Testing`) so the serving binary links zero verification or test modules.
- Add a write as a `Cmd` constructor and a `cmdHandler` case, then model-check (`lake test`) and
  search for counterexamples (`lake exe check find`) before proving; never leave `sorry` or
  unlisted trusted code (`TRUSTED.md`).
- Run `lake build --wfail && lake test && lake exe lanes lint` before calling a task done.
