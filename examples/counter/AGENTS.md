# counter

A [Lanes](https://github.com/tacitresearch/lanes) application. It needs elan and a C compiler to
build, and PostgreSQL to keep what it holds past its process.

```bash
lake build
lake test                                    # the model check, the proofs, the application in memory
LANES_POSTGRES=127.0.0.1:5432 lake test      # and the application on that PostgreSQL
lake test -- --json                          # as JSON: each result with its kind
lake exe check find                          # the search for a counterexample to the invariant, alone
lake exe counter --memory 8080              # run on the store in memory: the count ends with the process
PGHOST=... PGUSER=... PGDATABASE=... lake exe counter 8080   # run on PostgreSQL
```

Given neither `--memory` nor a database, the application refuses to start and says both.

## How the application is written

The application is a handler, a router and an invariant. The process keeps nothing: on
PostgreSQL the count is a row there, so instances share it and a restart loses nothing.

- **A request is one transaction.** `handler` is a pure function from a request to a `Txn`. The
  store runs it at `SERIALIZABLE` and runs it again after a conflict.
- **A request that only reads is a `Query`**, named in `queries`. A query has no write, so the
  store runs it `READ ONLY` and no proof of an invariant has a case for it. A transaction that
  also writes reads through `current.txn`.
- **The invariant is proved per transaction**: `preserves`, by `Preserves.of_queries`, then
  `txn_wp [handler, …]` and `grind` for each request that writes. `within_always` carries it to
  every database the store's model allows. Each headline theorem has a line in
  `Proofs/Axioms.lean`.
- **Each constructor of `Request` has a kind** (`Request.kind`). The metrics page counts calls,
  attempts, conflicts and outcomes by kind. A kind is a name of the application's, one of a
  few; a request's data stays out of it.
- **The router parses a request once** (`Web.router`), enforces auth/CSRF/body limits,
  attaches default HTML security headers, and answers three store outcomes: the handler's answer,
  a call that failed (nothing changed), and a call whose result is unknown (it may have
  committed). A request that a client may send again after an unknown result reads first, or
  carries a key the transaction remembers (`Keys.once`).
- **A handler that needs the time or a fresh id gives `txnAt` and `ids`.** `txnAt` takes the
  call's context (`Handler.Ctx`). A new row's id is `Handler.Ctx.id`, drawn from a sequence a
  migration creates; an id read from a row or a scan makes every writer conflict on it.
- **The tables are the declared ones.** At the start on PostgreSQL the application runs the
  migrations not yet run and refuses to start when the tables differ from `Counter.schema`; the
  store in memory runs `Counter.migrations`, the migrations as Lean sees them. A change to a
  table is a new file in `migrations/`, the same change to its `lanes_data` declaration, and a
  new `Db.Migration` whose obligation, from the old invariant to the new (`Migration.Keeps`), is
  searched in `Tests/Main.lean` and proved in `Proofs/Domain.lean`, and whose SQL `Tests/Main.lean`
  compares with its function on PostgreSQL (`firstCompared` does it for the first). A
  migration that ran may not change: an instance refuses to start on one whose text changed.

## Rules for agents

The rules are Lanes' own: see the `AGENTS.md` of the Lanes package this application requires (in
`.lake/packages/lanes` once Lake has fetched it, or
[on GitHub](https://github.com/tacitresearch/lanes/blob/main/AGENTS.md)), sections Design &
Architecture Principles, Code & Style, and Proofs & Verification. The ones every change here meets:

- Write or update the spec first, and model-check it before the implementation or a proof. Pair
  every `always` property with a `sometimes` witness.
- Before proving that the handler keeps an invariant, search for a counterexample to it:
  declare it in `searches` (`Tests/Main.lean`), and run `lake exe check find`. Add `--rows N` or
  `--work N` to change the bounds, and a name to run one search.
  - A counterexample is a database the invariant holds of, a request, and the clause its
    transaction breaks. The proof cannot succeed: strengthen the invariant or fix the handler.
  - A pass says no database of the candidate rows, request and context tried, within the
    bounds, breaks it. That is not a proof, and it says nothing of other rows.
  - A bound hit exits 2, and is not a pass. So does a run with `--rows` or `--work` below the
    bounds `searches` declares; a bound raised above them may pass.
- Encode invariants in types first, theorems second, runtime checks only at the router / edge
  boundary.
- Bound every table's growth, list and retry in its type or `Config`.
- Check a proof against the four places bugs hide beside one: a theorem weaker than its claim, a
  modelled world kinder than the real one, a seam with a catch-all, and a cost nothing measures.
- A transaction in a state its spec does not cover aborts (`Txn.abort`); it has no defensive
  fallback.
- Never leave `sorry` or `admit`; list every file with `partial`, `unsafe`, `axiom`, `extern` or
  `implemented_by` in `TRUSTED.md` with its line count.
- Code reads bare. A comment is for a *why* that a name, a type or a theorem cannot carry.
- Run `lake build && lake test && lake exe lanes lint` before claiming a task is done.
  `lake test` exits 0 only when every check explored its whole instance and the proofs build
  with no warning (a `sorry` is one); it exits 2 when a check passed but hit a bound, which is
  not a pass of the instance. A test that needs PostgreSQL prints `SKIPPED` without one and
  leaves the exit code 0; `LANES_REQUIRE=postgres` makes that a failure.

## Layout

Three top-level trust boundaries keep the production binary, offline proofs, and tests strictly
apart (see `docs/APP_LAYOUT.md` in Lanes):

- `Counter/Domain.lean`: the domain logic. Tables (`lanes_data`), queries, `Txn` handler,
  `queries`, `Request.kind`, and migrations. Pure: no IO, no HTML, and no theorems. When this
  grows past ~150 lines, extract `Counter/Schema.lean` and split into `Counter/Domain/*.lean`
  (composed with `Db.Program.combine`). Put background workers and outbox consumers in
  `Counter/Jobs.lean`.
- `Counter/Web.lean`: the HTTP edge. Typed `Http.Router`, auth scheme, HTML views, and `start`
  over any `Http.WebStore`. Split into `Counter/Web/{Auth,Layout,Views,Router}.lean` (using
  `Endpoint.mapLeft`/`mapRight` and `Router.mount`) and `Counter/Serve.lean` as routes grow; put
  external API clients in `Counter/Services/` and static CSS/JS in `assets/` (`include_str` +
  `[[input_dir]]` in `lakefile.toml`).
- `Proofs/Domain.lean` and `Proofs/Axioms.lean`: all theorems and their axiom gate, in a separate
  Lake library (`Proofs`). Split into `Proofs/{Invariants,Domain,Web}.lean` mirroring features,
  composing modular invariants with `Db.Preserves.sum` and `Db.Preserves.and`.
- `Tests/Main.lean`: `Db.checkModel`, counterexample search (`Find`), pure `Http.RouterLoopback`
  tests, proof axiom gate build, and live HTTP tests in memory and on PostgreSQL when
  `LANES_POSTGRES` names one. Split into `Tests/{Model,Web,Live}.lean` and `Tests/Fakes/` as the
  suite grows.
- `migrations/`: plain SQL, run once each, in the order of their names; `Counter.migrations`
  is each one in Lean.
- `Main.lean`: `main`, configured from the environment. It alone names the stores: the store in
  memory with `--memory` (`Db.Memory.Database`), else PostgreSQL (`Postgres.Database`). It
  refuses a `sqlite:` URL: to serve on SQLite, import `Lanes.Services.Sqlite` there and give
  `serve` a `Sqlite.Database.open path` (`Lanes/Services/README.md`).
- `Dockerfile`: multi-stage production container image building the binary and running `/healthz`.

Import DAG (enforced by `lanes lint`): `Schema` → `Domain` → `Jobs` / `Web` → `Serve` → `Main`.
Executable code imports `Lanes`, and only `Main.lean` and `Tests/` import `Lanes.Services.Postgres`.
Proof files live in `Proofs/` and import `Lanes.Semantics`; tests and fakes live in `Tests/` and
import `Lanes.Testing`. Neither `Main.lean` nor `Counter/` imports `Proofs/` or `Tests/`, so the
binary links no proof or test code and a broken proof does not stop the checks.
