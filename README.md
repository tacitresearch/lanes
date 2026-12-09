# Lean on Lanes

**Build full-stack, formally verified software in Lean 4.**

Lean on Lanes is a web framework, typed database layer, and verified runtime for Lean 4. You write
your tables, `SERIALIZABLE` transactions, routes, and optional HTML views as pure Lean code; Lanes
runs them on a native per-core event-loop server backed by PostgreSQL, SQLite, or memory — with
outbox jobs, live-updating routes, auth, S3, and Redis built in. WebSocket routes are not in
v0.1; the WebSocket protocol ships as a proved library.

Because your application logic is pure and zero-IO, the **exact code you deploy** is type-checked,
tested with a counterexample finder (`Find.Typed`), explored by a model checker (`Check.search`), and
proved correct by Lean's kernel (`db_wp`). It is built for software that agents write faster than
people can review: invariants, authorization rules, and schema migrations are machine-checked
alongside the code that runs.

> Status: preparing for `0.1.0` (clean-slate v0.1 stack). Open work is tracked in GitHub issues;
> accepted design limits live in `docs/CLAIMS.md`.
> **Platform support:** Linux and macOS are primary platforms (full pure, PostgreSQL, SQLite, TLS,
> and Redis suites). **Windows (`wepoll`) is experimental**: it builds and passes pure tests plus a
> live HTTP/SSE smoke test in CI, while PostgreSQL, TLS, and SQLite live suites are tested on Linux
> and macOS.

## What it looks like

From `examples/counter` (`Counter/Domain.lean`, `Counter/Web.lean`, `Main.lean`, `Proofs/Domain.lean`):

```lean
-- 1. Schema, config, and pure SERIALIZABLE transaction (Counter/Domain.lean)
lanes_data structure Count where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson
  table counts key name

lanes_data schema CounterDb where
  counts : Rows counts   -- generates CounterDb.countsRef (typed table handle)

inductive CounterError where
  | outOfBounds (current : Int64) (limit : Int64)

structure Config where
  limit : Int64 := 1000

def readCount : QueryM CounterDb CounterError Count := do
  match ← CounterDb.countsRef.get "main" with
  | some c => return c
  | none => return { name := "main", value := 0 }

def incrementTxn (config : Config) : TxnM CounterDb CounterError Count := do
  let c ← readCount
  if c.value < config.limit then
    let next : Count := { name := "main", value := c.value + 1 }
    CounterDb.countsRef.upsert_ next
    return next
  else
    DbM.abort (.outOfBounds c.value config.limit)

lanes_data inductive Cmd : Type → Type where
  | increment : Cmd Count
  deriving CmdKind

def cmdHandler (config : Config) : CmdHandler CounterDb CounterError Cmd where
  run
    | .increment => incrementTxn config

def spec (config : Config) : App.Spec CounterDb CounterError Cmd where
  handler := cmdHandler config

abbrev Within (config : Config) (db : CounterDb) : Prop :=
  db.counts.Every fun c => 0 ≤ c.value.toInt ∧ c.value.toInt ≤ config.limit.toInt

-- 2. Typed HTTP edge with XSS-proved HTML and live region (Counter/Web.lean & Main.lean)
def CounterView (value : Int64) (error : Option String := none) : Html :=
  <>
    <p>{s!"Count: {value}"}</p>
    {error.map fun msg => <p class="error">{msg}</p>}
    <form route={Routes.increment} {Hx.target "#counter"} {Hx.swap .innerHTML}>
      <button type="submit">"Add one"</button>
    </form>
  </>

def main (args : List String) : IO UInt32 :=
  App.run
    { name := "counter", migrations, spec := spec {}, router := Web.router
      stores := [Postgres.App.backend, Sqlite.App.backend] }
    args

-- 3. Kernel proof over every transaction and SQL run (Proofs/Domain.lean)
theorem within_sql_always (config : Config) :
    (DbM.Store.sqlSpec (spec config).alphabet (Db.Db.empty CounterDb.schema)).Invariant
      (fun w => ∃ db : CounterDb, Tables.Rep db w.db ∧ Within config db) :=
  App.Spec.invariant_sql CounterDb.rep_empty first_keeps
    (.of_commands rfl rfl (cmd_preserves config))
```

Before you write a proof, `lake exe check find` searches for counterexamples across databases and
transactions in seconds. Change `<` to `≤` in `Counter/Domain.lean` and it prints the exact trace:

```
before:
  counts { name: "main", value: 2 }
step: increment, at 0 ms, ids []
after:
  * counts { name: "main", value: 3 }
broken: every count is within the limit
FAIL (check) every command keeps every count within the limit
```

## Architecture

A Lanes application is a **stateless native binary** with a hard boundary between a thin trusted IO
edge, pure verified application logic, and a durable database:

```
┌────────┐       ┌─────────────────────────────────┐       ┌──────────────┐
│        │ HTTP/ │          Lanes Process          │       │   Database   │
│ Client │ HTML/ │ ┌────────────┐   ┌────────────┐ │ TxnM /│  PostgreSQL  │
│Browser │◄─────►│ │ Trusted IO │◄─►│ Pure Core  │ │◄─────►│   / SQLite   │
│ or API │ JSON/ │ │ loop · TLS │   │ (zero IO)  │ │QueryM │ SERIALIZABLE │
│        │ SSE   │ │ gate · SSE │   │ Router     │ │       │  (retried)   │
└────────┘       │ │            │   │ HTML·proved│ │       └──────┬───────┘
                 │ └────────────┘   └────────────┘ │              │ outbox
                 └─────────────────────────────────┘              ▼
                          ┌────────────────────────┐       ┌──────────────┐
                          │   External Services    │◄──────┤ Outbox Worker│
                          │  HTTP · S3 · Redis     │       │ leases·keys  │
                          └────────────────────────┘       └──────────────┘
```

- **One `SERIALIZABLE` transaction, zero IO in logic:** Every write is one pure `TxnM` (`DbM`)
  over typed `lanes_data schema` tables (`TableMap`), retried automatically on serialization
  conflict with 1-RTT `DbM.both` pipelining and typed domain aborts (`Db.Outcome`). Because the
  middle column performs no IO and sees serialized database state, `Http.Loopback`, `Find.Typed`,
  `Check.search`, and Lean's kernel (`db_wp`, `App.Spec.invariant_sql`) all run the exact code
  that serves traffic.
- **Post-commit effects and stateless live UI:** External side effects (payments, emails, webhooks)
  are written as outbox job rows (`Lanes/Db/Jobs.lean`, `Lanes/Db/Lease.lean`) in the same
  transaction and executed with leases and idempotency keys. Live routes (`docs/LIVE.md`) broadcast
  commit footprints so watching browsers subscribe via stateless `POST /_lanes/live` handles and
  refetch over SSE (or compose with HTMX via `lanes:changed`) without per-tab server state.
- **Scales cleanly to any app shape:** Works for background workers, JSON APIs, SQLite tools, or
  full-stack web apps with typed HTML templates (`open scoped Lanes.Html`). Start with one
  `Domain.lean` and compose features as typed `QueryM`/`TxnM` modules with mounted
  `Http.SubRouter`s (`Router.mount`, `docs/APP_LAYOUT.md`).
- **Opt-in infrastructure protocols and clean library layers:** Core production libraries
  (`LanesLib` → `LanesRuntime` → `LanesDb` → `LanesWeb` → `Lanes`) pull in zero verification or test modules.
  Pure-Lean PostgreSQL wire protocol (one `Loop` engine, SCRAM-SHA-256, TLS,
  startup schema & index verification), SQLite, S3 (SigV4), Redis (RESP), OAuth 2.0 / OIDC,
  Argon2id passwords, and the WebSocket protocol library are opt-in — you only link what you import
  (`Lanes/Services/README.md`).

`docs/ARCHITECTURE.md` maps every package and how the layers fit.

## What is proved vs. trusted

Verification runs from fastest feedback to strongest guarantee:

1. **Type checker:** Refuses IO inside `TxnM`/`QueryM`, catches broken route links at compile
   time, and enforces exhaustive `match`es at protocol seams.
2. **Pure loopback (`Http.Loopback`):** Drives full HTTP/HTML/JSON/DB flows in memory
   with zero sockets and deterministic clocks.
3. **Counterexample finder, model checker, and DST (`Find.Typed`, `Find.Migration`, `Check.search`, `Check.live`, `Check.dstWithRole`):**
   Exhaustively tests transactions, migrations, and small state-machine interleavings (with lost
   commits, retries, and restarts), checks fair liveness (`Lasso`) on jobs workers, and runs
   seeded weighted/swarm deterministic simulation with verified trace shrinking
   (`Check.shrinkTrace`) on larger multi-job and combined-fault scenarios beyond BFS bounds.
4. **Kernel proofs (`db_wp`, `Lanes.Proofs`):** Proves invariants for *all* inputs, database
   sizes, and concurrent `SERIALIZABLE` SQL runs — gated in `LanesTests/Axioms/` to Lean's three
   standard axioms with zero `sorry`.

Every framework claim — with its theorem, check, test, and accepted limits — is one line in
`docs/CLAIMS.md`. In short:

- **Proved in Lanes itself:** Whole-program `DbM` SQL simulation and store-contract lifting
  (`DbM.runViaSql_eq_run`, `DbM.Store.invariant`, `DbM.Store.invariant_sql`,
  `Check.Service.refines_store`), outbox safety
  (`Lease.calls_claimed`, `Lease.claimedOnly_oncePerRun`, `Queue.claimM_deadLetters_poison`,
  `Keys.onceM_mismatch`), live-route bounded recheck liveness
  (`Live.recheck_notifies_within_interval`), HTML escaping and URL sanitization (`Html.lex_render`,
  `Html.safeUrl_scheme`), route round-trips and `Router` body/auth/authz/CSRF guards
  (`TypedRoute.match?_link`, `Router.decide_enforces_maxBody`, `Router.decide_requires_auth`,
  `Router.decide_enforces_csrf`, `Router.decide_enforces_authz`), HTTP wire parsing,
  bounded gate admission (`Gate.admit_bounded`, `Gate.receive_bounded`, `Gate.expire_bounded`),
  S3 multipart failure safety (`S3.Multipart.Flow.failed_makes_nothing`), OAuth single-use state
  (`Auth.Rows.OAuthStates.claimM_once`), signed/encrypted tokens, WebSocket framing, and
  model-checker safety & fair-liveness soundness (`Check.search_sound`, `Check.live_sound`).
- **Checked against oracles & mutants:** Parsers and service models are fuzzed and replayed against
  Go, Python, real PostgreSQL, Redis, SQLite, and Moto/S3 (`oracles/README.md`), and nightly
  mutation runs (`scripts/mutants.py`) verify claims catch injected bugs.
- **Trusted computing base:** The IO adapters, per-core event loop, unproved runtime state
  machines, and C bindings — about 14,000 lines as `lake exe lanes stats` prints it — plus
  PostgreSQL and SQLite matching their store models. Every trusted file, why it is trusted, and
  how it is tested is listed in `TRUSTED.md`.

## Performance

Measured on a 64-vCPU Linux machine (32 CPUs for the server, 16 for PostgreSQL 16.15, 16 for the
load generator, 256 connections, pool of 64; full methodology, 64-vCPU numbers, and v0.1
apples-to-apples tables in `bench/README.md`):

| Workload (`SERIALIZABLE`, 256 conns) | Lanes (32 loops) | Go (`net/http` + `pgxpool`) | Server CPU / req |
| --- | ---: | ---: | --- |
| DB reads (`lanes-db-read`) | **122,933 req/s** (11.0 cores) | 130,396 req/s (25.1 cores) | **89.3 µs** vs 192.3 µs (~2.2× less) |
| DB writes (`lanes-db-write`) | **32,024 req/s** (4.2 cores) | 32,552 req/s (8.1 cores) | **132.5 µs** vs 249.9 µs (~1.9× less) |
| Pure HTTP (`lanes-handler`) | **1,330,566 req/s** | 418,808 req/s | **23.8 µs** vs 50.8 µs (~2.1× less) |

On the clean-slate v0.1 stack (unified `Loop` PostgreSQL `Postgres.Wire`, prepared statements with
`BEGIN` pipelining, `DbM`, and `Router` via `Site.serve`, measured on 1 server CPU
against PostgreSQL 16.15 and Go 1.24.3 + `pgxpool`, 3 runs of 3 s, medians in `bench/README.md`),
Lanes cuts server context switches by **4–5×** (`0.3` vs `1.3` switches/req on reads, `0.4` vs
`2.0` on writes at 64 connections), reduces PostgreSQL CPU by **10%** on reads (`146.7` vs
`163.3 µs/req`), and retains **70–76%** throughput with live-route snapshot/announcement tracking
enabled (`lanes-db-read-live` / `lanes-db-write-live`, zero conflicts).

## Quick start

Prerequisites: [elan](https://github.com/leanprover/elan) (installs Lean 4 and Lake) and a C
compiler (`build-essential` on Linux, `xcode-select --install` on macOS). OpenSSL ships with Lean's
toolchain.

Create a Lean package, pin the matching toolchain from `lean-toolchain`, and require `lanes` in
`lakefile.toml`:

```bash
lake init my-app
cd my-app
```

Add Lanes to `lakefile.toml`:

```toml
[[require]]
name = "lanes"
git = "https://github.com/tacitresearch/lanes"
rev = "v0.0.4"
```

Then fetch Lanes and verify:

```bash
lake update
lake exe lanes lint
```

`lake update` fetches the full package — including `docs/APP_LAYOUT.md`, `AGENTS.md`, and
`examples/` — into `.lake/packages/lanes/`, so both people and coding agents have the layout,
rules, and `lake exe lanes lint` available immediately. Tagged releases ship prebuilt Lake build
archives (Linux, macOS, and Windows — Windows experimental) that Lake downloads automatically; on
untagged commits (or platforms without a prebuilt archive), the first build compiles Lanes from
source (~10 minutes on 4 cores; incremental builds take seconds, and Lake's local artifact cache
shares outputs across projects on the same machine).

To scaffold a full starter app with `App` / `Proofs` / `Tests` libraries, migrations, and a
Dockerfile directly from the dependency, run `lake exe lanes new my-app --dir ../my-app`.

### What to import

- `import Lanes` — lean production umbrella (`LanesLib` + `LanesRuntime` + `LanesDb` + `LanesWeb`): web framework,
  `Router`, `Http.Loopback`, HTML templates, typed `DbM` layer (zero verification or test
  code).
- `import Lanes.Services.Postgres` (or `Sqlite`, `S3`, `Redis`, `Oidc`) — opt-in infrastructure
  drivers (`Lanes/Services/README.md`).
- `import Lanes.Testing` — fakes, scripted browser, and `Find.Typed` / `Find.Migration`
  counterexample search (tests only).
- `import Lanes.Proofs` / `import Lanes.Semantics` — framework soundness theorems and model/checker
  semantics for proof files.

## Examples

Each example in `examples/` is a standalone Lake package (see `examples/README.md` for reading
order):

| Example | What it shows |
| --- | --- |
| `examples/counter` | Minimal starter: `lanes_data schema`, `QueryM`/`TxnM`, one command type run by router, store and proofs, `Check.Service.model` check, `Find.Typed`, `db_wp` & `App.Spec.invariant_sql` proof, `Http.Router` HTML edge with live updates |
| `examples/site` | Store-less site (`App.Spec.unit`, `Db.Choice.none`): typed routes, `Lanes.Html`, static CSS, AEAD encrypted session-cookie preferences (`Auth.box`), and `--export` static HTML export with zero database |
| `examples/chat` | Live-updating room: immediate read-your-writes `DbM` transactions, keyset pagination, full-SSR `data-lanes-live` across multiple instances |
| `examples/payments` | Transactional outbox charging Stripe at most once (`Jobs`, `Keys.onceM` payload mismatch, `onEnd` hook, scheduled jobs, `--worker-only` & sealed `App.withStore` `cli` modes), proved against a payment model |
| `examples/rookery` | Flagship social network: mounted browser HTML + `live.js` timeline & JSON bot API `Http.SubRouter`s, Argon2id, CSRF, rate limits, and proved invariants on PostgreSQL |

Run any example with `lake build && lake test` (or `../../scripts/with-postgres lake test` from
inside its directory to run its live PostgreSQL tests).

## Further reading

- `docs/ARCHITECTURE.md` — execution model and package map
- `docs/APP_LAYOUT.md` — recommended directory layout and modular composition
- `docs/CLAIMS.md` — every proved claim, check, test, and accepted limit
- `TRUSTED.md` — every trusted IO, C, and macro file with line counts and gaps
- `docs/DEPLOY.md`, `docs/LIVE.md`, `docs/RELEASING.md` — deployment, live routes, and releases
- `docs/api/README.md` — building the doc-gen4 API reference
- `AGENTS.md`, `CONTRIBUTING.md`, `SECURITY.md` — engineering rules, contributing, and security

### Developing Lanes

```bash
lake build --wfail
lake test            # unit, integration, and live tests
lake exe lanesCheck  # larger model checks and scale checks
lake exe lanes lint  # sorry, trusted-size, layering, links, claims, seams, oracles
```

## License

Apache 2.0. See `LICENSE`.
