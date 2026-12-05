# Lean on Lanes

**Build full-stack, formally verified software in Lean 4.**

Lean on Lanes is a web framework, typed database layer, and verified runtime for Lean 4. You write
your tables, `SERIALIZABLE` transactions, routes, and optional HTML views as pure Lean code; Lanes
runs them on a native per-core event-loop server backed by PostgreSQL, SQLite, or memory — with
outbox jobs, live-updating routes, auth, WebSockets, S3, and Redis built in.

Because your application logic is pure and zero-IO, the **exact code you deploy** is type-checked,
tested with a counterexample finder (`FindDb`), explored by a model checker (`Check.Search`), and
proved correct by Lean's kernel (`txn_wp`). It is built for software that agents write faster than
people can review: invariants, authorization rules, and schema migrations are machine-checked
alongside the code that runs.

> Status: early preview (`0.0.4`, preparing for `0.1`). Open work is tracked in GitHub issues;
> accepted design limits live in `docs/CLAIMS.md`.

## What it looks like

From `examples/counter`:

```lean
-- 1. Table and pure SERIALIZABLE transaction (Counter/Domain.lean)
lanes_data structure Count where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable
  table counts key name

def handler (config : Config) : Handler Request Response where
  txn
    | .increment => do
      let c ← current.txn
      if c.value.toInt.toNat < config.limit then
        let c := { c with value := Int64.ofNat (c.value.toInt.toNat + 1) }
        let _ ← counts.upsert c
        return ⟨c.value, true⟩
      else return ⟨c.value, false⟩
    | .read => read.txn

-- 2. Typed HTTP edge with XSS-proved HTML or JSON (Counter/Web.lean)
def CounterView (response : Response) : Html :=
  <div id="counter">
    <p>{s!"Count: {response.value}"}</p>
    {if response.applied then Html.empty else <p class="error">"The counter is at its limit."</p>}
    <form method="post" action={Routes.increment.link ()}>
      <button type="submit">"Add one"</button>
    </form>
  </div>

-- 3. Kernel proof over every transaction and every store run (Proofs/Domain.lean)
theorem preserves : Preserves (handler config) (Within config) :=
  Preserves.of_queries (queries config) fun _ q hq db hw => by
    cases q with
    | read => cases hq
    | increment =>
      txn_wp [handler, current]
      grind [Within, Count.Within, ofNat_within]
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
FAIL (check) every transaction keeps every count within the limit
```

## Architecture

A Lanes application is a **stateless native binary** with a hard boundary between a thin trusted IO
edge, pure verified application logic, and a durable database:

```
  TRUSTED EDGE (IO / C)          PURE CORE (proved & checked)          DURABLE STATE
  ─────────────────────          ────────────────────────────          ─────────────
  HTTP / WS / CLI ──parse──►  Router · Handler · Txn / Query  ──SERIALIZABLE──►  PostgreSQL /
  (per-core loop,             • auth, CSRF, body limits         (auto-retry      SQLite / Memory
   TLS, bounded gate)         • zero IO, total functions         on conflict)          │
                              • proved invariants (txn_wp)                             │ commit
                                                                   ┌───────────────────┴───────────────────┐
                                                                   ▼                                       ▼
                                                            Outbox Job Rows                        Commit Footprints
                                                                   │                                       │
                                                          Jobs Worker (leases,                     Live Watches (SSE)
                                                          idempotency keys)                        (tells clients to refetch)
                                                                   ▼
                                                      External Services (HTTP, S3,
                                                       Redis, webhooks, payments)
```

- **One `SERIALIZABLE` transaction, zero IO in logic:** Every write is one pure `Db.Txn` over typed
  `lanes_data` tables, retried automatically on serialization conflict. Because the middle column
  performs no IO and sees serialized database state, `Http.RouterLoopback`, `FindDb`,
  `Check.Search`, and Lean's kernel (`txn_wp`) all run the exact code that serves traffic.
- **Post-commit effects and stateless live UI:** External side effects (payments, emails, webhooks)
  are written as outbox job rows (`Lanes/Db/Jobs.lean`, `Lanes/Db/Worker.lean`) in the same
  transaction and executed with leases and idempotency keys. Live routes (`docs/LIVE.md`) broadcast
  commit footprints so watching browsers refetch over SSE without per-tab server state.
- **Scales cleanly to any app shape:** Works for background workers, JSON APIs, SQLite tools, or
  full-stack web apps with typed HTML templates (`open scoped Lanes.Html`). Start with one
  `Domain.lean` and compose features with `Db.Program.combine`, `Db.Preserves.sum`, and
  `Http.Router.mount` (`docs/APP_LAYOUT.md`).
- **Opt-in infrastructure protocols:** Pure-Lean PostgreSQL wire protocol (SCRAM-SHA-256, TLS,
  `LISTEN/NOTIFY`, startup schema & index verification), SQLite, S3 (SigV4), Redis (RESP),
  OAuth 2.0 / OIDC, Argon2id passwords, and WebSockets (`Http.Hub`) — you only link what you import
  (`Lanes/Services/README.md`).

`docs/ARCHITECTURE.md` maps every package and how the layers fit.

## What is proved vs. trusted

Verification runs from fastest feedback to strongest guarantee:

1. **Type checker:** Refuses IO inside `Txn`/`Query`, catches broken route links at compile time,
   and enforces exhaustive `match`es at protocol seams.
2. **Pure loopback (`Http.RouterLoopback`):** Drives full HTTP/HTML/DB flows in memory with zero
   sockets and deterministic clocks.
3. **Counterexample finder & model checker (`FindDb`, `FindMigration`, `Check.Search`, `Lasso`):**
   Exhaustively tests transactions, migrations, and outbox interleavings (with lost commits,
   retries, and restarts) and prints failing traces.
4. **Kernel proofs (`txn_wp`, `Lanes.Proofs`):** Proves invariants for *all* inputs, database
   sizes, and concurrent `SERIALIZABLE` runs — gated in `Tests/Axioms/` to Lean's three standard
   axioms with zero `sorry`.

Every framework claim — with its theorem, check, test, and accepted limits — is one line in
`docs/CLAIMS.md`. In short:

- **Proved in Lanes itself:** Store-contract lifting (`Memory.keeps`, `Db.invariant`), outbox
  at-least-once delivery under fairness and steady store/clock assumptions
  (`Jobs.Contract.worker_atLeastOnce`), multi-worker lease mutual exclusion
  (`Worker.two_workers_mutex`), live-route bounded recheck liveness
  (`Live.recheck_notifies_within_interval`), contiguous sequenced tables
  (`Sequenced.wp_sequence_contiguous`), HTML escaping and URL sanitization (`Html.lex_render`,
  `Html.safeUrl_scheme`), route round-trips and router body/auth/CSRF guards (`Route.match?_link`,
  `Router.guard_maxBody`, `Router.guard_requires_auth`, `Router.guard_enforces_csrf`), HTTP wire
  parsing, bounded gate admission (`Gate.admit_bounded`, `Gate.receive_bounded`,
  `Gate.expire_bounded`), S3 multipart failure safety (`S3.Multipart.Flow.failed_makes_nothing`),
  OAuth single-use state (`Used.accepted_once`), signed/encrypted tokens, WebSocket framing,
  bounded `Http.Hub`, and model-checker safety & liveness soundness (`Check.system_sound`,
  `Check.live_sound`).
- **Checked against oracles & mutants:** Parsers and service models are fuzzed and replayed against
  Go, Python, real PostgreSQL, Redis, and Moto/S3 (`oracles/README.md`), and nightly mutation runs
  (`scripts/mutants.py`) verify claims catch injected bugs.
- **Trusted computing base:** The IO adapters, per-core event loop, and C bindings — about 12,000 lines as `lake exe lanes stats` prints it —
  plus PostgreSQL and SQLite matching their store models. Every trusted file, why it is trusted,
  and how it is tested is listed in `TRUSTED.md`.

## Performance

Measured on a 64-vCPU Linux machine (32 CPUs for the server, 16 for PostgreSQL 16.15, 16 for the
load generator, 256 connections, pool of 64; full methodology and tables in `bench/README.md`):

| Workload (`SERIALIZABLE`, 256 conns) | Lanes (32 loops) | Go (`net/http` + `pgxpool`) | Server CPU / req |
| --- | ---: | ---: | --- |
| DB reads (`lanes-db-read`) | **122,933 req/s** (11.0 cores) | 130,396 req/s (25.1 cores) | **89.3 µs** vs 192.3 µs (~2.2× less) |
| DB writes (`lanes-db-write`) | **32,024 req/s** (4.2 cores) | 32,552 req/s (8.1 cores) | **132.5 µs** vs 249.9 µs (~1.9× less) |
| Pure HTTP (`lanes-handler`) | **1,330,566 req/s** | 418,808 req/s | **23.8 µs** vs 50.8 µs (~2.1× less) |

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
rules, and `lake exe lanes lint` available immediately. The first build compiles Lanes from source
(~10 minutes on 4 cores; incremental builds take seconds, and Lake's local artifact cache shares
outputs across projects on the same machine).

To scaffold a full starter app with `App` / `Proofs` / `Test` libraries, migrations, and a
Dockerfile directly from the dependency, run `lake exe lanes new my-app --dir ../my-app`.

### What to import

- `import Lanes` — web framework, HTML templates, `Http.RouterLoopback`, typed DB layer, and proof
  helpers (`Std` only).
- `import Lanes.Services.Postgres` (or `Sqlite`, `S3`, `Redis`, `Oidc`) — opt-in infrastructure
  drivers (`Lanes/Services/README.md`).
- `import Lanes.Testing` — fakes, scripted browser, and `FindDb` counterexample search (tests only).
- `import Lanes.Proofs` / `import Lanes.Semantics` — framework soundness theorems for proof files.

## Examples

Each example in `examples/` is a standalone Lake package (see `examples/README.md` for reading
order):

| Example | What it shows |
| --- | --- |
| `examples/counter` | Minimal starter: `lanes_data` table, `Txn`/`Query`, `FindDb`, `txn_wp` proof, HTML edge |
| `examples/chat` | Live-updating room on a sequenced table (`Db.Sequenced`, `LISTEN/NOTIFY`, SSE) |
| `examples/payments` | Transactional outbox charging Stripe at most once, proved against a payment model |
| `examples/rookery` | Flagship social network: browser HTML + `live.js` timeline, JSON bot API, Argon2id, CSRF, rate limits, and proved invariants on PostgreSQL |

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
