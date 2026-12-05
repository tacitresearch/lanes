# Lanes

**Full-stack, formally verified web applications in Lean 4.**

Lanes is a web framework, database layer, and verified runtime for Lean 4. You write your
application's tables, `SERIALIZABLE` transactions, typed HTML views, and routes as pure Lean
code, and Lanes runs them on a native per-core event-loop server backed by PostgreSQL or SQLite
— with outbox jobs, live-updating routes, auth, WebSockets, S3, and Redis built in.

Because your logic is pure and deterministic, the **exact code you deploy** is checked by a
counterexample finder (`FindDb`), explored by a model checker (`Check.Search`), and proved
correct with Lean's kernel (`txn_wp`) — no separate spec language, no runtime ORM magic, and
no TypeScript build step.

It is built for software that agents write and people must be able to trust: an agent can write
code faster than anyone can review it, so business invariants, authorization rules, and schema
migrations are machine-checked alongside the code that runs.

> Status: early preview (`0.0.4`, actively reshaping toward `0.1`). See [Status](#status).

## The architecture

A Lanes application is a **stateless native binary** backed by a database (PostgreSQL in
production, SQLite for single-node apps, or `--memory` for instant tests):

```
                       browser / API client
                        │                 ▲
              HTTP / WS │                 │ HTML (htmx + live.js) / JSON / SSE
                        ▼                 │
           ┌────────────────────────────────────────┐
           │  Per-core HTTP server (epoll / kqueue) │
           │  typed routes · cookies · CSRF · TLS   │
           └───────────────────┬────────────────────┘
                               │
                 pure Txn / Query (zero IO)
                               │
           ┌───────────────────▼────────────────────┐
           │      PostgreSQL / SQLite / Memory      │
           │   SERIALIZABLE · outbox jobs · LIVE    │
           └───────────────────┬────────────────────┘
                               │
               committed jobs  │  commit footprints
                               ▼
           ┌──────────────────────┐  ┌────────────────────────┐
           │  Outbox Job Worker   │  │  Live Routes (SSE)     │
           │  at-least-once HTTP  │  │  auto-refreshes views  │
           └──────────────────────┘  └────────────────────────┘
```

1. **Pure `SERIALIZABLE` transactions (`Lanes/Db/`):** Every write is one pure `Db.Txn` over
   typed `lanes_data` tables, executed at `SERIALIZABLE` isolation and retried automatically on
   serialization conflict. Zero hidden ORM callbacks, zero lazy N+1 queries, zero IO in logic.
2. **Server-rendered typed HTML (`Lanes/Web/Html/`):** Write JSX-style HTML components directly
   inside `.lean` files (`open scoped Lanes.Html`) — zero codegen, zero second LSP, typed
   `htmx` attributes from `Http.Route`, and a formally proved XSS escaping theorem
   (`Lanes/Web/Html/BasicSound.lean`).
3. **Stateless real-time UI (`docs/LIVE.md`):** Mark a query as a live route. Whenever any
   server commits a transaction touching what a page read, Lanes notifies watching browsers over
   SSE so the view refreshes automatically — without holding per-tab stateful processes in RAM.
4. **Transactional outbox jobs (`Lanes/Db/Jobs.lean`, `Lanes/Db/Worker.lean`):** External side
   effects (payments, emails, webhooks) are written as job rows inside the same database
   transaction; a background worker executes them with leases, exponential backoff, and
   idempotency keys.
5. **Universal infrastructure protocols built in (`Lanes/Services/`):** Pure-Lean PostgreSQL
   wire protocol (SCRAM-SHA-256, TLS, `LISTEN/NOTIFY`, schema verification on startup), SQLite,
   S3 (SigV4), Redis (RESP), OAuth 2.0 / OIDC, Argon2id passwords, and WebSockets (`Http.Hub`).

`docs/ARCHITECTURE.md` maps every package and how the layers fit.

## An app in four pieces

From `examples/counter`:

```lean
-- 1. Declare your table and pure transaction (Counter/Domain.lean)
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

-- 2. Render typed, XSS-proved HTML with typed routes (Counter/Web.lean)
def CounterView (response : Response) : Html :=
  <div id="counter">
    <p>{s!"Count: {response.value}"}</p>
    {if response.applied then Html.empty else <p class="error">"The counter is at its limit."</p>}
    <form method="post" action={Routes.increment.link ()}>
      <button type="submit">"Add one"</button>
    </form>
  </div>

-- 3. Prove the invariant over every transaction and every store run (Proofs/Domain.lean)
theorem preserves : Preserves (handler config) (Within config) :=
  Preserves.of_queries (queries config) fun _ q hq db hw => by
    cases q with
    | read => cases hq
    | increment =>
      txn_wp [handler, current]
      grind [Within, Count.Within, ofNat_within]
```

And before you even write a proof, `lake exe check find` searches for counterexamples across
databases and transactions in seconds. Change `<` to `≤` in `Counter/Domain.lean` and run it:

```
before:
  counts { name: "main", value: 2 }
step: increment, at 0 ms, ids []
after:
  * counts { name: "main", value: 3 }
broken: every count is within the limit
FAIL (check) every transaction keeps every count within the limit
```

## Verification, from fastest to strongest

- **Type checker:** Refuses IO inside `Txn`/`Query`, catches broken route links and mismatched
  HTTP methods in `Hx.request`, and enforces exhaustive `match`es at protocol seams.
- **Pure loopback tests (`Http.RouterLoopback`):** Drive full HTTP/HTML/DB flows
  in memory with zero sockets and deterministic clocks.
- **Counterexample finder (`FindDb`) & model checker (`Check.Search`):** Exhaustively test
  transactions, migrations, and outbox worker interleavings (with lost commits, retries, and
  restarts) and print concrete failing traces.
- **Machine-checked proofs (`txn_wp`, `Lanes.Proofs`):** Prove invariants for *all* inputs, *all*
  database sizes, and *all* concurrent `SERIALIZABLE` runs — checked by Lean's kernel with
  axiom gates (`Tests/Axioms/`) allowing only Lean's three standard axioms.

## What is proved, checked, tested and trusted

Every claim, with its theorem, check, test, and accepted limits, is one line of `docs/CLAIMS.md`.
In short:

- **Proved** (each with an axiom gate in `Tests/Axioms/`):
  - `Db.Memory` meets the store contract (`Memory.keeps`), and `Db.invariant` lifts any
    per-transaction invariant to every run of the store model (including retries, restarts, and
    lost `COMMIT`s).
  - Outbox jobs satisfy at-least-once delivery under fairness and steady store/clock assumptions
    (`Jobs.Contract.worker_atLeastOnce`), multi-worker lease mutual exclusion
    (`Worker.two_workers_mutex`), live-route bounded recheck liveness
    (`Live.recheck_notifies_within_interval`), and contiguous sequenced tables
    (`Sequenced.wp_sequence_contiguous`).
  - `Lanes.Html` escaping and URL scheme sanitization (`Html.lex_render`, `Html.safeUrl_scheme`)
    prevent markup injection and `javascript:`/`data:` URLs.
  - Typed routes and `Http.Router` guards round-trip and enforce body limits, auth, and CSRF
    (`Route.match?_link`, `Router.guard_maxBody`, `Router.guard_requires_auth`,
    `Router.guard_enforces_csrf`).
  - HTTP wire parsing, gate admission (`Gate.admit_bounded`, `Gate.receive_bounded`,
    `Gate.expire_bounded`), offload scheduling, OAuth state single-use (`Used.accepted_once`),
    signed and encrypted tokens/cookies, WebSocket framing, bounded pub/sub `Http.Hub`, and
    model-checker safety & liveness completeness (`Check.system_sound`, `Check.live_sound`).
- **Model-checked:** Example workflows, migrations, and multi-client interleavings on bounded
  instances (`FindDb`, `FindMigration`, `Check.Search`).
- **Tested & fuzzed against oracles:** Protocol parsers and service models are tested against
  reference implementations (Go, Python, real PostgreSQL, Redis, Moto/S3) in `oracles/README.md`,
  and nightly mutation tests (`scripts/mutants.py`) verify claims catch injected bugs.
- **Trusted:** The IO adapters, per-core loop, and C bindings — about 12,000 lines as `lake exe lanes stats` prints it —
  plus PostgreSQL and SQLite matching their store models. `TRUSTED.md` lists every trusted file
  with why it is trusted and how it is tested.

## Performance

On a 64-vCPU Linux machine (32 CPUs pinned to the server, 16 to PostgreSQL 16.15, 16 to the load
generator, 256 connections, pool of 64), one Lanes process on 32 loops (`lanes-db-read`) served
**122,933 database reads/s on 11.0 cores** (89.3 µs server CPU/req; 127,164 reads/s at 64
connections) where Go (`net/http` + `pgxpool`, `go-db-read`) served **130,396 reads/s on 25.1
cores** (192.3 µs/req, ~2.2× more server CPU per request). On `SERIALIZABLE` writes
(`lanes-db-write`), Lanes served **32,024 writes/s on 4.2 cores** (132.5 µs/req) against Go's
**32,552 writes/s on 8.1 cores** (249.9 µs/req), and with no database operations (`lanes-handler`)
**1,330,566 req/s** at 256 connections (23.8 µs/req) against Go's **418,808 req/s** (50.8 µs/req).
`bench/README.md` has the methodology, settings, and full numbers.

## Examples

`examples/README.md` lists every example. The flagship is `examples/rookery`, a multi-user
social network for browsers (HTML forms + `live.js` live timeline) and bots (JSON API + bearer tokens) on
PostgreSQL, with Argon2id passwords, CSRF protection, rate limits, and proved invariants:

```bash
cd examples/rookery
lake build && lake test
../../scripts/with-postgres lake test                          # live HTTP + PostgreSQL tests
PGHOST=... PGUSER=... lake exe rookery 8080 rookery.secrets    # serves http://127.0.0.1:8080
```

Other examples show transactional outbox payments (`examples/payments`), live sequenced chat
(`examples/chat`), and the minimal starter (`examples/counter`).

*(The earlier experimental multi-core actor runtime and actor examples are archived on the
`archive/actors-v0` branch.)*

## Quick start

Scaffold a new verified app and run it in memory:

```bash
git clone https://github.com/tacitresearch/lanes
cd lanes
lake exe lanes new my-app --dir ../my-app
cd ../my-app
lake test                  # builds Lanes and the app, runs checks, finder, and proofs
lake exe my-app --memory   # serves http://127.0.0.1:8080
```

The first build compiles Lanes from source (~10 minutes on 4 cores; incremental builds take
seconds). Prerequisites: [elan](https://github.com/leanprover/elan) (installs Lean 4 and Lake)
and a C compiler (`build-essential` on Linux, `xcode-select --install` on macOS). OpenSSL ships
with Lean's toolchain.

To persist state across restarts, pass PostgreSQL (`PGHOST=localhost PGUSER=postgres lake exe
my-app`) or SQLite (`DATABASE_URL=sqlite:app.db` in an app linking `Lanes.Services.Sqlite`).

### Using Lanes as a dependency

```toml
[[require]]
name = "lanes"
git = "https://github.com/tacitresearch/lanes"
rev = "v0.0.4"
```

What to import:

- `import Lanes`: the web framework, HTML macros, `Http.RouterLoopback`, database layer, and proof
  helpers (imports `Std` only).
- `import Lanes.Services.Postgres` (or `Sqlite`, `S3`, `Redis`, `Oidc`): opt-in services
  (`Lanes/Services/README.md`).
- `import Lanes.Testing`: test helpers, browser harness, fakes, and counterexample search (tests only).
- `import Lanes.Proofs` / `import Lanes.Semantics`: framework soundness theorems for proof files.

## Status

Preview (`0.0.4`), actively moving toward a clean `0.1` API. Open work and known limits are
tracked as GitHub issues (`known-limit` label); accepted design limits are listed in
`docs/CLAIMS.md`.

- `CONTRIBUTING.md` — how to contribute
- `AGENTS.md` — engineering rules, conventions, and verification commands
- `SECURITY.md` — reporting vulnerabilities (a theorem that states less than the docs claim
  counts as one)
- `docs/ARCHITECTURE.md`, `docs/APP_LAYOUT.md`, `docs/CLAIMS.md`, `docs/DEPLOY.md`, `TRUSTED.md` — architecture,
  application layout, evidence, deployment, and trusted computing base
- `docs/api/README.md` — doc-gen4 API reference

To build and verify Lanes itself:

```bash
lake build --wfail
lake test            # unit, integration, and live tests
lake exe lanesCheck  # larger model checks and scale checks
lake exe lanes lint  # sorry, trusted-size, layering, links, claims, seams, oracles
```

## License

Apache 2.0. See `LICENSE`.
