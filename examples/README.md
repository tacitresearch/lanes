# Examples

Each directory under `examples/` is a standalone Lake package following `docs/APP_LAYOUT.md` (see
`README.md`, "Shapes & examples", for the shape overview; `examples/counter` matches what
`lake exe lanes new counter` generates, checked by `LanesTests/New.lean`).

```bash
cd examples/<name>
lake build --wfail
lake test                               # Loopback, Find.Db, Check.search, Memory & SQLite
../../scripts/with-postgres lake test   # also runs live PostgreSQL suites (-- --json for JSON)
```

`Lanes.Testing.report` exits `1` on failure and `2` if a model check hits a search bound.

## Feature index

| Feature | Where to see it |
| --- | --- |
| Store-less site, AEAD cookie session state (`Auth.box`), static assets, `--export` static HTML (`App.Spec.unit`, `Db.Choice.none`) | `site` |
| `lanes_data schema`, `live table`, JSON (`ToJson, FromJson`), `Enum`, startup catalog check | `counter`, `chat`, `payments`, `rookery` |
| Typed migrations (`Db.Migration`, `Db.Migration.ofSchema`, Day-2 `Migration.Keeps`): obligation searched & proved, SQL compared on PostgreSQL | `counter`, `chat`, `payments`, `rookery` |
| Per-command `db_wp` (`DbM.wp_sound`) proofs lifted across all SQL runs via `App.Spec.invariant_sql` | `counter`, `chat`, `payments`, `rookery` |
| Read-only queries at `SERIALIZABLE READ ONLY` (`QueryM`, `DbM.liftQuery`, `Http.Endpoint.read`) | `counter`, `chat`, `payments`, `rookery` |
| Per-kind store metrics on `/metrics` (`Db.Counts`) | `counter` |
| Transactional outbox, scheduled jobs, `--worker-only`, and sealed CLI (`App.withStore`) | `payments` |
| Idempotency keys across restarts with payload-mismatch rejection (`Lanes.Db.IdempotencyKeys.once`) | `payments`, `rookery` |
| Lazy retry-memoized sequence row IDs (`DbM.freshId`, `Postgres.Sql.Sequence`) | `rookery` |
| External service models (timeouts with `unknown` outcome, idempotency keys, webhooks; `Lanes/Outside/`) | `payments` (`examples/payments/Shop/Services/Stripe.lean`) |
| Mounted `Http.SubRouter`s, `Lanes.Html` SSR templates, progressive enhancement | `site`, `counter`, `chat`, `rookery` |
| Row-backed sessions & login windows (`Auth.Rows`), Argon2id passwords, bearer API & rate limits | `rookery` |
| OAuth 2.0 / OpenID Connect sign-in, S3 presigned POST/GET uploads, & in-route `RouteM.runCall` | `shelf` |
| WebSocket RFC 6455 protocol library | `LanesTests/WebSocket.lean` |
| Stateless multi-replica `/_lanes/live` SSE updates (`docs/LIVE.md`) | `counter`, `chat`, `rookery` |

## Testing a front end

`Http.Loopback` (`Lanes/Web/Http/Router/Loopback.lean`) drives an application's `Http.Router`
purely with no socket: each request runs through `Http.Router.decide`, policy guards, and
`Http.RouteM` against an in-memory typed database, carrying state across exchanges (`lb.atTime
now_ms` advances the deterministic clock; `LanesTests/Router.lean`). Live process tests use
`Http.Client.fetch port request` (`examples/rookery/Tests/Live.lean`).

## Checking and proving an application

- **State each invariant once:** Define the `Prop`, wrap it in `Db.Invariant` (`Counter.within`,
  `Rookery.invariants`), and reuse it across `inv.always (·.db)` (`Db.Invariant.always_holds`),
  `Find.Db.Problem`, and `App.Spec.invariant_sql`.
- **Omit unused outside models:** Apps with no external calls use `Check.Service.Closed`
  (`examples/chat/Tests/Service.lean`).
- **Generate requests from typed routes:** `Http.Route.requests` (`Lanes/Testing/Route.lean`)
  enumerates valid requests matching each route (`Http.Route.match?_request`); feed
  `Check.search`, `Check.live`, and `Check.dstWithRole` reports to `Testing.Result.{check,live,dst}`.
- **Prove rendered responses & read confidentiality:** Express handler output in `Http.Loopback`
  as a function of `QueryM` reads using `Lanes/Web/Http/Router/LoopbackSound.lean`
  (`Counter.Web.count_shows` in `examples/counter/Proofs/Domain.lean`;
  `Rookery.profile_confidential` in `examples/rookery`).

## What the examples' theorems do not cover

Each example's gated theorems are listed, without proofs, by
`lake exe lanesReach --app examples/<name> --receipt`. A theorem is the statement it makes and no
more (`docs/CLAIMS.md`, "How strong each status is"). Of every example:

- **Migrations.** The all-runs theorems start from the empty database and take the steps of
  `App.Spec`. A migration runs at start outside them unless `Migration.Keeps` is proved of it, as
  `chat` proves of its second (`Chat.migration_0002_keeps`); `lanesReach --app` does not ask for
  it.
- **The runtime and the database.** The theorems are about the pure router and transactions, on
  `Http.Loopback`, `Check.Service.model` and the SQL model. That the server, the driver and the
  database do the same is tested and trusted (`TRUSTED.md`).
- **Rendering and plumbing.** What a page shows is tested, and proved only where a theorem says
  so (`Counter.Web.count_shows`).
- **Time and memory.** Nothing is proved of either.

Of each:

- `counter`: no theorem says that an increment adds one. The invariant is that every count stays
  within the limit, which a command that wrote nothing would also keep; the tests and the model
  check's `sometimes` properties are what fail then.
- `payments`: `Shop.charged_at_most_once` is of the payment service's model, which keeps an
  idempotency key for the whole run. A real service drops keys after a time, and what then stops
  a late attempt is the check in `Shop.stripePerform` (`examples/payments/Shop/Serve.lean`), in
  IO and tested. The model is checked against a fake written here, not against the service.
- `rookery`: read confidentiality is proved of one route (`Rookery.profile_confidential`), on
  `Http.Loopback`, as equal responses; it says nothing of timing or of the other routes.
