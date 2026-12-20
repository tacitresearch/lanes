# Examples

Each directory under `examples/` is a standalone Lake package following `docs/APP_LAYOUT.md` (see
`README.md`, "Shapes & examples", for the shape overview; `examples/counter` matches what
`lake exe lanes new counter` generates, checked by `LanesTests/New.lean`).

```bash
cd examples/<name>
lake build --wfail
lake test                               # Loopback, Find.Db, Check.search, Memory & SQLite
LANES_REQUIRE=postgres ../../scripts/with-postgres lake test   # also the live PostgreSQL suites, none skipped (-- --json for JSON)
```

`Lanes.Testing.run` runs the build, the tests and the checks in that order, and exits `1` on
failure and `2` if a model check hits a search bound.

Each example ships `.env.example`, the variables it reads as `lake exe <app> --env-example` prints
them from its own `Environment.Reader`. Copy it to `.env` (gitignored) and fill it in: the binary
reads `.env` beside the process's environment, and a variable the process sets wins
(`docs/DEPLOY.md`). `lake exe lanesReach --app examples/<name>` fails with `stale-env-example`
when the committed file is not what the built binary prints.

## Feature index

| Feature | Where to see it |
| --- | --- |
| S3 read-through cache, circuit breaker and a service model with a clock | [`mirror`](mirror/README.md) |
| Typed cache policy inherited from the sub-router, with credential handling and ETags | [`site`](site/Site/Web.lean) |
| Shared public snapshots across server loops | [Live server tests](../LanesTests/CoresLive.lean) |
| Store-less site, AEAD cookie session state (`Auth.Box`), static assets, `--export` static HTML (`App.Writes.unit`, `Db.Choice.none`) | `site` |
| `lanes_data schema`, startup catalog check | `counter`, `chat`, `shelf`, `payments`, `rookery` |
| `live table` | `counter`, `chat`, `rookery` |
| `Enum` (every value of a sum type, `Enum.all`) | `payments` (`examples/payments/Shop/Services/Stripe.lean`) |
| JSON (`ToJson, FromJson`) | `counter`, `payments`, `rookery` |
| Typed migrations: Day 1 pinned with `Db.Migration.ofOps` and literal tables, checked against the schema by `Testing.migrationsDeclare` | `counter`, `chat`, `shelf`, `payments`, `rookery` |
| A Day-2 migration (`Migration.addColumn`, `Migration.Keeps`): obligation searched & proved, SQL compared on PostgreSQL (`Chat.migration_0002_keeps` speaks of the migrated rows only, not composed with its headline through `App.Writes.invariant_sql_after_migration`) | `chat` |
| Per-command `db_wp` (`DbM.wp_sound`) proofs lifted across all SQL runs via `App.Writes.always` | `counter`, `chat`, `payments`, `rookery` |
| Read-only queries at `SERIALIZABLE READ ONLY` (`QueryM`, `DbM.liftQuery`, a read that cannot fail lifted by `←` (`DbM.liftTotal`), `Http.Endpoint.read`) | `counter`, `chat`, `payments`, `rookery` |
| Per-kind store metrics on `/metrics` (`Db.Counts`) | `counter` |
| Transactional outbox, `--worker-only`, and sealed CLI (`App.withStore`) | `payments` |
| Idempotency keys across restarts with payload-mismatch rejection (`Lanes.Db.IdempotencyKeys.once`) | `payments`, `rookery` |
| Lazy retry-memoized sequence row IDs (`DbM.freshId`, `Postgres.Sql.Sequence`) | `rookery` |
| External service models (timeouts with `unknown` outcome, idempotency keys, webhooks; `Lanes/Outside/`) | `payments` (`examples/payments/Shop/Services/Stripe.lean`) |
| Mounted `Http.SubRouter`s, `Lanes.Html` SSR templates, progressive enhancement | `site`, `counter`, `chat`, `shelf`, `payments`, `rookery` |
| Forms as the `Form` component (`csrf={.token t r.csrf}` under a session, `csrf={.originOnly}` without one) | `site`, `counter`, `chat`, `shelf`, `rookery` |
| An htmx write (`<Form … htmx>`, `Hx.Head`, `Hx.script`; `scripts/htmx_browser_test.py`) | `counter`, `chat` |
| A refused form answered `422` with its error beside the field (`Form.run`, `Form.fieldError`, `Response.view`) | `chat`, `rookery` |
| Queries that cannot abort (`QueryM S Empty`, `HandlerM.total`, `HandlerM.liveTotal`) | `counter`, `chat`, `shelf`, `payments`, `rookery` |
| Row-backed sessions & login windows (`Auth.Rows`), Argon2id passwords, bearer API & rate limits | `rookery` |
| OAuth 2.0 / OpenID Connect sign-in, S3 presigned POST/GET uploads, & in-route `HandlerM.call` | `shelf` |
| WebSocket route (`Http.Endpoint.ws`: `onConnect`, `onMessage` through the same commands, `watch`; `docs/LIVE.md`) | no example: `feedRouter` in `LanesTests/WebSocket.lean` |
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
  `Find.Db.Problem`, and `App.Writes.always`.
- **Omit unused outside models:** Apps with no external calls use `Check.Service.Closed`
  (`examples/chat/Tests/Service.lean`).
- **Generate requests from typed routes:** `Http.Route.requests` (`Lanes/Testing/Route.lean`)
  enumerates valid requests matching each route (`Http.Route.match?_request`); feed
  `Check.search`, `Check.live`, and `Check.dstWithRole` reports to `Testing.Result.{check,live,dst}`.
- **Test a front end as a session, by its routes:** `Http.Loopback.session` runs requests in order,
  each `Http.Loopback.fetch` on the state the ones before left, so a request added names its answer
  and renumbers nothing; make each request from its route (`Http.Route.request`,
  `Http.Static.Asset.request`) so a renamed route keeps the tests right, and read a page by its
  elements with `Testing.page` (`p.byId`, `p.formFor?`, `p.missingTargets`; `docs/FORMS.md`), and
  the text a person reads with `Testing.shows` (`examples/counter/Tests/Main.lean`).
- **Prove router facts without naming endpoints:** `SubRouter.csrf_of_mem_mount` for CSRF and
  `Router.methodNotAllowed_405` for `405`, whose premises are computed from the router
  (`Counter.Web.router_enforces_csrf`, `Counter.Web.router_405_on_wrong_method`), so adding a route
  changes no proof; CI's `app` job checks this on a page and a form added
  (`scripts/routine_change.py`).
- **Prove rendered responses & read confidentiality:** Express handler output in `Http.Loopback`
  as a function of `QueryM` reads using `Lanes/Web/Http/Router/LoopbackSound.lean`
  (`Counter.Web.home_shows` in `examples/counter/Proofs/Web.lean`;
  `Rookery.Web.profile_confidential` in `examples/rookery`).
