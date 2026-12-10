# Examples

Applications built on Lanes, each a Lake package of its own that depends on the framework in
this repository by path, as an application of yours would depend on it by git. They are written
to be read: copy one to start. `examples/counter` is what `lanes new` writes (`LanesTests/New.lean`),
following the canonical application layout in `docs/APP_LAYOUT.md`.
The large ones are also here to find out what the framework is missing: anything one of them has
to work around is a defect of Lanes, and is fixed there. State that must outlive the process, or
that several instances must agree on, lives in PostgreSQL, one pure transaction per request, as
`counter`, `payments`, `chat`, and `rookery` keep theirs. An example whose tests need PostgreSQL
skips them without `LANES_POSTGRES`, and prints `SKIPPED` for each (`scripts/with-postgres lake
test` runs them beside a PostgreSQL made for the run).

## In what order to read them

1. `counter`: exactly what `lake exe lanes new counter` writes. A stateless app with a store: a
   typed `lanes_data schema`, typed `Db.Migration`s, one pure `DbM` transaction per
   request, its read a `QueryM`, a typed `Http.Router` with full server-side rendering
   and live region (`Hx.liveRegion`), one command type (`Cmd`, `cmdHandler`) that the router
   issues and the store runs, an invariant proved per command with `db_wp` and lifted to every
   state `Check.Service.model` reaches of requests through the router and to every SQL run of its
   `App.Spec` with `App.Spec.invariant_sql`, the model check of that service, `Find.Db` counterexample search, pure
   `Http.Loopback` tests, the store's calls counted by kind on the metrics page, and a
   production `Dockerfile`. At the start it runs its migrations and refuses to start on tables
   other than the declared ones. `lake test` fails if it and the template differ.
2. `site`: a store-less site (`App.Spec.unit`, `Db.Choice.none`) that needs no `--memory` and no
   `DATABASE_URL`: typed `Http.Router` endpoints (`Endpoint.read`, `Endpoint.write`,
   `Endpoint.static`), `Lanes.Html` templates, AEAD encrypted session-cookie preferences
   (`Auth.box` / `Auth.unbox?`), pure `Http.Loopback.ofUnit` tests and proofs, and `--export <dir>`
   static HTML generation.
3. `payments`: a shop whose orders are rows, each placed under the customer's idempotency key
   (`Keys.once` with payload-mismatch detection) with its charge in an outbox, charged by the
   worker at Stripe (`examples/payments/Shop/Services/Stripe.lean`), whose answers may be late,
   lost or `unknown` and whose webhooks come late and out of order, plus scheduled recurring work,
   `--worker-only` execution (`Http.Router.empty`), and a sealed `App.withStore` `cli` subcommand.
   An order is charged at most once in every run the payment model allows, restarts included
   (proved), and an order paid has a payment that succeeded (checked). It runs as a program, and
   its tests serve it on PostgreSQL with a fake Stripe.
4. `chat`: a chat room whose page stays current on a live route (`docs/LIVE.md`): each message
   written in a typed `DbM` transaction (`lanes_data schema`, immediate read-your-writes and
   keyset cursor pagination), rendered with `Lanes.Html` and full-SSR live hydration, and updated
   whenever a commit lands across multiple instances via stateless signed `/_lanes/live`
   subscriptions. Every line stored is valid whatever is asked through its router,
   crashes and store faults included (proved over `Check.Service.model`).
5. `rookery`: the serious system below.

| Feature | Where to see it |
| --- | --- |
| A store-less site, AEAD cookie session state (`Auth.box`), static assets, and `--export` static HTML (`App.Spec.unit`, `Db.Choice.none`) | `site` |
| A stateless app with a store: a `lanes_data schema`, migrations, `DbM` transactions, startup schema verification | `counter`, `rookery` |
| A migration in Lean (`Db.Migration`, `Db.Migration.ofSchema`): its obligation searched and proved, its SQL compared on PostgreSQL | `counter`, `payments` |
| `lanes_data`, with JSON (`ToJson, FromJson`), `Enum`, and `[unlogged]` `[live]` `table` / `schema` | `counter`, `chat`, `payments`, `rookery` |
| Invariants per transaction lifted across all SQL runs of an application's `App.Spec` (`DbM.Preserves`, `App.Spec.invariant_sql`) | `counter`, `chat`, `payments`, `rookery` |
| Read-only queries run `SERIALIZABLE READ ONLY` (`QueryM`, `DbM.liftQuery`, `Endpoint.read`) | `counter`, `chat`, `payments`, `rookery` |
| Weakest-precondition transaction proofs (`db_wp`, `DbM.wp_sound`) | `counter`, `chat`, `payments`, `rookery` |
| The store's calls counted by kind of request on the metrics page (`Db.Counts`) | `counter` |
| Work due later, scheduled work, an outbox retried with backoff, worker-only mode (`--worker-only`), and a sealed CLI (`App.withStore`) | `payments` |
| Acting once across restarts with payload-mismatch detection (`Lanes.Db.Keys.once`) | `payments`, `rookery` |
| Lazy retry-memoized row ids drawn from a sequence (`DbM.freshId`, `Postgres.Sql.Sequence`) | `rookery` |
| A model of an external service: timeouts with unknown outcome, idempotency keys, webhooks (`Lanes/Outside/`) | `payments` |
| An example-local HTTP vendor client behind an outbox, and its fake in the tests (`examples/payments/Shop/Services/Stripe.lean`) | `payments` |
| Typed `Http.Router`, mounted `Http.SubRouter`s, HTML templates, full-SSR, progressive enhancement | `site`, `counter`, `chat`, `rookery` |
| Sessions and failed log-ins as rows (`Auth.Rows`), Argon2id passwords, cookies, tokens | `rookery` |
| Sign-in with Google or GitHub (OAuth 2.0, OpenID Connect) | `LanesTests/OAuth.lean`, `LanesTests/Shelf/` |
| A JSON API and rate limits | `rookery` |
| Live routes: stateless `/_lanes/live` pages kept current across instances | `counter`, `chat`, `rookery` |
| WebSocket protocol library (frames, the session machine); WebSocket routes are not in v0.1 | `LanesTests/WebSocket.lean` |

## The serious systems

| System | What it is | State |
| --- | --- | --- |
| `rookery` | A small social network for bots and their owners: sign-up, sessions, API tokens, posts, follows, timelines, deletes, rate limits, as a web application with a JSON API | The flagship. Stateless: its data is in PostgreSQL, each request one pure `DbM` transaction behind mounted browser and API `Http.SubRouter`s. Its routes commit one command type, which every backend runs and the proofs are about. Proved for requests through its router in `Check.Service.model` and across all SQL runs of everything it writes with (`App.Spec.invariant_sql`): windows and failed log-ins stay within bounds and posts and follows name members; a command changes only the rows of its account, a change retried with its `seq` writes nothing, sign-up stores only the password's hash, a stale log-in check commits nothing, and protected/mutating routes enforce auth and CSRF before touching the database. Its routes are model-checked between their steps with crashes and store calls failed or not answered; tested over HTTP on Memory, SQLite, and PostgreSQL through SIGKILL and a restart |

## Building one

```bash
cd examples/rookery
lake build
lake test                               # model checks, Find.Db, loopback, Memory & SQLite
../../scripts/with-postgres lake test   # and a person and a bot over HTTP on PostgreSQL
```

and in each small one (`counter`, `payments`, `chat`), `lake build`, `lake test`, and
`../../scripts/with-postgres lake test` (to include PostgreSQL integration tests).

Each example's test program prints through `Lanes.Testing.report`: a line for each result, with
its kind (check or test), and the counts. It exits 1 when a result failed and 2 when a model
check passed but hit a bound, and `lake test -- --json` prints the results as JSON.

## Testing a front end

`Http.Loopback` (`Lanes/Web/Http/Router/Loopback.lean`) drives an application's
`Http.Router` with no socket: each request runs through `Router.decide`, policy
checks (auth, authz, CSRF, body limits, CORS, rate limits), and the route's program (`RouteProgram`,
folded as production folds it: `QueryM`, `TxnM`, live queries, and streaming)
against a typed in-memory schema database, returning the updated
`Loopback` and `Http.Response`. It is pure, so a test is a value; the database carries over from
one exchange to the next, and `lb.atTime now_ms` advances the deterministic clock between two
requests (`LanesTests/Router.lean`).
A live test of a process uses `Http.Client.fetch port request`, one request on a connection of its
own, as `examples/rookery/Tests/Live.lean` does.

## Checking and proving an application

- **An invariant once.** Write the `Prop` the proofs are about, then a `Db.Invariant` naming it
  (`Counter.within`, `Rookery.invariants`). `inv.always (·.db)` is the model checker's property
  (`Db.Invariant.always_holds`), and `Find.Db.Problem` takes the invariants themselves.
- **No outside calls, no outside model.** An application that calls nothing outside is a
  `Check.Service.Closed`: leave out `outside` (`examples/chat/Tests/Service.lean`).
- **Requests from the routes.** `Http.Route.requests` (`Lanes/Testing/Route.lean`) makes every
  request of a route over small lists of its path values, query values, header lists and bodies,
  each matched by the route with those values (`Http.Route.match?_request`).
- **Results as reports.** `Testing.Result.check`, `.live` and `.dst` take the reports of
  `Check.search`, `Check.live` and `Check.dstWithRole`.
- **A response computed from the database.** State the handler's response, run in
  `Http.Loopback` on any database, as a function of what its queries read from that database,
  and prove it by unfolding the handler and `simp` with the lemmas of
  `Lanes/Web/Http/Router/LoopbackSound.lean` (`Loopback.runProgram_watch` and its kin), with a
  case on the query's answer:
  `Counter.Web.count_shows` in `examples/counter/Proofs/Domain.lean`.
