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
   typed table, a migration, one pure transaction per request, its read a query, a typed
   `Http.Router` with full server-side rendering, an invariant proved per transaction with `txn_wp`
   and model-checked beside the store's model (`Db.checkModel`), pure `Http.RouterLoopback` tests,
   the store's calls counted by kind on the metrics page, and a production `Dockerfile`. At the
   start it runs its migrations and refuses to start on tables other than the declared ones.
   `lake test` fails if it and the template differ.
2. `payments`: a shop whose orders are rows, each placed under the customer's idempotency key
   with its charge in an outbox, charged by the worker at Stripe (`examples/payments/Shop/Services/Stripe.lean`),
   whose answers may be late, lost or `unknown` and whose webhooks come late and out of order.
   An order is charged at most once in every run the payment model allows, restarts included
   (proved), and an order paid has a payment that succeeded (checked). It runs as a program,
   and its tests serve it on PostgreSQL with a fake Stripe.
3. `chat`: a chat room whose page stays current on a live route (`docs/LIVE.md`): each line said
   staged under its call's order in a sequenced table (`Lanes.Db.Sequenced`), numbered by the
   decoupled library sequencer (`Sequencer.startOnStore`, `Lanes/Web/IO/Sequencer.lean`),
   rendered with `Lanes.Html` and full-SSR live hydration, and updated whenever a commit numbers
   more, on every instance.
4. `rookery`: the serious system below.

| Feature | Where to see it |
| --- | --- |
| A stateless app with a store: a table, a migration, transactions, a check of the schema at start | `counter`, `rookery` |
| A migration in Lean (`Db.Migration`): its obligation searched and proved, its SQL compared on PostgreSQL; a second migration that adds a column | `counter`; `payments` |
| `lanes_data`, with JSON (`ToJson, FromJson`) and a table (`table`) | `counter`, `chat`, `rookery` |
| Invariants per transaction, in every database the store allows (`Db.invariant`, `Txn.All.others`) | `counter`, `rookery` |
| A request that only reads, as a query the store runs read only (`Query`, `Queries`) | `counter`, `chat`, `payments`, `rookery` |
| A transaction's weakest precondition (`txn_wp`, `Preserves.of_queries`) | `counter`, `chat` |
| The store's calls counted by kind of request on the metrics page (`Db.Counts`) | `counter` |
| Work due later, an outbox, retried with a backoff, under an idempotency key (`Lanes.Db.Jobs`, `Lanes.Db.Worker`) | `payments` |
| Acting once across restarts: a key stored in the transaction (`Lanes.Db.Keys`) | `payments`, `rookery` |
| A row's id from the call's context, drawn from a sequence (`Handler.Ctx.id`, `Postgres.Sql.Sequence`) | `chat`, `rookery` |
| A model of an external service: timeouts with unknown outcome, idempotency keys, webhooks (`Lanes/Outside/`) | `payments` |
| An example-local HTTP vendor client behind an outbox, and its fake in the tests (`examples/payments/Shop/Services/Stripe.lean`) | `payments` |
| Typed `Http.Router`, HTML templates, full-SSR, progressive enhancement | `counter`, `chat`, `rookery` |
| Sessions and failed log-ins as rows, passwords checked against a stored hash, cookies, tokens | `rookery` |
| Sign-in with Google or GitHub (OAuth 2.0, OpenID Connect) | `LanesTests/OAuth.lean`, `LanesTests/Shelf/` |
| A JSON API and rate limits | `rookery` |
| Live routes: pages kept current across instances; a sequenced table | `chat`, `rookery` |
| WebSockets and `Http.Hub`: a request that switches protocols, messages in, broadcasts out | `LanesTests/WebSocket.lean` |

## The serious systems

| System | What it is | State |
| --- | --- | --- |
| `rookery` | A small social network for bots and their owners: sign-up, sessions, API tokens, posts, follows, timelines, deletes, rate limits, as a web application with a JSON API | The flagship. Stateless: its data is in PostgreSQL, each request one pure transaction. Proved per transaction, and so of every database the store's model allows: a request changes only the rows of the account it is made as, the windows and failed log-ins stay within their bounds, a response names the account asked as, a change retried with its `seq` writes nothing. Checked beside the store's model, with lost answers and restarts; tested over HTTP on PostgreSQL through SIGKILL and a restart. Its README says which claims are checked rather than proved, and keeps its friction log |

## Building one

```bash
cd examples/rookery
lake build
lake test                               # the model checks and the router's tests
../../scripts/with-postgres lake test   # and a person and a bot over HTTP on PostgreSQL
```

and in each small one (`counter`, `payments`, `chat`), `lake build`, `lake test`, and
`../../scripts/with-postgres lake test` (to include PostgreSQL integration tests).

Each example's test program prints through `Lanes.Testing.report`: a line for each result, with
its kind (check or test), and the counts. It exits 1 when a result failed and 2 when a model
check passed but hit a bound, and `lake test -- --json` prints the results as JSON.

## Testing a front end

`Http.RouterLoopback` (`Http.RouterLoopback.start router handler (Db.Db.empty schema)` or
`Http.RouterLoopback.program router program`) drives an application's `Http.Router` with no
socket: each request runs through `Router.decide`, policy checks (auth, CSRF, body limits, CORS),
and the handler's pure transaction against an in-memory database, returning the `Http.Response`. It
is pure, so a test is a value; the database carries over from one exchange to the next, and
`lb.atTime now_ms` advances the deterministic clock between two requests (`LanesTests/Router.lean`).
A live test of a process uses `Http.Client.fetch port request`, one request on a connection of its
own, as `examples/rookery/Tests/Live.lean` does.
