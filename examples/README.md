# Examples

Applications built on Lanes, each a Lake package of its own that depends on the framework in
this repository by path, as an application of yours would depend on it by git. They are written
to be read: copy one to start. `examples/counter` is what `lanes new` writes (`Tests/New.lean`).
The large ones are also here to find out what the framework is missing: anything one of them has
to work around is a defect of Lanes, and is fixed there. State that must outlive the process, or
that several instances must agree on, lives in PostgreSQL, one pure transaction per request, as
`counter`, `payments`, `reminders`, `chat`, and `rookery` keep theirs. (The earlier in-memory
actor examples — `bank`, `kv-cache`, `watchdog`, `upload`, `expenses` — are preserved on branch
`archive/actors-v0`.) An example whose tests need PostgreSQL skips them without `LANES_POSTGRES`,
and prints `SKIPPED` for each (`scripts/with-postgres lake test` runs them beside a PostgreSQL
made for the run).

## In what order to read them

1. `counter`: exactly what `lake exe lanes new counter` writes. A stateless app with a store: a
   typed table, a migration, one pure transaction per request, its read a query, the library's
   relay as its system, an invariant proved per transaction with `txn_wp` and model-checked
   beside the store's model, the store's calls counted by kind on the metrics page, and a web
   page with htmx. At the start it runs its migrations and refuses to start on tables other than the
   declared ones. `lake test` fails if it and the template differ.
2. `payments`: a shop whose orders are rows, each placed under the customer's idempotency key
   with its charge in an outbox, charged by the worker at Stripe (`examples/payments/Shop/Stripe.lean`),
   whose answers may be late, lost or `unknown` and whose webhooks come late and out of order.
   An order is charged at most once in every run the payment model allows, restarts included
   (proved), and an order paid has a payment that succeeded (checked). It runs as a program,
   and its tests serve it on PostgreSQL with a fake Stripe.
3. `sign-in`: a site whose members sign in with Google or GitHub. The
   sign-in is Lanes' and runs before the system, which gets only the identity it verified and
   gives the member a session.
4. `reminders`: reminders over HTTP, each a job of a jobs table in PostgreSQL
    (`Lanes.Db.Jobs`), posted by the worker to a notification service at its time, under the
    job's run as the idempotency key, and again with a backoff until it is taken, refused, out of
    attempts or cancelled.
5. `chat`: a chat room whose page stays current on a live route (`docs/LIVE.md`): each line said
    staged under its call's order in a sequenced table (`Lanes.Db.Sequenced`), numbered by the
    library's sequencer (`Lanes/Web/IO/Sequencer.lean`), and the last lines shown again whenever a
    commit numbers more, on every instance.
6. `rookery`: the serious system below.

| Feature | Where to see it |
| --- | --- |
| A stateless app with a store: a table, a migration, transactions, a check of the schema at start | `counter`, `rookery` |
| A migration in Lean (`Db.Migration`): its obligation searched and proved, its SQL compared on PostgreSQL; a second migration that adds a column | `counter`; `payments`, `reminders` |
| `lanes_data`, with JSON (`ToJson, FromJson`) and a table (`table`) | `counter`, `rookery` |
| Invariants per transaction, in every database the store allows (`Db.invariant`, `Txn.All.others`) | `counter`, `rookery` |
| A request that only reads, as a query the store runs read only (`Query`, `Queries`) | `counter`, `rookery`, `reminders`, `payments` |
| A transaction's weakest precondition (`txn_wp`, `Preserves.of_queries`) | `counter` |
| The store's calls counted by kind of request on the metrics page (`Db.Counts`) | `counter` |
| Work due later, an outbox, retried with a backoff, under an idempotency key (`Lanes.Db.Jobs`, `Lanes.Db.Worker`) | `reminders`, `payments` |
| Acting once across restarts: a key stored in the transaction (`Lanes.Db.Keys`) | `payments`, `rookery` |
| A row's id from the call's context, drawn from a sequence (`Handler.Ctx.id`, `Postgres.Sql.Sequence`) | `rookery`, `reminders` |
| A model of an external service: timeouts with unknown outcome, idempotency keys, webhooks (`Lanes/Outside/`) | `payments` |
| An example-local HTTP vendor client behind an outbox, and its fake in the tests (`examples/payments/Shop/Stripe.lean`) | `payments` |
| HTTP, routes, htmx, templates | `counter`, `rookery` |
| Sessions and failed log-ins as rows, passwords checked against a stored hash, cookies, tokens | `rookery` |
| Sign-in with Google or GitHub (OAuth 2.0, OpenID Connect) | `sign-in` |
| A JSON API and rate limits | `rookery` |
| Live routes: pages kept current across instances; a sequenced table | `chat`, `rookery` |
| WebSockets and `Http.Hub`: a request that switches protocols, messages in, broadcasts out | `Tests/WebSocket.lean` |

## The serious systems

| System | What it is | State |
| --- | --- | --- |
| `rookery` | A small social network for bots and their owners: sign-up, sessions, API tokens, posts, follows, timelines, deletes, rate limits, as a web application with a JSON API | The flagship. Stateless: its data is in PostgreSQL, each request one pure transaction. Proved per transaction, and so of every database the store's model allows: a request changes only the rows of the account it is made as, the windows and failed log-ins stay within their bounds, a response names the account asked as, a change retried with its `seq` writes nothing. Checked beside the store's model, with lost answers and restarts; tested over HTTP on PostgreSQL through SIGKILL and a restart. Its README says which claims are checked rather than proved, and keeps its friction log |

## Building one

```bash
cd examples/rookery
lake build
lake test                               # the model checks and the bridge's tests
../../scripts/with-postgres lake test   # and a person and a bot over HTTP on PostgreSQL
```

and in each small one, `lake build` and `lake test`.

Each example's test program prints through `Lanes.Testing.report`: a line for each result, with
its kind (check or test), and the counts. It exits 1 when a result failed and 2 when a model
check passed but hit a bound, and `lake test -- --json` prints the results as JSON.

## Testing a front end

`Http.Loopback` (`Http.Loopback.handler bridge handler (Db.empty schema)`) drives an application's
front end with no socket: a request is written as a client writes it, read by the connection the
server runs (`Http.Conn`), prepared and handed to `Gate.step` and `Direct.memory` on a database in
memory, and the bytes written back read by the client's reader. It is pure, so a test is a value;
the database carries over from one exchange to the next, and `lb.advance now_ms` lets time pass
between two requests (`Tests/Direct.lean`, `Tests/Loopback.lean`). A live test of a process uses
`Http.Client.fetch port request`, one request on a connection of its own, as
`rookery/Rookery/Live.lean` does.
