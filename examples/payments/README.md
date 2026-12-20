# payments

A shop that charges each order once. An order is a row, placed under the customer's
idempotency key. Its charge is a job of the order's id, written in the same transaction, and the
worker beside the application (`Lanes/Db/Lease.lean`) makes it at Stripe
(`Shop/Services/Stripe.lean`) under the job's run as the idempotency key. An order is paid when
Stripe's webhook, signed with the endpoint's secret, says its payment succeeded.

Lanes' API docs, <https://tacitresearch.github.io/lanes/Lanes.html>, document each library module this
application uses: search them before writing a helper.

```bash
cd examples/payments
lake build --wfail    # the application, its proofs, and its tests
lake test             # the proofs built, the shop over HTTP, its CLI and a worker-only replica, then the model checks
LANES_REQUIRE=postgres ../../scripts/with-postgres lake test
export STRIPE_SECRET_KEY=sk_test_placeholder STRIPE_WEBHOOK_SECRET=whsec_placeholder \
  SHOP_PAYMENT_METHOD=pm_card_visa STRIPE_URL=http://127.0.0.1:12111 DATABASE_URL=sqlite:shop.db
lake exe shop cli place k1 1 500    # placed
lake exe shop cli status 1          # placed
lake exe shop 8080                  # the shop and its charge worker, until Ctrl-C
```

The last four lines need no outside service: they keep the shop in a SQLite file (`shop.db`), and
`STRIPE_URL` points the charge worker at a fake Stripe on this machine
(`stripe-mock`, which answers every charge and sends no webhook). With none running there, each
attempt finds no answer and is tried again until the charge fails, and its order stays placed.
While the shop serves, `curl localhost:8080/orders/1` answers `{"status":"placed"}`. With a test
key of your account (`sk_test_…`) and `STRIPE_URL` unset, the charges are made in Stripe's test
mode. `lake exe shop --worker-only 8081` runs the worker alone beside the same file, and
`lake exe shop --memory 8080` keeps the shop in memory instead, for one process. Each also reads
`.env` (`cp .env.example .env`, then fill it in), where a variable the process sets wins
(`docs/DEPLOY.md`).

## Over HTTP and the CLI

- `POST /orders`, a JSON body `{"order": <int>, "amount": <int>}` (`Content-Type:
  application/json`) under an `Idempotency-Key` header, places an order and answers
  `{"placed": <order>}` (`Web.PlacedBody`). The order is an `OrderId` (not negative) and the amount an `Amount`
  (above zero), and the key 1 to 255 visible ASCII characters (`IdempotencyKeys.Key`), each read
  once; a request missing one, or with one malformed, is answered `400` saying which, and a body
  not declared JSON `415`. The same key and order again places nothing new and answers the same;
  the same key for another order or amount, or another key for an order already placed, is
  answered `409`.
- `GET /orders/<order>` answers `{"status": "placed" | "paid" | "declined"}` (`Web.StatusBody`),
  and `404` for no such order. A negative id is no `OrderId`, so its path matches no route (`Path.refine`) and gets the
  router's `404` for an unknown path.
- `POST /stripe/webhook` is the endpoint to register at Stripe, for the events
  `payment_intent.succeeded`, `payment_intent.payment_failed`, `payment_intent.processing`,
  `payment_intent.requires_action` and `payment_intent.canceled`. A request Stripe did not sign
  with the endpoint's secret, or signed more than five minutes before or after it arrived, is
  answered `400` and changes nothing. A signed one is answered `200` with a `Web.HookReply`: about
  a payment this shop did not make, or not an event of a status the shop knows, `"ignored"`;
  about this shop's payment, what it did to its order: `{"entered": {"status": "paid"}}` or
  `"declined"`, or `"unchanged"` when the order is not stored, is of another amount, is in that
  status already, is paid and the payment says declined (nothing unpays an order), or the
  payment's status is one the shop does not act on.
- `shop --worker-only [port]` runs the charge worker and the pruner of the same `Shop.writes`,
  and serves `/healthz`, `/readyz` and `/metrics` with no public route (`App.run`).
- `shop cli (status <order> | place <key> <order> <amount>)` opens the store
  (`App.withStore`), which takes only read-only queries and `Shop.Cmd` commands, runs one, and
  prints what the route answers (`Web.Said`, one table for both). It exits `0` when done; `1`
  when refused, when the store failed, or when the outcome is unknown, saying which; and `2` on
  arguments it does not take, a negative order among them, as no route takes one.

## The environment

`shop` reads its variables once, at the start (`Shop.setup`), from the process's environment
and `.env`, and refuses to start with a list of every one that is not valid. Its own are below;
`.env.example` lists them with the library's (`LANES_HOST`, `LANES_ORIGIN`, `DATABASE_URL` and the
others of `App.envReader`).

| Variable | Default | What |
| --- | --- | --- |
| `STRIPE_SECRET_KEY` | required | the account's secret key |
| `STRIPE_WEBHOOK_SECRET` | required | the endpoint's secret, which differs from the key |
| `STRIPE_URL` | `https://api.stripe.com` | Stripe's origin: `https`, or `http` to `localhost` or a loopback address |
| `STRIPE_NAME` | `shop` (`Shop.appName`) | the shop's name at the account |
| `SHOP_CURRENCY` | `usd` | every order's currency, three lower-case letters |
| `SHOP_PAYMENT_METHOD` | required | what every order is charged to |
| `SHOP_CUSTOMER` | unset | the customer the method is saved to |

- `STRIPE_NAME` is before a charge's id in its idempotency key and in each payment's metadata.
  Stripe keeps a key by the account, and sends the endpoint every payment's events. A second
  database that charges the same account takes another name: its charges would otherwise be
  answered with the first's payments, and its orders paid by them.
- Every order is charged to one payment method, on the server, with the customer absent. A
  shop that keeps its customers' methods would name each order's. `pm_card_visa` works in test
  mode only, so the method has no default: a test method with a live key would fail every
  charge, where a method unset stops the shop at start.
- A charge is sent only within 12 hours of its order's placing (`Config.key_ms`), by the
  worker's clock against the order's stamp (`Config.send`). Stripe forgets an idempotency key
  after 24, so a later repeat could be a second payment. A charge that old is left failed, for
  a person to resolve. This keeps an order to one payment while each clock the shop reads is
  within six hours of Stripe's (`Shop.Expiry.charged_at_most_once`).
- `STRIPE_URL=http://127.0.0.1:12111` runs the shop against stripe-mock, which answers every
  charge and sends no webhook. An `http` origin is taken only to `localhost` or a loopback address, so that the
  secret key never crosses a network in clear text.

## How it works

- `Shop/Config.lean`: what the shop is started with (`Setup`) and its reader (`setup`): the
  domain's `Config`, and the types it reads, `Stripe.Account`, `Stripe.Origin`, `Stripe.Name`
  (a `Jobs.KeyName` of at most 200 characters) and `Currency`.
- `Shop/Services/Stripe.lean`: the Stripe client. The request that makes a PaymentIntent under a
  key (`Client.Call.keyed`), how Stripe's answer reads (`Stripe.interpret`), and how a webhook is verified
  (`Stripe.verified`) against the raw body and the time the server stamped on the request.
- `Shop/Schema.lean`: the tables (`orders`, `charges`, `placed`) and the refined `OrderId` and
  `Amount` the rows, the commands, the routes and the replies hold, so that a negative id or an
  amount of nothing cannot reach a command, nor an id and an amount swapped.
  `Shop/Migrations.lean`: the pinned day-1 migration, its tables written out.
- `Shop/Domain.lean`: placing an order under `IdempotencyKeys.once`, which
  adds it and enqueues its charge in one transaction and records its answer (`Placed`) under the
  key; settling an order from a webhook, which says what it did (`Settled`); reading its status,
  which cannot fail; the commands (`Cmd`, `cmdHandler`) and the pruner's task; and the invariant
  every write keeps (`ShopInv`, `deriving Decidable`), written once for the checks (`shopInv`).
- `Shop/Jobs.lean`: the charge worker. Whether an attempt is sent and under which key
  (`Config.send`, the library's key of the job's run, `Jobs.Run.key`), how Stripe's answers read
  (`classify`) and its webhooks (`Config.hook?`), what
  an answer records (`onChargeAnswered`, which saves the PaymentIntent's id on the order in the
  lease-fenced transaction), and `Shop.writes`, everything the shop writes with.
- `Shop/Web.lean`: the routes, each endpoint's own reply (`PlacedBody`, `StatusBody`,
  `HookReply`), and `Web.Said`, the one table every answer is said by, over HTTP and on the CLI. A request that is no order (`PlaceProblem`) and a webhook (`Hook`: an event, one
  ignored, or unsigned) are each a type of their own, read once at the edge.
- `Shop/Serve.lean`: the `App.Config` made from a `Setup` (`Serve.app`, pure), the charge
  worker bound to Stripe (`Serve.workers`), and the CLI (`Serve.cli`). It decides no policy:
  `stripePerform` reads the clock and performs what `Config.send` says.
- `Main.lean`: `App.run { Serve.app (← Environment.load setup …) with stores } args`, linking
  PostgreSQL and SQLite.
- `Shop/Model/{Stripe,Expiry,Service}.lean`: the payment service's lifecycle, the worker beside a
  Stripe whose keys expire, and the shop as `Check.Service.model` runs it; the proofs and the
  tests import them, `Main` does not.

## The claims

`SPEC.md` holds the statement of each gated theorem. `python3 scripts/app_mutants.py payments`,
from the repository's root, breaks the shop's code one guarantee at a time and checks that a
proof, or a test it lists, stops it.

- Proved: the payment service makes at most one payment for each order, in every state
  `Check.Service.model` reaches of the shop's charge workers beside any request through
  `Web.router` and the payment model, whatever crashes, fails, is not answered or commits late
  (`Shop.charged_at_most_once`, `Shop.route_noCalls`). That payment model's keys do not expire.
  Beside a Stripe that forgets a key any time from 24 hours after first taking a request under it
  (`Shop.Expiry.machine`), with clocks of the shop's that read within `skew` of Stripe's, the
  worker's send decision alone keeps each order to one payment while `key_ms` plus twice `skew` is
  within the 24 hours (`Shop.Expiry.charged_at_most_once`): a request sent finds its order's key
  still kept (`Shop.Expiry.kept_of_sent`), an attempt within its key's time is sent and makes the
  payment (`Shop.Expiry.send_within`, `Shop.Expiry.attempt_charges`), and one past it is given up
  and fails the charge (`Shop.Expiry.send_past`). Not proved: the two models as one, with the
  workers, the store's faults and expiring keys together.
- Proved: every order is placed with the charge of its id or not at all, whichever of the shop's
  transactions commit: commands, the charge worker's, and the pruner's, which deletes placed keys
  and never a charge row (`Shop.cmd_preserves`, `Shop.writes_preserves`,
  `Shop.pruneTasks_preserve`, `Shop.shopInv_always`, `Shop.shopInv_served`). Once an order is
  `paid`, no SQL commit or database crash deletes it, changes its `paid` status, or alters its
  amount (`Shop.writes_stepPreserves_paid`, `Shop.paid_step_sql`, `Shop.paid_monotonic_sql`).
- Proved: replaying `placeOrder` with the same key and payload, on the database its first commit
  left, is idempotent (`Shop.placeOrder_idempotent`; a replay after other commits is not covered),
  and reusing a key with a different payload aborts with `ShopError.keyPayloadMismatch`
  (`Shop.placeOrder_payload_mismatch`). Each write command commits under stated preconditions and
  stores what it says, leaving every other row as it was: an order placed under an unused key is
  stored with its pending charge and the key's entry (`Shop.placeOrder_places`), an order stored
  already is answered `refused` under a new key (`Shop.placeOrder_refuses`), a webhook of a
  payment that succeeded stores its unpaid order paid with the PaymentIntent's id
  (`Shop.webhookTxn_pays`) and one of a payment declined stores its placed order declined
  (`Shop.webhookTxn_declines`), and a payment made is saved on its order
  (`Shop.onChargeAnswered_saves`), except by a finish whose lease is stale
  (`Shop.onChargeAnswered_fenced`).
- The shop uses `RoutePolicy.api` for its JSON endpoints. The proof
  `Shop.Web.api_anonymous` checks that the group is mounted, extracts no credentials and
  serves only anonymous endpoints under this policy. Put cookie-authenticated pages in
  their own group with CSRF checks enabled.
- Proved: a webhook command is issued only for a request Stripe signed, its signature the HMAC of
  the body with the endpoint's secret at a time within five minutes of its arrival
  (`Shop.Web.router_webhook_signed`); no two routes answer one request
  (`Shop.Web.router_routesDisjoint`), and a method a path does not allow is answered `405`
  (`Shop.Web.router_405_on_wrong_method`). `GET /orders/<order>` is served by its handler, which
  answers, on any database, the status of the order stored under its id, or `404`
  (`Shop.Web.orderStatus_shows`). A webhook
  about the payment the shop made for a charge names
  that charge, another shop's says nothing, and a webhook changes only an order of its payment's
  amount (`Shop.hook?_create`, `Shop.hook?_other`, `Shop.hook?_named`, `Shop.settle_amount`).
- Proved: beside tasks that commit only an order placed or a webhook, no two attempts in flight
  are of one charge under one lease, and a charge recorded done had its call answered
  (`Shop.charges_oneLease`, `Shop.charges_doneAnswered`). A charge is failed at once when Stripe
  rejected it with a status other than `429`, and only then, and its job's note is the status and
  Stripe's error code (`Shop.classify_rejected`, `Shop.classify_fatal`).
- Checked (`Tests/Service.lean`): in `Check.Service.model`, with two charge workers, orders and
  signed webhooks sent through `Web.router`, and the payment model: the invariant the proofs keep
  (`shopInv`: every order has its charge job, under its own key, run once), no order is charged
  twice, an order paid has a payment that succeeded, and an order is paid;
  with a crash, an attempt not answered, a store call not answered that commits late, and a
  rejection. Simulated runs take two orders and every fault at once.
- Checked (`Tests/Expiry.lean`): beside a Stripe whose keys expire, with `key_ms` of 12 hours and
  the clocks six hours apart either way, no order is charged twice, an order is charged, a key is
  forgotten and an attempt past its key's time is given up; with the clocks a millisecond further
  apart, and without the guard of `Config.send`, an order is charged twice.
- Tested over HTTP on a database in memory (`Http.Loopback`), each answer against `Web.Said`: an
  order placed twice under its key, refused under another key or for another amount, and refused
  without a key, with a bad key or body; webhooks forged, late, early, with a body other than the
  one signed, of another amount, about no order, and about another shop's payment for an order of
  the same number, each answered with what it did. Not proved: that every request Stripe signed is acted on; these tests check it
  at the tolerance and one past it.
- Tested as served, on PostgreSQL and the fake Stripe: an order is charged once, under one key,
  Stripe's id is saved on the order before any webhook arrives, retries on `429` and on a lost
  answer reuse the same key, the answer to a charge pays nothing and the webhook does, after a
  restart nothing is charged again, and a charge past its key's time is not sent.
- Tested as operated, on SQLite and the fake Stripe: `shop cli` places an order and reads it, and
  `shop --worker-only` serves `/readyz`, `/healthz` and `/metrics`, no public route, and charges
  the order. The reader takes its defaults and refuses, each with its message, a bad currency, a
  name with a colon, a `STRIPE_URL` that is no origin or `http` to a host other than `localhost`
  or a loopback address, a payment method unset, and a webhook secret equal to the key.
- Not tested: Stripe itself. A run in Stripe's test mode needs a test key.
