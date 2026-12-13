# payments

A shop that charges each order once. An order is a row, placed under the customer's
idempotency key. Its charge is a job of the order's id, written in the same transaction, and the
worker beside the application (`Lanes/Db/Lease.lean`) makes it at Stripe
(`examples/payments/Shop/Services/Stripe.lean`) under the job's run as the idempotency key. An order is paid when
Stripe's webhook says its payment succeeded.

```bash
cd examples/payments
lake build            # the application, the proofs and the tests
lake test             # the model check and the shop over HTTP in memory; with
                      # LANES_POSTGRES=host:port, the shop served on it with a fake Stripe too
STRIPE_SECRET_KEY=sk_test_… STRIPE_WEBHOOK_SECRET=whsec_… lake exe shop 8080
STRIPE_SECRET_KEY=sk_test_… STRIPE_WEBHOOK_SECRET=whsec_… lake exe shop --worker-only 8081
STRIPE_SECRET_KEY=sk_test_… STRIPE_WEBHOOK_SECRET=whsec_… lake exe shop cli status 1
```

`../../scripts/with-postgres lake test` makes a PostgreSQL for the run.

## Over HTTP and CLI

- `POST /orders`, a JSON body `{"order": <int>, "amount": <int>}` (`Content-Type: application/json`)
  with an `Idempotency-Key`, places an order and returns JSON (`{"status": "placed"|"paid"|"declined"}`).
  The same key again places nothing new. Another key for an order already placed is answered
  `409`.
- `GET /orders/<order>` answers JSON (`{"order": <int>, "amount": <int>, "status": "placed"|"paid"|"declined"}`).
- `POST /stripe/webhook` is the endpoint to register at Stripe, for the events
  `payment_intent.succeeded`, `payment_intent.payment_failed`, `payment_intent.processing`,
  `payment_intent.requires_action` and `payment_intent.canceled`. A request Stripe did not sign
  with the endpoint's secret, or signed more than five minutes before it arrived, is answered
  `400`.
- `shop --worker-only [port]` starts the same pure `App.Spec` (`Shop.spec`: charge outbox worker,
  recurring schedule worker, and pruners) and `/healthz`, `/readyz`, `/metrics` with
  `Http.Router.empty`, exposing zero public HTTP routes.
- `shop cli (status <order> | place <key> <order> <amount> | schedule <key> <every_ms>)` opens the
  store through `App.withStore`, exposing only read-only `QueryM` queries and proved `Shop.Cmd`
  commands (`ShopInv` holds by type).

## The environment

`shop` reads these once, at the start, and refuses to start with a list of every one that is
not valid. PostgreSQL is named by libpq's variables (`PGHOST`, `PGPORT`, `PGUSER`,
`PGPASSWORD`, `PGDATABASE`).

| Variable | Default | What |
| --- | --- | --- |
| `STRIPE_SECRET_KEY` | required | the account's secret key |
| `STRIPE_WEBHOOK_SECRET` | required | the endpoint's secret |
| `STRIPE_URL` | `https://api.stripe.com` | Stripe's origin |
| `STRIPE_NAME` | `shop` | the shop's name at the account |
| `SHOP_CURRENCY` | `usd` | every order's currency |
| `SHOP_PAYMENT_METHOD` | `pm_card_visa` | what every order is charged to |
| `SHOP_CUSTOMER` | unset | the customer the method is saved to |
| `LANES_HOST` | `127.0.0.1` | the address to listen on |

- `STRIPE_NAME` is before a charge's id in its idempotency key and in each payment's metadata.
  Stripe keeps a key by the account, and sends the endpoint every payment's events. A second
  database that charges the same account takes another name: its charges would otherwise be
  answered with the first's payments, and its orders paid by them.
- Every order is charged to one payment method, on the server, with the customer absent. A
  shop that keeps its customers' methods would name each order's. `pm_card_visa` works in test
  mode only.
- A charge is sent only within 12 hours of its order's placing (`Config.key_ms`), by the
  worker's clock against the order's stamp (`Config.send`). Stripe forgets an idempotency key
  after 24, so a later repeat could be a second payment. A charge that old is left failed, for
  a person to resolve. This keeps an order to one payment while each clock the shop reads is
  within six hours of Stripe's (`Shop.Expiry.charged_at_most_once`).
- `STRIPE_URL=http://127.0.0.1:12111` runs the shop against stripe-mock, which answers every
  charge and sends no webhook.

## How it works

- `Shop/Domain.lean`: the `lanes_data schema ShopDb` (`orders`, `charges`, `placed`, `schedules`),
  Day-1 migration (`Shop.migrations` via `Db.Migration.ofSchema`), `IdempotencyKeys.once` with
  `requestHash` payload-mismatch rejection, recurring schedules (`Shop.scheduleJob`), and pure
  `DbM` transactions.
- `Shop/Jobs.lean`: the charge and schedule workers' configuration (`Config.lease`,
  `Config.scheduleLease`, `Shop.chargeWorker`, `Shop.scheduleWorker`), how it reads Stripe's
  answers (`classify`), `onChargeFinished` and `onChargeAnswered` (saving Stripe's PaymentIntent id
  or idempotency key on the order in one lease-fenced transaction), `Config.send` (whether an
  attempt is sent, under which key, or given up because Stripe may have forgotten the key),
  `Shop.Cmd` / `cmdHandler`,
  `Shop.pruneTasks`, and the pure `Shop.spec` (`App.Spec`). `Config.create` builds the
  PaymentIntent metadata, and `Config.hook?` reads the charge back from a webhook's event.
- `Shop/Services/Stripe.lean`: example-local Stripe PaymentIntents client and webhook verifier.
- `Shop/Web.lean`: the shop over HTTP (`Http.Router`), decoding JSON orders with `Request.json?`,
  answering with `Response.ofJson`, and mapping 4-way `Db.Outcome` (including `409` on
  `Idempotency-Key` payload mismatch and on a charge taken). Its table answers every
  `ShopError`, those no route raises too. A webhook is verified (`Stripe.verified`) against the raw
  request body and the time the server stamped on the request.
- `Shop/Serve.lean`: `Serve.workers` (binding `stripePerform` and `schedulePerform` via
  `App.BoundWorker` to pure `Shop.spec`), `Serve.runCli` (`App.withStore`), and `Serve.run`
  (`--worker-only` and normal serving). It decides nothing: `stripePerform` reads the clock and
  performs what `Config.send` says.
- `Main.lean` reads the environment and runs `Serve.appConfig` through `Serve.run`.

## The claims

- Proved (`Proofs/Service.lean`, `Proofs/Charged.lean`, `Proofs/Domain.lean`): the payment service
  makes at most one payment for each order, in every state `Check.Service.model` reaches of the
  shop's charge workers beside any request through `Web.router` and the payment model, whatever
  crashes, fails, is not answered or commits late (`Shop.charged_at_most_once`, `Shop.route_noCalls`).
  That payment model's keys do not expire. Beside a Stripe that forgets a key any time from 24
  hours after first taking a request under it (`Proofs/Expiry.lean`, `Shop.Expiry.machine`),
  with clocks of the shop's that read within `skew` of Stripe's, the worker's send decision
  alone keeps each order to one payment while `key_ms` plus twice `skew` is within the 24 hours
  (`Shop.Expiry.charged_at_most_once`): a request sent finds its order's key still kept
  (`Shop.Expiry.kept_of_sent`), an attempt within its key's time is sent and makes the payment
  (`Shop.Expiry.send_within`, `Shop.Expiry.attempt_charges`), and one past it is given up and
  fails the charge (`Shop.Expiry.send_past`). Not proved: the two models as one, with the
  workers, the store's faults and expiring keys together.
  Every order is placed with the charge of its id or not at all, whichever of the shop's
  transactions commit: commands, the charge and schedule workers, and the pruner's,
  which deletes placed keys and never a charge row (`Proofs/Spec.lean`: `Shop.spec_preserves`,
  `Shop.pruneTasks_preserve`, `Shop.charged_preserves`, `Shop.charged_store_always`,
  `Shop.charged_sql_always`, `Shop.shopInv_ofApp`). Once an order is `paid`, no SQL commit or database crash ever
  deletes it, changes its `paid` status, or alters its amount (`Shop.spec_stepPreserves_paid`,
  `Shop.paid_step_sql`, `Shop.paid_monotonic_sql`). Replaying `placeOrder` with the same key
  and payload is idempotent (`Shop.placeOrder_idempotent`), reusing a key with a different payload
  aborts with `ShopError.keyPayloadMismatch` (`Shop.placeOrder_payload_mismatch`), and an abort in
  `onChargeFinished` rolls back the enclosing job finish atomically (`Shop.onChargeFinished_atomic`).
  Each write command commits under stated preconditions, and stores what it says, leaving every
  other row as it was: an order placed under an unused key is stored with its pending charge and
  the key's entry (`Shop.placeOrder_places`), a webhook of a payment that succeeded stores its
  unpaid order paid with the PaymentIntent's id (`Shop.webhookTxn_pays`) and one of a payment
  declined stores its placed order declined (`Shop.webhookTxn_declines`), a charge answered with a
  payment made or ended done saves its id on the order (`Shop.onChargeAnswered_saves`,
  `Shop.onChargeFinished_saves`). An order that is stored is answered `refused` under a new
  key (`Shop.placeOrder_refuses`), and a charge done on an order that has a charge id leaves it
  (`Shop.onChargeFinished_keeps_id`). On any database with no schedule under its key, `scheduleJob`
  commits for every drawn id no stored schedule has (`DbM.wpTotalFresh`), stores the job pending
  under that id and changes nothing else (`Shop.scheduleJob_schedules`); a key scheduled already
  is answered `noted` with the database as it was (`Shop.scheduleJob_dedupes`). That the store
  draws a free id is assumed, not proved: on a taken one `scheduleJob` aborts with
  `ShopError.idCollision`, and `shop cli schedule` says to try again, as another attempt draws
  another id.
  Beside tasks that commit only an order placed or a webhook, no two attempts in flight are of one
  charge under one lease, and a charge recorded done had its call answered (`Proofs/Leases.lean`:
  `Shop.charges_oneLease`, `Shop.charges_doneAnswered`).
  A webhook about the payment the shop made for a charge names that charge, another shop's says
  nothing, and a webhook changes only an order of its payment's amount (`Shop.hook?_create`,
  `Shop.hook?_other`, `Shop.hook?_named`, `Shop.settle_amount`). A charge is failed at once when
  Stripe rejected it with a status other than `429`, and only then, and its job's note is the status
  and Stripe's error code (`Shop.classify_rejected`, `Shop.classify_fatal`).
- Checked (`Tests/Service.lean`): in `Check.Service.model`, with two charge workers, orders and
  signed webhooks sent through `Web.router`, and the payment model: no order is charged twice,
  every order has its charge job, an order paid has a payment that succeeded, and an order is paid;
  with a crash, an attempt not answered, a store call not answered that commits late, and a
  rejection. Simulated runs take two orders and every fault at once.
- Checked (`Tests/Expiry.lean`): beside a Stripe whose keys expire, with `key_ms` of 12 hours
  and the clocks six hours apart either way, no order is charged twice, an order is charged, a
  key is forgotten and an attempt past its key's time is given up; with the clocks a
  millisecond further apart, and without the guard of `Config.send`, an order is charged twice.
- Tested over HTTP on a database in memory (`Http.Loopback`): an order placed twice under its
  key, `409` on payload mismatch, refused under another key; webhooks forged, late, repeated, of
  another amount, about no order, and about another shop's payment for an order of the same number.
- Tested on the transactions (`Tests/Main.lean`): a charge whose id another job holds aborts
  the order as `ShopError.chargeTaken`, a schedule drawn a taken id as `ShopError.idCollision`,
  a schedule too large for its row as `ShopError.jobTooLarge` and one with a period not above
  zero as `ShopError.periodNotPositive`; `Web.onOutcome` gives them `409`, `503`, `422` and `422`.
- Tested as served, on PostgreSQL and the fake Stripe: an order is charged once, under one key,
  `onChargeFinished` persists `stripe_charge_id` on `orders` before any webhook arrives, retries on
  `429` and lost answer reuse the same key, the answer to a charge pays nothing and the webhook does,
  after a restart nothing is charged again, and a charge past its key's time is not sent.
- Not tested: Stripe itself. A run in Stripe's test mode needs a test key.
