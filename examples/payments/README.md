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

- `POST /orders`, a form of `order` and `amount` with an `Idempotency-Key`, places an order.
  The same key again places nothing new. Another key for an order already placed is answered
  `409`.
- `GET /orders/<order>` answers `placed`, `paid` or `declined`.
- `POST /stripe/webhook` is the endpoint to register at Stripe, for the events
  `payment_intent.succeeded`, `payment_intent.payment_failed`, `payment_intent.processing`,
  `payment_intent.requires_action` and `payment_intent.canceled`. A request Stripe did not sign
  with the endpoint's secret, or signed more than five minutes before it arrived, is answered
  `400`.
- `shop --worker-only [port]` starts the same `App.Spec` (`Serve.spec`: charge outbox worker,
  recurring schedule worker, and pruners) and `/healthz`, `/readyz`, `/metrics` with
  `Http.Router.empty`, exposing zero public HTTP routes.
- `shop cli (status <order> | place <key> <order> <amount> | schedule <key> <every_ms>)` opens the
  store through `App.withStore`, exposing only read-only `QueryM` queries and proved `ShopCmd`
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
- A charge is sent only within 12 hours of its order's placing (`Config.key_ms`). Stripe
  forgets an idempotency key after 24, so a later repeat could be a second payment. A charge
  that old is left failed, for a person to resolve.
- `STRIPE_URL=http://127.0.0.1:12111` runs the shop against stripe-mock, which answers every
  charge and sends no webhook.

## How it works

- `Shop/Domain.lean`: the `lanes_data schema ShopDb` (`orders`, `charges`, `placed`, `schedules`),
  pinned Day-1 migration (`Shop.migrations` via `Db.Migration.ofOps`), `Keys.onceM` with
  `requestHash` payload-mismatch rejection, recurring schedules (`Shop.scheduleJob`), and pure
  `DbM` transactions.
- `Shop/Jobs.lean`: the charge and schedule workers' configuration (`Config.lease`,
  `Config.scheduleLease`), how it reads Stripe's answers (`classify`), `onChargeFinished` (saving
  the charge's key on its order in the transaction that records the charge done), and `ShopCmd`:
  every transaction the router or CLI commits, run by `cmdHandler`. `Config.create` is the
  PaymentIntent of a charge, with the shop's name, the order and when it was placed in its metadata.
  `Config.hook?` reads the charge back from a webhook's event, and reads nothing from a payment
  without the shop's name.
- `Shop/Services/Stripe.lean`: example-local Stripe PaymentIntents client and webhook verifier.
- `Shop/Web.lean`: the shop over HTTP (`Http.Router`), validating orders with `Form.Parser` and
  mapping 4-way `Db.Outcome` (including `409` on `Idempotency-Key` payload mismatch). A webhook is
  verified (`Stripe.verified`) against the time the server stamped on the request.
- `Shop/Serve.lean`: `Serve.spec` (`App.Spec`: `cmdHandler`, the Stripe charge worker, the
  recurring schedule worker, and the pruner's tasks), `Serve.runCli` (`App.withStore`), and
  `Serve.run` (`--worker-only` and normal serving). It decides nothing.
- `Main.lean` reads the environment and runs `Serve.appConfig` through `Serve.run`.

## The claims

- Proved (`Proofs/Service.lean`, `Proofs/Charged.lean`, `Proofs/Domain.lean`): the payment service
  makes at most one payment for each order, in every state `Check.Service.model` reaches of the
  shop's charge workers beside any request through `Web.router` and the payment model, whatever
  crashes, fails, is not answered or commits late (`Shop.charged_at_most_once`, `Shop.route_front`).
  Every order is placed with the charge of its id or not at all, whichever of the shop's
  transactions commit: commands, the charge worker's with `onChargeFinished`, and the pruner's,
  which deletes placed keys and never a charge row (`Proofs/Spec.lean`: `Shop.spec_keeps`,
  `Shop.pruneTasks_keep`, `Shop.charged_preserves`, `Shop.charged_store_always`,
  `Shop.charged_sql_always`). Once an order is `paid`, no SQL commit or database crash ever
  deletes it, changes its `paid` status, or alters its amount (`Shop.spec_stepKeeps_paid`,
  `Shop.paid_step_sql`, `Shop.paid_monotonic_sql`). Replaying `placeOrder` with the same key
  and payload is idempotent (`Shop.placeOrder_idempotent`), reusing a key with a different payload
  aborts with `ShopError.keyPayloadMismatch` (`Shop.placeOrder_payload_mismatch`), and an abort in
  `onChargeFinished` rolls back the enclosing job finish atomically (`Shop.onChargeFinished_atomic`).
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
- Tested over HTTP on a database in memory (`Http.Loopback`): an order placed twice under its
  key, `409` on payload mismatch, refused under another key; webhooks forged, late, repeated, of
  another amount, about no order, and about another shop's payment for an order of the same number.
- Tested as served, on PostgreSQL and the fake Stripe: an order is charged once, under one key,
  `onChargeFinished` persists `stripe_charge_id` on `orders` before any webhook arrives, retries on
  `429` and lost answer reuse the same key, the answer to a charge pays nothing and the webhook does,
  after a restart nothing is charged again, and a charge past its key's time is not sent.
- Not tested: Stripe itself. A run in Stripe's test mode needs a test key.
