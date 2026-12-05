# payments

A shop that charges each order once. An order is a row, placed under the customer's
idempotency key. Its charge is a job of the order's id, written in the same transaction, and the
worker beside the application (`Lanes/Db/Worker.lean`) makes it at Stripe
(`examples/payments/Shop/Services/Stripe.lean`) under the job's run as the idempotency key. An order is paid when
Stripe's webhook says its payment succeeded.

```bash
cd examples/payments
lake build            # the application, the proofs and the tests
lake test             # the model check and the shop over HTTP in memory; with
                      # LANES_POSTGRES=host:port, the shop served on it with a fake Stripe too
STRIPE_SECRET_KEY=sk_test_… STRIPE_WEBHOOK_SECRET=whsec_… lake exe shop 8080
```

`../../scripts/with-postgres lake test` makes a PostgreSQL for the run.

## Over HTTP

- `POST /orders`, a form of `order` and `amount` with an `Idempotency-Key`, places an order.
  The same key again places nothing new. Another key for an order already placed is answered
  `409`.
- `GET /orders/<order>` answers `placed`, `paid` or `declined`.
- `POST /stripe/webhook` is the endpoint to register at Stripe, for the events
  `payment_intent.succeeded`, `payment_intent.payment_failed`, `payment_intent.processing`,
  `payment_intent.requires_action` and `payment_intent.canceled`. A request Stripe did not sign
  with the endpoint's secret, or signed more than five minutes before it arrived, is answered
  `400`.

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
| `LANES_MIGRATIONS` | `migrations` | the directory of `.sql` files |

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

- `Shop/Domain.lean`: the tables, outbox queue, and one pure transaction per request.
- `Shop/Jobs.lean`: the outbox worker config, Stripe verdict classifier (`classify`), and store/world
  wiring. `Config.create` is the PaymentIntent of a charge, with the shop's name, the order and when
  it was placed in its metadata. `Config.hook?` reads the charge back from a webhook's event,
  and reads nothing from a payment without the shop's name.
- `Shop/Services/Stripe.lean`: example-local Stripe PaymentIntents client, webhook verifier, and
  payment lifecycle model.
- `Shop/Web.lean`: the shop over HTTP, in pure functions. A webhook is verified
  (`Stripe.verified`) against the time the server stamped on the request.
- `Shop/Serve.lean` runs the requests on PostgreSQL through the typed store's driver and starts
  the worker, whose attempts are `Stripe.perform`. It decides nothing.
- `Main.lean` reads the environment into `Serve.Deployment`.

## The claims

- Proved (`Proofs/Domain.lean`, `Proofs/Stripe.lean`): the service makes at most one payment for each order, in every
  run the payment model allows, with retries, lost commits and restarts
  (`Shop.charged_at_most_once`). A webhook about the payment the shop made for a charge names
  that charge, another shop's says nothing, and a webhook changes only an order of its
  payment's amount (`Shop.hook?_create`, `Shop.hook?_other`, `Shop.hook?_named`,
  `Shop.settle_amount`). A charge is failed at once when Stripe rejected it with a status
  other than `429`, and only then, and its job's note is the status and Stripe's error code
  (`Shop.classify_rejected`, `Shop.classify_fatal`).
- Proved (`Proofs/Charged.lean`): an order in every database
  the store may hold has its charge attempted at Stripe under the order's id, or given up
  (`Shop.charged_at_least_once`), from the proved contract of jobs
  (`Lanes/Semantics/JobContract.lean`, `Lanes.Db.Jobs.Contract.worker_atLeastOnce`). An order is
  placed with the charge of its id or not at all (`Shop.charged_preserves`).
- Checked (`Tests/Main.lean`, with fake Stripe in `Tests/Fakes/Stripe.lean`): beside the store's model and the payment model, no order is charged
  twice, an order paid has a payment that succeeded, and an order is paid. A charge is failed
  by a rejection, and one so failed has its order paid. An order paid in every database the
  store may hold stays paid. `lake test` checks it four times: with a restart only, where a
  declined webhook comes to an order paid; with a crash, a restart and messages lost and
  reordered, where a webhook overtakes the answer that made its payment; with a message handed
  over twice and messages reordered; and with a restart and calls to the store failed and not
  answered, where a call is answered failed. Each fails unless its faults fired and its witnesses
  were reached. `lake exe check --large` runs the last three at wider bounds, nightly, the duplicate one on an ordered link.
- Tested over HTTP on a database in memory (`Http.RouterLoopback`): an order placed twice under its
  key, refused under another; webhooks forged, late, repeated, of another amount, about no
  order, and about another shop's payment for an order of the same number.
- Tested as served, on PostgreSQL and the fake Stripe: an order is charged once, under one key,
  when Stripe answers `429` first and when its answer is lost; the answer to a charge pays
  nothing and the webhook does; after a restart nothing is charged again; a charge past its
  key's time is not sent.
- Not tested: Stripe itself. A run in Stripe's test mode needs a test key.
