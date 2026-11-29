# payments

A shop that charges each order once. An order is a row, placed under the customer's
idempotency key. Its charge is a job of an outbox written in the same transaction, and the
worker beside the application (`Lanes/Db/Worker.lean`) makes it at Stripe
(`Lanes/Services/Stripe/`) under the job's id as the idempotency key. An order is paid when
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
| `STRIPE_KEY_PREFIX` | `shop-` | before a charge's id in its key |
| `SHOP_CURRENCY` | `usd` | every order's currency |
| `SHOP_PAYMENT_METHOD` | unset | confirms every charge at once |
| `LANES_HOST` | `127.0.0.1` | the address to listen on |
| `LANES_MIGRATIONS` | `migrations` | the directory of `.sql` files |

- Stripe remembers an idempotency key by the account for 24 hours. A database made again that
  charges the same account takes another `STRIPE_KEY_PREFIX`, or its first charges are answered
  with the earlier database's payments.
- With `SHOP_PAYMENT_METHOD` unset a payment waits in `requires_payment_method` for the
  customer's browser to confirm it, which this example has no page for. In test mode,
  `SHOP_PAYMENT_METHOD=pm_card_visa` confirms each charge on the server.
- `STRIPE_URL=http://127.0.0.1:12111` runs the shop against stripe-mock, which answers every
  charge and sends no webhook.

## How it works

- `Shop.lean`: the tables, one transaction per request, and what the worker makes of an answer.
  `Config.create` is the PaymentIntent of a charge, with the order in its metadata, and `hook?`
  reads the charge back from a webhook's event.
- `Shop/Web.lean`: the shop over HTTP, in pure functions. A webhook is verified
  (`Stripe.verified`) against the time the server stamped on the request.
- `Shop/Serve.lean` runs the requests on PostgreSQL through the typed store's driver and starts
  the worker, whose attempts are `Stripe.perform`. It decides nothing.
- `Main.lean` reads the environment into `Serve.Deployment`.

## The claims

- Proved (`Shop/Proofs.lean`): the service makes at most one payment for each order, in every
  run the payment model allows, with retries, lost commits and restarts
  (`Shop.charged_at_most_once`). A webhook about the payment made for a charge names that charge
  (`Shop.hook?_create`).
- Checked (`Check.lean`): beside the store's model and the payment model, no order is charged
  twice, an order paid has a payment that succeeded, and an order is paid.
- Tested over HTTP on a database in memory (`Http.Loopback`): an order placed twice under its
  key, refused under another; webhooks forged, late, repeated and about no order.
- Tested as served, on PostgreSQL and the fake Stripe: an order is charged once, under one key,
  when Stripe answers `429` first and when its answer is lost; the answer to a charge pays
  nothing and the webhook does; after a restart nothing is charged again.
- Not tested: Stripe itself. A run in Stripe's test mode needs a test key.
