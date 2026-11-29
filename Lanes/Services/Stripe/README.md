# Stripe

Status: **checked: model plus oracle**. `examples/payments` proves a property against the model
and runs on the client. Its tests are `Tests/Stripe.lean`.

- **Client**: `Client.lean`, `IO/Client.lean`. It makes a PaymentIntent
  (`POST /v1/payment_intents`) under an idempotency key, and reads a webhook: its signature
  (`verified`) and its event (`event?`). `Stripe.perform` is an attempt of a job of an outbox.
- **Model**: `Payments.lean`, a payment with the statuses and webhooks Stripe documents for a
  PaymentIntent. It is a lifecycle of the core's shape of services that hold things which change
  on their own (`Lanes/Outside/Effects/Basic.lean`), behind idempotency keys
  (`Lanes/Outside/Idempotent.lean`) and with webhooks (`Lanes/Outside/Events.lean`).
  `examples/payments` proves a shop charges each order at most once against it.
- **Fake**: `Testing.lean`, for an application's tests. It honours idempotency keys, and
  Stripe's test payment methods say what becomes of a payment.
- **Oracle**: Stripe's Python library for the request and the signature, and stripe-mock for the
  request against Stripe's OpenAPI description (`oracles/README.md`, "Stripe").

## What the client proves, and what it assumes

Proved (`ClientSound.lean`):

- The form Stripe is sent reads back as exactly the fields of the payment (`call_form`), under
  the key given (`call_key`).
- Two jobs never share an idempotency key (`jobKey_injective`).
- A webhook is taken only when its header carries the HMAC, under the endpoint's secret, of its
  body and a time no more than the tolerance ago (`verified_signed`).
- An event read is one the payment model reports (`event?_reported`).

Assumed, and owed to a run in Stripe's test mode (issue #411):

- Stripe behaves as `Payments.lean` says. stripe-mock reads no idempotency key, so nothing here
  checks the model's keys against Stripe.
- A webhook's event has the shape `event?` reads: `type`, and the PaymentIntent in
  `data.object` with its `id`, `status`, `amount` and `metadata`.

## What an answer means

`Stripe.interpret` reads an answer in the model's terms.

| Answer | Read as |
| --- | --- |
| `200` with a PaymentIntent | made, in its status |
| `402` with a PaymentIntent | made, and declined |
| `409`, `idempotency_error` | a repeat refused |
| anything else | unknown |

- A `401`, a `400` and a `429` are read as unknown, though Stripe made no payment. The model has
  no answer that says a first request did nothing. A job answered so is attempted again under its
  key, until its attempts run out (issue #412).
- The client has no retrieve, list, capture, cancel or refund (issue #325).
- Stripe forgets an idempotency key after 24 hours, and the model's keys do not expire (issue
  #325). A job's lease and backoff are far shorter.
- Stripe remembers a key by the account. Two databases that charge one account take two prefixes
  (`perform`'s `keyPrefix`), or a job of one is answered with the other's payment.

## A payment from an outbox

The charge is a job written in the transaction that places the order, and the outbox's worker
(`Lanes/Db/Worker.lean`) performs it through `Stripe.perform`. The job's id, after a prefix, is
the idempotency key, the same at every attempt. `Worker.once_each` says each job takes effect at
most once at a service that honours keys. An order is paid by Stripe's webhook, never by the
answer to the charge. `examples/payments` is that shop.
