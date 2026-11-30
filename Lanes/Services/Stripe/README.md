# Stripe

Status: a client checked against two oracles, and a model with **no recorded run**. Nothing
here has run against Stripe: the model's keys and a payment's moves wait for a run in test mode
(issue #411). `examples/payments` proves a property against the model and runs on the client.
Its tests are `Tests/Stripe.lean`.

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
  request against Stripe's OpenAPI description (`oracles/README.md`, "Stripe"). Neither checks
  the model.

## What the client can finish

One kind of payment: confirmed at once on the server, with the customer absent.

- In test mode, with one of Stripe's test methods, as `pm_card_visa`.
- Live, with a payment method saved to a customer: `Create.customer` names the customer, and
  the request is `off_session`, so a card that asks for the customer is declined.
- It makes no payment for a browser to confirm. It does not read a PaymentIntent's
  `client_secret`, and has no retrieve, list, capture, cancel or refund (issue #325).

## What the client proves, and what it assumes

Proved (`ClientSound.lean`):

- The form Stripe is sent reads back as exactly the fields of the payment (`call_form`), under
  the key given (`call_key`).
- Two runs never share an idempotency key, of one job or of two, of one application or of two
  (`jobKey_injective`).
- An attempt sent is sent before Stripe forgets a key first sent when the job's work was made
  (`sendable_live`).
- A webhook is taken only when its header carries the HMAC, under the endpoint's secret, of its
  body and a time no more than the tolerance ago (`verified_signed`).
- An event read is one the payment model reports (`event?_reported`).

Assumed, and owed to a run in Stripe's test mode (issue #411):

- Stripe behaves as `Payments.lean` says: a repeat under a key is answered as the first was, and
  a payment moves only as the lifecycle allows.
- Stripe takes the request as stripe-mock's validator does, and runs it as documented.
- A webhook's event has the shape `event?` reads: `type`, and the PaymentIntent in
  `data.object` with its `id`, `status`, `amount` and `metadata`.

## What an answer means

`Stripe.interpret` reads an answer as a `Stripe.Answer`, and `Answer.modelled` says what the
payment model makes of it.

| Answer | `Stripe.Answer` | The model reads |
| --- | --- | --- |
| `200` with a PaymentIntent | `made`, in its status | made |
| `402` with a PaymentIntent | `made`, declined | made |
| `409`, `idempotency_error` | `refused` | a repeat refused |
| any other `4xx` but `402`, with Stripe's error | `rejected` | unknown |
| anything else | `uncertain` | unknown |

- `refused`, `rejected` and `uncertain` carry the status and Stripe's error `code`, or its
  `type` when the error has no code.
- Stripe's error is the body's `error` object with a `type`. A `4xx` without one, as a proxy's
  `408` or `403` page, is `uncertain`.
- A `rejected` says this request made no payment. An earlier attempt under the same key may
  have: Stripe authenticates a repeat before it replays the first answer, so after a payment
  whose answer was lost and a key rolled, the repeat gets a `401`.
- So a job failed by a rejection is not a payment not made. An application does not cancel an
  order on it; `examples/payments` settles an order by webhook only, and its check reaches a
  charge failed by a rejection with its order paid.
- The model reads `rejected` as unknown, after which the payment may exist.
- An application's `classify` decides what a job does with each. `examples/payments` fails a
  charge at once on a `rejected` other than a `429`, and tries again after a `429`, a
  `refused` and an `uncertain`.
- A world whose adapter answers with `Stripe.Answer` reads it at the model with
  `Rpc.Server.read Answer.modelled`.

## Keys

- A run's key is the application's name, a colon and the run's key, the job's id, a colon and
  the run's number (`jobKey`). A name has no colon and at most 200 characters (`Name.of?`), so
  no two names and runs make one key.
- Stripe keeps a key by the account. Two databases that charge one account take two names, or
  a job of one is answered with the other's payment.
- Stripe forgets a key after 24 hours, and the model's keys do not expire (issue #325). So an
  attempt is sent only within `key_ms` of the making of its job's work (`sendable`), which is
  under 24 hours by its type. Past it nothing is sent: the attempt has no answer, and the job
  fails when its attempts run out, for a person to resolve. This rests on the wall clocks of
  the instance that wrote the job and the one that attempts it.

## Webhooks

Stripe sends an endpoint the events of every PaymentIntent of the account. An application
tells its own by what it wrote in the payment's metadata: `examples/payments` writes its name
there, and takes a webhook only with that name and for an order of the payment's amount.

## A payment from an outbox

The charge is a job written in the transaction that places the order, and the outbox's worker
(`Lanes/Db/Worker.lean`) performs it through `Stripe.perform`. `Worker.once_each` says each run of
a job takes effect at most once at a service that honours keys. An order is paid by Stripe's webhook,
never by the answer to the charge. `examples/payments` is that shop.
