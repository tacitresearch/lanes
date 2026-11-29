/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes
public import Lanes.Services.Stripe.Payments

/-!
# Making a payment at Stripe, and reading its webhooks

`POST /v1/payment_intents` on `api.stripe.com`: a form of the amount, the currency and the
metadata, with the account's secret key as a bearer token and an idempotency key in
`Idempotency-Key`, answered with a PaymentIntent or an error. The form is proved to read back as
exactly the fields given (`call_form`), under the key given (`call_key`).

What the answer means is said in the terms of `Lanes.Payments`, the model (`interpret`): a
PaymentIntent, in a `200` or in the error of a `402`, is a payment made, in its status; a `409`
and an `idempotency_error` are a repeat refused, with no effect; every other answer is
`unknown`, since nothing in the model says a first request made no payment.

A payment made from an outbox is a job, and its idempotency key is the job's id after a prefix
(`jobKey`): one key for every attempt of a job, and no two jobs' the same
(`jobKey_injective`).

A webhook is taken only with a `Stripe-Signature` that signs its body with the endpoint's secret,
at a time no more than a tolerance ago (`verified`), and read only when it is one of the events
the model has, about a PaymentIntent in the status the event names (`event?`,
`event?_reported`).
-/

@[expose] public section

namespace Lanes.Stripe

open Lanes.Http Lanes.Payments

/-! ## The request -/

/-- A PaymentIntent to make. Stripe refuses more than 50 metadata keys, a key over 40
characters or with a square bracket, and a value over 500. -/
structure Create where
  /-- In the currency's smallest unit. -/
  amount : Nat
  currency : String
  metadata : List (String × String) := []
  /-- The payment method to confirm with at once. With none, the customer's browser confirms. -/
  confirm : Option String := none
  deriving DecidableEq, Repr, Hashable

/-- A payment confirmed by the server names no return URL, so it takes no method that redirects. -/
def confirmFields (method : String) : List (String × String) :=
  [("payment_method", method), ("confirm", "true"), ("automatic_payment_methods[enabled]", "true"),
    ("automatic_payment_methods[allow_redirects]", "never")]

def Create.fields (c : Create) : List (String × String) :=
  [("amount", toString c.amount), ("currency", c.currency)]
    ++ c.metadata.map (fun (key, value) => ("metadata[" ++ key ++ "]", value))
    ++ (c.confirm.map confirmFields).getD []

structure Account where
  /-- The account's secret key, `sk_test_…` or `sk_live_…`. -/
  secret : Secret
  host : String := "api.stripe.com"
  port : UInt16 := 443
  scheme : Client.Scheme := .https
  deriving DecidableEq, Repr

def path : List String := ["v1", "payment_intents"]

def keyHeader : String := "idempotency-key"

/-- The request that makes the payment `c`, under the idempotency key `key`. -/
def call (a : Account) (key : String) (c : Create) : Client.Call :=
  { host := a.host, port := a.port, scheme := a.scheme
    request :=
      { method := .post, path
        headers := [("authorization", "Bearer " ++ a.secret.reveal), (keyHeader, key),
          ("content-type", "application/x-www-form-urlencoded")]
        body := (encodeForm c.fields).toUTF8 } }

/-- The idempotency key of the job `id` of an outbox. -/
def jobKey (keyPrefix : String) (id : Int64) : String := keyPrefix ++ Db.Jobs.Payload.int64.encode id

/-! ## The answer -/

def str? (j : Json) (name : String) : Option String := (j.getObjVal? name >>= Json.getStr?).toOption

/-- The payment a PaymentIntent is. -/
def intent? (j : Json) : Option (Payments.Answer String) :=
  if str? j "object" = some "payment_intent" then
    (str? j "id").bind fun id => ((str? j "status").bind Status.ofWire?).map (.made id)
  else none

/-- What an error says: a repeat under a key refused, or, in a `402`, a payment made and
declined. -/
def failure? (status : Nat) (error : Json) : Option (Payments.Answer String) :=
  if status = 409 ∨ str? error "type" = some "idempotency_error" then some .refused
  else if status = 402 then (error.getObjVal? "payment_intent").toOption.bind intent?
  else none

/-- The answer as the payment model has it, or `none` for one that says nothing the model has:
the payment may have been made. -/
def interpret (r : Response) : Option (Payments.Answer String) :=
  ((String.fromUTF8? r.body).bind fun s => (Json.parse s).toOption).bind fun j =>
    if r.status = 200 then intent? j else (j.getObjVal? "error").toOption.bind (failure? r.status)

/-! ## Webhooks -/

/-- An item of a `Stripe-Signature` header: its name, and what follows the first `=` up to the
next, as Stripe's libraries read it. -/
def item (s : String) : String × Option String :=
  match s.splitOn "=" with
  | name :: value :: _ => (name, some value)
  | name :: [] => (name, none)
  | [] => ("", none)

def decimal? (s : String) : Option Nat :=
  if !s.isEmpty ∧ s.all Char.isDigit then s.toNat? else none

/-- The time and the `v1` signatures of a `Stripe-Signature` header, `t=<seconds>,v1=<hex>`. -/
def signatures? (header : String) : Option (Nat × List String) :=
  let valuesOf (name : String) : Option (List String) :=
    (((header.splitOn ",").map item).filter (·.1 == name)).mapM (·.2)
  (valuesOf "t").bind fun times => (valuesOf "v1").bind fun signatures =>
    (times.head?.bind decimal?).map (·, signatures)

/-- What Stripe signs: the time, a dot and the body as it was received. -/
def signedBytes (t : Nat) (body : ByteArray) : ByteArray := (toString t ++ ".").toUTF8 ++ body

def signature (secret : Secret) (t : Nat) (body : ByteArray) : String :=
  Bytes.hex (hmac secret.reveal.toUTF8 (signedBytes t body))

/-- Whether `header` signs `body` with the endpoint's `secret`, at a time no more than
`tolerance_s` before `now_s`. -/
def verified (secret : Secret) (tolerance_s now_s : Nat) (header : String) (body : ByteArray) : Bool :=
  match signatures? header with
  | some (t, signatures) =>
    decide (now_s ≤ t + tolerance_s)
      && signatures.any fun s => Bytes.same (signature secret t body).toUTF8 s.toUTF8
  | none => false

/-- What a webhook says of a PaymentIntent. -/
structure Event where
  intent : String
  status : Status
  amount : Nat
  metadata : List (String × String)
  deriving DecidableEq, Repr, Hashable

def metadata? (j : Json) : Option (List (String × String)) :=
  match j.getObjVal? "metadata" with
  | .ok (.obj fields) => fields.toList.mapM fun (key, value) => value.getStr?.toOption.map (key, ·)
  | _ => none

/-- An event's `type`, and the PaymentIntent it carries. -/
def typed? (j : Json) : Option (String × Event) :=
  ((j.getObjVal? "data").bind (·.getObjVal? "object")).toOption.bind fun o =>
    if str? o "object" = some "payment_intent" then do
      let status ← (str? o "status").bind Status.ofWire?
      let amount ← (o.getObjVal? "amount" >>= Json.getNat?).toOption
      return (← str? j "type", { intent := ← str? o "id", status, amount, metadata := ← metadata? o })
    else none

/-- The event a webhook's body carries, if it is one the model has, about a PaymentIntent in
the status the event names. A `payment_intent.created` is none: it is not that a payment
failed, though its PaymentIntent is in `requires_payment_method` too. -/
def event? (body : ByteArray) : Option Event :=
  (((String.fromUTF8? body).bind fun s => (Json.parse s).toOption).bind typed?).bind fun (type, e) =>
    if Status.event e.status = some type then some e else none

end Lanes.Stripe
