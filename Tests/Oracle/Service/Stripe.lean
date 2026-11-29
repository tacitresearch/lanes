/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Stripe
import Tests.Oracle.Service.Basic

/-!
The Stripe client's request against stripe-mock (`oracles/stripe`), Stripe's server generated
from its OpenAPI description. It validates a request against Stripe's description of
`POST /v1/payment_intents`, and answers one it takes with a PaymentIntent from a fixture.

What is checked: stripe-mock takes each request `Stripe.call` writes (a payment, one with
metadata, one of a customer's saved method), `Stripe.interpret` reads the PaymentIntent it
answers with, and it refuses the same request with a field Stripe does not have or without
its currency, so its taking ours says something. Each request and its status is recorded in
`oracles/stripe/stripe-mock.jsonl`, and `lake test` checks that the client still writes the
fields recorded as taken.

What is not: the payment model. stripe-mock keeps no state. It reads no idempotency key, so a
repeat under a key is answered with another payment, and a payment confirmed with a card that
succeeds is answered in `requires_payment_method`. Both are checked as known differences.
-/

namespace Tests.Oracle.Service.Stripe

open Lanes Lanes.Http Lanes.Stripe Lanes.Payments Std Std.Async
open Tests.Stripe (order)

def pairsJson (pairs : List (String × String)) : Json :=
  .arr (pairs.map fun (k, v) => Json.arr #[.str k, .str v]).toArray

def readPairs (j : Json) : Option (List (String × String)) := do
  (← j.getArr?.toOption).toList.mapM fun pair =>
    match pair with
    | .arr #[.str k, .str v] => some (k, v)
    | _ => none

/-- A request sent: the payment, the form's fields as they were sent, and the status answered. -/
structure Sent where
  create : Create
  fields : List (String × String)
  status : Nat

def Sent.json (s : Sent) : Json :=
  Json.mkObj [("amount", s.create.amount), ("currency", s.create.currency), ("method", s.create.method),
    ("customer", (s.create.customer.map Json.str).getD .null), ("metadata", pairsJson s.create.metadata),
    ("fields", pairsJson s.fields), ("status", s.status)]

def readSent (j : Json) : Option Sent := do
  return { create := { amount := ← nat? j "amount", currency := ← str? j "currency", method := ← str? j "method",
                       customer := str? j "customer"
                       metadata := ← readPairs (← (j.getObjVal? "metadata").toOption) }
           fields := ← readPairs (← (j.getObjVal? "fields").toOption), status := ← nat? j "status" }

/-- Whether the client writes these fields for the payment today. -/
def Sent.ours (s : Sent) : Bool := s.create.fields == s.fields

def config : Client.Config := { timeout_ms := 5000 }

/-- The request for `c` with its form replaced by `fields`. -/
def send (a : Account) (key : String) (c : Create) (fields : List (String × String)) :
    Async (Option Response × Sent) := do
  let call := Stripe.call a key c
  let answer ← Client.exchange
    { call with request := { call.request with body := (encodeForm fields).toUTF8 } } config
  return (answer, { create := c, fields, status := (answer.map (·.status)).getD 0 })

def payments : List Create :=
  [ order 1,
    { amount := 99999999, currency := "eur", method := "pm_card_visa"
      metadata := [("order", "2"), ("a b", "x&y=z"), ("é", "100%")] },
    { order 3 700 with customer := some "cus_123" } ]

def exercise (a : Account) : Async (List (String × Bool) × List Json) := do
  let mut taken : List (Option Response × Sent) := []
  for (c, n) in payments.zipIdx do
    taken := taken ++ [← send a s!"order:{n}" c c.fields]
  let (_, extra) ← send a "control:1" (order 1) ((order 1).fields ++ [("no_such_field", "1")])
  let (_, less) ← send a "control:2" (order 1) ((order 1).fields.filter (·.1 != "currency"))
  let (repeated, _) ← send a "order:0" (order 1) (order 1).fields
  let answers := taken.map fun (r, _) => r.map interpret
  let id : Option Answer → Option String
    | some (.made id _) => some id
    | some (.refused ..) | some (.rejected ..) | some (.uncertain ..) | none => none
  return ([
    ("stripe on stripe-mock: a payment, one with metadata and one of a customer's method are taken, and each answer read",
      taken.all (fun (_, s) => s.status == 200 && s.ours) && answers.all (id · |>.isSome)),
    ("stripe on stripe-mock: a field Stripe does not have, and a payment without its currency, are refused",
      extra.status == 400 && less.status == 400),
    ("stripe on stripe-mock, known: it reads no idempotency key, and answers a repeat with another payment",
      (id (repeated.map interpret)).isSome && id (repeated.map interpret) != (answers.head?.bind id)),
    ("stripe on stripe-mock, known: it runs no payment, and answers a card that succeeds in requires_payment_method",
      answers.head? == some (some (.made ((answers.head?.bind id).getD "") .requiresPaymentMethod))) ],
    (taken.map (·.2) ++ [extra, less]).map Sent.json)

def run (host : String) (tcpPort : UInt16) : IO (List (String × Bool) × List Json) :=
  (exercise { secret := ⟨"sk_test_123"⟩, host, port := tcpPort, scheme := .http }).block

def replay (lines : List Json) : List (String × Bool) :=
  let sent := lines.filterMap readSent
  let (ours, controls) := sent.partition (·.ours)
  [ ("stripe on stripe-mock, recorded: every line reads", sent.length == lines.length && !lines.isEmpty),
    ("stripe on stripe-mock, recorded: the fields the client writes today for each payment were taken",
      ours.map (·.create) == payments && ours.all (·.status == 200)),
    ("stripe on stripe-mock, recorded: the forms the client does not write were refused",
      controls.length == 2 && controls.all (·.status == 400)) ]

def oracle : Oracle where
  name := "stripe-mock"
  reference := "stripe"
  envVar := "LANES_STRIPE_MOCK"
  live := run
  replay := replay

end Tests.Oracle.Service.Stripe
