/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Stripe
import Tests.Oracle.Service.Basic

/-!
The Stripe client against stripe-mock (`oracles/stripe`), Stripe's server generated from its
OpenAPI description: payments made through `Stripe.exchange`, each under its own key, plain,
with metadata, and confirmed at once, then one with a secret key stripe-mock refuses. Recorded
in `oracles/stripe/stripe-mock.jsonl`.

Two things are checked. stripe-mock validates each request against Stripe's description of
`POST /v1/payment_intents` and takes ours, and `Stripe.interpret` reads the PaymentIntent it
answers with. And the run is one the payment model allows.

stripe-mock keeps no state and reads no idempotency key: it answers a repeat under a key with
another payment, which the model refuses. That is checked as a known difference, so the model's
keys are not checked here.
-/

namespace Tests.Oracle.Service.Stripe

open Lanes Lanes.Http Lanes.Stripe Lanes.Payments Std Std.Async
open Tests.Stripe (sig port model Run order)

def replyJson : Rpc.Reply (Payments.Answer String) → Json
  | .unknown => Json.mkObj [("answer", "unknown")]
  | .answer .refused => Json.mkObj [("answer", "refused")]
  | .answer (.made id status) => Json.mkObj [("answer", "made"), ("id", id), ("status", status.wire)]

def readReply (j : Json) : Option (Rpc.Reply (Payments.Answer String)) := do
  match ← str? j "answer" with
  | "unknown" => return .unknown
  | "refused" => return .answer .refused
  | "made" => return .answer (.made (← str? j "id") (← Status.ofWire? (← str? j "status")))
  | _ => none

def pairsJson (pairs : List (String × String)) : Json :=
  .arr (pairs.map fun (k, v) => Json.arr #[.str k, .str v]).toArray

def readPairs (j : Json) : Option (List (String × String)) := do
  (← j.getArr?.toOption).toList.mapM fun pair =>
    match pair with
    | .arr #[.str k, .str v] => some (k, v)
    | _ => none

def eventJson : Event sig → Option Json
  | .output c => some (Json.mkObj [("call", c.id), ("deadline_ms", c.deadline_ms),
      ("key", (c.request.key.map Json.str).getD .null), ("amount", c.request.request.1),
      ("metadata", pairsJson c.request.request.2)])
  | .input (.reply id r) => some (Json.mkObj [("reply", id), ("answer", replyJson r)])
  | _ => none

def readEvent (j : Json) : Option (Event sig) :=
  match nat? j "call", nat? j "reply" with
  | some id, _ => do
    let metadata ← readPairs (← (j.getObjVal? "metadata").toOption)
    return .output ⟨id, ← nat? j "deadline_ms", ⟨str? j "key", (← nat? j "amount", metadata)⟩⟩
  | none, some id => do return .input (.reply id (← readReply (← (j.getObjVal? "answer").toOption)))
  | none, none => none

def config : Client.Config := { timeout_ms := 5000 }

def made (answer : Option (Payments.Answer String)) : Bool := answer matches some (.made _ _)

def exercise (a : Account) : Async (List (String × Bool) × List Json) := do
  let mut run : Run := {}
  run ← run.pay a "order-1" (order 1) config
  run ← run.pay a "order-2"
    { amount := 99999999, currency := "eur", metadata := [("order", "2"), ("a b", "x&y=z"), ("é", "100%")] } config
  run ← run.pay a "order-3" (order 3 700 (some "pm_card_visa")) config
  run ← run.pay { a with secret := ⟨"not a key"⟩ } "order-4" (order 4) config
  let again ← run.pay a "order-1" (order 1) config
  let seen := run.events.filterMap eventJson
  let ids := run.answers.filterMap fun | some (.made id _) => some id | _ => none
  return ([
    ("stripe on stripe-mock: a payment, one with metadata and one confirmed at once are taken, and each answer read",
      (run.answers.take 3).all made && ids.eraseDups.length == 3),
    ("stripe on stripe-mock: a secret key it refuses makes no payment the client reads",
      run.answers[3]? == some none),
    ("stripe on stripe-mock: the run is one the payment model allows",
      model.allows run.events && (seen.filterMap readEvent).length == run.events.length),
    ("stripe on stripe-mock, known: it reads no idempotency key, and answers a repeat with another payment",
      made (again.answers.getLast?.getD none) && !model.allows again.events) ],
    seen)

def run (host : String) (tcpPort : UInt16) : IO (List (String × Bool) × List Json) :=
  (exercise { secret := ⟨"sk_test_123"⟩, host, port := tcpPort, scheme := .http }).block

def replay (lines : List Json) : List (String × Bool) :=
  let events := lines.filterMap readEvent
  [ ("stripe on stripe-mock, recorded: every line reads", events.length == lines.length && !lines.isEmpty),
    ("stripe on stripe-mock, recorded: the run is one the payment model allows", model.allows events) ]

def oracle : Oracle where
  name := "stripe-mock"
  reference := "stripe"
  envVar := "LANES_STRIPE_MOCK"
  live := run
  replay := replay

end Tests.Oracle.Service.Stripe
