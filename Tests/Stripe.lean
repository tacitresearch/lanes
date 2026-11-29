/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Stripe
import Lanes.Services.Stripe.Testing
import Tests.Live

/-!
The Stripe client: the request it writes, what it makes of an answer, the key of a job, a
webhook's signature and its event; then the client against the fake Stripe
(`Lanes/Services/Stripe/Testing.lean`) over HTTP: a payment under a key, a repeat, a repeat
that asks for something else, a payment confirmed and one declined, a wrong secret key, a
`429`, and an answer that never comes followed by a repeat. The run, with the webhooks of the
payments the fake moved, is one the payment model allows (`Outside.allows`).
-/

namespace Tests.Stripe

open Lanes Lanes.Http Lanes.Stripe Lanes.Payments Lanes.Testing.Stripe Std Std.Async

def account : Account := { secret := ⟨"sk_test_abc"⟩ }

def order (n : Nat) (amount : Nat := 500) (confirm : Option String := none) : Create :=
  { amount, currency := "usd", metadata := [("order", toString n)], confirm }

def requestTests : List (String × Bool) :=
  let c := call account "shop-7" (order 7 500 (some "pm_card_visa"))
  [ ("stripe request: POST /v1/payment_intents on api.stripe.com over HTTPS",
      c.host == "api.stripe.com" && c.port == 443 && c.scheme == .https
        && c.request.method == .post && c.request.target == "/v1/payment_intents"),
    ("stripe request: the secret key as a bearer token, the idempotency key, a form",
      c.request.headers == [("authorization", "Bearer sk_test_abc"), ("idempotency-key", "shop-7"),
        ("content-type", "application/x-www-form-urlencoded")]),
    ("stripe request: the form, a payment confirmed at once without a redirect",
      String.fromUTF8? c.request.body == some ("amount=500&currency=usd&metadata%5Border%5D=7"
        ++ "&payment_method=pm_card_visa&confirm=true&automatic_payment_methods%5Benabled%5D=true"
        ++ "&automatic_payment_methods%5Ballow_redirects%5D=never")),
    ("stripe request: it reads back as the fields, and the fake reads the payment",
      c.request.form == (order 7 500 (some "pm_card_visa")).fields
        && create? c.request.form == some (order 7 500 (some "pm_card_visa"))),
    ("stripe request: a job's key is its id after the prefix", jobKey "shop-" 7 == "shop-7"
      && jobKey "" (-3) == "-3") ]

def answerTests : List (String × Bool) :=
  let r (status : Nat) (body : String) : Response := { status, body := body.toUTF8 }
  let intent (status : String) :=
    "{\"id\":\"pi_3\",\"object\":\"payment_intent\",\"amount\":500,\"status\":\"" ++ status ++ "\"}"
  [ ("stripe answer: a PaymentIntent is a payment made, in its status",
      interpret (r 200 (intent "requires_payment_method")) == some (.made "pi_3" .requiresPaymentMethod)
        && interpret (r 200 (intent "succeeded")) == some (.made "pi_3" .succeeded)),
    ("stripe answer: a 402 carries the payment that was declined",
      interpret (r 402 ("{\"error\":{\"type\":\"card_error\",\"code\":\"card_declined\",\"payment_intent\":"
        ++ intent "requires_payment_method" ++ "}}")) == some (.made "pi_3" .requiresPaymentMethod)),
    ("stripe answer: a 409 and an idempotency_error are a repeat refused",
      interpret (r 409 "{\"error\":{\"type\":\"invalid_request_error\",\"code\":\"idempotency_key_in_use\"}}")
          == some .refused
        && interpret (r 400 "{\"error\":{\"type\":\"idempotency_error\"}}") == some .refused),
    ("stripe answer: a 401, a 400, a 429, a 500, a status the model lacks and what is not JSON say nothing",
      [r 401 "{\"error\":{\"type\":\"invalid_request_error\"}}",
        r 400 "{\"error\":{\"type\":\"invalid_request_error\",\"code\":\"parameter_unknown\"}}",
        r 429 "{\"error\":{\"type\":\"invalid_request_error\",\"code\":\"rate_limit\"}}",
        r 500 "{\"error\":{\"type\":\"api_error\"}}", r 200 (intent "requires_capture"),
        r 200 "{\"id\":\"cus_1\",\"object\":\"customer\",\"status\":\"succeeded\"}", r 200 "<html>",
        r 402 "{\"error\":{\"type\":\"card_error\"}}"].all (interpret · == none)) ]

def secret : Secret := ⟨"whsec_test"⟩

def paid : Intent := ⟨"pi_1", .succeeded, order 7⟩

def webhookTests : List (String × Bool) :=
  let body := (eventBody 0 paid).getD .empty
  let header := s!"t=1000,v1={signature secret 1000 body}"
  let ok (header : String) (now : Nat := 1000) (body : ByteArray := body) (s : Secret := secret) :=
    verified s 300 now header body
  [ ("stripe webhook: a body signed with the endpoint's secret is taken, up to the tolerance later",
      ok header && ok header 1300 && !ok header 1301),
    ("stripe webhook: another secret, another body and another time are refused",
      !ok header (s := ⟨"whsec_other"⟩) && !ok header (body := body ++ " ".toUTF8)
        && !ok s!"t=1001,v1={signature secret 1000 body}"),
    ("stripe webhook: one good signature among several is enough, and v0 is not read",
      ok s!"t=1000,v1={signature ⟨"old"⟩ 1000 body},v1={signature secret 1000 body},v0=abc"
        && !ok s!"t=1000,v0={signature secret 1000 body}"),
    ("stripe webhook: a header without a time, without a signature or with a time not in digits is refused",
      !ok s!"v1={signature secret 1000 body}" && !ok "t=1000" && !ok "" && !ok s!"t=+1000,v1=x"
        && !ok s!"t,v1={signature secret 1000 body}"),
    ("stripe webhook: the event of a payment that succeeded",
      event? body == some ⟨"pi_1", .succeeded, 500, [("order", "7")]⟩),
    ("stripe webhook: a payment made is not a payment failed, and another object is not read",
      event? ("{\"type\":\"payment_intent.created\",\"data\":{\"object\":"
          ++ Json.compress (intentJson { paid with status := .requiresPaymentMethod }) ++ "}}").toUTF8 == none
        && event? ("{\"type\":\"payment_intent.succeeded\",\"data\":{\"object\":"
          ++ Json.compress (intentJson { paid with status := .processing }) ++ "}}").toUTF8 == none
        && event? "{\"type\":\"charge.succeeded\",\"data\":{\"object\":{\"object\":\"charge\"}}}".toUTF8 == none
        && (eventBody 0 { paid with status := .requiresConfirmation }).isNone) ]

def tests : List (String × Bool) := requestTests ++ answerTests ++ webhookTests

/-! ## Against the fake, and the payment model -/

/-- A payment as a webhook tells it: its amount and its metadata. -/
abbrev Params := Nat × List (String × String)

inductive In where
  | reply (call : Nat) (reply : Rpc.Reply (Payments.Answer String))
  | hook (w : Payments.Webhook String Params)
  deriving DecidableEq, Repr, Hashable

abbrev sig : Signature where
  Id := Unit
  Msg _ := Unit
  In := In
  Out := Rpc.Call (Idempotent.Keyed String Params)

def port : Rpc.Port sig (Idempotent.Keyed String Params) (Payments.Answer String)
    (Payments.Webhook String Params) where
  called c := some c
  replied | .reply call r => some (call, r) | .hook _ => none
  notified | .hook w => some w | .reply .. => none

def model := Payments.outside port 2

def config : Client.Config := { timeout_ms := 300 }

/-- The calls made, with the events of each and its answer. -/
structure Run where
  events : List (Event sig) := []
  answers : List (Option (Payments.Answer String)) := []

def Run.pay (run : Run) (a : Account) (key : String) (c : Create) (config : Client.Config := config) :
    Async Run := do
  let answer ← exchange a key c config
  let id := run.answers.length
  return { events := run.events ++ [.output ⟨id, config.timeout_ms, ⟨some key, (c.amount, c.metadata)⟩⟩,
             .input (.reply id (match answer with | some a => .answer a | none => .unknown))]
           answers := run.answers ++ [answer] }

/-- The fake moves a payment, and the webhook it would send is read as the shop would read it. -/
def Run.move (run : Run) (fake : Fake) (id : String) (status : Status) : IO Run := do
  let some body ← fake.move id status | return run
  let request := webhook secret 1000 ["hook"] body
  unless verified secret 300 1000 ((request.header? "stripe-signature").getD "") request.body do return run
  let some e := event? request.body | return run
  return { run with events := run.events ++ [.input (.hook ⟨e.intent, e.status, (e.amount, e.metadata)⟩)] }

def exchanges : Async (List (String × Bool)) := do
  let fake ← Fake.start (hold_ms := 400)
  let a := fake.account
  let mut run : Run := {}
  run ← run.pay a "k1" (order 1)
  run ← run.pay a "k1" (order 1)
  run ← run.pay a "k1" (order 1 900)
  run ← run.pay a "k2" (order 2 700 (some "pm_card_visa"))
  run ← run.pay a "k3" (order 3 700 (some "pm_card_chargeDeclined"))
  run ← run.pay a "k4" (order 4 700 (some "pm_usBankAccount_processing"))
  let before := (← fake.intents).length
  run ← run.pay { a with secret := ⟨"sk_test_wrong"⟩ } "k5" (order 5)
  let unpaid := (← fake.intents).length == before
  fake.refuse 1
  run ← run.pay a "k5" (order 5)
  run ← run.pay a "k5" (order 5)
  fake.silence 1
  run ← run.pay a "k6" (order 6)
  run ← run.pay a "k6" (order 6)
  run ← run.pay a "k7" (order 7 0)
  run ← run.move fake "pi_4" .succeeded
  run ← run.move fake "pi_4" .succeeded
  run ← run.move fake "pi_1" .canceled
  let moved := run.events.length
  run ← run.move fake "pi_2" .canceled
  let attempt := perform (fun n => order n) a "shop-" config
  let performed ← attempt 9 5000 9
  let intents ← fake.intents
  let keys ← fake.keys
  fake.stop
  let twice := run.events ++ [.output ⟨90, 300, ⟨some "k1", (500, [("order", "1")])⟩⟩,
    .input (.reply 90 (.answer (.made "pi_90" .requiresPaymentMethod)))]
  return [
    ("stripe fake: a payment under a key is made, and a repeat is answered as the first was",
      run.answers.take 2 == [some (.made "pi_1" .requiresPaymentMethod), some (.made "pi_1" .requiresPaymentMethod)]
        && (intents.head?.map (·.create)) == some (order 1)),
    ("stripe fake: a repeat that asks for something else is refused, with no effect",
      run.answers[2]? == some (some .refused)),
    ("stripe fake: confirmed at once, a payment succeeds, is declined with a 402, or is processing",
      (run.answers.drop 3).take 3 == [some (.made "pi_2" .succeeded),
        some (.made "pi_3" .requiresPaymentMethod), some (.made "pi_4" .processing)]),
    ("stripe fake: with another secret key nothing is made, and the answer says nothing",
      run.answers[6]? == some none && unpaid),
    ("stripe fake: a 429 says nothing, and the repeat makes the payment",
      (run.answers.drop 7).take 2 == [none, some (.made "pi_5" .requiresPaymentMethod)]),
    ("stripe fake: a payment made and not answered is made once, and the repeat is told of it",
      (run.answers.drop 9).take 2 == [none, some (.made "pi_6" .requiresPaymentMethod)]
        && (intents.filter (·.create == order 6)).length == 1),
    ("stripe fake: an amount of nothing is refused, and nothing is made",
      run.answers[11]? == some none && !intents.any (·.create == order 7 0)),
    ("stripe fake: a payment moves only as its lifecycle allows",
      moved == run.events.length && (intents.find? (·.id == "pi_2")).map (·.status) == some .succeeded),
    ("stripe outbox: an attempt makes the payment of the job's work under the job's key",
      performed == some (.made "pi_7" .requiresPaymentMethod) && keys.getLast? == some "shop-9"),
    ("stripe fake: the run, with its webhooks, is one the payment model allows", model.allows run.events),
    ("stripe fake: and the model refuses a second payment under one key", !model.allows twice) ]

def live : Async (List (String × Bool)) := exchanges

end Tests.Stripe
