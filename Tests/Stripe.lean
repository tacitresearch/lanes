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
that asks for something else, a payment declined, one processing and one that waits for the
customer, a wrong secret key, a `429`, and an answer that never comes followed by a repeat. The
run, each answer read as the model reads it (`Answer.modelled`), with the webhooks of the payments the fake moved, each one named, is one the payment model
allows (`Outside.allows`).
-/

namespace Tests.Stripe

open Lanes Lanes.Http Lanes.Stripe Lanes.Payments Lanes.Testing.Stripe Std Std.Async

def account : Account := { secret := ⟨"sk_test_abc"⟩ }

def order (n : Nat) (amount : Nat := 500) (method : String := "pm_card_visa") : Create :=
  { amount, currency := "usd", method, metadata := [("order", toString n)] }

def shop : Name := ⟨"shop", by decide⟩

def halfDay : Fin keyLifetime_ms := ⟨12 * 3600 * 1000, by decide⟩

def requestTests : List (String × Bool) :=
  let c := call account "shop:7" (order 7)
  let saved := call account "shop:7" { order 7 with customer := some "cus_1" }
  [ ("stripe request: POST /v1/payment_intents on api.stripe.com over HTTPS",
      c.host == "api.stripe.com" && c.port == 443 && c.scheme == .https
        && c.request.method == .post && c.request.target == "/v1/payment_intents"),
    ("stripe request: the secret key as a bearer token, the idempotency key, a form",
      c.request.headers == [("authorization", "Bearer sk_test_abc"), ("idempotency-key", "shop:7"),
        ("content-type", "application/x-www-form-urlencoded")]),
    ("stripe request: the form, a payment confirmed at once without a redirect",
      String.fromUTF8? c.request.body == some ("amount=500&currency=usd&metadata%5Border%5D=7"
        ++ "&payment_method=pm_card_visa&confirm=true&automatic_payment_methods%5Benabled%5D=true"
        ++ "&automatic_payment_methods%5Ballow_redirects%5D=never")),
    ("stripe request: a method saved to a customer is charged with the customer named, off session",
      (String.fromUTF8? saved.request.body).any (·.endsWith "&customer=cus_1&off_session=true")),
    ("stripe request: it reads back as the fields, and the fake reads the payment",
      c.request.form == (order 7).fields && create? c.request.form == some (order 7)
        && create? saved.request.form == some { order 7 with customer := some "cus_1" }),
    ("stripe request: a run's key is the application's name, the job's id and the run's number, with colons",
      jobKey shop ⟨7, 0⟩ == "shop:7:0" && jobKey shop ⟨-3, 2⟩ == "shop:-3:2"
        && (Name.of? "shop1").map (jobKey · ⟨1, 0⟩) == some "shop1:1:0"),
    ("stripe request: a name with a colon, or of more than 200 characters, is refused",
      (Name.of? "a:b").isNone && (Name.of? (String.ofList (List.replicate 201 'a'))).isNone
        && (Name.of? (String.ofList (List.replicate 200 'a'))).isSome && (Name.of? "").isSome),
    ("stripe request: a job is sent within the key's time of its making, and not at it",
      sendable halfDay 1000 1000 && sendable halfDay 1000 (1000 + 43199999)
        && !sendable halfDay 1000 (1000 + 43200000) && sendable halfDay 1000 0) ]

def answerTests : List (String × Bool) :=
  let r (status : Nat) (body : String) : Response := { status, body := body.toUTF8 }
  let intent (status : String) :=
    "{\"id\":\"pi_3\",\"object\":\"payment_intent\",\"amount\":500,\"status\":\"" ++ status ++ "\"}"
  let error (code : String) := "{\"error\":{\"type\":\"invalid_request_error\",\"code\":\"" ++ code ++ "\"}}"
  let bounds : List Nat := [399, 400, 401, 402, 429, 499, 500]
  [ ("stripe answer: a PaymentIntent is a payment made, in its status",
      interpret (r 200 (intent "requires_payment_method")) == .made "pi_3" .requiresPaymentMethod
        && interpret (r 200 (intent "succeeded")) == .made "pi_3" .succeeded),
    ("stripe answer: a 402 carries the payment that was declined",
      interpret (r 402 ("{\"error\":{\"type\":\"card_error\",\"code\":\"card_declined\",\"payment_intent\":"
        ++ intent "requires_payment_method" ++ "}}")) == .made "pi_3" .requiresPaymentMethod),
    ("stripe answer: a 409 and an idempotency_error are a repeat refused",
      interpret (r 409 (error "idempotency_key_in_use")) == .refused 409 "idempotency_key_in_use"
        && interpret (r 400 "{\"error\":{\"type\":\"idempotency_error\"}}") == .refused 400 "idempotency_error"),
    ("stripe answer: a 401, a 400 and a 429 are rejected, each with its status and Stripe's code, or its type",
      interpret (r 401 "{\"error\":{\"type\":\"invalid_request_error\"}}") == .rejected 401 "invalid_request_error"
        && interpret (r 400 (error "parameter_unknown")) == .rejected 400 "parameter_unknown"
        && interpret (r 429 (error "rate_limit")) == .rejected 429 "rate_limit"),
    ("stripe answer: from 400 to 499 an error of Stripe's is rejected, but a 402 without its payment; a 399, a 500 and whatever is not Stripe's error are uncertain",
      bounds.map (fun status => interpret (r status (error "x")))
          == [.uncertain 399 "x", .rejected 400 "x", .rejected 401 "x", .uncertain 402 "x", .rejected 429 "x",
            .rejected 499 "x", .uncertain 500 "x"]
        && ["<html>", "{\"error\":\"Forbidden\"}", "{\"error\":{\"code\":\"x\"}}", "{}"].all (fun body =>
          (bounds ++ [403, 408, 409, 421, 425]).all fun status => interpret (r status body) == Answer.uncertain status "")),
    ("stripe answer: a 200 that is not a PaymentIntent in a status the model has is uncertain",
      [r 200 (intent "requires_capture"), r 200 "{\"id\":\"cus_1\",\"object\":\"customer\",\"status\":\"succeeded\"}",
        r 200 "<html>"].all (interpret · == .uncertain 200 "")),
    ("stripe answer: the model reads a payment and a repeat refused, and a rejection and an uncertain answer as unknown",
      Answer.modelled (.made "pi_3" .succeeded) == .answer (.made "pi_3" .succeeded)
        && Answer.modelled (.refused 409 "x") == .answer .refused
        && Answer.modelled (.rejected 401 "x") == .unknown && Answer.modelled (.uncertain 500 "x") == .unknown) ]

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

/-- The calls made, with the events of each and its answer, and what went wrong on the way. -/
structure Run where
  events : List (Event sig) := []
  answers : List (Option Answer) := []
  problems : List String := []

def Run.pay (run : Run) (a : Account) (key : String) (c : Create) (config : Client.Config := config) :
    Async Run := do
  let answer ← exchange a key c config
  let id := run.answers.length
  return { run with
    events := run.events ++ [.output ⟨id, config.timeout_ms, ⟨some key, (c.amount, c.metadata)⟩⟩,
      .input (.reply id (match answer with | some a => a.modelled | none => .unknown))]
    answers := run.answers ++ [answer] }

/-- The fake moves a payment, and the webhook it sends is read as an application reads it. -/
def Run.move (run : Run) (fake : Fake) (id : String) (status : Status) : IO Run := do
  let problem (why : String) : Run := { run with problems := run.problems ++ [s!"{id} to {status.wire}: {why}"] }
  let some body ← fake.move id status | return problem "the fake does not move it"
  let request := webhook secret 1000 ["hook"] body
  unless verified secret 300 1000 ((request.header? "stripe-signature").getD "") request.body do
    return problem "the webhook's signature does not verify"
  let some e := event? request.body | return problem "the webhook's event is not read"
  return { run with events := run.events ++ [.input (.hook ⟨e.intent, e.status, (e.amount, e.metadata)⟩)] }

def Run.hooks (run : Run) : List (Payments.Webhook String Params) :=
  run.events.filterMap fun | .input (.hook w) => some w | _ => none

def exchanges : Async (List (String × Bool)) := do
  let fake ← Fake.start (hold_ms := 400)
  let a := fake.account
  let mut run : Run := {}
  run ← run.pay a "k1" (order 1)
  run ← run.pay a "k1" (order 1)
  run ← run.pay a "k1" (order 1 900)
  run ← run.pay a "k2" (order 2 700 "pm_card_chargeDeclined")
  run ← run.pay a "k3" (order 3 700 "pm_usBankAccount_processing")
  run ← run.pay a "k4" (order 4 700 "pm_card_authenticationRequired")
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
  run ← run.pay a "k8" (order 8 500 "pm_no_such_method")
  run ← run.move fake "pi_3" .succeeded
  run := { run with events := run.events ++ run.events.getLast?.toList }
  run ← run.move fake "pi_4" .processing
  run ← run.move fake "pi_4" .succeeded
  run ← run.move fake "pi_2" .canceled
  let refused ← fake.move "pi_1" .canceled
  let now := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat
  let performed ← perform (fun n => order n) (fun _ => now) a shop halfDay config ⟨9, 0⟩ 5000 9
  let sent := (← fake.keys).length
  let stale ← perform (fun n => order n) (fun _ => now - 43200000) a shop halfDay config ⟨10, 0⟩ 5000 10
  let unsent := (← fake.keys).length
  let later ← perform (fun n => order n) (fun _ => now) a shop halfDay config ⟨9, 1⟩ 5000 9
  let intents ← fake.intents
  let keys ← fake.keys
  fake.stop
  let twice := run.events ++ [.output ⟨90, 300, ⟨some "k1", (500, [("order", "1")])⟩⟩,
    .input (.reply 90 (.answer (.made "pi_90" .succeeded)))]
  let undone := run.events ++ [.input (.hook ⟨"pi_3", .canceled, (700, [("order", "3")])⟩)]
  let hook (id : String) (status : Status) (n : Nat) : Payments.Webhook String Params :=
    ⟨id, status, (700, [("order", toString n)])⟩
  return [
    ("stripe fake: a payment under a key is made, and a repeat is answered as the first was",
      run.answers.take 2 == [some (.made "pi_1" .succeeded), some (.made "pi_1" .succeeded)]
        && (intents.head?.map (·.create)) == some (order 1)),
    ("stripe fake: a repeat that asks for something else is refused, with no effect",
      run.answers[2]? == some (some (.refused 400 "idempotency_error"))),
    ("stripe fake: a payment is declined with a 402, is processing, or waits for the customer",
      (run.answers.drop 3).take 3 == [some (.made "pi_2" .requiresPaymentMethod),
        some (.made "pi_3" .processing), some (.made "pi_4" .requiresAction)]),
    ("stripe fake: with another secret key nothing is made, and the answer is a 401 rejected",
      run.answers[6]? == some (some (.rejected 401 "invalid_request_error")) && unpaid),
    ("stripe fake: a 429 is rejected, and the repeat makes the payment",
      (run.answers.drop 7).take 2 == [some (.rejected 429 "rate_limit"), some (.made "pi_5" .succeeded)]),
    ("stripe fake: a payment made and not answered is made once, and the repeat is told of it",
      (run.answers.drop 9).take 2 == [none, some (.made "pi_6" .succeeded)]
        && (intents.filter (·.create == order 6)).length == 1),
    ("stripe fake: an amount of nothing and a method Stripe does not have are refused, and nothing is made",
      (run.answers.drop 11).take 2 == [some (.rejected 400 "parameter_invalid_integer"),
          some (.rejected 400 "resource_missing")]
        && !intents.any fun i => i.create == order 7 0 || i.create.method == "pm_no_such_method"),
    ("stripe fake: a payment moves only as its lifecycle allows", refused.isNone),
    (s!"stripe fake: each payment moved sent its webhook, signed and read: {run.problems}",
      run.problems.isEmpty && run.hooks == [hook "pi_3" .succeeded 3, hook "pi_3" .succeeded 3,
        hook "pi_4" .processing 4, hook "pi_4" .succeeded 4, hook "pi_2" .canceled 2]),
    ("stripe outbox: an attempt makes the payment of the job's work under the job's key",
      performed == some (.made "pi_7" .succeeded) && keys[sent - 1]? == some "shop:9:0"),
    ("stripe outbox: an attempt at a job made half a day ago is not sent",
      stale.isNone && unsent == sent),
    ("stripe outbox: an attempt at a later run of the job is under that run's key",
      later.isSome && keys.getLast? == some "shop:9:1"),
    ("stripe fake: the run, with its webhooks, is one the payment model allows", model.allows run.events),
    ("stripe fake: and the model refuses a second payment under one key, and a payment that succeeded canceled",
      !model.allows twice && !model.allows undone) ]

def live : Async (List (String × Bool)) := exchanges

end Tests.Stripe
