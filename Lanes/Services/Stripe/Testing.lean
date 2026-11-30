/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Testing.Http
public import Lanes.Services.Stripe.IO.Client

/-!
A fake Stripe for tests, over plain HTTP on a local port, on the test kit's server
(`Testing.serve`). It takes `POST /v1/payment_intents` with the account's secret key, in exactly
the form the client writes, and refuses any other as Stripe does. It honours idempotency keys as
Stripe documents them: a repeat under a key is answered as the first was, a repeat that asks for
something else is refused (`400 idempotency_error`), and an answer is kept only for a request
that made a payment.

The payment method says what becomes of a payment, by Stripe's own test methods:
`pm_card_visa` succeeds, `pm_card_chargeDeclined` is declined with a `402`,
`pm_card_authenticationRequired` waits for the customer, `pm_usBankAccount_processing` is
processing. `Fake.refuse n` has it answer the next `n` requests `429`, with no effect, and
`Fake.silence n` has it make the next `n` payments and not answer, so that a test can see a
repeat under one key. `Fake.move` moves a payment as its lifecycle allows and gives the event
Stripe would send, and `webhook` is that event as Stripe posts it, signed.
-/

@[expose] public section

namespace Lanes.Testing.Stripe

open Lanes Lanes.Http Lanes.Stripe Lanes.Payments Std Std.Async

structure Intent where
  id : String
  status : Status
  create : Create
  deriving DecidableEq, Repr

/-- A request that made a payment under a key, and the answer every repeat gets. -/
structure Saved where
  key : String
  fields : List (String × String)
  response : Response

structure State where
  intents : List Intent := []
  saved : List Saved := []
  /-- The idempotency key of every request to make a payment, in order. -/
  keys : List String := []
  /-- The next requests answered `429`. -/
  refusing : Nat := 0
  /-- The next payments made and not answered. -/
  silent : Nat := 0
  events : Nat := 0

def failure (status : Nat) (type code : String) : Response :=
  Lanes.Testing.json (status := status)
    (Json.compress (Json.mkObj [("error",
      Json.mkObj (("type", type) :: if code.isEmpty then [] else [("code", code)]))]))

def intentJson (i : Intent) : Json :=
  Json.mkObj [("id", i.id), ("object", "payment_intent"), ("amount", i.create.amount),
    ("currency", i.create.currency), ("status", i.status.wire),
    ("metadata", Json.mkObj (i.create.metadata.map fun (key, value) => (key, Json.str value)))]

def metadataKey? (name : String) : Option String :=
  let cs := name.toList
  if "metadata[".toList.isPrefixOf cs && cs.getLast? == some ']' then
    some (String.ofList ((cs.drop 9).dropLast))
  else none

/-- The payment a form asks for, if the form is exactly what the client writes for it. -/
def create? (fields : List (String × String)) : Option Create := do
  let c : Create :=
    { amount := ← (fields.lookup "amount").bind String.toNat?
      currency := ← fields.lookup "currency"
      method := ← fields.lookup "payment_method"
      customer := fields.lookup "customer"
      metadata := fields.filterMap fun (name, value) => (metadataKey? name).map (·, value) }
  if c.fields == fields then some c else none

/-- What becomes of a payment confirmed with a test method of Stripe's, and whether Stripe
answers it with a `402`. -/
def confirmed : String → Option (Status × Bool)
  | "pm_card_visa" => some (.succeeded, false)
  | "pm_card_chargeDeclined" => some (.requiresPaymentMethod, true)
  | "pm_card_authenticationRequired" => some (.requiresAction, false)
  | "pm_usBankAccount_processing" => some (.processing, false)
  | _ => none

/-- A payment made, or the refusal of a form Stripe would not take. -/
def make (s : State) (c : Create) : Except Response (Intent × Response) :=
  if c.amount = 0 then .error (failure 400 "invalid_request_error" "parameter_invalid_integer")
  else
    match confirmed c.method with
    | none => .error (failure 400 "invalid_request_error" "resource_missing")
    | some (status, declined) =>
      let i : Intent := ⟨s!"pi_{s.intents.length + 1}", status, c⟩
      if declined then
        .ok (i, Lanes.Testing.json (status := 402) (Json.compress (Json.mkObj [("error",
          Json.mkObj [("type", "card_error"), ("code", "card_declined"),
            ("payment_intent", intentJson i)])])))
      else .ok (i, Lanes.Testing.json (Json.compress (intentJson i)))

/-- A request to make a payment, under `key` if it has one. -/
def pay (s : State) (key : Option String) (fields : List (String × String)) : State × Response :=
  match key.bind fun k => s.saved.find? (·.key == k) with
  | some saved =>
    if saved.fields == fields then (s, saved.response)
    else (s, failure 400 "idempotency_error" "")
  | none =>
    match create? fields with
    | none => (s, failure 400 "invalid_request_error" "parameter_unknown")
    | some c =>
      match make s c with
      | .error refusal => (s, refusal)
      | .ok (i, response) =>
        ({ s with intents := s.intents ++ [i]
                  saved := (key.map fun k => ⟨k, fields, response⟩).toList ++ s.saved }, response)

/-- The answer to a request, or `none` for none. -/
def serve (secret : Secret) (s : State) (r : Request) : State × Option Response :=
  if r.header? "authorization" != some ("Bearer " ++ secret.reveal) then
    (s, some (failure 401 "invalid_request_error" ""))
  else if r.method != .post || r.path != Stripe.path then
    (s, some (failure 404 "invalid_request_error" "resource_missing"))
  else
    let key := r.header? keyHeader
    let s := { s with keys := s.keys ++ [key.getD ""] }
    if s.refusing > 0 then
      ({ s with refusing := s.refusing - 1 }, some (failure 429 "invalid_request_error" "rate_limit"))
    else
      let (s, response) := pay s key r.form
      if s.silent > 0 then ({ s with silent := s.silent - 1 }, none) else (s, some response)

/-- The body of the event Stripe sends about payment `i` in its status, if it sends one. -/
def eventBody (n : Nat) (i : Intent) : Option ByteArray :=
  (Status.event i.status).map fun type =>
    (Json.compress (Json.mkObj [("id", s!"evt_{n}"), ("object", "event"), ("type", type),
      ("data", Json.mkObj [("object", intentJson i)])])).toUTF8

/-- Payment `id` moved to `status`, if its lifecycle allows, and the event's body. -/
def move (s : State) (id : String) (status : Status) : Option (State × ByteArray) := do
  let i ← s.intents.find? (·.id == id)
  if !Status.next i.status status then none
  let moved := { i with status }
  let body ← eventBody s.events moved
  return ({ s with events := s.events + 1
                   intents := s.intents.map fun j => if j.id == id then moved else j }, body)

/-- An event as Stripe posts it to `path`, signed with the endpoint's `secret` at `t`. -/
def webhook (secret : Secret) (t : Nat) (path : List String) (body : ByteArray) : Request :=
  { method := .post, path, body
    headers := [("content-type", "application/json"),
      ("stripe-signature", s!"t={t},v1={signature secret t body}")] }

/-- A fake Stripe that is running. -/
structure Fake where
  server : TCP.Socket.Server
  account : Account
  state : IO.Ref State

/-- A fake Stripe on a local port, whose account's secret key is `secret`. A request it does
not answer is held for `hold_ms`. -/
def Fake.start (secret : Secret := ⟨"sk_test_fake"⟩) (hold_ms : Nat := 5000) : Async Fake := do
  let state ← IO.mkRef ({} : State)
  let (server, port) ← Lanes.Testing.serve (hold_ms := hold_ms) fun i =>
    state.modifyGet fun s => let (s, answer) := serve secret s i.request; (answer, s)
  return { server, state, account := { secret, host := "127.0.0.1", port, scheme := .http } }

def Fake.intents (f : Fake) : IO (List Intent) := return (← f.state.get).intents

def Fake.keys (f : Fake) : IO (List String) := return (← f.state.get).keys

def Fake.refuse (f : Fake) (n : Nat) : IO Unit := f.state.modify fun s => { s with refusing := n }

def Fake.silence (f : Fake) (n : Nat) : IO Unit := f.state.modify fun s => { s with silent := n }

def Fake.move (f : Fake) (id : String) (status : Status) : IO (Option ByteArray) :=
  f.state.modifyGet fun s =>
    match Lanes.Testing.Stripe.move s id status with
    | some (s', body) => (some body, s')
    | none => (none, s)

def Fake.stop (f : Fake) : Async Unit := f.server.close

end Lanes.Testing.Stripe
