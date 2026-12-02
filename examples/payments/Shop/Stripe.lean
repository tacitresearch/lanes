/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
Example-local Stripe PaymentIntents client, webhook verifier, and abstract payment lifecycle
model for the `payments` example. Demonstrates building a verified, idempotent vendor integration
directly on top of `Lanes.Http.Client`, `Lanes.Db.Jobs`, `Lanes.Hmac`, and `Lanes.Outside.Effects`.
-/

open Lanes

namespace Shop.Payments

open Effects

/-- Stripe's `status` of a PaymentIntent, without `requires_capture` (capture is not modelled:
a payment is captured when it succeeds). -/
lanes_data inductive Status where
  | requiresPaymentMethod
  | requiresConfirmation
  | requiresAction
  | processing
  | succeeded
  | canceled
  deriving DecidableEq, Repr, Hashable, Enum

namespace Status

def next : Status → Status → Bool
  | .requiresPaymentMethod, .requiresConfirmation | .requiresPaymentMethod, .requiresAction
  | .requiresPaymentMethod, .processing | .requiresPaymentMethod, .succeeded
  | .requiresPaymentMethod, .canceled => true
  | .requiresConfirmation, .requiresPaymentMethod | .requiresConfirmation, .requiresAction
  | .requiresConfirmation, .processing | .requiresConfirmation, .succeeded
  | .requiresConfirmation, .canceled => true
  | .requiresAction, .requiresPaymentMethod | .requiresAction, .processing
  | .requiresAction, .succeeded | .requiresAction, .canceled => true
  | .processing, .requiresPaymentMethod | .processing, .succeeded => true
  | _, _ => false

/-- No status is final but `succeeded` and `canceled`. A payment that fails goes back to
`requiresPaymentMethod`, and the event says so (`payment_intent.payment_failed`). -/
def phase : Status → Phase
  | .requiresPaymentMethod | .requiresConfirmation => .created
  | .requiresAction | .processing => .pending
  | .succeeded => .succeeded
  | .canceled => .canceled

/-- The webhook sent when a payment enters a status, if any. -/
def event : Status → Option String
  | .requiresPaymentMethod => some "payment_intent.payment_failed"
  | .requiresConfirmation => none
  | .requiresAction => some "payment_intent.requires_action"
  | .processing => some "payment_intent.processing"
  | .succeeded => some "payment_intent.succeeded"
  | .canceled => some "payment_intent.canceled"

/-- Stripe's name for the status, in a PaymentIntent's `status`. -/
def wire : Status → String
  | .requiresPaymentMethod => "requires_payment_method"
  | .requiresConfirmation => "requires_confirmation"
  | .requiresAction => "requires_action"
  | .processing => "processing"
  | .succeeded => "succeeded"
  | .canceled => "canceled"

def ofWire? (s : String) : Option Status := (Enum.all (α := Status)).find? (wire · == s)

theorem ofWire?_wire (st : Status) : ofWire? (wire st) = some st := by cases st <;> decide

end Status

/-- A payment just made may be in any status but `canceled`: declined (`requiresPaymentMethod`),
not yet confirmed, waiting for the customer, processing or already succeeded. -/
def lifecycle : Lifecycle Status where
  first st := st != .canceled
  next := Status.next
  phase := Status.phase
  reported st := (Status.event st).isSome

theorem final : lifecycle.Final := by
  intro a b h
  cases a <;> cases b <;> simp_all [lifecycle, Status.next, Status.phase, Phase.final]

/-- A payment that succeeded stays so. -/
theorem succeeded_terminal : lifecycle.Terminal .succeeded := by
  intro x
  cases x <;> rfl

abbrev Answer (R : Type) : Type := Effects.Answer R Status

abbrev Webhook (R P : Type) : Type := Report R Status P

variable {σ : Signature} {K R P : Type} [DecidableEq K] [DecidableEq R] [DecidableEq P]

/-- What a payment service may do, its webhooks each delivered at most `maxDeliveries` times. -/
def outside (port : Rpc.Port σ (Idempotent.Keyed K P) (Answer R) (Webhook R P))
    (maxDeliveries : Nat) : Outside σ (Rpc.State (Model K R Status P)) :=
  Effects.outside port lifecycle maxDeliveries

end Shop.Payments

namespace Shop.Stripe

open Lanes Lanes.Http Shop.Payments

/-! ## The request -/

/-- What an application is called at its Stripe account: at most 200 characters, none a colon.
It comes before a job's id in an idempotency key, which Stripe keeps by the account, so two
databases that charge one account take two names. -/
abbrev Name := {s : String // s.length ≤ 200 ∧ ∀ c ∈ s.toList, c ≠ ':'}

def Name.of? (s : String) : Option Name :=
  if h : s.length ≤ 200 ∧ ∀ c ∈ s.toList, c ≠ ':' then some ⟨s, h⟩ else none

/-- A PaymentIntent to make and confirm at once, with the customer absent. Stripe refuses more
than 50 metadata keys, a key over 40 characters or with a square bracket, and a value over
500. -/
structure Create where
  /-- In the currency's smallest unit. -/
  amount : Nat
  currency : String
  /-- The payment method to charge: one saved to `customer`, or, in test mode, one of Stripe's
  test methods, as `pm_card_visa`. -/
  method : String
  /-- The customer the method is saved to. Stripe charges a saved method only with its
  customer named. -/
  customer : Option String := none
  metadata : List (String × String) := []
  deriving DecidableEq, Repr, Hashable

/-- A payment confirmed by the server names no return URL, so it takes no method that
redirects. With a customer it is off session: a card that asks for the customer is declined. -/
def Create.fields (c : Create) : List (String × String) :=
  [("amount", toString c.amount), ("currency", c.currency)]
    ++ c.metadata.map (fun (key, value) => ("metadata[" ++ key ++ "]", value))
    ++ [("payment_method", c.method), ("confirm", "true"),
      ("automatic_payment_methods[enabled]", "true"),
      ("automatic_payment_methods[allow_redirects]", "never")]
    ++ (c.customer.map fun customer => [("customer", customer), ("off_session", "true")]).getD []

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

/-! ## The key of a job -/

def namePayload : Db.Jobs.Payload Name where
  encode name := name.val
  decode := Name.of?
  decode_encode name := by
    unfold Name.of?
    split
    · rfl
    · next h => exact absurd name.property h

/-- A name, a colon and a run's key. -/
def keyPayload : Db.Jobs.Payload (Name × Db.Jobs.Run) :=
  .pair namePayload Db.Jobs.Run.payload fun name => name.property.2

/-- The idempotency key of `run` of a job of an outbox of the application `name`. -/
def jobKey (name : Name) (run : Db.Jobs.Run) : String := keyPayload.encode (name, run)

/-- How long Stripe keeps an idempotency key. A repeat after it is a payment of its own. -/
def keyLifetime_ms : Nat := 24 * 3600 * 1000

/-- Whether a job whose work was made at `made_ms` is sent at `now_ms`: within `key_ms` of its
making, so that its key, first sent no earlier, is one Stripe still keeps. -/
def sendable (key_ms : Fin keyLifetime_ms) (made_ms now_ms : Nat) : Bool :=
  decide (now_ms < made_ms + key_ms)

/-! ## The answer -/

def str? (j : Json) (name : String) : Option String := (j.getObjVal? name >>= Json.getStr?).toOption

/-- `refused`, `rejected` and `uncertain` carry the status and the error's `code`, or its `type`
when it has no code, or `""` when the answer is not an error of Stripe's. -/
inductive Answer where
  | made (id : String) (status : Status)
  /-- A repeat under a key refused, with no effect. -/
  | refused (status : Nat) (code : String)
  /-- A `4xx` of Stripe's: this request made no payment. An earlier one under its key may have. -/
  | rejected (status : Nat) (code : String)
  /-- Any other answer: this request may have made the payment. -/
  | uncertain (status : Nat) (code : String)
  deriving DecidableEq, Repr, Hashable

/-- The payment a PaymentIntent is. -/
def intent? (j : Json) : Option Answer :=
  if str? j "object" = some "payment_intent" then
    (str? j "id").bind fun id => ((str? j "status").bind Status.ofWire?).map (.made id)
  else none

def json? (r : Response) : Option Json := (String.fromUTF8? r.body).bind fun s => (Json.parse s).toOption

/-- Stripe's error object, which has a `type`, with that type. -/
def error? (r : Response) : Option (Json × String) :=
  ((json? r).bind fun j => (j.getObjVal? "error").toOption).bind fun error =>
    (str? error "type").map (error, ·)

/-- What an error of Stripe's says: a repeat under a key refused, in a `402` a payment made and
declined, in any other `4xx` a rejection. -/
def failure (status : Nat) (error : Json) (type : String) : Answer :=
  let code := (str? error "code").getD type
  if status = 409 ∨ type = "idempotency_error" then .refused status code
  else if status = 402 then
    ((error.getObjVal? "payment_intent").toOption.bind intent?).getD (.uncertain status code)
  else if 400 ≤ status ∧ status < 500 then .rejected status code
  else .uncertain status code

def interpret (r : Response) : Answer :=
  if r.status = 200 then ((json? r).bind intent?).getD (.uncertain 200 "")
  else
    match error? r with
    | some (error, type) => failure r.status error type
    | none => .uncertain r.status ""

def Answer.modelled : Answer → Rpc.Reply (Payments.Answer String)
  | .made id status => .answer (.made id status)
  | .refused .. => .answer .refused
  | .rejected .. => .unknown
  | .uncertain .. => .unknown

/-! ## Webhooks -/

/-- An item of a `Stripe-Signature` header: its name, and what follows the first `=` up to the
next, as Stripe's libraries read it. -/
def item (s : String) : String × Option String :=
  match s.splitOn "=" with
  | name :: value :: _ => (name, some value)
  | name :: [] => (name, none)
  | [] => ("", none)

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

end Shop.Stripe

namespace Shop.Stripe

open Lanes Lanes.Http Std.Async

/-- Makes the payment `c` under `key`: what Stripe answered, or `none` when there is no answer
by the deadline, and the payment may have been made. -/
def exchange (a : Account) (key : String) (c : Create) (config : Client.Config := {}) :
    Async (Option Answer) := do
  return (← Client.exchange (call a key c) config).map interpret

/-- An attempt of a job of an outbox (`Db.Worker.start`'s `perform`): the payment
`render` makes of the job's work, under the run's key (`jobKey`), the same at every attempt of it,
waiting for the attempt's deadline or the client's timeout, whichever is shorter. Nothing is
sent, and the answer is `none`, once the wall clock is `key_ms` past `made_ms` of the work
(`sendable`). -/
def perform {W : Type} (render : W → Create) (made_ms : W → Nat) (a : Account) (name : Name)
    (key_ms : Fin keyLifetime_ms) (config : Client.Config := {}) :
    Db.Jobs.Run → Nat → W → Async (Option Answer) :=
  fun run deadline_ms work => do
    let now ← Std.Time.Timestamp.now
    if sendable key_ms (made_ms work) now.toMillisecondsSinceUnixEpoch.toInt.toNat then
      exchange a (jobKey name run) (render work)
        { config with timeout_ms := min config.timeout_ms deadline_ms }
    else return none

end Shop.Stripe
