/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Shop.Domain

/-! The shop's charge worker: its configuration, how it reads Stripe's answers, what it records when a charge is finished, and the shop's commands. -/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Jobs

/-- A payment made, in whatever status, is the charge done: what it comes to, a webhook tells.
A refusal is a repeat while the first is being handled: try again, as after a `429` and an
answer that leaves the payment uncertain. Any other rejection no attempt will mend. The note of
all but a payment made is the status and Stripe's code. -/
def classify : Stripe.Answer → Verdict
  | .made _ _ => .ok
  | .refused status code => .retry s!"{status} {code}"
  | .rejected status code =>
    if status = 429 then .retry s!"{status} {code}" else .fatal s!"{status} {code}"
  | .uncertain status code => .retry s!"{status} {code}"

structure Config where
  jobs : Jobs.Config := { attempts_max := 5, lease_ms := 30000, backoff_ms := 1000 }
  attempt_ms : Nat := 10000
  attempt_lt_lease : attempt_ms < jobs.lease_ms := by decide
  /-- What the shop is called at its Stripe account: before a charge's id in its idempotency
  key, and in the metadata of its payments. Two databases that charge one account take two
  names. -/
  name : Stripe.Name := ⟨"shop", by decide⟩
  /-- How long after an order was placed its charge is still sent: under the 24 hours Stripe
  keeps an idempotency key. -/
  key_ms : Fin Stripe.keyLifetime_ms := ⟨12 * 3600 * 1000, by decide⟩
  currency : String := "usd"
  /-- The payment method every order is charged to, where a shop that keeps its customers'
  methods would name each order's. -/
  method : String := "pm_card_visa"
  /-- The customer the method is saved to. -/
  customer : Option String := none

def Config.lease (config : Config) : Lease.Config Stripe.Answer :=
  { jobs := config.jobs, attempt_ms := config.attempt_ms, attempt_lt_lease := config.attempt_lt_lease
    classify }

def Config.scheduleLease (config : Config) : Lease.Config Unit :=
  { jobs := config.jobs, attempt_ms := config.attempt_ms, attempt_lt_lease := config.attempt_lt_lease
    classify := fun () => .ok }

/-- The payment Stripe is asked to make for a charge. Its metadata names the shop, the order
and when it was placed. -/
def Config.create (config : Config) (c : Charge) : Stripe.Create :=
  { amount := c.amount.toNatClampNeg, currency := config.currency, method := config.method
    customer := config.customer
    metadata := [("shop", config.name.val), ("order", Payload.int64.encode c.order),
      ("placed_ms", Payload.int64.encode c.placed_ms)] }

/-- What an attempt of a charge does: sends the payment under a key, or answers without
sending. -/
inductive Send where
  | send (key : String) (create : Stripe.Create)
  /-- No request is made, and the attempt is answered `answer`. -/
  | giveUp (answer : Stripe.Answer)
  deriving DecidableEq, Repr

/-- The answer of an attempt not sent because Stripe may have forgotten its key: a rejection,
which fails the charge at once (`classify`). -/
def expired : Stripe.Answer := .rejected 400 "idempotency_key_expired"

/-- What an attempt of a charge does at `now_ms` by the worker's clock: within `key_ms` of when
the order was placed it sends the payment under the run's idempotency key, and after that it
gives up, since Stripe may have forgotten the key and would take a repeat for a new payment. -/
def Config.send (config : Config) (call : Lease.Call Charge) (now_ms : Nat) : Send :=
  if Stripe.sendable config.key_ms call.work.placed_ms.toNatClampNeg now_ms then
    .send (Stripe.jobKey config.name call.run) (config.create call.work)
  else .giveUp expired

/-- The charge a payment was made for, if this shop made it: by its metadata and its amount. -/
def Config.charge? (config : Config) (e : Stripe.Event) : Option Charge :=
  if e.metadata.lookup "shop" = some config.name.val then
    ((e.metadata.lookup "order").bind Payload.int64.decode).bind fun order =>
      ((e.metadata.lookup "placed_ms").bind Payload.int64.decode).map
        (⟨order, Int64.ofNat e.amount, ·⟩)
  else none

/-- What an event of Stripe's says to the shop, if its payment is one the shop made. The
account's endpoint is sent every payment's events, another shop's among them. -/
def Config.hook? (config : Config) (e : Stripe.Event) : Option Webhook :=
  (config.charge? e).map (⟨e.intent, e.status, ·⟩)

/-- Saves the charge's key on its order, in the transaction that records the charge done. -/
def onChargeFinished (config : Config) : Ending Charge → TxnM ShopDb ShopError Unit
  | .done j => do
    match ← ShopDb.ordersRef.get j.work.order with
    | some o =>
      if o.stripeChargeId.isNone then
        ShopDb.ordersRef.replace_
          { o with stripeChargeId := some (Stripe.jobKey config.name j.run) }
    | none => pure ()
  | .failed _ | .cancelled _ | .unreadable _ => pure ()

/-- Saves Stripe's PaymentIntent id on its order, in the lease-fenced transaction that records
the attempt's answer. -/
def onChargeAnswered (j : Job Charge) (a : Stripe.Answer) (_ : Verdict) :
    TxnM ShopDb ShopError Unit :=
  match a with
  | .made intent _ => do
    match ← ShopDb.ordersRef.get j.work.order with
    | some o => ShopDb.ordersRef.replace_ { o with stripeChargeId := some intent }
    | none => pure ()
  | .refused _ _ | .rejected _ _ | .uncertain _ _ => pure ()

/-- Every transaction the shop's HTTP router or CLI commits: placing an order, handling a Stripe
webhook, or enqueuing a recurring schedule. Worker transactions (`claim`/`finish`) live in
`Lease.Cmd`. -/
lanes_data inductive Cmd : Type → Type where
  | place (key : String) (order amount : Int64) : Cmd Reply
  | webhook (w : Webhook) : Cmd Reply
  | schedule (key work : String) (every_ms : Int64) : Cmd Reply
  deriving CmdKind

def cmdHandler : CmdHandler ShopDb ShopError Cmd where
  run
    | .place key order amount => placeOrder key order amount
    | .webhook w => webhookTxn w
    | .schedule key work every_ms => scheduleJob key work every_ms

/-- What the pruner deletes: placed keys and terminal schedule rows past their time. A charge row is
never pruned, since every order keeps its charge (`Charged`). -/
def pruneTasks (config : Config) : List (Db.PruneTask ShopDb ShopError) :=
  [ Db.PruneTask.keys Shop.placed (name := "prune.placed") (retention_ms := config.key_ms),
    Db.PruneTask.jobs Shop.schedules (name := "prune.schedules") (retention_ms := config.key_ms) ]

def chargeWorker (config : Config) (poll_ms : Nat := 1000) : App.Worker ShopDb ShopError where
  W := Charge
  A := Stripe.Answer
  queue := charges
  lease := config.lease
  onEnd := onChargeFinished config
  onAnswer := onChargeAnswered
  poll_ms := poll_ms

def scheduleWorker (config : Config) (poll_ms : Nat := 1000) : App.Worker ShopDb ShopError where
  W := String
  A := Unit
  queue := schedules
  lease := config.scheduleLease
  poll_ms := poll_ms

/-- Everything the shop writes with (100% pure): its router's commands, its Stripe charge worker,
its recurring schedule worker, and the tasks of its pruner. -/
def spec (config : Config) (poll_ms : Nat := 1000) : App.Spec ShopDb ShopError Cmd where
  handler := cmdHandler
  workers := [chargeWorker config poll_ms, scheduleWorker config poll_ms]
  prunes := pruneTasks config

end Shop
