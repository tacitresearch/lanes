/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Shop.Domain
import Shop.Services.Stripe
import Lanes.Db.WorkerModel

/-! The shop's outbox worker, Stripe verdict classification, and store/world wiring. -/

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

def Config.worker (config : Config) : Worker.Config Stripe.Answer :=
  { jobs := config.jobs, attempt_ms := config.attempt_ms, claim_ms := config.attempt_ms, classify }

/-- The payment Stripe is asked to make for a charge. Its metadata names the shop, the order
and when it was placed. -/
def Config.create (config : Config) (c : Charge) : Stripe.Create :=
  { amount := c.amount.toNatClampNeg, currency := config.currency, method := config.method
    customer := config.customer
    metadata := [("shop", config.name.val), ("order", Payload.int64.encode c.order),
      ("placed_ms", Payload.int64.encode c.placed_ms)] }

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

/-- The store's handler: the shop's transactions and the worker's. -/
def store (config : Config) : Handler (Action ⊕ Req) (Reply ⊕ Ans Charge) :=
  beside handler (charges.handler config.jobs)

def storeQueries (config : Config) : Queries (store config) :=
  besideQueries queries (charges.queries config.jobs)

/-- What the shop runs on its store. -/
def program (config : Config) : Program (Action ⊕ Req) (Reply ⊕ Ans Charge) :=
  { schema, handler := store config, queries := storeQueries config }

/-- The transactions that carry an event of the payment service: webhooks. -/
def event : Action → Option Webhook
  | .webhook w => some w
  | _ => none

abbrev ShopIn := Worker.AppIn Action Reply Charge Stripe.Answer
abbrev ShopOut := Worker.AppOut Action Charge

def worker (config : Config) : Lanes.Model.Process (Worker.State × Nat) ShopIn ShopOut :=
  Worker.withApp config.worker Action Reply

/-- The payment service behind keys, each webhook delivered at most `maxDeliveries` times. -/
def service (maxDeliveries : Nat) :
    Rpc.Server (Effects.Model Jobs.Run IntentId Payments.Status Charge) (Idempotent.Keyed Jobs.Run Charge)
      Answer Webhook :=
  Effects.service Payments.lifecycle maxDeliveries

/-- The worker's outsides: any clients, the store with the shop's transactions, each call at one
of the contexts `ctxs` gives it, and the payment service, which sends the webhooks and reads
what Stripe answered as `Stripe.Answer.modelled` says. -/
def world {D : Type} (clients : Outside ShopIn ShopOut D) (dbcfg : Db.Config) (config : Config) (start : Db)
    (maxDeliveries : Nat)
    (ctxs : Db.Call (Action ⊕ Req) → List (Handler.Ctx (store config).ids) := fun _ => [{}]) :=
  Worker.world clients dbcfg (store config) start ((service maxDeliveries).read Stripe.Answer.modelled)
    event ctxs

/-- The payments the service may have made for `order`, seen by the shop or not. -/
def chargesFor {S : Type} (held : Rpc.State (Idempotent.State Jobs.Run Charge Answer S)) (order : Int64) : Nat :=
  (held.server.slots.filter (·.request.order == order)).length

end Shop
