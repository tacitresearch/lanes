/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Shop.Domain

/-!
The shop's outbox worker configuration, Stripe verdict classification, atomic `onChargeFinished`
saga hook, and unified `ShopCmd` / `cmdHandler` shared by HTTP, `Worker.startDbMWith`, proofs,
and DST. Pure production code: zero `Model`/`Outside`/`Check` imports.
-/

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

/-- Atomic `onFinish` saga hook: marks the charge job done and saves `stripe_charge_id` on the
order row in the SAME `SERIALIZABLE` `TxnME` (`Queue.finishWithM`). -/
def onChargeFinished (config : Config) (j : Job Charge) : Verdict → ShopTxn Unit
  | .ok => do
    match ← ShopDb.ordersRef.get j.work.order with
    | some o =>
      if o.stripeChargeId.isNone then
        discard <| ShopDb.ordersRef.replace
          { o with stripeChargeId := some (Stripe.jobKey config.name j.run) }
    | none => pure ()
  | .retry _ | .fatal _ => pure ()

/-- Unified indexed command GADT shared by the HTTP router (`EffectRouter`), the background jobs
worker (`Worker.startDbMWith`), and store proofs. -/
inductive ShopCmd : Type → Type where
  | place (key : String) (order amount : Int64) : ShopCmd Reply
  | webhook (w : Webhook) : ShopCmd Reply
  | worker (req : Jobs.Req) : ShopCmd (Jobs.Ans Charge)

def ShopCmd.kind : ∀ {R : Type}, ShopCmd R → String
  | _, .place .. => "place"
  | _, .webhook _ => "webhook"
  | _, .worker r => r.kind

/-- Single unified `CmdHandlerE` executing both HTTP mutations and the single safe `DbM` jobs
handler with the atomic `onChargeFinished` saga hook. -/
def cmdHandler (config : Config) : CmdHandlerE ShopDb ShopError ShopCmd where
  run
    | .place key order amount => placeOrder key order amount
    | .webhook w => webhookTxn w
    | .worker req =>
      (charges.handlerWithM ShopDb.chargesRef config.jobs (onChargeFinished config)) req

/-- Flat sum-typed store request/answer for `DbM.Store.outside` / `DbM.dstWithOutside`. -/
abbrev StoreReq := Action ⊕ Jobs.Req
abbrev StoreAns := Reply ⊕ Jobs.Ans Charge

/-- Unified `DbM` store transition function executing every shop action and every safe worker
request (including the atomic `onChargeFinished` hook). -/
def execStore (config : Config) : StoreReq → ShopTxn StoreAns
  | .inl (.place key order amount) => .inl <$> placeOrder key order amount
  | .inl (.webhook w) => .inl <$> webhookTxn w
  | .inl (.status order) => .inl <$> DbM.liftQuery (statusQuery order)
  | .inr req =>
    .inr <$> (charges.handlerWithM ShopDb.chargesRef config.jobs (onChargeFinished config)) req

end Shop
