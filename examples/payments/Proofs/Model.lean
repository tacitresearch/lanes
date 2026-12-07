/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs
import Lanes.Db.DbMCheck
import Shop.Jobs
import Proofs.Stripe

/-!
Verification process and `Outside` environment for `examples/payments`: connects `Worker.step` and
shop actions directly to `DbM.Store.outside` and `Effects.service` for both `DbM.checkWithOutside` /
`DbM.dstWithOutside` (with generic `Check.Dst.Role` chaos→heal) and the all-runs theorem
`Shop.charged_at_most_once`.
-/

namespace Shop

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Db.Jobs Lanes.Model

/-- Inputs to the shop verification process: clock ticks, Stripe attempt replies, client actions
(including Stripe webhooks), and native 4-way `DbM.Store.Reply` replies. -/
inductive ShopIn where
  | tick (now_ms : Int64) (salt : Nat)
  | ran (id lease : Int64) (reply : Rpc.Reply Stripe.Answer)
  | action (a : Action)
  | store (reply : DbM.Store.Reply ShopError StoreAns)
  deriving DecidableEq, Repr, Hashable

/-- Outputs from the shop verification process: worker outputs (store calls or Stripe runs) and
application store calls. -/
abbrev ShopOut := Worker.Out Charge ⊕ Db.Call Action

/-- A worker store call's outcome as `Worker.step` reads it (`Db.Outcome.toResult`). -/
def workerOutcomeToResult (outcome : Db.Outcome ShopError StoreAns) : Db.Result (Ans Charge) :=
  match (outcome.mapError fun _ => "aborted").toResult with
  | .committed (.inr ans) => .committed ans
  | .committed (.inl _) => .failed (.aborted "unexpected app answer for worker call")
  | .failed why => .failed why
  | .unknown => .unknown

/-- Pure crash-only verification process combining `Worker.step` with the application submitter over
native `DbM.Store.Reply`. -/
def shopProcess (config : Config) : Process (Worker.State × Nat) ShopIn ShopOut where
  init := ({}, 0)
  step st
    | .tick now_ms salt =>
      let (ws', outs) := Worker.step config.worker st.1 (.tick now_ms salt)
      ((ws', st.2), outs.map .inl)
    | .ran id lease reply =>
      let (ws', outs) := Worker.step config.worker st.1 (.ran id lease reply)
      ((ws', st.2), outs.map .inl)
    | .action a => ((st.1, st.2 + 1), [.inr ⟨st.2, a⟩])
    | .store r =>
      if r.id % 2 == 0 then
        let (ws', outs) := Worker.step config.worker st.1
          (.store ⟨r.id / 2, workerOutcomeToResult r.outcome⟩)
        ((ws', st.2), outs.map .inl)
      else (st, [])
  recover st :=
    (({ now_ms := st.1.now_ms, nextCall := st.1.nextCall, salt := st.1.salt }, st.2), [])

/-- Native `DbM.Store.Port` multiplexing worker calls (even ids) and app calls (odd ids). -/
def shopStorePort : DbM.Store.Port ShopIn ShopOut ShopError StoreReq StoreAns where
  call
    | .inl (.store c) => some ⟨2 * c.id, .inr c.request⟩
    | .inl (.run ..) => none
    | .inr c => some ⟨2 * c.id + 1, .inl c.request⟩
  reply r := .store r
  replied
    | .store r => some r
    | .tick .. | .ran .. | .action .. => none

/-- External RPC port connecting worker `.run` attempts and incoming Stripe webhooks to
`Effects.service`. -/
def shopRunPort :
    Rpc.Port ShopIn ShopOut (Idempotent.Keyed Jobs.Run Charge) Stripe.Answer
      (Effects.Report IntentId Payments.Status Charge) where
  called
    | .inl (.run run lease deadline_ms work) =>
      some ⟨Worker.attemptNumber run.job lease, deadline_ms, ⟨some run, work⟩⟩
    | .inl (.store _) | .inr _ => none
  replied
    | .ran id lease reply => some (Worker.attemptNumber id lease, reply)
    | .tick .. | .action .. | .store _ => none
  notified
    | .action (.webhook w) => some ⟨w.id, w.state, w.params⟩
    | .tick .. | .ran .. | .action (.place ..) | .action (.status _) | .store _ => none

/-- The payment service behind idempotency keys, each webhook delivered at most `maxDeliveries`
times, interpreting Stripe answers via `Stripe.Answer.modelled`. -/
def shopService (maxDeliveries : Nat) :
    Rpc.Server (Effects.Model Jobs.Run IntentId Payments.Status Charge)
      (Idempotent.Keyed Jobs.Run Charge) Stripe.Answer
      (Effects.Report IntentId Payments.Status Charge) :=
  (Effects.service Payments.lifecycle maxDeliveries).read Stripe.Answer.modelled

/-- Inputs originating from the client driver rather than the external payment service. -/
def isShopClient : ShopIn → Bool
  | .tick .. => true
  | .action (.webhook _) => false
  | .action _ => true
  | .ran .. | .store _ => false

/-- External environment combining client inputs and the Stripe RPC model, ready to plug straight
into `DbM.checkWithOutside` and `DbM.dstWithOutside`. -/
def shopExtOutside {D : Type} (clients : Outside ShopIn ShopOut D) (maxDeliveries : Nat) :
    Outside ShopIn ShopOut (D × Rpc.State (Effects.Model Jobs.Run IntentId Payments.Status Charge)) :=
  clients.combine (Rpc.outside shopRunPort (shopService maxDeliveries)) isShopClient

/-- Full composed outside (`DbM.Store.outside` + clients + Stripe RPC model), identical to what
`DbM.execModelWithOutside` builds. -/
def shopWorld {D : Type} (clients : Outside ShopIn ShopOut D) (dbcfg : DbM.Store.Config)
    (config : Config) (start : ShopDb) (maxDeliveries : Nat)
    (ctxs : Db.Call StoreReq → List DbM.Store.CallCtx := DbM.Store.ownCtx) :
    Outside ShopIn ShopOut
      (DbM.Store.State ShopDb ShopError StoreReq StoreAns ×
        (D × Rpc.State (Effects.Model Jobs.Run IntentId Payments.Status Charge))) :=
  (DbM.Store.outside dbcfg (execStore config) start shopStorePort ctxs).combine
    (shopExtOutside clients maxDeliveries) (fun x => (shopStorePort.replied x).isSome)

/-- The payments the service may have made for `order`, seen by the shop or not. -/
def chargesFor {S : Type} (held : Rpc.State (Idempotent.State Jobs.Run Charge (Payments.Answer IntentId) S))
    (order : Int64) : Nat :=
  (held.server.slots.filter (·.request.order == order)).length

/-- Generic `Check.Dst.Role` classifier for `DbM.dstWithOutside` chaos→heal schedules (zero
ad-hoc tick hacks). -/
def shopEventRole : Process.Event ShopIn ShopOut → Check.Dst.Role
  | .crash => .fault
  | .restart => .progress
  | .deliver _ | .output _ => .progress
  | .input (.tick ..) => .clock
  | .input (.store ⟨_, .failed _⟩) | .input (.store ⟨_, .unknown _⟩) => .fault
  | .input (.ran _ _ .unknown) => .fault
  | .input (.ran _ _ (.answer (.rejected ..)))
  | .input (.ran _ _ (.answer (.refused ..)))
  | .input (.ran _ _ (.answer (.uncertain ..))) => .fault
  | .input _ => .input

end Shop
