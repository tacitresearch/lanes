/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Proofs.Charged
import Shop.Web

/-! The shop as a service: charge workers beside its requests and the payment service, and no order charged twice. -/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Jobs Lanes.Check

abbrev Held := Outside.Resource.ComposedState Jobs.Run IntentId Payments.Status Charge
abbrev Event := Outside.Resource.Event IntentId Payments.Status Charge

/-- The payment service behind idempotency keys, its answers read as the shop reads Stripe's. -/
def stripe (maxDeliveries : Nat := 1) :
    Lanes.Model.Rpc.Server Held (Outside.Idempotent.Keyed Jobs.Run Charge) Stripe.Answer Event :=
  (Outside.Resource.keyedServer Payments.lifecycle maxDeliveries).read Stripe.Answer.modelled

/-- The transaction is a router command of the shop's (`Cmd`: an order placed or a webhook). -/
def IsRequest {β : Type} (t : TxnM ShopDb ShopError β) : Prop :=
  ∃ cmd : Cmd β, t = cmdHandler.run cmd

/-- The shop as `Check.Service.model` runs it: `workers` charge workers (the worker of `Shop.spec`) beside
the shop's own tasks `front` and the payment service. -/
def service {F R : Type} (config : Config)
    (front : F → Workflow ShopDb ShopError (Lease.Call Charge) Stripe.Answer R) (workers : Nat)
    (answers : Held → Nat → List Stripe.Answer) (todo : List F := [])
    (events : Held → List (Event × List F) := fun _ => []) (faults : Service.Faults := {})
    (maxDeliveries : Nat := 1) (idleRounds : Bool := false)
    (tasks_max : Nat := todo.length + workers * (config.jobs.batch_max + 1)) :
    Service.Setup (F ⊕ Lease.Of Charge) ShopDb ShopError (Lease.Call Charge) Stripe.Answer
      (R ⊕ Lease.Result Charge) Held Event :=
  Lease.beside charges front workers config.lease (onChargeFinished config)
    ShopDb.empty (stripe maxDeliveries) answers todo events faults idleRounds tasks_max
    onChargeAnswered

/-- The shop's routes as tasks: what `Web.router` decides, its commands run by `cmdHandler`. -/
def routes :
    Service.Routes ShopDb ShopError Cmd (Lease.Call Charge) Stripe.Answer where
  cmd c := cmdHandler.run c

/-- A request to the shop as a task: the router's own decision. -/
def route {R : Type} (config : Config) (settings : Web.Settings) (observe : Http.Response → R)
    (request : Http.Request) : Workflow ShopDb ShopError (Lease.Call Charge) Stripe.Answer R :=
  routes.decide (Web.router config settings) observe request

/-- Whatever the request, its task commits only the shop's router commands (`Cmd`) and calls
nothing outside. -/
theorem route_noCalls {R : Type} (config : Config) (settings : Web.Settings)
    (observe : Http.Response → R) (request : Http.Request) :
    Service.NoCalls (fun {_} t => IsRequest t) (route config settings observe request) :=
  routes.task_noCalls observe _

/-- **An order is charged at most once.** In every state `Check.Service.model` reaches of the
shop's charge workers beside any tasks that commit only the shop's router commands and call nothing
outside, and the payment service's model: the service has made at most one payment for each
order, seen or not. Every interleaving of the tasks' steps is a run, with crashes, store calls
failed or not answered that commit late or never, attempts not answered, webhooks, and moves of
the clock. The payment service's model keeps every idempotency key for good; beside a Stripe
that forgets them, see `Shop.Expiry.charged_at_most_once`. -/
theorem charged_at_most_once {F R : Type} [BEq (F ⊕ Lease.Of Charge)]
    [LawfulBEq (F ⊕ Lease.Of Charge)] (config : Config)
    (front : F → Workflow ShopDb ShopError (Lease.Call Charge) Stripe.Answer R)
    (hfront : ∀ f, Service.NoCalls (fun {_} t => IsRequest t) (front f)) (workers : Nat)
    (answers : Held → Nat → List Stripe.Answer) (todo : List F)
    (events : Held → List (Event × List F)) (faults : Service.Faults) (maxDeliveries : Nat)
    (idleRounds : Bool) (tasks_max : Nat) :
    (Service.model (service config front workers answers todo events faults maxDeliveries
      idleRounds tasks_max)).toSpec.Invariant fun s =>
      ∀ order, (s.outside.slots.filter (·.request.order == order)).length ≤ 1 := by
  intro s hs order
  obtain ⟨⟨hK, -⟩, -, hholds⟩ :=
    (Lease.calls_claimed (q := charges) (cfg := config.lease) ShopInv
      shopInv_empty (idWell_of_allKeyed shopInv_empty.1)
      ((Outside.Idempotent.slotted _ _).read _)
      (fun f => (hfront f).imp fun t ⟨cmd, ht⟩ => ht ▸ cmdHandler_safe cmd)
      (fun limit => workerHandler_preserves config (.claim limit))
      (fun job verdict answer => workerHandler_preserves config (.finish job verdict answer))
      (onChargeFinished_keeps config) onChargeAnswered_keeps) s hs
  by_cases hsome : ∃ slot ∈ s.outside.slots, slot.request.order = order
  · obtain ⟨slot₀, hmem₀, horder₀⟩ := hsome
    have hgood₀ := hholds.2.1 (slot₀.key, slot₀.request) (List.mem_map.mpr ⟨slot₀, hmem₀, rfl⟩)
    obtain ⟨run₀, hkey₀, hhas₀⟩ := hgood₀
    refine hholds.at_most_once (·.order == order) run₀ ?_
    rintro ⟨key, work⟩ ⟨run, rfl, hhas⟩ hp
    have hwork : work.order = order := by simpa using hp
    obtain ⟨raw, j, hget, hdec, hid, hw, hruns⟩ := (has_iff hK run work).mp hhas
    obtain ⟨raw₀, j₀, hget₀, hdec₀, hid₀, hw₀, hruns₀⟩ := (has_iff hK run₀ slot₀.request).mp hhas₀
    have hjob : run.job = order := by
      rw [← hwork, ← hw]; exact ((hK _ raw hget).2 j hdec).2.2.symm
    have hjob₀ : run₀.job = order := by
      rw [← horder₀, ← hw₀]; exact ((hK _ raw₀ hget₀).2 j₀ hdec₀).2.2.symm
    rw [hjob] at hget
    rw [hjob₀, hget, Option.some.injEq] at hget₀
    subst hget₀
    rw [hdec, Option.some.injEq] at hdec₀
    subst hdec₀
    show some run = some run₀
    congr 1
    exact Jobs.Run.ext (hjob.trans hjob₀.symm) (hruns.symm.trans hruns₀)
  · have hnone : s.outside.slots.filter (·.request.order == order) = [] :=
      List.filter_eq_nil_iff.mpr fun slot hmem hp => hsome ⟨slot, hmem, by simpa using hp⟩
    simp [hnone]

end Shop
