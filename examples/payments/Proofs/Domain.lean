/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs
import Shop.Domain
import Proofs.Stripe

/-!
# An order is charged at most once

In every run of the shop's worker, under every environment model (lost, reordered and repeated
messages, crashes, and restarts of the process), beside any clients, the store's model with the
shop's transactions running at any moment, and whatever the payment service does that its model
allows (answers late, never or `unknown`, refuses a repeat, reports a payment only by webhook,
late, twice or out of order), the service has made at most one payment for each order, counting
those it may have made without saying so (`charged_at_most_once`). What Stripe answered, the model reads as `Stripe.Answer.modelled`
says: a rejection and an uncertain answer as `unknown`, after which the payment may exist.

The proof is four facts, none about time:

- every payment the service may have had is under the key of a run of a job of the outbox, with
  that job's charge, in every database the store may hold, and a job that runs once is still at
  that run (`Worker.slots_held`, from `Worker.committed_only`);
- every job of the outbox is under its order's key, `charge-<order>`, and runs once: the shop
  only adds jobs so, and no claim or finish changes a job's key, work or period
  (`keyed_preserves`);
- no two jobs hold one key (`Queue.one_per_key`);
- no two payments are under one run's key (`Idempotent.keys_nodup`).

Before, the shop numbered its calls itself and a restart set the number back, so that an answer
to an earlier call could be taken for another order's. Here an attempt is named by its job and
lease, which the database keeps.
-/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Jobs

theorem keyed_stable : Queue.Stable Keyed := fun _ _ ⟨_, hk, hw, he, _⟩ h => by
  unfold Keyed at *; rw [hk, hw, he]; exact h

theorem orders_name : orders.table.name ≠ charges.name := by decide

/-- A charge the shop adds: under its order's key, once, and pending. -/
def Added (j : Job Charge) : Prop := Keyed j ∧ j.status = .pending

theorem add_adds (now_ms order amount : Int64) :
    (add now_ms order amount).All (charges.Adds Added) := by
  refine Txn.All.bind (Queue.get_other orders orders_name _ _) fun r => ?_
  cases r with
  | some _ => exact .pure _
  | none =>
    refine Txn.All.bind (Queue.insert_other orders orders_name _ _) fun b => ?_
    cases b
    · exact .pure _
    · exact Txn.All.bind (Queue.enqueue_adds _ _ _ _ _ fun _ => ⟨⟨rfl, rfl⟩, rfl⟩) fun e => by
        cases e
        · exact .pure _
        · exact .abort _

theorem webhook_adds (w : Webhook) : (webhook w).All (charges.Adds Added) := by
  refine Txn.All.bind (Queue.get_other orders orders_name _ _) fun r => ?_
  cases r with
  | none => exact .pure _
  | some o =>
    simp only
    split
    · exact Txn.All.bind (Txn.All.map _ (Queue.update_other orders orders_name _ _)) fun _ => .pure _
    · exact Txn.All.bind (.pure _) fun _ => .pure _

/-- The shop's transactions only add charges, each pending, under its order's key. -/
theorem shop_adds (c : Handler.Ctx 0) : ∀ x, (handler.txnAt c x).All (charges.Adds Added)
  | .place key order amount =>
    Txn.All.bind (Keys.once_all placed (fun o ho => .inl (by rw [ho]; decide)) key (add_adds _ order amount))
      fun b => by cases b <;> exact .pure _
  | .webhook w => webhook_adds w
  | .status order => by
    rw [show handler.txnAt c (.status order) = _ from Query.txn_bind _ _, KeyOf.txn_queryGet]
    exact Txn.All.bind (Queue.get_other orders orders_name _ _) fun _ => .pure _

/-- Every job of the outbox is under its order's key, in every database the store may hold. -/
theorem keyed_preserves (config : Config) : Preserves (store config) (charges.Fixed Keyed) := by
  intro c x db a db' hP hrun
  cases x with
  | inl x =>
    exact Queue.fixed_of_adds (fun _ h => h.1) (Txn.All.map _ (shop_adds c x)) db a db' hP hrun
  | inr r =>
    obtain ⟨b, hb, -⟩ := Queue.run_map _ _ hrun
    exact Queue.handler_fixed keyed_stable config.jobs r db b db' hP hb

theorem count_le {α : Type} (l : List α) (key : α → Option Jobs.Run) (p : α → Bool)
    (hnd : (l.filterMap key).Nodup) (hsame : ∀ a ∈ l, ∀ b ∈ l, p a → p b → key a = key b)
    (hsome : ∀ a ∈ l, p a → (key a).isSome) : (l.filter p).length ≤ 1 := by
  cases h : l.filter p with
  | nil => simp
  | cons a rest =>
    have ha : a ∈ l.filter p := h ▸ List.mem_cons_self
    obtain ⟨hal, hpa⟩ := List.mem_filter.mp ha
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hsome a hal hpa)
    have heq : l.filter p = (l.filter fun x => key x == some k).filter p := by
      rw [List.filter_filter]
      refine List.filter_congr fun x hx => ?_
      by_cases hpx : p x
      · simp [hpx, hsame x hx a hal hpx hpa, hk]
      · simp [hpx]
    rw [← h, heq]
    exact Nat.le_trans (List.length_filter_le _ _) (Worker.filter_key_le l hnd k)

/-- **An order is charged at most once.** In every run of the worker under every environment
model, process restarts included, beside any clients, the store's model with the shop's
transactions, and the payment service's model, the service has made at most one payment for
each order, seen or not. -/
theorem charged_at_most_once {D : Type} (clients : Outside sig D) (dbcfg : Db.Config) (config : Config)
    (maxDeliveries : Nat) (ctxs : Db.Call (Action ⊕ Req) → List (Handler.Ctx (store config).ids))
    (env : EnvModel sig) {events : List (Event sig)}
    {c : SysState (worker config)} (hrun : (SysState.init (worker config) env).run env events = some c)
    {d : (D × Db.State (Action ⊕ Req) (Reply ⊕ Ans Charge)) ×
      Rpc.State (Effects.Model Jobs.Run IntentId Payments.Status Charge)}
    (hd : (world clients dbcfg config (Db.empty schema) maxDeliveries ctxs).after events = some d)
    (order : Int64) : chargesFor d.2 order ≤ 1 := by
  have happ : ∀ c x, charges.Keeps (handler.txnAt c x) := fun c x => Queue.keeps_of_adds (shop_adds c x)
  have hslots := Worker.slots_held (cfg := config.worker) (q := charges) (app := handler) happ
    (Queue.functional_empty _) env hrun hd
  have hstore := (Outside.after_both _ _ _ (Outside.after_both _ _ _ hd).1).2
  have hkeyed := Db.invariant dbcfg Worker.storePort (fun j hj => by simp [Queue.jobs, Queue.rows_empty] at hj)
    (keyed_preserves config) hstore
  have hone := Queue.one_per_key (fun c x => Queue.onTable_of_adds (shop_adds c x)) config.jobs dbcfg
    Worker.storePort (Queue.keyUnique_empty _) hstore
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (Db.worlds_ne_nil dbcfg Worker.storePort hstore)
  have hself := expand_self (h := store config) (ctxs := ctxs) w w.fuel
  have hjob : ∀ slot ∈ d.2.server.slots, slot.request.order = order →
      ∃ j ∈ charges.jobs w.db, slot.key = some j.run ∧ j.key = chargeKey order := by
    intro slot hslot hord
    obtain ⟨run, hkey, hh⟩ := hslots slot hslot
    obtain ⟨-, j, hj, hid, hwork, hruns⟩ := hh w hw w hself
    obtain ⟨hk, hevery⟩ := hkeyed w hw w hself j hj
    refine ⟨j, hj, ?_, ?_⟩
    · rw [hkey, Job.run, hid, hruns (by simp [hevery])]
    · rw [hk, hwork, hord]
  unfold chargesFor
  refine count_le _ (fun s : Idempotent.Slot Jobs.Run Charge Answer => s.key)
    (fun s : Idempotent.Slot Jobs.Run Charge Answer => s.request.order == order)
    (Idempotent.keys_nodup _ _ _ (Rpc.outside_read .. ▸ (Outside.after_both _ _ _ hd).2)) ?_ ?_
  · intro a ha b hb hpa hpb
    obtain ⟨ja, hja, hka, hkeya⟩ := hjob a ha (by simpa using hpa)
    obtain ⟨jb, hjb, hkb, hkeyb⟩ := hjob b hb (by simpa using hpb)
    obtain ⟨_, -, hh⟩ := hslots a ha
    rw [hka, hkb, (hh w hw w hself).1 ja hja jb hjb (hone w hw w hself ja hja jb hjb (hkeya.trans hkeyb.symm))]
  · intro a ha hpa
    obtain ⟨_, _, hka, _⟩ := hjob a ha (by simpa using hpa)
    simp [hka]

/-! ## A charge failed at once -/

/-- A charge is failed at once only when Stripe rejected it, with a status other than `429`:
never after a repeat refused or an answer that leaves the payment uncertain. Its note is the
status and Stripe's code. The order may be paid all the same, by an earlier attempt
(`Check.lean`, "a charge is failed by a rejection and its order is paid"). -/
theorem classify_fatal {a : Stripe.Answer} {why : String} (h : classify a = .fatal why) :
    ∃ status code, a = .rejected status code ∧ status ≠ 429 ∧ why = s!"{status} {code}" := by
  cases a with
  | rejected status code =>
    simp only [classify] at h
    split at h
    · cases h
    · next hs => exact ⟨status, code, rfl, hs, by cases h; rfl⟩
  | made | refused | uncertain => cases h

/-- A rejection other than a `429` fails the charge at once. -/
theorem classify_rejected (status : Nat) (code : String) (h : status ≠ 429) :
    classify (.rejected status code) = .fatal s!"{status} {code}" := by
  simp [classify, h]

/-! ## A webhook is the shop's own -/

/-- A webhook about the payment this shop made for a charge names that charge: the order and
when it was placed by the payment's metadata, the amount by the payment's. -/
theorem hook?_create (config : Config) (c : Charge) (h : 0 ≤ c.amount) (intent : String)
    (status : Payments.Status) :
    config.hook? ⟨intent, status, (config.create c).amount, (config.create c).metadata⟩
      = some ⟨intent, status, c⟩ := by
  simp [Config.hook?, Config.charge?, Config.create, List.lookup, Payload.int64.decode_encode,
    Int64.ofNat_toNatClampNeg _ h]

/-- A webhook about a payment another shop of the account made says nothing to this one. -/
theorem hook?_other (config other : Config) (hne : other.name ≠ config.name) (c : Charge)
    (intent : String) (status : Payments.Status) :
    config.hook? ⟨intent, status, (other.create c).amount, (other.create c).metadata⟩ = none := by
  have : other.name.val ≠ config.name.val := fun h => hne (Subtype.ext h)
  simp [Config.hook?, Config.charge?, Config.create, this]

/-- A webhook the shop takes is about a payment that carries the shop's name. -/
theorem hook?_named {config : Config} {e : Stripe.Event} {w : Webhook} (h : config.hook? e = some w) :
    e.metadata.lookup "shop" = some config.name.val ∧ w.id = e.intent ∧ w.state = e.status ∧
      w.params.amount = Int64.ofNat e.amount := by
  simp only [Config.hook?, Config.charge?, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  split at hc
  · next hname =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨_, _, _, _, rfl⟩ := hc
    exact ⟨hname, rfl, rfl, rfl⟩
  · simp at hc

/-- A webhook changes an order only of its payment's amount, and changes only its status. -/
theorem settle_amount {o o' : Order} {amount : Int64} {status : Payments.Status}
    (h : settle o amount status = some o') : o.amount = amount ∧ o'.id = o.id ∧ o'.amount = o.amount := by
  unfold settle at h
  split at h
  · next ha =>
    refine ⟨ha, ?_⟩
    split at h <;> (try split at h) <;> simp_all <;> (subst h; exact ⟨rfl, rfl⟩)
  · simp at h

/-! ## The migrations -/

/-- The first migration makes the outbox with no charge in it. -/
theorem first_keeps : first.Keeps (fun db => db.rows charges.name = [])
    (fun db => ∀ j ∈ charges.jobsBeforeRuns db, Keyed j) := by
  intro db h j hj
  simp only [Queue.jobsBeforeRuns, Migration.rows_apply, first] at hj
  split at hj <;> simp [Db.rows_create, h] at hj

/-- Adding `runs` keeps every job under its order's key. -/
theorem runs_keeps : runs.Keeps (fun db => ∀ j ∈ charges.jobsBeforeRuns db, Keyed j) (charges.Fixed Keyed) :=
  Queue.addRuns_keeps (fun js => ∀ j ∈ js, Keyed j) _

end Shop
