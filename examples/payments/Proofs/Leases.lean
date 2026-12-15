import Lanes.Proofs
import Proofs.Service

/-! The lease worker's invariants of the shop: one lease an attempt, and a charge done was answered. -/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Jobs Lanes.Check

/-- The charges table has no unique index but its key. -/
theorem charges_keyIndexed : Queue.KeyIndexed ShopDb.chargesQueue :=
  Queue.KeyIndexed.of_codec _ rfl

theorem addOrder_grew (now_ms : Int64) (order : OrderId) (amount : Amount) (m : Moment) (db : ShopDb) :
    (addOrder now_ms order amount).wp (fun _ db' => ShopDb.chargesQueue.Grew db db') m db := by
  unfold addOrder
  db_wp
  refine ⟨fun _ => ShopDb.chargesQueue.wp_enqueueWithId_grew charges_keyIndexed _ _ _ m _ fun e db' hg => ?_,
    fun _ => grew_of_charges rfl⟩
  cases e <;> db_wp
  exact (grew_of_charges rfl).trans hg

theorem placeOrder_grew (key : IdempotencyKeys.Key) (order : OrderId) (amount : Amount) (m : Moment)
    (db : ShopDb) :
    (placeOrder key order amount).wp (fun _ db' => ShopDb.chargesQueue.Grew db db') m db := by
  unfold placeOrder
  db_wp
  refine ShopDb.placedKeys.wp_once _ _ _ _ _ m db (fun _ _ _ _ _ => .refl db) fun _ => ?_
  db_wp
  exact DbM.wp_mono (addOrder_grew _ order amount m db) fun _ _ hg _ _ =>
    hg.trans (grew_of_charges rfl)

theorem webhookTxn_charges (w : Webhook) (m : Moment) (db : ShopDb) :
    (webhookTxn w).wp (fun _ db' => db'.charges = db.charges) m db := by
  unfold webhookTxn
  db_wp
  split
  · split <;> db_wp
  · trivial

theorem request_grew {β : Type} {t : TxnM ShopDb ShopError β} (h : IsRequest t)
    (m : Moment) (db : ShopDb) : t.wp (fun _ db' => ShopDb.chargesQueue.Grew db db') m db := by
  obtain ⟨cmd, rfl⟩ := h
  cases cmd <;> unfold cmdHandler
  case place key order amount => exact placeOrder_grew key order amount m db
  case webhook w => exact DbM.wp_mono (webhookTxn_charges w m db) fun _ _ h => grew_of_charges h
  -- A command that reads and writes nothing keeps the charges as they were.
  all_goals db_wp; exact grew_of_charges rfl

/-- A command a request issues keeps the charges' ids, their keys apart and every lease. -/
theorem request_leaseKeeps {β : Type} {t : TxnM ShopDb ShopError β} (h : IsRequest t) :
    Queue.LeaseKeeps ShopDb.chargesQueue t :=
  .of_grew ShopDb.chargesQueue charges_keyIndexed (request_grew h)

/-- A command a request issues keeps every job of the charges table, and records none done. -/
theorem request_keeps {β : Type} {t : TxnM ShopDb ShopError β} (h : IsRequest t) :
    ShopDb.chargesQueue.Keeps t ∧ ShopDb.chargesQueue.KeepsDone t :=
  ⟨.of_grew ShopDb.chargesQueue (request_grew h), .of_grew ShopDb.chargesQueue (request_grew h)⟩

/-- Recording Stripe's answer on the order keeps every lease and its bound, and records no job done. -/
theorem onChargeAnswered_leases (j : Job Charge) (a : Stripe.Answer) (v : Jobs.Verdict) :
    Queue.LeaseKeeps ShopDb.chargesQueue (onChargeAnswered j a v) ∧
      ShopDb.chargesQueue.KeepsDone (onChargeAnswered j a v) ∧
      ShopDb.chargesQueue.BoundKeeps (onChargeAnswered j a v) :=
  have h := onChargeAnswered_grew j a v
  ⟨.of_grew ShopDb.chargesQueue charges_keyIndexed h, .of_grew ShopDb.chargesQueue h, .of_grew ShopDb.chargesQueue h⟩

theorem onChargeAnswered_keepsDone (j : Job Charge) (a : Stripe.Answer) (v : Jobs.Verdict) :
    ShopDb.chargesQueue.KeepsDone (onChargeAnswered j a v) :=
  (onChargeAnswered_leases j a v).2.1

theorem charges_empty (id : Int64) : (ShopDb.chargesQueue.ref.getMap ShopDb.empty).get id = none := by
  simp [ShopDb.chargesQueue_ref, ShopDb.chargesRef_getMap, ShopDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty]

/-- The payment service records each answer the shop's `classify` reads as `ok`: a payment made,
never a repeat refused. -/
theorem stripe_records (config : Config) (maxDeliveries : Nat) :
    Lease.Records (stripe maxDeliveries) fun a => decide (config.lease.classify a = .ok) :=
  (Lease.records (K := Jobs.Run) (Lanes.Outside.Events.bounded maxDeliveries (Outside.Resource.server Stripe.lifecycle))
    Outside.Resource.Answer.isRefused (fun a => !a.isRefused) (fun a h => by simp [h])).read
      Stripe.Answer.modelled _ fun t ht => by
        cases t with
        | made id status => exact ⟨.made id status, rfl, rfl⟩
        | refused _ _ => simp [Config.lease, classify] at ht
        | rejected status _ => by_cases h : status = 429 <;> simp [Config.lease, classify, h] at ht
        | uncertain _ _ => simp [Config.lease, classify] at ht

section Workers

variable {F R : Type} [BEq (F ⊕ Lease.Of Charge)] [LawfulBEq (F ⊕ Lease.Of Charge)]
  (config : Config) (front : F → Workflow ShopDb ShopError (Lease.Call Charge) Stripe.Answer R)
  (hfront : ∀ f, Service.NoCalls (fun {_} t => IsRequest t) (front f)) (workers : Nat)
  (answers : Held → Nat → List Stripe.Answer) (todo : List F)
  (events : Held → List (Event × List F)) (faults : Service.Faults) (maxDeliveries : Nat)
  (idleRounds : Bool) (tasks_max : Nat)

include hfront in
/-- **No two attempts in flight are of one charge under one lease.** In every state
`Check.Service.model` reaches of the shop's charge workers beside any tasks that commit only
what a request issues (an order placed, a webhook), by runs whose leases stay within
`Lease.lease_max`: at most one attempt in flight holds the lease its charge's pending row has,
whatever crashes, fails, is not answered or commits late. -/
theorem charges_oneLease :
    ((Service.model (service config front workers answers todo events faults maxDeliveries
      idleRounds tasks_max)).constrainedSpec fun s => Lease.fits ShopDb.chargesQueue s.db).Invariant fun s =>
      Lease.OneLease (Lease.World.view ShopDb.chargesQueue s) = true ∧
        Lease.LeasesApart (Lease.World.view ShopDb.chargesQueue s) = true :=
  Lease.oneLease (q := ShopDb.chargesQueue) (Queue.KeyIndexed.clash_same ShopDb.chargesQueue charges_keyIndexed)
    (fun id raw h => by rw [charges_empty] at h; cases h)
    (fun id raw _ h => by rw [charges_empty] at h; cases h)
    (fun id raw h => by rw [charges_empty] at h; cases h)
    (fun f => (hfront f).imp fun _ h => request_leaseKeeps h)
    (fun _ => Queue.LeaseKeeps.pure _ ())
    (fun _ => Queue.BoundKeeps.pure _ ())
    fun j a v => (onChargeAnswered_leases j a v).1

include hfront in
/-- **A charge recorded done had the call of its run answered.** In every state
`Check.Service.model` reaches of the shop's charge workers beside any tasks that commit only
what a request issues, and the payment service's model: the service answered a call under the
run of every charge done, also when the finish was not answered and commits late. -/
theorem charges_doneAnswered :
    (Service.model (service config front workers answers todo events faults maxDeliveries
      idleRounds tasks_max)).toSpec.Invariant fun s =>
      Lease.DoneAnswered (Lease.World.view ShopDb.chargesQueue s) = true :=
  Lease.doneAnswered (q := ShopDb.chargesQueue) (fun id raw h => by rw [charges_empty] at h; cases h)
    (fun j ⟨id, raw, h, _⟩ => by rw [charges_empty] at h; cases h)
    (stripe_records config maxDeliveries)
    (fun f => (hfront f).imp fun _ h => request_keeps h) (fun _ => Queue.Keeps.pure _ ())
    (fun _ => Queue.KeepsDone.pure _ ())
    onChargeAnswered_keeps onChargeAnswered_keepsDone

end Workers

end Shop
