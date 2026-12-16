import Lanes.Proofs
import Shop.Model.Expiry

/-! Theorems of the charge worker's send decision beside a Stripe whose idempotency keys expire
(`Shop/Model/Expiry.lean`): no order is charged twice while the clocks are within `skew`. -/

namespace Shop.Expiry

open Lanes Lanes.Db Lanes.Db.Jobs Lanes.Check Lanes.Outside.Idempotent

/-! ## What the worker decides -/

/-- An attempt is sent exactly within `key_ms` of its order's stamp by the worker's clock, under
the key of its run, for the payment of its charge. -/
theorem send_eq_send (config : Config) (call : Lease.Call Charge) (now_ms : Nat) (key : String)
    (create : Stripe.Create) :
    config.send call now_ms = .send key create ↔
      now_ms < call.work.placed_ms.toNatClampNeg + config.key_ms ∧
        key = call.run.key config.name.toKeyName ∧ create = config.create call.work := by
  unfold Config.send Stripe.sendable
  by_cases h : now_ms < call.work.placed_ms.toNatClampNeg + config.key_ms <;> simp [h, eq_comm]

/-- **Within its key's time an attempt is sent**, under the key of its run. -/
theorem send_within (config : Config) (call : Lease.Call Charge) {now_ms : Nat}
    (h : now_ms < call.work.placed_ms.toNatClampNeg + config.key_ms) :
    config.send call now_ms =
      .send (call.run.key config.name.toKeyName) (config.create call.work) :=
  (send_eq_send ..).mpr ⟨h, rfl, rfl⟩

/-- **Past its key's time an attempt is given up**, with an answer that fails the charge and
is not tried again. -/
theorem send_past (config : Config) (call : Lease.Call Charge) {now_ms : Nat}
    (h : call.work.placed_ms.toNatClampNeg + config.key_ms ≤ now_ms) :
    config.send call now_ms = .giveUp expired ∧
      classify expired = .fatal "400 idempotency_key_expired" := by
  refine ⟨?_, by decide⟩
  unfold Config.send Stripe.sendable
  simp [Nat.not_lt.mpr h]

/-! ## At most one payment for each order -/

/-- The idempotency key `config` assigns to a charge. -/
abbrev keyOf (config : Config) (c : Charge) : String :=
  (call c).run.key config.name.toKeyName

/-- What every step keeps: the charges placed, each key Stripe took, and one key at most for
each order, kept or forgotten. -/
abbrev Inv (config : Config) (skew : Nat) (s : World) : Prop :=
  Timed.Inv (params skew) (keyOf config) s

/-- A key Stripe has for the order of a charge sent within its key's time is one it still
keeps: the request arrives before the key's lifetime is over. -/
theorem kept_of_sent {config : Config} {skew : Nat} {s : World} {c : Charge} {read_ms : Nat}
    {k : Key} (hskew : config.key_ms + 2 * skew ≤ Stripe.keyLifetime_ms)
    (h : Inv config skew s) (hk : k ∈ s.keys) (hc : c ∈ s.placed) (horder : k.work.order = c.order)
    (hnear : near skew read_ms s.now_ms = true)
    (hread : read_ms < c.placed_ms.toNatClampNeg + config.key_ms) :
    k.kept = true ∧ k.key = (call c).run.key config.name.toKeyName :=
  Timed.kept_of_sent hskew h hk hc horder hnear hread

/-- **An order is charged at most once beside a Stripe whose keys expire.** While `key_ms` and
twice the skew of the clocks are within the lifetime of Stripe's keys, in every state the
worker's attempts reach beside Stripe, whichever steps are offered: Stripe has made at most one
payment for each order, whenever its clock moves, whatever the shop's clocks read within `skew`
of it, and whichever keys it forgets after their lifetime. -/
theorem charged_at_most_once (config : Config) (skew : Nat)
    (hskew : config.key_ms + 2 * skew ≤ Stripe.keyLifetime_ms) (offer : World → List Step) :
    (machine config.send skew offer).toSpec.Invariant fun s =>
      ∀ order, (payments s order).length ≤ 1 :=
  Timed.at_most_once (params skew) (keyOf config) config.key_ms (sendFn config.send)
    (fun c read_ms key h => by
      unfold sendFn at h
      split at h
      · next k create hsend =>
        obtain rfl := Option.some.inj h
        obtain ⟨hread, rfl, -⟩ := (send_eq_send ..).mp hsend
        exact ⟨hread, rfl⟩
      · cases h)
    hskew offer

/-- **An attempt within its key's time makes the payment.** For a charge placed that Stripe has
no key of, an attempt decided within `skew` of Stripe's clock and within `key_ms` of the
charge's stamp is a step, and after it Stripe has the charge's key, taken now and kept. -/
theorem attempt_charges (config : Config) (skew : Nat) {s : World} {c : Charge} {read_ms : Nat}
    (hc : c ∈ s.placed) (hnear : near skew read_ms s.now_ms = true)
    (hread : read_ms < c.placed_ms.toNatClampNeg + config.key_ms)
    (hnone : ∀ k ∈ s.keys, k.key ≠ (call c).run.key config.name.toKeyName) :
    step config.send skew s (.attempt c read_ms) =
      some { s with keys := ⟨(call c).run.key config.name.toKeyName, c, s.now_ms, true⟩ :: s.keys } :=
  Timed.attempt_executes (params skew) (sendFn config.send) hc hnear
    (by simp [sendFn, send_within config (call c) hread]) hnone

end Shop.Expiry
