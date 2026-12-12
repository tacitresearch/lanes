/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs
import Lanes.Check
import Shop.Jobs

/-!
The charge worker's send decision (`Shop.Config.send`) beside a Stripe whose idempotency keys
expire, with time.

`World.now_ms` is Stripe's clock. Stripe forgets a key no earlier than `Stripe.keyLifetime_ms`
after it first took a request under it, and a request under a forgotten key is a payment of its
own. The shop reads clocks of its own: the stamp of an order when it is placed, and the worker's
clock when it decides an attempt. `skew` bounds how far each reading is from Stripe's clock at
the moment it counts: when the order is placed, and when Stripe receives the request the
reading decided, so it takes in the request's time on the way.

A payment is a key Stripe first took a request under (`World.keys`), kept or forgotten. The job
of an order's charge has the order's id and runs once, so its attempts are all of run
`⟨order, 0⟩` (`Shop.addOrder`).
-/

namespace Shop.Expiry

open Lanes Lanes.Db Lanes.Db.Jobs Lanes.Check

/-- A key Stripe first took a request under at `at_ms` by its clock, which made the payment of
`work`. Not `kept`, a request under it is a payment of its own. -/
structure Key where
  key : String
  work : Charge
  at_ms : Nat
  kept : Bool
  deriving DecidableEq, Repr, Hashable

structure World where
  /-- Stripe's clock. -/
  now_ms : Nat := 0
  /-- The charges of the orders placed, each with the shop's stamp of its placing. -/
  placed : List Charge := []
  keys : List Key := []
  /-- The orders with an attempt given up. -/
  unsent : List Int64 := []
  deriving DecidableEq, Repr, Hashable

inductive Step where
  /-- Stripe's clock moves on to `now_ms`. -/
  | tick (now_ms : Nat)
  /-- An order is placed, with its charge stamped by the shop's clock. -/
  | place (charge : Charge)
  /-- An attempt of a charge, decided at `read_ms` by the worker's clock. -/
  | attempt (charge : Charge) (read_ms : Nat)
  /-- Stripe forgets a key it has kept its lifetime. -/
  | forget (key : String)
  deriving DecidableEq, Repr, Hashable

/-- Whether a reading of the shop's clock is within `skew` of Stripe's. -/
def near (skew read_ms now_ms : Nat) : Bool := read_ms ≤ now_ms + skew && now_ms ≤ read_ms + skew

/-- The call of an attempt of a charge: under run 0 of the job of its order's id. -/
def call (c : Charge) : Lease.Call Charge := ⟨⟨c.order, 0⟩, c⟩

/-- Stripe forgets `key` where it has kept it its lifetime. -/
def forget (key : String) (now_ms : Nat) (k : Key) : Key :=
  if k.key = key ∧ k.at_ms + Stripe.keyLifetime_ms ≤ now_ms then { k with kept := false } else k

/-- The state after a step, or none where it may not be taken. `send` is the worker's decision
(`Config.send`). -/
def step (send : Lease.Call Charge → Nat → Send) (skew : Nat) (s : World) : Step → Option World
  | .tick now_ms => if s.now_ms < now_ms then some { s with now_ms } else none
  | .place c =>
    if near skew c.placed_ms.toNatClampNeg s.now_ms ∧ ∀ p ∈ s.placed, p.order ≠ c.order then
      some { s with placed := c :: s.placed }
    else none
  | .attempt c read_ms =>
    if c ∈ s.placed ∧ near skew read_ms s.now_ms then
      match send (call c) read_ms with
      | .send key _ =>
        if s.keys.any fun k => k.kept && k.key == key then some s
        else some { s with keys := ⟨key, c, s.now_ms, true⟩ :: s.keys }
      | .giveUp _ => some { s with unsent := if c.order ∈ s.unsent then s.unsent else c.order :: s.unsent }
    else none
  | .forget key =>
    if s.keys.any fun k => k.kept && k.key == key && decide (k.at_ms + Stripe.keyLifetime_ms ≤ s.now_ms)
    then some { s with keys := s.keys.map (forget key s.now_ms) }
    else none

/-- The shop's attempts beside Stripe, taking of the steps `offer` names those that may be
taken. -/
def machine (send : Lease.Call Charge → Nat → Send) (skew : Nat) (offer : World → List Step) :
    Machine World Step where
  init := [{}]
  next s := (offer s).filterMap fun l => (step send skew s l).map (l, ·)

/-- The payments Stripe made for `order`. -/
def payments (s : World) (order : Int64) : List Key := s.keys.filter (·.work.order == order)

/-! ## What the worker decides -/

/-- An attempt is sent exactly within `key_ms` of its order's stamp by the worker's clock, under
the key of its run, for the payment of its charge. -/
theorem send_eq_send (config : Config) (call : Lease.Call Charge) (now_ms : Nat) (key : String)
    (create : Stripe.Create) :
    config.send call now_ms = .send key create ↔
      now_ms < call.work.placed_ms.toNatClampNeg + config.key_ms ∧
        key = Stripe.jobKey config.name call.run ∧ create = config.create call.work := by
  unfold Config.send Stripe.sendable
  by_cases h : now_ms < call.work.placed_ms.toNatClampNeg + config.key_ms <;> simp [h, eq_comm]

/-- **Within its key's time an attempt is sent**, under the key of its run. -/
theorem send_within (config : Config) (call : Lease.Call Charge) {now_ms : Nat}
    (h : now_ms < call.work.placed_ms.toNatClampNeg + config.key_ms) :
    config.send call now_ms =
      .send (Stripe.jobKey config.name call.run) (config.create call.work) :=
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

/-- No two charges placed are of one order, and no stamp is more than `skew` past Stripe's
clock. -/
def Placed (skew : Nat) (s : World) : Prop :=
  (∀ c ∈ s.placed, ∀ c' ∈ s.placed, c.order = c'.order → c = c') ∧
    ∀ c ∈ s.placed, c.placed_ms.toNatClampNeg ≤ s.now_ms + skew

/-- The key is the one the worker sends for a charge placed; Stripe took it no more than `skew`
before the charge's stamp; and Stripe has forgotten it only after keeping it its lifetime. -/
def Taken (config : Config) (skew : Nat) (s : World) (k : Key) : Prop :=
  (k.work ∈ s.placed ∧ k.key = Stripe.jobKey config.name (call k.work).run) ∧
    k.work.placed_ms.toNatClampNeg ≤ k.at_ms + skew ∧
    (k.kept = false → k.at_ms + Stripe.keyLifetime_ms ≤ s.now_ms)

/-- What every step keeps: the charges placed, each key Stripe took, and one key at most for
each order, kept or forgotten. -/
structure Inv (config : Config) (skew : Nat) (s : World) : Prop where
  placed : Placed skew s
  taken : ∀ k ∈ s.keys, Taken config skew s k
  once : (s.keys.map (·.work.order)).Nodup

theorem inv_init (config : Config) (skew : Nat) : Inv config skew {} :=
  ⟨by simp [Placed], by simp, by simp⟩

theorem inv_tick {config : Config} {skew : Nat} {s : World} {now_ms : Nat}
    (h : Inv config skew s) (hlater : s.now_ms < now_ms) : Inv config skew { s with now_ms } where
  placed := ⟨h.placed.1, fun c hc => Nat.le_trans (h.placed.2 c hc) (by simp only; omega)⟩
  taken k hk :=
    have ⟨hof, hstamp, hkept⟩ := h.taken k hk
    ⟨hof, hstamp, fun hf => Nat.le_trans (hkept hf) (Nat.le_of_lt hlater)⟩
  once := h.once

theorem inv_place {config : Config} {skew : Nat} {s : World} {c : Charge}
    (h : Inv config skew s) (hnear : near skew c.placed_ms.toNatClampNeg s.now_ms = true)
    (hnew : ∀ p ∈ s.placed, p.order ≠ c.order) :
    Inv config skew { s with placed := c :: s.placed } where
  placed := by
    simp only [near, Bool.and_eq_true, decide_eq_true_eq] at hnear
    refine ⟨fun a ha b hb hab => ?_, fun a ha => ?_⟩
    · rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
      · rw [ha', hb']
      · exact absurd (ha' ▸ hab).symm (hnew b hb')
      · exact absurd (hb' ▸ hab) (hnew a ha')
      · exact h.placed.1 a ha' b hb' hab
    · rcases List.mem_cons.mp ha with ha' | ha'
      · exact ha' ▸ hnear.1
      · exact h.placed.2 a ha'
  taken k hk :=
    have ⟨⟨hmem, hkey⟩, hrest⟩ := h.taken k hk
    ⟨⟨List.mem_cons_of_mem _ hmem, hkey⟩, hrest⟩
  once := h.once

/-- A key Stripe has for the order of a charge sent within its key's time is one it still
keeps: the request arrives before the key's lifetime is over. -/
theorem kept_of_sent {config : Config} {skew : Nat} {s : World} {c : Charge} {read_ms : Nat}
    {k : Key} (hskew : config.key_ms + 2 * skew ≤ Stripe.keyLifetime_ms)
    (h : Inv config skew s) (hk : k ∈ s.keys) (hc : c ∈ s.placed) (horder : k.work.order = c.order)
    (hnear : near skew read_ms s.now_ms = true)
    (hread : read_ms < c.placed_ms.toNatClampNeg + config.key_ms) :
    k.kept = true ∧ k.key = Stripe.jobKey config.name (call c).run := by
  obtain ⟨⟨hmem, hkey⟩, hstamp, hkept⟩ := h.taken k hk
  obtain rfl := h.placed.1 _ hmem _ hc horder
  simp only [near, Bool.and_eq_true, decide_eq_true_eq] at hnear
  refine ⟨?_, hkey⟩
  cases hkk : k.kept with
  | true => rfl
  | false => have := hkept hkk; omega

theorem inv_attempt {config : Config} {skew : Nat} {s : World} {c : Charge} {read_ms : Nat}
    (hskew : config.key_ms + 2 * skew ≤ Stripe.keyLifetime_ms) (h : Inv config skew s)
    (hc : c ∈ s.placed) (hnear : near skew read_ms s.now_ms = true)
    (hread : read_ms < c.placed_ms.toNatClampNeg + config.key_ms)
    (hnone : (s.keys.any fun k => k.kept && k.key == Stripe.jobKey config.name (call c).run) = false) :
    Inv config skew
      { s with keys := ⟨Stripe.jobKey config.name (call c).run, c, s.now_ms, true⟩ :: s.keys } where
  placed := h.placed
  taken k hk := by
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨⟨hc, rfl⟩, h.placed.2 c hc, fun hf => by simp at hf⟩
    · exact h.taken k hk
  once := by
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, h.once⟩
    obtain ⟨k, hk, horder⟩ := List.mem_map.mp hmem
    obtain ⟨hkept, hkey⟩ := kept_of_sent hskew h hk hc horder hnear hread
    have := List.any_eq_false.mp hnone k hk
    simp [hkept, hkey] at this

theorem inv_forget {config : Config} {skew : Nat} {s : World} (key : String)
    (h : Inv config skew s) : Inv config skew { s with keys := s.keys.map (forget key s.now_ms) } where
  placed := h.placed
  taken k hk := by
    obtain ⟨k₀, hk₀, rfl⟩ := List.mem_map.mp hk
    obtain ⟨hof, hstamp, hkept⟩ := h.taken k₀ hk₀
    unfold forget
    split
    · next hold => exact ⟨hof, hstamp, fun _ => hold.2⟩
    · exact ⟨hof, hstamp, hkept⟩
  once := by
    have hsame : (s.keys.map (forget key s.now_ms)).map (·.work.order) = s.keys.map (·.work.order) := by
      rw [List.map_map]
      refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp, forget]
      split <;> rfl
    simpa [hsame] using h.once

/-- An attempt keeps `Inv`: deduplicated, sent as a first request, or given up. -/
theorem inv_step_attempt {config : Config} {skew : Nat} {s s' : World} {c : Charge}
    {read_ms : Nat} (hskew : config.key_ms + 2 * skew ≤ Stripe.keyLifetime_ms)
    (h : Inv config skew s) (hstep : step config.send skew s (.attempt c read_ms) = some s') :
    Inv config skew s' := by
  simp only [step] at hstep
  split at hstep
  · next hok =>
    split at hstep
    · next key create hsend =>
      obtain ⟨hread, rfl, -⟩ := (send_eq_send ..).mp hsend
      split at hstep
      · obtain rfl := Option.some.inj hstep; exact h
      · next hnone =>
        obtain rfl := Option.some.inj hstep
        exact inv_attempt hskew h hok.1 hok.2 hread (by simpa using hnone)
    · obtain rfl := Option.some.inj hstep
      exact ⟨h.placed, h.taken, h.once⟩
  · cases hstep

/-- Every step keeps `Inv` while `key_ms` and twice the skew are within the key's lifetime. -/
theorem inv_step {config : Config} {skew : Nat} {s s' : World} {l : Step}
    (hskew : config.key_ms + 2 * skew ≤ Stripe.keyLifetime_ms) (h : Inv config skew s)
    (hstep : step config.send skew s l = some s') : Inv config skew s' := by
  cases l with
  | tick now_ms =>
    simp only [step] at hstep
    split at hstep
    · next hlater => obtain rfl := Option.some.inj hstep; exact inv_tick h hlater
    · cases hstep
  | place c =>
    simp only [step] at hstep
    split at hstep
    · next hok => obtain rfl := Option.some.inj hstep; exact inv_place h hok.1 hok.2
    · cases hstep
  | attempt c read_ms => exact inv_step_attempt hskew h hstep
  | forget key =>
    simp only [step] at hstep
    split at hstep
    · obtain rfl := Option.some.inj hstep; exact inv_forget key h
    · cases hstep

/-- At most one element of a list maps to `b` when no two map to one value. -/
theorem length_filter_le_one {α β : Type} [BEq β] [LawfulBEq β] (f : α → β) (b : β) :
    ∀ l : List α, (l.map f).Nodup → (l.filter (f · == b)).length ≤ 1
  | [], _ => by simp
  | a :: l, h => by
    obtain ⟨hnot, hl⟩ := List.nodup_cons.mp h
    by_cases hab : f a = b
    · have hnil : l.filter (f · == b) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx hxb =>
          hnot (List.mem_map.mpr ⟨x, hx, (beq_iff_eq.mp hxb).trans hab.symm⟩)
      simp [hab, hnil]
    · simpa [List.filter_cons, hab] using length_filter_le_one f b l hl

/-- **An order is charged at most once beside a Stripe whose keys expire.** While `key_ms` and
twice the skew of the clocks are within the lifetime of Stripe's keys, in every state the
worker's attempts reach beside Stripe, whichever steps are offered: Stripe has made at most one
payment for each order, whenever its clock moves, whatever the shop's clocks read within `skew`
of it, and whichever keys it forgets after their lifetime. -/
theorem charged_at_most_once (config : Config) (skew : Nat)
    (hskew : config.key_ms + 2 * skew ≤ Stripe.keyLifetime_ms) (offer : World → List Step) :
    (machine config.send skew offer).toSpec.Invariant fun s =>
      ∀ order, (payments s order).length ≤ 1 := by
  have hinv : (machine config.send skew offer).toSpec.Invariant (Inv config skew) := by
    refine Model.Spec.Invariant.of_inductive (fun s hs => ?_) fun s l s' h htr => ?_
    · obtain rfl : s = {} := by simpa [Machine.toSpec, machine] using hs
      exact inv_init config skew
    · obtain ⟨l', -, hl'⟩ := List.mem_filterMap.mp htr
      obtain ⟨s'', hstep, heq⟩ := Option.map_eq_some_iff.mp hl'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact inv_step hskew h hstep
  exact hinv.mono fun s h order =>
    length_filter_le_one (fun k : Key => k.work.order) order s.keys h.once

/-- **An attempt within its key's time makes the payment.** For a charge placed that Stripe has
no key of, an attempt decided within `skew` of Stripe's clock and within `key_ms` of the
charge's stamp is a step, and after it Stripe has the charge's key, taken now and kept. -/
theorem attempt_charges (config : Config) (skew : Nat) {s : World} {c : Charge} {read_ms : Nat}
    (hc : c ∈ s.placed) (hnear : near skew read_ms s.now_ms = true)
    (hread : read_ms < c.placed_ms.toNatClampNeg + config.key_ms)
    (hnone : ∀ k ∈ s.keys, k.key ≠ Stripe.jobKey config.name (call c).run) :
    step config.send skew s (.attempt c read_ms) =
      some { s with keys := ⟨Stripe.jobKey config.name (call c).run, c, s.now_ms, true⟩ :: s.keys } := by
  have hany : (s.keys.any fun k => k.kept && k.key == Stripe.jobKey config.name (call c).run) = false :=
    List.any_eq_false.mpr fun k hk => by simp [hnone k hk]
  simp only [step, hc, hnear, and_self, ↓reduceIte, send_within config (call c) hread, hany,
    Bool.false_eq_true]

end Shop.Expiry
