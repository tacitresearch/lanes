/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Model.Rpc

/-!
# Requests with idempotency keys

A request that changes something may carry a key. The service has the effect of the first
request under a key, and a repeat under that key has none: it is answered as the first was, or
refused for now (the first is still being handled, or the repeat asks for something else). A
request without a key has an effect of its own each time it is sent.

`server inner refusal` is the service `inner` behind keys. Each effect the service may have
had is a `Slot`: made by the first request under its key, or by one without a key, and told to
`inner` as a call whose id is the slot's index. Its `result` is the first answer given, if one
has been. A slot is made when the request is sent, not when its effect is known: a request
whose answer was `unknown` may have had its effect, and a slot counts it.

`Holds.at_most_once` is the guarantee: every call and answer keeps `Holds` (`holds_receive`,
`holds_answer`), and while it holds a request that is always sent under one key has its effect
at most once, whatever was lost, repeated, late or timed out.

Not yet checked against a real service: no run recorded from one that takes idempotency keys;
the runs are written by hand (`oracles/README.md`).
-/

@[expose] public section

namespace Lanes.Outside.Idempotent

structure Keyed (K Q : Type) where
  key : Option K
  request : Q
  deriving DecidableEq, Repr, Hashable

/-- An effect the service may have had. -/
structure Slot (K Q A : Type) where
  key : Option K
  request : Q
  /-- The first answer given about it, which every repeat that is answered gets. -/
  result : Option A
  /-- Whether the vendor still remembers this slot's idempotency key (`false` once expired by the
  vendor's retention window, e.g. Stripe's 24-hour TTL). -/
  retained : Bool := true
  deriving DecidableEq, Repr, Hashable

/-- How a call is answered: from slot `slot`, as the call that made it (`first`) or as a
repeat, with the same request as the first (`same`) or another, which only a refusal answers. -/
structure CallSlot where
  call : Nat
  slot : Nat
  first : Bool
  same : Bool
  deriving DecidableEq, Repr, Hashable

structure State (K Q A S : Type) where
  slots : List (Slot K Q A)
  routes : List CallSlot
  inner : S
  deriving DecidableEq, Repr, Hashable

/-- An event of an idempotent service with finite key retention: either an inner service event or
expiration of a vendor idempotency key (e.g. after a 24-hour TTL). -/
inductive Event (K E : Type) where
  | inner (e : E)
  | expire (key : K)
  deriving DecidableEq, Repr, Hashable

variable {K Q A S E : Type} [DecidableEq K] [DecidableEq Q] [DecidableEq A]

/-- The key and request of each slot. -/
def requests (d : State K Q A S) : List (Option K × Q) :=
  d.slots.map fun slot => (slot.key, slot.request)

/-- The retained slot a request under `key` repeats, if any. -/
def holder (d : State K Q A S) (key : Option K) : Option Nat :=
  key.bind fun k => d.slots.findIdx? fun slot => slot.key == some k && slot.retained

/-- Expire idempotency key `k` from the vendor's key cache. Existing slots remain in `d.slots`
because their effects already occurred; future calls under `k` are no longer deduplicated against
them. -/
def expire (d : State K Q A S) (k : K) : State K Q A S :=
  { d with slots := d.slots.map fun slot =>
      if slot.key == some k then { slot with retained := false } else slot }

/-- `inner` behind keys (assuming keys never expire during the run). `refusal` says which answers
refuse a repeat without effect: Stripe's `409` while the first is being handled and `400` when the
parameters differ. -/
def server (inner : Rpc.Server S Q A E) (refusal : A → Bool) :
    Rpc.Server (State K Q A S) (Keyed K Q) A E where
  init := ⟨[], [], inner.init⟩
  receive d call :=
    match holder d call.request.key with
    | some n =>
      { d with routes := ⟨call.id, n, false,
          decide ((d.slots[n]?).map (·.request) = some call.request.request)⟩ :: d.routes }
    | none =>
      { slots := d.slots ++ [⟨call.request.key, call.request.request, none, true⟩]
        routes := ⟨call.id, d.slots.length, true, true⟩ :: d.routes
        inner := inner.receive d.inner ⟨d.slots.length, call.deadline_ms, call.request.request⟩ }
  answer d call a :=
    match d.routes.find? (·.call == call) with
    | none => none
    | some r =>
      if !r.first && refusal a then some d
      else if !r.same then none
      else
        match d.slots[r.slot]? with
        | none => none
        | some slot =>
          match slot.result with
          | some first => if a = first then some d else none
          | none =>
            (inner.answer d.inner r.slot a).map fun s =>
              { d with slots := d.slots.set r.slot { slot with result := some a }, inner := s }
  event d e := (inner.event d.inner e).map ({ d with inner := · })

/-- `inner` behind keys with finite vendor key retention: `.expire k` models the vendor forgetting
idempotency key `k` after its TTL, allowing subsequent retries under `k` to create duplicate slots. -/
def serverWithExpiry (inner : Rpc.Server S Q A E) (refusal : A → Bool) :
    Rpc.Server (State K Q A S) (Keyed K Q) A (Event K E) where
  init := (server inner refusal).init
  receive := (server inner refusal).receive
  answer := (server inner refusal).answer
  event d
    | .inner e => (inner.event d.inner e).map ({ d with inner := · })
    | .expire k => some (expire d k)

omit [DecidableEq K] [DecidableEq Q] [DecidableEq A] in
theorem requests_set {d : State K Q A S} {n : Nat} {slot : Slot K Q A} {a : A}
    (h : d.slots[n]? = some slot) (inner : S) :
    requests { d with slots := d.slots.set n { slot with result := some a }, inner } =
      requests d := by
  simp only [requests, List.map_set]
  have hn : n < d.slots.length := (List.getElem?_eq_some_iff.mp h).1
  have hslot : d.slots[n] = slot := (List.getElem?_eq_some_iff.mp h).2
  have hget : (d.slots.map fun slot => (slot.key, slot.request))[n]'(by simpa using hn) =
      (slot.key, slot.request) := by simp [hslot]
  rw [← hget, List.set_getElem_self]

/-- The keys of the slots are distinct, every slot's key and request is one `good` admits, and every
slot's key is still retained by the vendor. -/
def Holds (good : Option K × Q → Prop) (d : State K Q A S) : Prop :=
  ((requests d).filterMap (·.1)).Nodup ∧ (∀ r ∈ requests d, good r) ∧
    ∀ slot ∈ d.slots, slot.retained = true

theorem holds_receive {good : Option K × Q → Prop} (inner : Rpc.Server S Q A E)
    (refusal : A → Bool) {d : State K Q A S} {call : Rpc.Call (Keyed K Q)} (h : Holds good d)
    (hcall : good (call.request.key, call.request.request)) :
    Holds good ((server inner refusal).receive d call) := by
  simp only [server]
  split
  · exact h
  · next hholder =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [requests, List.map_append, List.map_cons, List.map_nil, List.filterMap_append]
      refine List.nodup_append.mpr ⟨h.1, ?_, ?_⟩
      · cases call.request.key <;> simp
      · intro k hk k' hk'
        cases hkey : call.request.key with
        | none => simp [hkey] at hk'
        | some k₀ =>
          simp only [hkey, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hk'
          subst hk'
          simp only [holder, hkey, Option.bind_some, List.findIdx?_eq_none_iff] at hholder
          intro hkk
          subst hkk
          obtain ⟨⟨key, _⟩, hmem, hk⟩ := List.mem_filterMap.mp hk
          obtain ⟨slot, hslot, hkr⟩ := List.mem_map.mp hmem
          simp only [Prod.mk.injEq] at hkr
          obtain ⟨rfl, -⟩ := hkr
          have hret := h.2.2 slot hslot
          have := hholder slot hslot
          simp_all
    · intro r hr
      simp only [requests, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact h.2.1 r hr
      · exact hcall
    · intro slot hslot
      simp only [List.mem_append, List.mem_singleton] at hslot
      rcases hslot with hslot | rfl
      · exact h.2.2 slot hslot
      · rfl

theorem holds_answer {good : Option K × Q → Prop} (inner : Rpc.Server S Q A E)
    (refusal : A → Bool) {d d' : State K Q A S} {call : Nat} {a : A} (h : Holds good d)
    (hanswer : (server inner refusal).answer d call a = some d') : Holds good d' := by
  simp only [server] at hanswer
  split at hanswer
  · simp at hanswer
  · split at hanswer
    · obtain rfl := Option.some.inj hanswer; exact h
    · split at hanswer
      · simp at hanswer
      · split at hanswer
        · simp at hanswer
        · next slot hslot =>
          split at hanswer
          · split at hanswer
            · obtain rfl := Option.some.inj hanswer; exact h
            · simp at hanswer
          · obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp hanswer
            refine ⟨?_, ?_, ?_⟩
            · rw [requests_set hslot]; exact h.1
            · rw [requests_set hslot]; exact h.2.1
            · intro sl hsl
              rcases List.mem_or_eq_of_mem_set hsl with hmem | rfl
              · exact h.2.2 sl hmem
              · exact h.2.2 slot (List.mem_of_getElem? hslot)

/-- A server whose slots are made only by the first call under each key, as `server`'s are:
whatever holds of the slots' keys and requests, its steps keep. -/
structure Slotted {R : Type} (srv : Rpc.Server (State K Q A S) (Keyed K Q) R E) : Prop where
  init : srv.init.slots = []
  receive : ∀ {good : Option K × Q → Prop} {d call}, Holds good d →
    good (call.request.key, call.request.request) → Holds good (srv.receive d call)
  answer : ∀ {good : Option K × Q → Prop} {d id a d'}, Holds good d →
    srv.answer d id a = some d' → Holds good d'
  event : ∀ {good : Option K × Q → Prop} {d e d'}, Holds good d → srv.event d e = some d' →
    Holds good d'

theorem slotted (inner : Rpc.Server S Q A E) (refusal : A → Bool) :
    Slotted (K := K) (server inner refusal) where
  init := rfl
  receive h hcall := holds_receive inner refusal h hcall
  answer h hanswer := holds_answer inner refusal h hanswer
  event h hevent := by
    obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp hevent
    exact h

omit [DecidableEq K] [DecidableEq Q] [DecidableEq A] in
theorem Slotted.read {R : Type} {srv : Rpc.Server (State K Q A S) (Keyed K Q) A E}
    (h : Slotted srv) (read : R → Rpc.Reply A) : Slotted (srv.read read) where
  init := h.init
  receive := h.receive
  answer := by
    intro good d id a d' hd hanswer
    simp only [Lanes.Model.Rpc.Server.read] at hanswer
    split at hanswer
    · exact h.answer hd hanswer
    · obtain rfl := Option.some.inj hanswer; exact hd
  event := h.event

omit [DecidableEq K] [DecidableEq Q] [DecidableEq A] in
/-- At most one slot is of a request `p` picks, when every such request `good` admits is under
key `k`. -/
theorem Holds.at_most_once {good : Option K × Q → Prop} {d : State K Q A S} (h : Holds good d)
    (p : Q → Bool) (k : K) (hk : ∀ r, good r → p r.2 = true → r.1 = some k) :
    (d.slots.filter (p ·.request)).length ≤ 1 := by
  obtain ⟨hnodup, hgood, -⟩ := h
  let picked := d.slots.filter (p ·.request)
  have hkeys : picked.filterMap (·.key) = List.replicate picked.length k := by
    have hall : ∀ slot ∈ picked, slot.key = some k := by
      intro slot hslot
      obtain ⟨hmem, hp⟩ := List.mem_filter.mp hslot
      exact hk _ (hgood (slot.key, slot.request) (List.mem_map.mpr ⟨slot, hmem, rfl⟩)) hp
    clear_value picked
    induction picked with
    | nil => rfl
    | cons slot rest ih =>
      simp only [List.filterMap_cons, hall slot List.mem_cons_self, List.length_cons,
        List.replicate_succ, ih fun s hs => hall s (List.mem_cons_of_mem _ hs)]
  have hsub : (picked.filterMap (·.key)).Sublist (d.slots.filterMap (·.key)) :=
    (List.filter_sublist).filterMap _
  have hn : (picked.filterMap (·.key)).Nodup :=
    hsub.nodup (by simpa [requests, List.filterMap_map, Function.comp_def] using hnodup)
  rw [hkeys] at hn
  exact List.nodup_replicate.mp hn

/-- A repeat is answered as the first was, or refused: an answer the model allows to a call
whose slot was answered before is that answer, or a refusal of a repeat. -/
theorem answer_repeat (inner : Rpc.Server S Q A E) (refusal : A → Bool)
    {d d' : State K Q A S} {call : Nat} {a first : A} {r : CallSlot} {slot : Slot K Q A}
    (hroute : d.routes.find? (·.call == call) = some r) (hslot : d.slots[r.slot]? = some slot)
    (hfirst : slot.result = some first)
    (h : (server inner refusal).answer d call a = some d') :
    a = first ∨ (r.first = false ∧ refusal a = true) := by
  simp only [server, hroute, hslot, hfirst] at h
  by_cases hrefused : (!r.first && refusal a) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hrefused
    exact .inr hrefused
  · simp only [hrefused, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · simp at h
    · split at h
      · next heq => exact .inl heq
      · simp at h

/-- While all slots remain retained (no `.expire` fired for an active key), `serverWithExpiry`
preserves `Holds` on `receive`. -/
theorem serverWithExpiry_holds_receive {good : Option K × Q → Prop} (inner : Rpc.Server S Q A E)
    (refusal : A → Bool) {d : State K Q A S} {call : Rpc.Call (Keyed K Q)} (h : Holds good d)
    (hcall : good (call.request.key, call.request.request)) :
    Holds good ((serverWithExpiry inner refusal).receive d call) :=
  holds_receive inner refusal h hcall

/-- Inner service events preserve `Holds` under `serverWithExpiry`. -/
theorem serverWithExpiry_holds_inner {good : Option K × Q → Prop} (inner : Rpc.Server S Q A E)
    (refusal : A → Bool) {d d' : State K Q A S} {e : E} (h : Holds good d)
    (he : (serverWithExpiry inner refusal).event d (.inner e) = some d') :
    Holds good d' := by
  obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp he
  exact h

/-- **Expiry breaks deduplication (negative witness):** after `.expire k`, `holder` finds no
retained slot for `k`, so a retry under `k` appends a new slot and strictly increases the number
of effects recorded under `k`. -/
theorem expire_allows_duplicate (inner : Rpc.Server S Q A E) (refusal : A → Bool)
    (d : State K Q A S) (k : K) (call : Rpc.Call (Keyed K Q))
    (hkey : call.request.key = some k) :
    let d₁ := expire d k
    let d₂ := (serverWithExpiry inner refusal).receive d₁ call
    (d₂.slots.filter (·.key == some k)).length = (d.slots.filter (·.key == some k)).length + 1 := by
  intro d₁ d₂
  have hholder : holder d₁ (some k) = none := by
    simp only [holder, d₁, expire, Option.bind_some, List.findIdx?_eq_none_iff, List.mem_map]
    rintro _ ⟨slot, _, rfl⟩
    by_cases hk : (slot.key == some k) = true <;> simp [hk]
  have hrec : d₂ = { slots := d₁.slots ++ [⟨some k, call.request.request, none, true⟩]
                     routes := ⟨call.id, d₁.slots.length, true, true⟩ :: d₁.routes
                     inner := inner.receive d₁.inner ⟨d₁.slots.length, call.deadline_ms, call.request.request⟩ } := by
    simp [d₂, serverWithExpiry, server, hkey, hholder]
  rw [hrec]
  simp only [List.filter_append, List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte,
    List.length_append, List.length_singleton]
  have hmap : (d₁.slots.filter (·.key == some k)).length = (d.slots.filter (·.key == some k)).length := by
    simp only [d₁, expire, List.filter_map]
    rw [List.length_map]
    congr 1
    apply List.filter_congr
    intro slot _
    by_cases hk : slot.key = some k <;> simp [hk]
  omega

/-- Per-key scoped retention invariant for `serverWithExpiry`: every slot's `(key, request)`
satisfies `good`, and for every key `k` in the active retention set `live`, at most one slot
carries `some k` and any such slot is still `retained`. Unlike global `Holds`, expiring an
unrelated key `k'` with `¬ live k'` preserves `HoldsFor good live`. -/
def HoldsFor (good : Option K × Q → Prop) (live : K → Prop) (d : State K Q A S) : Prop :=
  (∀ r ∈ requests d, good r) ∧
  (∀ k, live k → (d.slots.filter (·.key == some k)).length ≤ 1) ∧
  (∀ slot ∈ d.slots, ∀ k, slot.key = some k → live k → slot.retained = true)

theorem serverWithExpiry_holdsFor_receive {good : Option K × Q → Prop} {live : K → Prop}
    (inner : Rpc.Server S Q A E) (refusal : A → Bool) {d : State K Q A S}
    {call : Rpc.Call (Keyed K Q)} (h : HoldsFor good live d)
    (hcall : good (call.request.key, call.request.request)) :
    HoldsFor good live ((serverWithExpiry inner refusal).receive d call) := by
  simp only [serverWithExpiry, server]
  split
  · exact h
  · next hholder =>
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      simp only [requests, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact h.1 r hr
      · exact hcall
    · intro k hk
      simp only [List.filter_append, List.filter_cons, List.filter_nil, List.length_append]
      by_cases hkeq : call.request.key = some k
      · have hzero : (d.slots.filter (·.key == some k)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro slot hslot hmatch
          simp only [holder, hkeq, Option.bind_some, List.findIdx?_eq_none_iff] at hholder
          have hkey : slot.key = some k := by simpa using hmatch
          have hret := h.2.2 slot hslot k hkey hk
          have := hholder slot hslot
          simp [hkey, hret] at this
        simp [hkeq, hzero]
      · have hneq : (call.request.key == some k) = false := beq_false_of_ne hkeq
        simp only [hneq, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
        exact h.2.1 k hk
    · intro slot hslot k hkey hk
      simp only [List.mem_append, List.mem_singleton] at hslot
      rcases hslot with hslot | rfl
      · exact h.2.2 slot hslot k hkey hk
      · rfl

theorem serverWithExpiry_holdsFor_answer {good : Option K × Q → Prop} {live : K → Prop}
    (inner : Rpc.Server S Q A E) (refusal : A → Bool) {d d' : State K Q A S} {call : Nat} {a : A}
    (h : HoldsFor good live d)
    (hanswer : (serverWithExpiry inner refusal).answer d call a = some d') :
    HoldsFor good live d' := by
  simp only [serverWithExpiry, server] at hanswer
  split at hanswer
  · simp at hanswer
  · next r _ =>
    split at hanswer
    · obtain rfl := Option.some.inj hanswer; exact h
    · split at hanswer
      · simp at hanswer
      · split at hanswer
        · simp at hanswer
        · next slot hslot =>
          split at hanswer
          · split at hanswer
            · obtain rfl := Option.some.inj hanswer; exact h
            · simp at hanswer
          · obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp hanswer
            have hkeys : (d.slots.set r.slot { slot with result := some a }).map (·.key) =
                d.slots.map (·.key) := by
              have hn : r.slot < d.slots.length := (List.getElem?_eq_some_iff.mp hslot).1
              have hsl : d.slots[r.slot] = slot := (List.getElem?_eq_some_iff.mp hslot).2
              rw [List.map_set]
              have hget : (d.slots.map (·.key))[r.slot]'(by simpa using hn) = slot.key := by simp [hsl]
              rw [← hget, List.set_getElem_self]
            refine ⟨?_, ?_, ?_⟩
            · rw [requests_set hslot]; exact h.1
            · intro k hk
              have hlen : ((d.slots.set r.slot { slot with result := some a }).filter (·.key == some k)).length =
                  (d.slots.filter (·.key == some k)).length := by
                have h1 : ∀ l : List (Slot K Q A), (l.filter (·.key == some k)).length =
                    ((l.map (·.key)).filter (· == some k)).length := by
                  intro l; rw [List.filter_map, List.length_map]; rfl
                rw [h1, h1, hkeys]
              rw [hlen]
              exact h.2.1 k hk
            · intro sl hsl k hkey hk
              rcases List.mem_or_eq_of_mem_set hsl with hmem | rfl
              · exact h.2.2 sl hmem k hkey hk
              · exact h.2.2 slot (List.mem_of_getElem? hslot) k hkey hk

omit [DecidableEq Q] [DecidableEq A] in
/-- Expiring an unrelated key `k'` (`¬ live k'`) preserves `HoldsFor good live`. -/
theorem serverWithExpiry_holdsFor_expire {good : Option K × Q → Prop} {live : K → Prop}
    {d : State K Q A S} {k' : K} (h : HoldsFor good live d) (hn : ¬ live k') :
    HoldsFor good live (expire d k') := by
  have hreq : requests (expire d k') = requests d := by
    simp only [requests, expire, List.map_map]
    apply List.map_congr_left
    intro slot _
    by_cases hk : slot.key = some k' <;> simp [hk]
  refine ⟨?_, ?_, ?_⟩
  · rw [hreq]; exact h.1
  · intro k hk
    have hlen : ((expire d k').slots.filter (·.key == some k)).length =
        (d.slots.filter (·.key == some k)).length := by
      simp only [expire, List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro slot _
      by_cases hk' : slot.key = some k' <;> simp [hk']
    rw [hlen]
    exact h.2.1 k hk
  · intro slot hslot k hkey hk
    simp only [expire, List.mem_map] at hslot
    obtain ⟨sl, hsl, rfl⟩ := hslot
    by_cases hkeq : sl.key = some k'
    · simp only [hkeq, beq_self_eq_true, ↓reduceIte] at hkey
      obtain rfl := Option.some.inj hkey
      exact (hn hk).elim
    · have hne : (sl.key == some k') = false := beq_false_of_ne hkeq
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hkey ⊢
      exact h.2.2 sl hsl k hkey hk

omit [DecidableEq Q] [DecidableEq A] in
/-- Per-key at-most-once guarantee under finite retention: for any key `k` still in `live`, at most
one slot is of a request `p` picks, even while unrelated keys `k' ≠ k` expire. -/
theorem HoldsFor.at_most_once {good : Option K × Q → Prop} {live : K → Prop}
    {d : State K Q A S} (h : HoldsFor good live d) (p : Q → Bool) (k : K) (hk_live : live k)
    (hk : ∀ r, good r → p r.2 = true → r.1 = some k) :
    (d.slots.filter (p ·.request)).length ≤ 1 := by
  have hsub : (d.slots.filter (p ·.request)).length ≤ (d.slots.filter (·.key == some k)).length := by
    have hle : ∀ l : List (Slot K Q A), (∀ slot ∈ l, p slot.request = true → slot.key = some k) →
        (l.filter (p ·.request)).length ≤ (l.filter (·.key == some k)).length := by
      intro l hl
      induction l with
      | nil => simp
      | cons s rest ih =>
        have ih' := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        by_cases hp : p s.request = true
        · have hsk : s.key = some k := hl s List.mem_cons_self hp
          simp only [List.filter_cons, hp, ↓reduceIte, hsk, beq_self_eq_true, List.length_cons]
          omega
        · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
          by_cases hsk : (s.key == some k) = true <;> simp [hsk] <;> omega
    exact hle d.slots fun slot hslot hp =>
      hk (slot.key, slot.request) (h.1 _ (List.mem_map.mpr ⟨slot, hslot, rfl⟩)) hp
  exact Nat.le_trans hsub (h.2.1 k hk_live)

end Lanes.Outside.Idempotent
