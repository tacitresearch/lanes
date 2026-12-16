/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Model.Rpc
public import Lanes.Model.Spec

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

/-- How an idempotent server classifies answers `A`. -/
structure Policy (A : Type) where
  /-- Answers that refuse a repeat with the same request without effect (e.g. Stripe `409`). -/
  repeatRefusal : A → Bool := fun _ => false
  /-- Answers that refuse a repeat whose request differs from the slot's first request
  (e.g. Stripe `400`, or a mail provider's `.rejected`/`.retryable`). -/
  mismatchRefusal : A → Bool := fun _ => false
  /-- Transient nonterminal answers (e.g. HTTP 429/5xx): when a slot has no terminal result yet,
  the call may be answered via `inner` without finalizing `slot.result`. -/
  retryable : A → Bool := fun _ => false

/-- The standard policy where `refusal` refuses any repeat (same or mismatched) and every
non-refusal answer from `inner` is immediately terminal. -/
def Policy.ofRefusal (refusal : A → Bool) : Policy A where
  repeatRefusal := refusal
  mismatchRefusal := refusal
  retryable := fun _ => false

/-- `inner` behind keys with an explicit answer classification `policy`. -/
def serverWithPolicy (inner : Rpc.Server S Q A E) (policy : Policy A) :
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
      if !r.first && !r.same then
        if policy.mismatchRefusal a then some d else none
      else if !r.first && policy.repeatRefusal a then
        some d
      else if !r.same then
        none
      else
        match d.slots[r.slot]? with
        | none => none
        | some slot =>
          match slot.result with
          | some first => if a = first then some d else none
          | none =>
            (inner.answer d.inner r.slot a).map fun s =>
              if policy.retryable a then { d with inner := s }
              else { d with slots := d.slots.set r.slot { slot with result := some a }, inner := s }
  event d e := (inner.event d.inner e).map ({ d with inner := · })

/-- `inner` behind keys (assuming keys never expire during the run). `refusal` says which answers
refuse a repeat without effect: Stripe's `409` while the first is being handled and `400` when the
parameters differ. -/
def server (inner : Rpc.Server S Q A E) (refusal : A → Bool) :
    Rpc.Server (State K Q A S) (Keyed K Q) A E :=
  serverWithPolicy inner (Policy.ofRefusal refusal)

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

theorem holds_receive_with {good : Option K × Q → Prop} (inner : Rpc.Server S Q A E)
    (policy : Policy A) {d : State K Q A S} {call : Rpc.Call (Keyed K Q)} (h : Holds good d)
    (hcall : good (call.request.key, call.request.request)) :
    Holds good ((serverWithPolicy inner policy).receive d call) := by
  simp only [serverWithPolicy]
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

theorem holds_receive {good : Option K × Q → Prop} (inner : Rpc.Server S Q A E)
    (refusal : A → Bool) {d : State K Q A S} {call : Rpc.Call (Keyed K Q)} (h : Holds good d)
    (hcall : good (call.request.key, call.request.request)) :
    Holds good ((server inner refusal).receive d call) :=
  holds_receive_with inner (Policy.ofRefusal refusal) h hcall

/-- Case decomposition of a successful `(serverWithPolicy inner policy).answer` step: either the state is
unchanged (repeat/mismatch refusal, or replay of a previously recorded terminal result), or `inner`
answered an undecided slot (recording `some a` unless `policy.retryable a`). -/
theorem answer_cases {inner : Rpc.Server S Q A E} {policy : Policy A}
    {d d' : State K Q A S} {call : Nat} {a : A}
    (h : (serverWithPolicy inner policy).answer d call a = some d') :
    (d' = d ∧ ∃ r, d.routes.find? (·.call == call) = some r ∧
      ((r.first = false ∧ r.same = false ∧ policy.mismatchRefusal a = true) ∨
       (r.first = false ∧ r.same = true ∧ policy.repeatRefusal a = true) ∨
       (r.same = true ∧ ∃ slot, d.slots[r.slot]? = some slot ∧ slot.result = some a))) ∨
    (∃ r slot s, d.routes.find? (·.call == call) = some r ∧ r.same = true ∧
      d.slots[r.slot]? = some slot ∧ slot.result = none ∧
      inner.answer d.inner r.slot a = some s ∧
      d' = if policy.retryable a then { d with inner := s }
           else { d with slots := d.slots.set r.slot { slot with result := some a }, inner := s }) := by
  simp only [serverWithPolicy] at h
  split at h
  · simp at h
  · next r hr =>
    split at h
    · next hmis =>
      split at h
      · next href =>
        obtain rfl := Option.some.inj h
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hmis
        exact .inl ⟨rfl, r, hr, .inl ⟨hmis.1, hmis.2, href⟩⟩
      · simp at h
    · next hmis =>
      split at h
      · next href =>
        obtain rfl := Option.some.inj h
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at href
        have hsame : r.same = true := by
          cases hs : r.same <;> simp [href.1, hs] at hmis; rfl
        exact .inl ⟨rfl, r, hr, .inr (.inl ⟨href.1, hsame, href.2⟩)⟩
      · split at h
        · simp at h
        · next hsame =>
          have hsame' : r.same = true := by simpa using hsame
          split at h
          · simp at h
          · next slot hslot =>
            split at h
            · next first hfirst =>
              split at h
              · next heq =>
                obtain rfl := Option.some.inj h
                exact .inl ⟨rfl, r, hr, .inr (.inr ⟨hsame', slot, hslot, heq ▸ hfirst⟩)⟩
              · simp at h
            · next hnone =>
              obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
              exact .inr ⟨r, slot, s, hr, hsame', hslot, hnone, hs, rfl⟩

theorem holds_answer_with {good : Option K × Q → Prop} (inner : Rpc.Server S Q A E)
    (policy : Policy A) {d d' : State K Q A S} {call : Nat} {a : A} (h : Holds good d)
    (hanswer : (serverWithPolicy inner policy).answer d call a = some d') : Holds good d' := by
  rcases answer_cases hanswer with ⟨rfl, -⟩ | ⟨r, slot, s, -, -, hslot, -, -, rfl⟩
  · exact h
  · split
    · exact h
    · refine ⟨by rw [requests_set hslot]; exact h.1, by rw [requests_set hslot]; exact h.2.1, ?_⟩
      intro sl hsl
      rcases List.mem_or_eq_of_mem_set hsl with hmem | rfl
      · exact h.2.2 sl hmem
      · exact h.2.2 slot (List.mem_of_getElem? hslot)

theorem holds_answer {good : Option K × Q → Prop} (inner : Rpc.Server S Q A E)
    (refusal : A → Bool) {d d' : State K Q A S} {call : Nat} {a : A} (h : Holds good d)
    (hanswer : (server inner refusal).answer d call a = some d') : Holds good d' :=
  holds_answer_with inner (Policy.ofRefusal refusal) h hanswer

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

theorem slotted_with (inner : Rpc.Server S Q A E) (policy : Policy A) :
    Slotted (K := K) (serverWithPolicy inner policy) where
  init := rfl
  receive h hcall := holds_receive_with inner policy h hcall
  answer h hanswer := holds_answer_with inner policy h hanswer
  event h hevent := by
    obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp hevent
    exact h

theorem slotted (inner : Rpc.Server S Q A E) (refusal : A → Bool) :
    Slotted (K := K) (server inner refusal) :=
  slotted_with inner (Policy.ofRefusal refusal)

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
/-- Two slots holding the same idempotency key under `Holds` must be the same slot index. -/
theorem Holds.eq_idx_of_key {good : Option K × Q → Prop} {d : State K Q A S} (h : Holds good d)
    {i j : Nat} {s₁ s₂ : Slot K Q A} {k : K}
    (hi : d.slots[i]? = some s₁) (hj : d.slots[j]? = some s₂)
    (hk₁ : s₁.key = some k) (hk₂ : s₂.key = some k) : i = j := by
  have hnodup : (d.slots.filterMap (·.key)).Nodup := by
    simpa [requests, List.filterMap_map, Function.comp_def] using h.1
  generalize d.slots = slots at hnodup hi hj
  induction slots generalizing i j with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i <;> cases j
    · rfl
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
      simp only [List.getElem?_cons_succ] at hj
      simp only [List.filterMap_cons, hk₁, List.nodup_cons] at hnodup
      exact absurd (List.mem_filterMap.mpr ⟨s₂, List.mem_of_getElem? hj, hk₂⟩) hnodup.1
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
      simp only [List.getElem?_cons_succ] at hi
      simp only [List.filterMap_cons, hk₂, List.nodup_cons] at hnodup
      exact absurd (List.mem_filterMap.mpr ⟨s₁, List.mem_of_getElem? hi, hk₁⟩) hnodup.1
    · exact congrArg Nat.succ (ih (by
        simp only [List.filterMap_cons] at hnodup
        cases hdk : hd.key <;> simp_all [List.nodup_cons]) hi hj)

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

/-- A repeat is answered as the first was, or refused: an answer `serverWithPolicy` allows to a call
whose slot was answered before is that answer, or a repeat/mismatch refusal. -/
theorem answer_repeat_with (inner : Rpc.Server S Q A E) (policy : Policy A)
    {d d' : State K Q A S} {call : Nat} {a first : A} {r : CallSlot} {slot : Slot K Q A}
    (hroute : d.routes.find? (·.call == call) = some r) (hslot : d.slots[r.slot]? = some slot)
    (hfirst : slot.result = some first)
    (h : (serverWithPolicy inner policy).answer d call a = some d') :
    a = first ∨ (r.first = false ∧
      (policy.repeatRefusal a = true ∨ (r.same = false ∧ policy.mismatchRefusal a = true))) := by
  rcases answer_cases h with ⟨-, r', hr', hcase⟩ | ⟨r', slot', -, hr', -, hslot', hnone, -, -⟩
  · rw [hroute, Option.some.injEq] at hr'; subst hr'
    rcases hcase with ⟨hf, hs, hm⟩ | ⟨hf, -, hr⟩ | ⟨-, slot', hslot', hres⟩
    · exact .inr ⟨hf, .inr ⟨hs, hm⟩⟩
    · exact .inr ⟨hf, .inl hr⟩
    · rw [hslot, Option.some.injEq] at hslot'; subst hslot'
      exact .inl (Option.some.inj (hres.symm.trans hfirst))
  · rw [hroute, Option.some.injEq] at hr'; subst hr'
    rw [hslot, Option.some.injEq] at hslot'; subst hslot'
    simp [hfirst] at hnone

/-- A repeat is answered as the first was, or refused: an answer the model allows to a call
whose slot was answered before is that answer, or a refusal of a repeat. -/
theorem answer_repeat (inner : Rpc.Server S Q A E) (refusal : A → Bool)
    {d d' : State K Q A S} {call : Nat} {a first : A} {r : CallSlot} {slot : Slot K Q A}
    (hroute : d.routes.find? (·.call == call) = some r) (hslot : d.slots[r.slot]? = some slot)
    (hfirst : slot.result = some first)
    (h : (server inner refusal).answer d call a = some d') :
    a = first ∨ (r.first = false ∧ refusal a = true) := by
  rcases answer_repeat_with inner (Policy.ofRefusal refusal) hroute hslot hfirst h with
    heq | ⟨hfirst', href | ⟨-, href⟩⟩
  · exact .inl heq
  · exact .inr ⟨hfirst', href⟩
  · exact .inr ⟨hfirst', href⟩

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
    simp [d₂, serverWithExpiry, server, serverWithPolicy, hkey, hholder]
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
  simp only [serverWithExpiry, server, serverWithPolicy]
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
  rcases answer_cases hanswer with ⟨rfl, -⟩ | ⟨r, slot, s, -, -, hslot, -, -, rfl⟩
  · exact h
  · simp only [Policy.ofRefusal, Bool.false_eq_true, ↓reduceIte]
    have hkeys : (d.slots.set r.slot { slot with result := some a }).map (·.key) =
        d.slots.map (·.key) := by
      have hn : r.slot < d.slots.length := (List.getElem?_eq_some_iff.mp hslot).1
      have hsl : d.slots[r.slot] = slot := (List.getElem?_eq_some_iff.mp hslot).2
      rw [List.map_set]
      have hget : (d.slots.map (·.key))[r.slot]'(by simpa using hn) = slot.key := by simp [hsl]
      rw [← hget, List.set_getElem_self]
    refine ⟨by rw [requests_set hslot]; exact h.1, fun k hk => ?_, fun sl hsl k hkey hk => ?_⟩
    · have h1 : ∀ l : List (Slot K Q A), (l.filter (·.key == some k)).length =
          ((l.map (·.key)).filter (· == some k)).length := by
        intro l; rw [List.filter_map, List.length_map]; rfl
      rw [h1, hkeys, ← h1]
      exact h.2.1 k hk
    · rcases List.mem_or_eq_of_mem_set hsl with hmem | rfl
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

/-!
## Timed vendor idempotency key expiry

A client with a skewed clock sends attempts for logical items (`Id`) backed by work items (`W`) to
an idempotent vendor whose keys expire after `keyLifetime_ms`.

`World.now_ms` is the vendor's clock. The vendor forgets a key no earlier than `keyLifetime_ms`
after it first took a request under it, and a request under a forgotten key creates a new effect.
The client reads its own clock when placing an item (`placed_ms w`) and when deciding whether to
send an attempt (`read_ms`). `skew` bounds how far each client clock reading is from the vendor's
clock at the moment it counts (placement, and vendor receipt of the decided attempt).

`Timed.at_most_once` is the generic guarantee: whenever the client only sends under `keyOf w`
while `read_ms < placed_ms w + sendWindow_ms` and `sendWindow_ms + 2 * skew ≤ keyLifetime_ms`,
every reachable state has at most one vendor effect per logical item id.
-/

namespace Timed

/-- A key the vendor first took a request under at `at_ms` by its clock, which made the effect of
`work`. When `kept = false`, a later request under `key` creates a new effect. -/
structure Key (K W : Type) where
  key : K
  work : W
  at_ms : Nat
  kept : Bool
  deriving DecidableEq, Repr, Hashable

/-- State of a timed idempotent vendor beside a client with skewed clocks. -/
structure World (K W Id : Type) where
  /-- Vendor's clock (ms). -/
  now_ms : Nat := 0
  /-- Work items placed by the client, each carrying the client's placement timestamp. -/
  placed : List W := []
  /-- Effects the vendor made, kept or forgotten. -/
  keys : List (Key K W) := []
  /-- Logical ids of items whose attempt was given up by the client. -/
  unsent : List Id := []
  deriving DecidableEq, Repr, Hashable

/-- Steps of the timed vendor-expiry model. -/
inductive Step (K W : Type) where
  /-- Vendor's clock moves on to `now_ms`. -/
  | tick (now_ms : Nat)
  /-- A work item is placed, stamped by the client's clock. -/
  | place (work : W)
  /-- An attempt of `work`, decided at `read_ms` by the client's clock. -/
  | attempt (work : W) (read_ms : Nat)
  /-- Vendor forgets a key retained at least its lifetime. -/
  | forget (key : K)
  deriving DecidableEq, Repr, Hashable

/-- Timing and identity parameters of a timed idempotency-key system. -/
structure Params (W Id : Type) where
  /-- Logical identifier of a work item (e.g. order id). -/
  id : W → Id
  /-- Client clock timestamp (ms) recorded when the work item was placed. -/
  placed_ms : W → Nat
  /-- Minimum duration (ms) the vendor retains an idempotency key after first use. -/
  keyLifetime_ms : Nat
  /-- Maximum clock skew (ms) between client clock readings and the vendor's clock. -/
  skew : Nat

/-- Whether a reading of the client's clock is within `skew` of the vendor's clock. -/
def near (skew read_ms now_ms : Nat) : Bool :=
  read_ms ≤ now_ms + skew && now_ms ≤ read_ms + skew

/-- Canonical send guard: send `work` under `keyOf work` while `read_ms` is strictly within
`sendWindow_ms` of `placed_ms work`, otherwise give up (`none`). -/
def guard {K W : Type} (placed_ms : W → Nat) (keyOf : W → K) (sendWindow_ms : Nat)
    (w : W) (read_ms : Nat) : Option K :=
  if read_ms < placed_ms w + sendWindow_ms then some (keyOf w) else none

/-- Vendor forgets `key` where it has retained it at least `keyLifetime_ms`. -/
def forget {K W : Type} [DecidableEq K] (keyLifetime_ms : Nat) (key : K) (now_ms : Nat)
    (k : Key K W) : Key K W :=
  if k.key = key ∧ k.at_ms + keyLifetime_ms ≤ now_ms then { k with kept := false } else k

/-- The state after a step, or `none` when the step is not enabled. `send` is the client's
decision at `(work, read_ms)`: `some key` sends under `key`, `none` gives up. -/
def step {K W Id : Type} [DecidableEq K] [DecidableEq W] [DecidableEq Id]
    (p : Params W Id) (send : W → Nat → Option K) (s : World K W Id) :
    Step K W → Option (World K W Id)
  | .tick now_ms => if s.now_ms < now_ms then some { s with now_ms } else none
  | .place w =>
    if near p.skew (p.placed_ms w) s.now_ms ∧ ∀ x ∈ s.placed, p.id x ≠ p.id w then
      some { s with placed := w :: s.placed }
    else none
  | .attempt w read_ms =>
    if w ∈ s.placed ∧ near p.skew read_ms s.now_ms then
      match send w read_ms with
      | some key =>
        if s.keys.any fun k => k.kept && k.key == key then some s
        else some { s with keys := ⟨key, w, s.now_ms, true⟩ :: s.keys }
      | none =>
        let itemId := p.id w
        some { s with unsent := if itemId ∈ s.unsent then s.unsent else itemId :: s.unsent }
    else none
  | .forget key =>
    if s.keys.any fun k =>
        k.kept && k.key == key && decide (k.at_ms + p.keyLifetime_ms ≤ s.now_ms)
    then some { s with keys := s.keys.map (forget p.keyLifetime_ms key s.now_ms) }
    else none

/-- The enabled `(step, nextState)` transitions offered in `s`. -/
def next {K W Id : Type} [DecidableEq K] [DecidableEq W] [DecidableEq Id]
    (p : Params W Id) (send : W → Nat → Option K) (offer : World K W Id → List (Step K W))
    (s : World K W Id) : List (Step K W × World K W Id) :=
  (offer s).filterMap fun l => (step p send s l).map (l, ·)

/-- The transition spec of the client's attempts beside a timed expiring vendor, taking of the
steps `offer` names those that are enabled. Definitionally equal to
`({ init := [{}], next := Timed.next p send offer } : Check.Machine _ _).toSpec`. -/
def spec {K W Id : Type} [DecidableEq K] [DecidableEq W] [DecidableEq Id]
    (p : Params W Id) (send : W → Nat → Option K) (offer : World K W Id → List (Step K W)) :
    Model.Spec (World K W Id) (Step K W) where
  init s := s ∈ ([{}] : List (World K W Id))
  Tr s l s' := (l, s') ∈ next p send offer s

/-- The vendor effects made for logical item `itemId`. -/
def effects {K W Id : Type} [BEq Id] (id : W → Id) (s : World K W Id) (itemId : Id) :
    List (Key K W) :=
  s.keys.filter (id ·.work == itemId)

section Proofs

variable {K W Id : Type} [DecidableEq K] [DecidableEq W] [DecidableEq Id]

/-- No two placed work items share a logical id, and no placement stamp is more than `p.skew` past
the vendor's clock. -/
def Placed (p : Params W Id) (s : World K W Id) : Prop :=
  (∀ w ∈ s.placed, ∀ w' ∈ s.placed, p.id w = p.id w' → w = w') ∧
    ∀ w ∈ s.placed, p.placed_ms w ≤ s.now_ms + p.skew

/-- The key is `keyOf k.work` for a placed work item; the vendor took it no more than `p.skew`
before the item's stamp; and the vendor has forgotten it only after keeping it `p.keyLifetime_ms`. -/
def Taken (p : Params W Id) (keyOf : W → K) (s : World K W Id) (k : Key K W) : Prop :=
  (k.work ∈ s.placed ∧ k.key = keyOf k.work) ∧
    p.placed_ms k.work ≤ k.at_ms + p.skew ∧
    (k.kept = false → k.at_ms + p.keyLifetime_ms ≤ s.now_ms)

/-- Inductive invariant of the timed expiry model: placed items are well-stamped with distinct ids,
every recorded key satisfies `Taken`, and at most one effect exists per logical item id. -/
structure Inv (p : Params W Id) (keyOf : W → K) (s : World K W Id) : Prop where
  placed : Placed p s
  taken : ∀ k ∈ s.keys, Taken p keyOf s k
  once : (s.keys.map (p.id ·.work)).Nodup

omit [DecidableEq K] [DecidableEq W] [DecidableEq Id] in
theorem inv_init (p : Params W Id) (keyOf : W → K) : Inv p keyOf {} :=
  ⟨by simp [Placed], by simp, by simp⟩

omit [DecidableEq K] [DecidableEq W] [DecidableEq Id] in
theorem inv_tick {p : Params W Id} {keyOf : W → K} {s : World K W Id} {now_ms : Nat}
    (h : Inv p keyOf s) (hlater : s.now_ms < now_ms) : Inv p keyOf { s with now_ms } where
  placed := ⟨h.placed.1, fun w hw => Nat.le_trans (h.placed.2 w hw) (by simp only; omega)⟩
  taken k hk :=
    have ⟨hof, hstamp, hkept⟩ := h.taken k hk
    ⟨hof, hstamp, fun hf => Nat.le_trans (hkept hf) (Nat.le_of_lt hlater)⟩
  once := h.once

omit [DecidableEq K] [DecidableEq W] [DecidableEq Id] in
theorem inv_place {p : Params W Id} {keyOf : W → K} {s : World K W Id} {w : W}
    (h : Inv p keyOf s) (hnear : near p.skew (p.placed_ms w) s.now_ms = true)
    (hnew : ∀ x ∈ s.placed, p.id x ≠ p.id w) :
    Inv p keyOf { s with placed := w :: s.placed } where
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

omit [DecidableEq K] [DecidableEq W] [DecidableEq Id] in
/-- A key the vendor has for the logical item of a work item sent within `sendWindow_ms` is still
retained: the request arrives before the key's lifetime is over. -/
theorem kept_of_sent {p : Params W Id} {keyOf : W → K} {sendWindow_ms : Nat}
    {s : World K W Id} {w : W} {read_ms : Nat} {k : Key K W}
    (hskew : sendWindow_ms + 2 * p.skew ≤ p.keyLifetime_ms)
    (h : Inv p keyOf s) (hk : k ∈ s.keys) (hw : w ∈ s.placed) (hid : p.id k.work = p.id w)
    (hnear : near p.skew read_ms s.now_ms = true)
    (hread : read_ms < p.placed_ms w + sendWindow_ms) :
    k.kept = true ∧ k.key = keyOf w := by
  obtain ⟨⟨hmem, hkey⟩, hstamp, hkept⟩ := h.taken k hk
  obtain rfl := h.placed.1 _ hmem _ hw hid
  simp only [near, Bool.and_eq_true, decide_eq_true_eq] at hnear
  refine ⟨?_, hkey⟩
  cases hkk : k.kept with
  | true => rfl
  | false => have := hkept hkk; omega

omit [DecidableEq W] [DecidableEq Id] in
theorem inv_attempt {p : Params W Id} {keyOf : W → K} {sendWindow_ms : Nat}
    {s : World K W Id} {w : W} {read_ms : Nat}
    (hskew : sendWindow_ms + 2 * p.skew ≤ p.keyLifetime_ms) (h : Inv p keyOf s)
    (hw : w ∈ s.placed) (hnear : near p.skew read_ms s.now_ms = true)
    (hread : read_ms < p.placed_ms w + sendWindow_ms)
    (hnone : (s.keys.any fun k => k.kept && k.key == keyOf w) = false) :
    Inv p keyOf { s with keys := ⟨keyOf w, w, s.now_ms, true⟩ :: s.keys } where
  placed := h.placed
  taken k hk := by
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨⟨hw, rfl⟩, h.placed.2 w hw, fun hf => by simp at hf⟩
    · exact h.taken k hk
  once := by
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, h.once⟩
    obtain ⟨k, hk, hid⟩ := List.mem_map.mp hmem
    obtain ⟨hkept, hkey⟩ := kept_of_sent hskew h hk hw hid hnear hread
    have := List.any_eq_false.mp hnone k hk
    simp [hkept, hkey] at this

omit [DecidableEq W] [DecidableEq Id] in
theorem inv_forget {p : Params W Id} {keyOf : W → K} {s : World K W Id} (key : K)
    (h : Inv p keyOf s) :
    Inv p keyOf { s with keys := s.keys.map (forget p.keyLifetime_ms key s.now_ms) } where
  placed := h.placed
  taken k hk := by
    obtain ⟨k₀, hk₀, rfl⟩ := List.mem_map.mp hk
    obtain ⟨hof, hstamp, hkept⟩ := h.taken k₀ hk₀
    unfold forget
    split
    · next hold => exact ⟨hof, hstamp, fun _ => hold.2⟩
    · exact ⟨hof, hstamp, hkept⟩
  once := by
    have hsame : (s.keys.map (forget p.keyLifetime_ms key s.now_ms)).map (p.id ·.work) =
        s.keys.map (p.id ·.work) := by
      rw [List.map_map]
      refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp, forget]
      split <;> rfl
    simpa [hsame] using h.once

/-- An attempt step preserves `Inv`: deduplicated, recorded as a first effect, or given up. -/
theorem inv_step_attempt {p : Params W Id} {keyOf : W → K} {sendWindow_ms : Nat}
    {send : W → Nat → Option K} {s s' : World K W Id} {w : W} {read_ms : Nat}
    (hsend : ∀ w read_ms k, send w read_ms = some k →
      read_ms < p.placed_ms w + sendWindow_ms ∧ k = keyOf w)
    (hskew : sendWindow_ms + 2 * p.skew ≤ p.keyLifetime_ms)
    (h : Inv p keyOf s) (hstep : step p send s (.attempt w read_ms) = some s') :
    Inv p keyOf s' := by
  simp only [step] at hstep
  split at hstep
  · next hok =>
    split at hstep
    · next key hdec =>
      obtain ⟨hread, rfl⟩ := hsend w read_ms key hdec
      split at hstep
      · obtain rfl := Option.some.inj hstep; exact h
      · next hnone =>
        obtain rfl := Option.some.inj hstep
        exact inv_attempt hskew h hok.1 hok.2 hread (by simpa using hnone)
    · obtain rfl := Option.some.inj hstep
      exact ⟨h.placed, h.taken, h.once⟩
  · cases hstep

/-- Every enabled step preserves `Inv` while `sendWindow_ms + 2 * p.skew ≤ p.keyLifetime_ms`. -/
theorem inv_step {p : Params W Id} {keyOf : W → K} {sendWindow_ms : Nat}
    {send : W → Nat → Option K} {s s' : World K W Id} {l : Step K W}
    (hsend : ∀ w read_ms k, send w read_ms = some k →
      read_ms < p.placed_ms w + sendWindow_ms ∧ k = keyOf w)
    (hskew : sendWindow_ms + 2 * p.skew ≤ p.keyLifetime_ms)
    (h : Inv p keyOf s) (hstep : step p send s l = some s') : Inv p keyOf s' := by
  cases l with
  | tick now_ms =>
    simp only [step] at hstep
    split at hstep
    · next hlater => obtain rfl := Option.some.inj hstep; exact inv_tick h hlater
    · cases hstep
  | place w =>
    simp only [step] at hstep
    split at hstep
    · next hok => obtain rfl := Option.some.inj hstep; exact inv_place h hok.1 hok.2
    · cases hstep
  | attempt w read_ms => exact inv_step_attempt hsend hskew h hstep
  | forget key =>
    simp only [step] at hstep
    split at hstep
    · obtain rfl := Option.some.inj hstep; exact inv_forget key h
    · cases hstep

private theorem length_filter_le_one_of_nodup {α β : Type} [BEq β] [LawfulBEq β] (f : α → β) (b : β) :
    ∀ {xs : List α}, (xs.map f).Nodup → (xs.filter (f · == b)).length ≤ 1
  | [], _ => Nat.zero_le 1
  | x :: xs, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := length_filter_le_one_of_nodup f b hnd.2
    by_cases h : f x = b
    · have hnil : xs.filter (f · == b) = [] := List.filter_eq_nil_iff.mpr fun y hy => by
        simp only [beq_iff_eq]; intro hfy; exact hnd.1 (List.mem_map.mpr ⟨y, hy, hfy.trans h.symm⟩)
      simp [h, hnil]
    · simp [h, ih]

/-- **At-most-once execution beside a vendor whose idempotency keys expire.** While the client
only sends an item under `keyOf w` within `sendWindow_ms` of its placement stamp and
`sendWindow_ms + 2 * p.skew ≤ p.keyLifetime_ms`, every state reached by `spec p send offer`
has at most one vendor effect per logical item id, regardless of clock advancement, client clock
skew within `p.skew`, and key expirations after `p.keyLifetime_ms`. -/
theorem at_most_once [BEq Id] [LawfulBEq Id] (p : Params W Id) (keyOf : W → K) (sendWindow_ms : Nat)
    (send : W → Nat → Option K)
    (hsend : ∀ w read_ms k, send w read_ms = some k →
      read_ms < p.placed_ms w + sendWindow_ms ∧ k = keyOf w)
    (hskew : sendWindow_ms + 2 * p.skew ≤ p.keyLifetime_ms)
    (offer : World K W Id → List (Step K W)) :
    (spec p send offer).Invariant fun s =>
      ∀ itemId, (effects p.id s itemId).length ≤ 1 := by
  have hinv : (spec p send offer).Invariant (Inv p keyOf) := by
    refine Model.Spec.Invariant.of_inductive (fun s hs => ?_) fun s l s' h htr => ?_
    · obtain rfl : s = {} := by simpa [spec] using hs
      exact inv_init p keyOf
    · obtain ⟨l', -, hl'⟩ := List.mem_filterMap.mp htr
      obtain ⟨s'', hstep, heq⟩ := Option.map_eq_some_iff.mp hl'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact inv_step hsend hskew h hstep
  exact hinv.mono fun s h itemId =>
    length_filter_le_one_of_nodup (fun k : Key K W => p.id k.work) itemId h.once

/-- Corollary of `at_most_once` for the canonical `guard` decision function. -/
theorem guard_at_most_once [BEq Id] [LawfulBEq Id] (p : Params W Id) (keyOf : W → K)
    (sendWindow_ms : Nat) (hskew : sendWindow_ms + 2 * p.skew ≤ p.keyLifetime_ms)
    (offer : World K W Id → List (Step K W)) :
    (spec p (guard p.placed_ms keyOf sendWindow_ms) offer).Invariant fun s =>
      ∀ itemId, (effects p.id s itemId).length ≤ 1 :=
  at_most_once p keyOf sendWindow_ms (guard p.placed_ms keyOf sendWindow_ms)
    (fun w read_ms k h => by
      unfold guard at h
      split at h
      · next hlt => obtain rfl := Option.some.inj h; exact ⟨hlt, rfl⟩
      · cases h)
    hskew offer

/-- **Positive witness (single step):** for a placed item with no recorded key yet, an attempt
within `p.skew` of the vendor's clock where `send w read_ms = some key` is an enabled step that
records the effect under `key`. -/
theorem attempt_executes (p : Params W Id) (send : W → Nat → Option K)
    {s : World K W Id} {w : W} {read_ms : Nat} {key : K}
    (hw : w ∈ s.placed) (hnear : near p.skew read_ms s.now_ms = true)
    (hsend : send w read_ms = some key)
    (hnone : ∀ k ∈ s.keys, k.key ≠ key) :
    step p send s (.attempt w read_ms) =
      some { s with keys := ⟨key, w, s.now_ms, true⟩ :: s.keys } := by
  have hany : (s.keys.any fun k => k.kept && k.key == key) = false :=
    List.any_eq_false.mpr fun k hk => by simp [hnone k hk]
  simp only [step, hw, hnear, and_self, ↓reduceIte, hsend, hany, Bool.false_eq_true]

/-- **Positive witness (from initial state):** placing `w` at `now_ms = 0` and attempting it
within `p.skew` executes `w` exactly once. -/
theorem can_execute_once [BEq Id] [LawfulBEq Id] (p : Params W Id) (send : W → Nat → Option K)
    {w : W} {read_ms : Nat} {key : K}
    (hplace : near p.skew (p.placed_ms w) 0 = true)
    (hnear : near p.skew read_ms 0 = true)
    (hsend : send w read_ms = some key) :
    ∃ s₁ s₂,
      step p send ({} : World K W Id) (.place w) = some s₁ ∧
      step p send s₁ (.attempt w read_ms) = some s₂ ∧
      (effects p.id s₂ (p.id w)).length = 1 := by
  refine ⟨{ placed := [w] }, { placed := [w], keys := [⟨key, w, 0, true⟩] }, ?_, ?_, ?_⟩
  · simp [step, hplace]
  · exact attempt_executes p send (s := { placed := [w] }) (by simp) hnear hsend (by simp)
  · simp [effects]

end Proofs

end Timed

end Lanes.Outside.Idempotent
