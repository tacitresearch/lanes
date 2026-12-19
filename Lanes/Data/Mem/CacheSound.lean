/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Mem.Cache
public import Lanes.Model.Mem

/-!
# Soundness of the bounded cache (`Mem.cache`)

It never holds more than `capacity` entries, a get answers only a value one of its entries holds
under the key whose time has not passed, and a get right after a put, within `ttl_ms` of it, answers what it put.
-/

@[expose] public section

namespace Lanes.Mem.Cache

variable {K V : Type} [BEq K] {cfg : Config}

@[simp] theorem cache_init : (cache K V cfg).init = [] := rfl
@[simp] theorem cache_step {β : Type} (s : List (Entry K V)) (op : Op K V β) :
    (cache K V cfg).step s op = step cfg s op := rfl

/-- A get answers the value of the first live entry under its key, and forgets the entries whose
time has passed. -/
@[simp] theorem step_get (s : List (Entry K V)) (now_ms : Nat) (key : K) :
    step cfg s (.get now_ms key) = ((live now_ms s |>.find? (·.key == key)).map (·.value), live now_ms s) :=
  rfl

/-- A put holds its value first, in place of any under its key, and keeps at most `capacity`. -/
@[simp] theorem step_put (s : List (Entry K V)) (now_ms : Nat) (key : K) (value : V) :
    step cfg s (.put now_ms key value) =
      ((), (⟨key, value, now_ms + cfg.ttl_ms⟩ :: (live now_ms s).filter (!·.key == key)).take cfg.capacity) :=
  rfl

@[simp] theorem step_erase (s : List (Entry K V)) (key : K) :
    step cfg s (.erase key) = ((), s.filter (!·.key == key)) := rfl

/-- **The cache never holds more than `capacity` entries**, in every state it reaches. -/
theorem preserves_bounded : (cache K V cfg).Preserves (fun s => s.length ≤ cfg.capacity) where
  init := Nat.zero_le _
  step s op hs := by
    cases op with
    | get now_ms key => exact Nat.le_trans (List.length_filter_le _ _) hs
    | put now_ms key value => exact List.length_take_le _ _
    | erase key => exact Nat.le_trans (List.length_filter_le _ _) hs

/-- **A get answers only a value held under its key whose time has not passed.** -/
theorem get_fresh [LawfulBEq K] {s : List (Entry K V)} {now_ms : Nat} {key : K} {value : V}
    (h : (step cfg s (.get now_ms key)).1 = some value) :
    ∃ e ∈ s, e.key = key ∧ e.value = value ∧ now_ms < e.until_ms := by
  simp only [step, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have hmem := List.mem_of_find?_eq_some he
  have hkey := List.find?_some he
  simp only [live, List.mem_filter, decide_eq_true_eq] at hmem
  exact ⟨e, hmem.1, beq_iff_eq.mp hkey, rfl, hmem.2⟩

/-- **A get right after a put, within `ttl_ms` of it, answers what it put**, when the cache holds
anything. Puts of other keys between may evict it: the cache keeps the newest `capacity`. -/
theorem get_put [LawfulBEq K] (s : List (Entry K V)) {now_ms later_ms : Nat} (key : K) (value : V)
    (hcap : 0 < cfg.capacity) (hlater : later_ms < now_ms + cfg.ttl_ms) :
    (step cfg (step cfg s (.put now_ms key value)).2 (.get later_ms key)).1 = some value := by
  obtain ⟨c, hc⟩ : ∃ c, cfg.capacity = c + 1 := ⟨cfg.capacity - 1, by omega⟩
  simp [step, live, hc, List.take_succ_cons, hlater]

/-- A get right after an erase of its key answers none. -/
theorem get_erase [LawfulBEq K] (s : List (Entry K V)) (now_ms : Nat) (key : K) :
    (step cfg (step cfg s (.erase key)).2 (.get now_ms key)).1 = Option.none := by
  simp only [step, live, Option.map_eq_none_iff, List.find?_eq_none, List.mem_filter]
  intro e ⟨⟨_, he⟩, _⟩
  simpa using he

end Lanes.Mem.Cache
