/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Hub

/-!
Soundness of the bounded pub/sub hub (`Lanes/Web/Http/Hub.lean`): topic, per-topic, and total
subscription bounds (`Within`) and topic/member consistency (`Consistent`) are preserved by
`subscribe`, `unsubscribe`, and `leave`, and `leave` removes a subscriber from every topic without
touching any other subscriber.
-/

@[expose] public section

namespace Lanes.Http.Hub.State

variable {Id : Type} [BEq Id] [Hashable Id] [EquivBEq Id] [LawfulHashable Id]

/-- Every hub bound (`topics_max`, `subs_max`, `subs_per_topic_max`, `topics_per_sub_max`,
`topic_bytes_max`) holds of `s`. -/
def Within (cfg : Config) (s : State Id) : Prop :=
  s.topics.size ≤ cfg.topics_max
    ∧ s.total ≤ cfg.subs_max
    ∧ (∀ (t : String) (set : Std.HashSet Id), s.topics[t]? = some set →
        set.size ≤ cfg.subs_per_topic_max ∧ t.utf8ByteSize ≤ cfg.topic_bytes_max)
    ∧ (∀ (id : Id) (ts : Std.HashSet String), s.members[id]? = some ts →
        ts.size ≤ cfg.topics_per_sub_max)

/-- Forward (`topics`) and reverse (`members`) membership tables agree on every `(topic, id)`. -/
def Consistent (s : State Id) : Prop :=
  ∀ (t : String) (id : Id),
    s.subscribed t id = (match s.members[id]? with | some ts => ts.contains t | none => false)

omit [EquivBEq Id] [LawfulHashable Id] in
theorem Within.empty (cfg : Config) : Within cfg (State.empty : State Id) := by
  refine ⟨by simp [State.empty], by simp [State.empty], ?_, ?_⟩
  · intro t set h; simp [State.empty] at h
  · intro id ts h; simp [State.empty] at h

theorem Consistent.empty : Consistent (State.empty : State Id) := by
  intro t id
  simp [State.empty, subscribed]

private theorem map_size_insert_of_some {α β : Type} [BEq α] [Hashable α] [EquivBEq α]
    [LawfulHashable α] {m : Std.HashMap α β} {k : α} {v v' : β} (h : m[k]? = some v) :
    (m.insert k v').size = m.size := by
  have hm : k ∈ m := Std.HashMap.mem_iff_contains.mpr (by rw [Std.HashMap.contains_eq_isSome_getElem?, h]; rfl)
  simp [Std.HashMap.size_insert, hm]

private theorem map_size_insert_of_none {α β : Type} [BEq α] [Hashable α] [EquivBEq α]
    [LawfulHashable α] {m : Std.HashMap α β} {k : α} {v : β} (h : m[k]? = none) :
    (m.insert k v).size = m.size + 1 := by
  have hm : k ∉ m := fun hm => by
    have hc := Std.HashMap.mem_iff_contains.mp hm
    rw [Std.HashMap.contains_eq_isSome_getElem?, h] at hc
    cases hc
  simp [Std.HashMap.size_insert, hm]

private theorem set_contains_of_isEmpty {α : Type} [BEq α] [Hashable α] [EquivBEq α]
    [LawfulHashable α] {set : Std.HashSet α} (h : set.isEmpty = true) (x : α) :
    set.contains x = false := by
  have hall := Std.HashSet.isEmpty_iff_forall_contains.mp h
  exact hall x

private theorem members_insert_size_le (cfg : Config) (topic : String) (id : Id) (s : State Id)
    (hmem : ∀ (i : Id) (ts : Std.HashSet String), s.members[i]? = some ts → ts.size ≤ cfg.topics_per_sub_max)
    (hsub : ¬ cfg.topics_per_sub_max ≤ (s.members[id]?.map (·.size)).getD 0) :
    ∀ (i : Id) (ts : Std.HashSet String),
      (s.members.insert id ((s.members[id]?.getD {}).insert topic))[i]? = some ts →
      ts.size ≤ cfg.topics_per_sub_max := by
  intro i ts hi
  by_cases hieq : (id == i) = true
  · simp only [Std.HashMap.getElem?_insert, hieq, ↓reduceIte] at hi
    cases hi
    cases hmi : s.members[id]? with
    | none =>
      simp only [hmi, Option.map_none, Option.getD_none] at hsub
      simp only [Option.getD_none, Std.HashSet.size_insert, Std.HashSet.not_mem_empty, ↓reduceIte,
        Std.HashSet.size_empty]
      omega
    | some prev =>
      simp only [hmi, Option.map_some, Option.getD_some] at hsub
      simp only [Option.getD_some, Std.HashSet.size_insert]
      split <;> omega
  · simp only [Std.HashMap.getElem?_insert, hieq, Bool.false_eq_true, ↓reduceIte] at hi
    exact hmem i ts hi

theorem subscribe_within (cfg : Config) (topic : String) (id : Id) {s : State Id}
    (hw : Within cfg s) : Within cfg (s.subscribe cfg topic id).2 := by
  obtain ⟨htop, htot, hper, hmem⟩ := hw
  unfold subscribe
  cases hget : s.topics[topic]? with
  | some set =>
    by_cases hcon : set.contains id = true
    · simp [hcon]; exact ⟨htop, htot, hper, hmem⟩
    · by_cases hlim : (cfg.topic_bytes_max < topic.utf8ByteSize
          || cfg.topics_per_sub_max ≤ (s.members[id]?.map (·.size)).getD 0
          || cfg.subs_per_topic_max ≤ set.size || cfg.subs_max ≤ s.total) = true
      · simp [hcon, hlim]; exact ⟨htop, htot, hper, hmem⟩
      · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hlim
        have hfl : (cfg.topic_bytes_max < topic.utf8ByteSize
            || cfg.topics_per_sub_max ≤ (s.members[id]?.map (·.size)).getD 0
            || cfg.subs_per_topic_max ≤ set.size || cfg.subs_max ≤ s.total) = false := by
          simp [hlim.1.1.1, hlim.1.1.2, hlim.1.2, hlim.2]
        simp only [hcon, Bool.false_eq_true, ↓reduceIte, hfl]
        refine ⟨?_, by dsimp only; omega, ?_, members_insert_size_le cfg topic id s hmem hlim.1.1.2⟩
        · dsimp only; rw [map_size_insert_of_some hget]; exact htop
        · intro t set' ht
          dsimp only at ht
          by_cases hteq : (topic == t) = true
          · simp only [Std.HashMap.getElem?_insert, hteq, ↓reduceIte] at ht
            cases ht
            have ht' : topic = t := eq_of_beq hteq
            subst ht'
            have hnmem : id ∉ set := fun h => hcon (Std.HashSet.mem_iff_contains.mp h)
            have hsz : (set.insert id).size = set.size + 1 := by
              simp [Std.HashSet.size_insert, hnmem]
            have hset := hper topic set hget
            exact ⟨by omega, by omega⟩
          · simp only [Std.HashMap.getElem?_insert, hteq, Bool.false_eq_true, ↓reduceIte] at ht
            exact hper t set' ht
  | none =>
    by_cases hlim : (cfg.topic_bytes_max < topic.utf8ByteSize
        || cfg.topics_per_sub_max ≤ (s.members[id]?.map (·.size)).getD 0
        || cfg.topics_max ≤ s.topics.size || cfg.subs_per_topic_max == 0
        || cfg.subs_max ≤ s.total) = true
    · simp [hlim]; exact ⟨htop, htot, hper, hmem⟩
    · simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hlim
      have hfl : (cfg.topic_bytes_max < topic.utf8ByteSize
          || cfg.topics_per_sub_max ≤ (s.members[id]?.map (·.size)).getD 0
          || cfg.topics_max ≤ s.topics.size || cfg.subs_per_topic_max == 0
          || cfg.subs_max ≤ s.total) = false := by
        simp [hlim.1.1.1.1, hlim.1.1.1.2, hlim.1.1.2, hlim.1.2, hlim.2]
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, by dsimp only; omega, ?_, members_insert_size_le cfg topic id s hmem hlim.1.1.1.2⟩
      · dsimp only; rw [map_size_insert_of_none hget]; omega
      · intro t set' ht
        dsimp only at ht
        by_cases hteq : (topic == t) = true
        · simp only [Std.HashMap.getElem?_insert, hteq, ↓reduceIte] at ht
          cases ht
          have ht' : topic = t := eq_of_beq hteq
          subst ht'
          simp only [Std.HashSet.size_insert, Std.HashSet.not_mem_empty, ↓reduceIte,
            Std.HashSet.size_empty]
          exact ⟨by omega, by omega⟩
        · simp only [Std.HashMap.getElem?_insert, hteq, Bool.false_eq_true, ↓reduceIte] at ht
          exact hper t set' ht

theorem subscribe_consistent (cfg : Config) (topic : String) (id : Id) {s : State Id}
    (hc : Consistent s) : Consistent (s.subscribe cfg topic id).2 := by
  unfold subscribe
  cases hget : s.topics[topic]? with
  | some set =>
    by_cases hcon : set.contains id = true
    · simp [hcon]; exact hc
    · by_cases hlim : (cfg.topic_bytes_max < topic.utf8ByteSize
          || cfg.topics_per_sub_max ≤ (s.members[id]?.map (·.size)).getD 0
          || cfg.subs_per_topic_max ≤ set.size || cfg.subs_max ≤ s.total) = true
      · simp [hcon, hlim]; exact hc
      · simp only [hcon, Bool.false_eq_true, ↓reduceIte, hlim]
        intro t i
        unfold subscribed
        by_cases hteq : (topic == t) = true
        · have hteq' : topic = t := eq_of_beq hteq
          subst hteq'
          rw [Std.HashMap.getElem?_insert_self]
          by_cases hieq : (id == i) = true
          · rw [Std.HashMap.getElem?_insert]
            simp only [hieq, ↓reduceIte, Std.HashSet.contains_insert, beq_self_eq_true, Bool.true_or]
          · rw [Std.HashMap.getElem?_insert]
            simp only [hieq, Bool.false_eq_true, ↓reduceIte, Std.HashSet.contains_insert, Bool.false_or]
            have h1 := hc topic i
            simp only [subscribed, hget] at h1
            exact h1
        · rw [Std.HashMap.getElem?_insert]
          simp only [hteq, Bool.false_eq_true, ↓reduceIte]
          by_cases hieq : (id == i) = true
          · rw [Std.HashMap.getElem?_insert]
            simp only [hieq, ↓reduceIte]
            have h1 := hc t i
            have hme : s.members[i]? = s.members[id]? := Std.HashMap.getElem?_congr (BEq.symm hieq)
            rw [hme] at h1
            simp only [subscribed] at h1
            rw [h1]
            cases s.members[id]? <;> simp [Std.HashSet.contains_insert, hteq]
          · rw [Std.HashMap.getElem?_insert]
            simp only [hieq, Bool.false_eq_true, ↓reduceIte]
            exact hc t i
  | none =>
    by_cases hlim : (cfg.topic_bytes_max < topic.utf8ByteSize
        || cfg.topics_per_sub_max ≤ (s.members[id]?.map (·.size)).getD 0
        || cfg.topics_max ≤ s.topics.size || cfg.subs_per_topic_max == 0
        || cfg.subs_max ≤ s.total) = true
    · simp [hlim]; exact hc
    · simp only [hlim, Bool.false_eq_true, ↓reduceIte]
      intro t i
      unfold subscribed
      by_cases hteq : (topic == t) = true
      · have hteq' : topic = t := eq_of_beq hteq
        subst hteq'
        rw [Std.HashMap.getElem?_insert_self]
        by_cases hieq : (id == i) = true
        · rw [Std.HashMap.getElem?_insert]
          simp only [hieq, ↓reduceIte, Std.HashSet.contains_insert, beq_self_eq_true, Bool.true_or]
        · rw [Std.HashMap.getElem?_insert]
          simp only [hieq, Bool.false_eq_true, ↓reduceIte, Std.HashSet.contains_insert,
            Std.HashSet.contains_empty, Bool.false_or]
          have h1 := hc topic i
          simp only [subscribed, hget] at h1
          exact h1
      · rw [Std.HashMap.getElem?_insert]
        simp only [hteq, Bool.false_eq_true, ↓reduceIte]
        by_cases hieq : (id == i) = true
        · rw [Std.HashMap.getElem?_insert]
          simp only [hieq, ↓reduceIte]
          have h1 := hc t i
          have hme : s.members[i]? = s.members[id]? := Std.HashMap.getElem?_congr (BEq.symm hieq)
          rw [hme] at h1
          simp only [subscribed] at h1
          rw [h1]
          cases s.members[id]? <;> simp [Std.HashSet.contains_insert, hteq]
        · rw [Std.HashMap.getElem?_insert]
          simp only [hieq, Bool.false_eq_true, ↓reduceIte]
          exact hc t i

theorem subscribe_mem (cfg : Config) (topic : String) (id : Id) (s : State Id)
    (hok : (s.subscribe cfg topic id).1 = true) :
    (s.subscribe cfg topic id).2.subscribed topic id = true := by
  unfold subscribe at hok ⊢
  cases hget : s.topics[topic]? with
  | some set =>
    rw [hget] at hok
    by_cases hcon : set.contains id = true
    · simp [hcon, subscribed, hget]
    · by_cases hlim : (cfg.topic_bytes_max < topic.utf8ByteSize
          || cfg.topics_per_sub_max ≤ (s.members[id]?.map (·.size)).getD 0
          || cfg.subs_per_topic_max ≤ set.size || cfg.subs_max ≤ s.total) = true
      · simp [hcon, hlim] at hok
      · simp [hcon, hlim, subscribed, Std.HashSet.contains_insert]
  | none =>
    rw [hget] at hok
    by_cases hlim : (cfg.topic_bytes_max < topic.utf8ByteSize
        || cfg.topics_per_sub_max ≤ (s.members[id]?.map (·.size)).getD 0
        || cfg.topics_max ≤ s.topics.size || cfg.subs_per_topic_max == 0
        || cfg.subs_max ≤ s.total) = true
    · simp [hlim] at hok
    · simp [hlim, subscribed, Std.HashSet.contains_insert]

theorem subscribe_other (cfg : Config) (topic topic' : String) (id id' : Id) (s : State Id)
    (hne : (topic == topic') = false ∨ (id == id') = false) :
    (s.subscribe cfg topic id).2.subscribed topic' id' = s.subscribed topic' id' := by
  unfold subscribe
  cases hget : s.topics[topic]? with
  | some set =>
    by_cases hcon : set.contains id = true
    · simp [hcon]
    · by_cases hlim : (cfg.topic_bytes_max < topic.utf8ByteSize
          || cfg.topics_per_sub_max ≤ (s.members[id]?.map (·.size)).getD 0
          || cfg.subs_per_topic_max ≤ set.size || cfg.subs_max ≤ s.total) = true
      · simp [hcon, hlim]
      · simp only [hcon, Bool.false_eq_true, ↓reduceIte, hlim, subscribed]
        by_cases hteq : (topic == topic') = true
        · have hteq' : topic = topic' := eq_of_beq hteq
          subst hteq'
          have hieq : (id == id') = false := hne.resolve_left (by simp)
          rw [Std.HashMap.getElem?_insert_self, hget]
          simp [Std.HashSet.contains_insert, hieq]
        · simp [Std.HashMap.getElem?_insert, hteq]
  | none =>
    by_cases hlim : (cfg.topic_bytes_max < topic.utf8ByteSize
        || cfg.topics_per_sub_max ≤ (s.members[id]?.map (·.size)).getD 0
        || cfg.topics_max ≤ s.topics.size || cfg.subs_per_topic_max == 0
        || cfg.subs_max ≤ s.total) = true
    · simp [hlim]
    · simp only [hlim, Bool.false_eq_true, ↓reduceIte, subscribed]
      by_cases hteq : (topic == topic') = true
      · have hteq' : topic = topic' := eq_of_beq hteq
        subst hteq'
        have hieq : (id == id') = false := hne.resolve_left (by simp)
        rw [Std.HashMap.getElem?_insert_self, hget]
        simp [Std.HashSet.contains_insert, hieq]
      · simp [Std.HashMap.getElem?_insert, hteq]

private theorem members_erase_size_le (cfg : Config) (topic : String) (id : Id) (s : State Id)
    (hmem : ∀ (i : Id) (ts : Std.HashSet String), s.members[i]? = some ts → ts.size ≤ cfg.topics_per_sub_max) :
    ∀ (i : Id) (ts : Std.HashSet String),
      (match s.members[id]? with
        | none => s.members
        | some ts =>
          let ts' := ts.erase topic
          if ts'.isEmpty then s.members.erase id else s.members.insert id ts')[i]? = some ts →
      ts.size ≤ cfg.topics_per_sub_max := by
  intro i ts hi
  cases hmi : s.members[id]? with
  | none =>
    simp only [hmi] at hi
    exact hmem i ts hi
  | some prev =>
    simp only [hmi] at hi
    by_cases hemp : (prev.erase topic).isEmpty = true
    · simp only [hemp, ↓reduceIte] at hi
      by_cases hieq : (id == i) = true
      · simp only [Std.HashMap.getElem?_erase, hieq, ↓reduceIte] at hi; cases hi
      · simp only [Std.HashMap.getElem?_erase, hieq, Bool.false_eq_true, ↓reduceIte] at hi
        exact hmem i ts hi
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hi
      by_cases hieq : (id == i) = true
      · simp only [Std.HashMap.getElem?_insert, hieq, ↓reduceIte] at hi
        cases hi
        have h1 : (prev.erase topic).size ≤ prev.size := Std.HashSet.size_erase_le
        have h2 := hmem id prev hmi
        omega
      · simp only [Std.HashMap.getElem?_insert, hieq, Bool.false_eq_true, ↓reduceIte] at hi
        exact hmem i ts hi

theorem unsubscribe_within (cfg : Config) (topic : String) (id : Id) {s : State Id}
    (hw : Within cfg s) : Within cfg (s.unsubscribe topic id) := by
  obtain ⟨htop, htot, hper, hmem⟩ := hw
  unfold unsubscribe
  cases hget : s.topics[topic]? with
  | none => exact ⟨htop, htot, hper, hmem⟩
  | some set =>
    by_cases hcon : set.contains id = true
    · simp only [hcon, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hsz : (set.erase id).size ≤ set.size := Std.HashSet.size_erase_le
      have hset := hper topic set hget
      by_cases hemp : (set.erase id).isEmpty = true
      · simp only [hemp, ↓reduceIte]
        refine ⟨Nat.le_trans Std.HashMap.size_erase_le htop, by dsimp only; omega, ?_,
          members_erase_size_le cfg topic id s hmem⟩
        intro t set' ht
        dsimp only at ht
        by_cases hteq : (topic == t) = true
        · simp only [Std.HashMap.getElem?_erase, hteq, ↓reduceIte] at ht; cases ht
        · simp only [Std.HashMap.getElem?_erase, hteq, Bool.false_eq_true, ↓reduceIte] at ht
          exact hper t set' ht
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by dsimp only; rw [map_size_insert_of_some hget]; exact htop, by dsimp only; omega, ?_,
          members_erase_size_le cfg topic id s hmem⟩
        intro t set' ht
        dsimp only at ht
        by_cases hteq : (topic == t) = true
        · simp only [Std.HashMap.getElem?_insert, hteq, ↓reduceIte] at ht
          cases ht
          have ht' : topic = t := eq_of_beq hteq
          subst ht'
          exact ⟨by omega, hset.2⟩
        · simp only [Std.HashMap.getElem?_insert, hteq, Bool.false_eq_true, ↓reduceIte] at ht
          exact hper t set' ht
    · simp [hcon]; exact ⟨htop, htot, hper, hmem⟩

theorem unsubscribe_not_mem (topic : String) (id : Id) (s : State Id) :
    (s.unsubscribe topic id).subscribed topic id = false := by
  unfold unsubscribe
  cases hget : s.topics[topic]? with
  | none => simp [subscribed, hget]
  | some set =>
    by_cases hmem : set.contains id = true
    · simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, subscribed]
      by_cases hemp : (set.erase id).isEmpty = true
      · simp [hemp]
      · simp [hemp, Std.HashSet.contains_erase]
    · simp [hmem, subscribed, hget]

theorem unsubscribe_other (topic topic' : String) (id id' : Id) (s : State Id)
    (hne : (topic == topic') = false ∨ (id == id') = false) :
    (s.unsubscribe topic id).subscribed topic' id' = s.subscribed topic' id' := by
  unfold unsubscribe
  cases hget : s.topics[topic]? with
  | none => rfl
  | some set =>
    by_cases hmem : set.contains id = true
    · simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, subscribed]
      by_cases hteq : (topic == topic') = true
      · have hteq' : topic = topic' := eq_of_beq hteq
        subst hteq'
        have hieq : (id == id') = false := hne.resolve_left (by simp)
        by_cases hemp : (set.erase id).isEmpty = true
        · simp only [hemp, ↓reduceIte, Std.HashMap.getElem?_erase_self, hget]
          have h0 := set_contains_of_isEmpty hemp id'
          rw [Std.HashSet.contains_erase, hieq] at h0
          simpa using h0.symm
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert_self, hget]
          simp [Std.HashSet.contains_erase, hieq]
      · by_cases hemp : (set.erase id).isEmpty = true
        · simp [hemp, Std.HashMap.getElem?_erase, hteq]
        · simp [hemp, Std.HashMap.getElem?_insert, hteq]
    · simp [hmem]

theorem unsubscribe_consistent (topic : String) (id : Id) {s : State Id}
    (hc : Consistent s) : Consistent (s.unsubscribe topic id) := by
  intro t i
  by_cases hpair : (topic == t) = true ∧ (id == i) = true
  · have ht : topic = t := eq_of_beq hpair.1
    subst ht
    have hi : (id == i) = true := hpair.2
    have hleft : (s.unsubscribe topic id).subscribed topic i = false := by
      have hsub := unsubscribe_not_mem topic id s
      unfold subscribed at hsub ⊢
      cases hget : (s.unsubscribe topic id).topics[topic]? with
      | none => rfl
      | some set =>
        rw [hget] at hsub
        dsimp only at hsub ⊢
        rw [← Std.HashSet.contains_congr hi]
        exact hsub
    rw [hleft]
    unfold unsubscribe
    cases hget : s.topics[topic]? with
    | none =>
      have h1 := hc topic i
      simp only [subscribed, hget] at h1
      exact h1
    | some set =>
      by_cases hmem : set.contains id = true
      · simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hm : s.members[id]? with
        | none =>
          have hme : s.members[i]? = s.members[id]? := Std.HashMap.getElem?_congr (BEq.symm hi)
          rw [hme, hm]
        | some ts =>
          by_cases hemp : (ts.erase topic).isEmpty = true
          · simp [hemp, hi]
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
            rw [Std.HashMap.getElem?_insert]
            simp only [hi, ↓reduceIte, Std.HashSet.contains_erase, beq_self_eq_true, Bool.not_true,
              Bool.false_and]
      · simp only [hmem, Bool.not_false, ↓reduceIte]
        have h1 := hc topic i
        have hmem' : set.contains i = false := by
          rw [← Std.HashSet.contains_congr hi]; exact Bool.eq_false_iff.mpr hmem
        simp only [subscribed, hget, hmem'] at h1
        exact h1
  · have hne : (topic == t) = false ∨ (id == i) = false := by
      by_cases h1 : (topic == t) = true
      · right; exact Bool.eq_false_iff.mpr fun h2 => hpair ⟨h1, h2⟩
      · left; exact Bool.eq_false_iff.mpr h1
    rw [unsubscribe_other topic t id i s hne]
    rw [hc t i]
    unfold unsubscribe
    cases hget : s.topics[topic]? with
    | none => rfl
    | some set =>
      by_cases hmem : set.contains id = true
      · simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hieq : (id == i) = true
        · have hteq : (topic == t) = false := hne.resolve_right (by simp [hieq])
          have hme : s.members[i]? = s.members[id]? := Std.HashMap.getElem?_congr (BEq.symm hieq)
          rw [hme]
          cases hm : s.members[id]? with
          | none => simp [hme, hm]
          | some ts =>
            by_cases hemp : (ts.erase topic).isEmpty = true
            · simp only [hemp, ↓reduceIte]
              rw [Std.HashMap.getElem?_erase]
              simp only [hieq, ↓reduceIte]
              have h0 := set_contains_of_isEmpty hemp t
              rw [Std.HashSet.contains_erase, hteq] at h0
              simpa using h0
            · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
              rw [Std.HashMap.getElem?_insert]
              simp only [hieq, ↓reduceIte, Std.HashSet.contains_erase, hteq, Bool.not_false,
                Bool.true_and]
        · cases s.members[id]? with
          | none => rfl
          | some ts =>
            by_cases hemp : (ts.erase topic).isEmpty = true
            · simp [hemp, Std.HashMap.getElem?_erase, hieq]
            · simp [hemp, Std.HashMap.getElem?_insert, hieq]
      · simp [hmem]

private theorem foldl_unsubscribe_within (cfg : Config) (id : Id) :
    ∀ (ts : List String) (_s : State Id), Within cfg _s →
      Within cfg (ts.foldl (fun acc t => acc.unsubscribe t id) _s)
  | [], _, hw => hw
  | t :: rest, _, hw => foldl_unsubscribe_within cfg id rest _ (unsubscribe_within cfg t id hw)

private theorem foldl_unsubscribe_consistent (id : Id) :
    ∀ (ts : List String) (_s : State Id), Consistent _s →
      Consistent (ts.foldl (fun acc t => acc.unsubscribe t id) _s)
  | [], _, hc => hc
  | t :: rest, _, hc => foldl_unsubscribe_consistent id rest _ (unsubscribe_consistent t id hc)

private theorem foldl_unsubscribe_not_mem (id : Id) (topic : String) :
    ∀ (ts : List String) (s : State Id),
      (topic ∈ ts ∨ s.subscribed topic id = false) →
      (ts.foldl (fun acc t => acc.unsubscribe t id) s).subscribed topic id = false
  | [], s, h => h.resolve_left (by simp)
  | t :: rest, s, h => by
    apply foldl_unsubscribe_not_mem id topic rest
    rcases h with hmem | hfalse
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · right; exact unsubscribe_not_mem topic id s
      · left; exact hrest
    · right
      by_cases hteq : (t == topic) = true
      · have ht : t = topic := eq_of_beq hteq; subst ht
        exact unsubscribe_not_mem t id s
      · rw [unsubscribe_other t topic id id s (Or.inl (Bool.eq_false_iff.mpr hteq))]
        exact hfalse

private theorem foldl_unsubscribe_other (id id' : Id) (topic : String) (hne : (id == id') = false) :
    ∀ (ts : List String) (s : State Id),
      (ts.foldl (fun acc t => acc.unsubscribe t id) s).subscribed topic id' = s.subscribed topic id'
  | [], _ => rfl
  | t :: rest, s => by
    rw [List.foldl_cons, foldl_unsubscribe_other id id' topic hne rest,
      unsubscribe_other t topic id id' s (Or.inr hne)]

theorem leave_within (cfg : Config) (id : Id) {s : State Id} (hw : Within cfg s) :
    Within cfg (s.leave id) := by
  unfold leave
  cases s.members[id]? with
  | none => exact hw
  | some ts => exact foldl_unsubscribe_within cfg id ts.toList s hw

theorem leave_consistent (id : Id) {s : State Id} (hc : Consistent s) :
    Consistent (s.leave id) := by
  unfold leave
  cases s.members[id]? with
  | none => exact hc
  | some ts => exact foldl_unsubscribe_consistent id ts.toList s hc

theorem leave_not_mem (id : Id) (topic : String) {s : State Id} (hc : Consistent s) :
    (s.leave id).subscribed topic id = false := by
  unfold leave
  cases hm : s.members[id]? with
  | none =>
    have h1 := hc topic id
    rw [hm] at h1
    exact h1
  | some ts =>
    apply foldl_unsubscribe_not_mem id topic ts.toList s
    by_cases hsub : s.subscribed topic id = true
    · left
      have h1 := hc topic id
      rw [hm, hsub] at h1
      exact Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr h1.symm)
    · right; exact Bool.eq_false_iff.mpr hsub

theorem leave_other (id id' : Id) (topic : String) (hne : (id == id') = false) (s : State Id) :
    (s.leave id).subscribed topic id' = s.subscribed topic id' := by
  unfold leave
  cases s.members[id]? with
  | none => rfl
  | some ts => exact foldl_unsubscribe_other id id' topic hne ts.toList s

end Lanes.Http.Hub.State

namespace Lanes.Http.Hub.Mailboxes

variable {Id α : Type} [BEq Id] [Hashable Id] [EquivBEq Id] [LawfulHashable Id]

/-- Every socket's bounded mailbox holds at most `limit` queued messages. -/
def Bounded (limit : Nat) (m : Mailboxes Id α) : Prop :=
  ∀ (id : Id) (q : Array α), m.queues[id]? = some q → q.size ≤ limit

omit [EquivBEq Id] [LawfulHashable Id] in
theorem Bounded.empty (limit : Nat) : Bounded limit (Mailboxes.empty : Mailboxes Id α) := by
  intro id q h
  simp [Mailboxes.empty] at h

/-- Pushing a message to `id` preserves the per-socket mailbox bound `limit`. -/
theorem push_bounded (limit : Nat) (id : Id) (msg : α) {m : Mailboxes Id α}
    (hb : Bounded limit m) : Bounded limit (m.push limit id msg).2 := by
  intro i q hi
  unfold push at hi
  dsimp only at hi
  split at hi
  · rename_i hlt
    dsimp only at hi
    by_cases heq : (id == i) = true
    · simp only [Std.HashMap.getElem?_insert, heq, ↓reduceIte] at hi
      cases hi
      simp only [Array.size_push]
      omega
    · simp only [Std.HashMap.getElem?_insert, heq, Bool.false_eq_true, ↓reduceIte] at hi
      exact hb i q hi
  · exact hb i q hi

/-- Slow-consumer isolation: pushing to `id` (even when `id` overflows its mailbox!) never alters
any other socket `other`'s queued messages or overflow status. -/
theorem push_isolates (limit : Nat) (id other : Id) (msg : α) (hne : (id == other) = false)
    (m : Mailboxes Id α) :
    (m.push limit id msg).2.queues[other]? = m.queues[other]?
      ∧ (m.push limit id msg).2.overflowed.contains other = m.overflowed.contains other := by
  unfold push
  dsimp only
  split
  · simp [Std.HashMap.getElem?_insert, hne]
  · simp [Std.HashSet.contains_insert, hne]

/-- Removing `id` never alters any other socket `other`'s queued messages or overflow status. -/
theorem remove_isolates (id other : Id) (hne : (id == other) = false) (m : Mailboxes Id α) :
    (m.remove id).queues[other]? = m.queues[other]?
      ∧ (m.remove id).overflowed.contains other = m.overflowed.contains other := by
  unfold remove
  simp [Std.HashMap.getElem?_erase, Std.HashSet.contains_erase, hne]

end Lanes.Http.Hub.Mailboxes
