/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.WsTopic

/-!
Soundness theorems for the pure bounded WebSocket topic fan-out machine (`Lanes/Web/Http/WsTopic.lean`):
- `Topic.ring_bounded`: ring length `≤ ring_max` and payload bytes `≤ ringBytes_max` after `applyPoll`
- `Topic.headCursor_mono`: `headCursor` never decreases on `applyPoll`
- `Topic.ring_sorted`: strictly ascending cursors in `(floorCursor, headCursor]` preserved by `applyPoll`
- `Topic.no_duplicate_delivery`: every `.push` action has `cursor > oldSubCursor` and advances the subscriber's cursor
- `Topic.no_silent_drop`: every non-lagged subscriber receives every accepted batch with `cursor > oldSubCursor`
- `Hub.topics_bounded`: active topic count `≤ topics_max` across `join`, `leave`, `advanceSub`, `applyPoll`
- `Hub.leave_last_erases`: leaving the last subscriber erases the topic from the hub
-/

@[expose] public section

namespace Lanes.Http.WsTopic

open Lanes.Runtime (ReqId)

/-! ### Helper predicates -/

/-- A ring has strictly ascending cursors strictly above `lo` and at most `hi`. -/
def StrictlyBetween (lo hi : Int64) : List WsTopicBatch → Prop
  | [] => lo ≤ hi
  | b :: rest => lo < b.cursor ∧ StrictlyBetween b.cursor hi rest

theorem StrictlyBetween.le {lo hi : Int64} {bs : List WsTopicBatch}
    (h : StrictlyBetween lo hi bs) : lo ≤ hi := by
  induction bs generalizing lo with
  | nil => exact h
  | cons b rest ih =>
    exact Int64.le_trans (Int64.le_of_lt h.1) (ih h.2)

theorem StrictlyBetween.weaken_lo {lo lo' hi : Int64} {bs : List WsTopicBatch}
    (hle : lo' ≤ lo) (h : StrictlyBetween lo hi bs) : StrictlyBetween lo' hi bs := by
  cases bs with
  | nil => exact Int64.le_trans hle h
  | cons b rest => exact ⟨Int64.lt_of_le_of_lt hle h.1, h.2⟩

theorem StrictlyBetween.weaken_hi {lo hi hi' : Int64} {bs : List WsTopicBatch}
    (hle : hi ≤ hi') (h : StrictlyBetween lo hi bs) : StrictlyBetween lo hi' bs := by
  induction bs generalizing lo with
  | nil => exact Int64.le_trans h hle
  | cons b rest ih => exact ⟨h.1, ih h.2⟩

theorem StrictlyBetween.append {lo mid hi : Int64} {a b : List WsTopicBatch}
    (ha : StrictlyBetween lo mid a) (hb : StrictlyBetween mid hi b) :
    StrictlyBetween lo hi (a ++ b) := by
  induction a generalizing lo with
  | nil => exact hb.weaken_lo ha
  | cons x xs ih => exact ⟨ha.1, ih ha.2⟩

theorem StrictlyBetween.mem_gt {lo hi : Int64} {bs : List WsTopicBatch}
    (h : StrictlyBetween lo hi bs) {b : WsTopicBatch} (hb : b ∈ bs) : lo < b.cursor := by
  induction bs generalizing lo with
  | nil => cases hb
  | cons x xs ih =>
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact h.1
    · exact Int64.lt_trans h.1 (ih h.2 hmem)

theorem StrictlyBetween.mem_le {lo hi : Int64} {bs : List WsTopicBatch}
    (h : StrictlyBetween lo hi bs) {b : WsTopicBatch} (hb : b ∈ bs) : b.cursor ≤ hi := by
  induction bs generalizing lo with
  | nil => cases hb
  | cons x xs ih =>
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact h.2.le
    · exact ih h.2 hmem

theorem StrictlyBetween.filter {lo hi : Int64} {bs : List WsTopicBatch}
    (p : WsTopicBatch → Bool) (h : StrictlyBetween lo hi bs) :
    StrictlyBetween lo hi (bs.filter p) := by
  induction bs generalizing lo with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x
    · exact (ih h.2).weaken_lo (Int64.le_of_lt h.1)
    · exact ⟨h.1, ih h.2⟩

theorem StrictlyBetween.getLast_ge {lo hi : Int64} {bs : List WsTopicBatch}
    (h : StrictlyBetween lo hi bs) {b last : WsTopicBatch}
    (hb : b ∈ bs) (hlast : bs.getLast? = some last) : b.cursor ≤ last.cursor := by
  induction bs generalizing lo b with
  | nil => cases hb
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      rcases List.mem_singleton.mp hb with rfl
      subst hlast
      exact Int64.le_refl _
    | cons y ys =>
      have hlast' : (y :: ys).getLast? = some last := by
        simpa [List.getLast?_cons_cons] using hlast
      rcases List.mem_cons.mp hb with rfl | hmem
      · have hylast : y.cursor ≤ last.cursor := ih h.2 (List.mem_cons_self ..) hlast'
        exact Int64.le_trans (Int64.le_of_lt h.2.1) hylast
      · exact ih h.2 hmem hlast'

namespace Topic

/-- Ring bounds invariant for a `Topic`: retained batch count, payload bytes, and total frame count. -/
def RingBounded (cfg : Config) (t : Topic) : Prop :=
  t.ring.length ≤ cfg.ring_max ∧
    ringBytes t.ring ≤ cfg.ringBytes_max ∧
    ringFrames t.ring ≤ cfg.ringFrames_max

/-- Ring sorting invariant for a `Topic`: strictly ascending cursors in `(floorCursor, headCursor]`. -/
def RingSorted (t : Topic) : Prop :=
  StrictlyBetween t.floorCursor t.headCursor t.ring

/-! ### `acceptBatches` lemmas -/

theorem acceptBatches_spec (head : Int64) (raw : List WsTopicBatch) :
    let (head', accepted) := acceptBatches head raw
    head ≤ head' ∧ StrictlyBetween head head' accepted := by
  induction raw generalizing head with
  | nil => exact ⟨Int64.le_refl _, Int64.le_refl _⟩
  | cons b rest ih =>
    simp only [acceptBatches]
    split
    · rename_i hlt
      have ⟨hle, hsb⟩ := ih b.cursor
      exact ⟨Int64.le_trans (Int64.le_of_lt hlt) hle, ⟨hlt, hsb⟩⟩
    · exact ih head

/-! ### `evict` lemmas -/

theorem evict_bounded (cfg : Config) (floor : Int64) (bs : List WsTopicBatch) :
    let (_, ring') := evict cfg floor bs
    ring'.length ≤ cfg.ring_max ∧
      ringBytes ring' ≤ cfg.ringBytes_max ∧
      ringFrames ring' ≤ cfg.ringFrames_max := by
  induction bs generalizing floor with
  | nil => simp [evict]
  | cons b rest ih =>
    simp only [evict]
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    · exact ih b.cursor

theorem evict_sorted (cfg : Config) {floor hi : Int64} {bs : List WsTopicBatch}
    (hs : StrictlyBetween floor hi bs) :
    let (floor', ring') := evict cfg floor bs
    floor ≤ floor' ∧ StrictlyBetween floor' hi ring' := by
  induction bs generalizing floor with
  | nil => exact ⟨Int64.le_refl _, hs⟩
  | cons b rest ih =>
    simp only [evict]
    split
    · exact ⟨Int64.le_refl _, hs⟩
    · have ⟨hle, hsb⟩ := ih hs.2
      exact ⟨Int64.le_trans (Int64.le_of_lt hs.1) hle, hsb⟩

theorem evict_keeps_above_floor (cfg : Config) {floor hi : Int64} {bs : List WsTopicBatch}
    (hs : StrictlyBetween floor hi bs) {b : WsTopicBatch} (hb : b ∈ bs)
    (hgt : (evict cfg floor bs).1 < b.cursor) :
    b ∈ (evict cfg floor bs).2 := by
  induction bs generalizing floor with
  | nil => cases hb
  | cons x xs ih =>
    simp only [evict] at hgt ⊢
    split at hgt
    · rename_i hcond
      simp only [hcond, ↓reduceIte]
      exact hb
    · rename_i hcond
      simp only [hcond]
      rcases List.mem_cons.mp hb with rfl | hmem
      · have ⟨hle, _⟩ := evict_sorted cfg hs.2
        have hcontr : ¬ (evict cfg b.cursor xs).1 < b.cursor := fun hlt =>
          Int64.lt_irrefl (Int64.lt_of_le_of_lt hle hlt)
        exact absurd hgt hcontr
      · exact ih hs.2 hmem hgt

/-! ### Core `Topic` theorems -/

/-- `Topic.applyPoll` always maintains both `ring.length ≤ ring_max` and
`ringBytes ring ≤ ringBytes_max`. -/
theorem ring_bounded (cfg : Config) (t : Topic) (rawBatches : List WsTopicBatch) :
    RingBounded cfg (t.applyPoll cfg rawBatches).1 := by
  unfold applyPoll RingBounded
  exact evict_bounded cfg t.floorCursor _

/-- `Topic.applyPoll` never decreases `headCursor`. -/
theorem headCursor_mono (cfg : Config) (t : Topic) (rawBatches : List WsTopicBatch) :
    t.headCursor ≤ (t.applyPoll cfg rawBatches).1.headCursor := by
  unfold applyPoll
  exact (acceptBatches_spec t.headCursor (rawBatches.take cfg.batch_max)).1

/-- `Topic.applyPoll` preserves strictly ascending cursors in `(floorCursor, headCursor]`. -/
theorem ring_sorted (cfg : Config) (t : Topic) (rawBatches : List WsTopicBatch)
    (hs : RingSorted t) :
    RingSorted (t.applyPoll cfg rawBatches).1 := by
  unfold applyPoll RingSorted at *
  have hacc := acceptBatches_spec t.headCursor (rawBatches.take cfg.batch_max)
  have hcomb : StrictlyBetween t.floorCursor
      (acceptBatches t.headCursor (rawBatches.take cfg.batch_max)).1
      (t.ring ++ (acceptBatches t.headCursor (rawBatches.take cfg.batch_max)).2) :=
    hs.append hacc.2
  exact (evict_sorted cfg hcomb).2

/-! ### `Std.HashMap` subscriber cursor theorems (`init`, `join`, `leave`, `advanceSub`) -/

theorem subCursor?_init (id k : ReqId) (initCursor : Int64) :
    (Topic.init id initCursor).subCursor? k = if k == id then some initCursor else none := by
  by_cases h : k = id
  · subst h; simp [Topic.init, subCursor?]
  · have hne : id ≠ k := Ne.symm h
    simp [Topic.init, subCursor?, h, hne]

theorem subCursor?_leave (t : Topic) (id k : ReqId) :
    (t.leave id).subCursor? k = if k == id then none else t.subCursor? k := by
  by_cases h : k = id
  · subst h; simp [leave, subCursor?]
  · have hne : id ≠ k := Ne.symm h
    simp [leave, subCursor?, h, Std.HashMap.getElem?_erase, hne]

theorem subCursor?_advanceSub_self (t : Topic) (id : ReqId) (c cur : Int64)
    (h : t.subCursor? id = some c) :
    (t.advanceSub id cur).subCursor? id = some (if c < cur then cur else c) := by
  unfold subCursor? at h
  unfold advanceSub subCursor?
  rw [h]
  dsimp only
  split
  · simp
  · exact h

theorem subCursor?_advanceSub_ne (t : Topic) {id k : ReqId} (cur : Int64) (hne : k ≠ id) :
    (t.advanceSub id cur).subCursor? k = t.subCursor? k := by
  unfold advanceSub subCursor?
  cases h : t.subs[id]? with
  | none => rfl
  | some c =>
    dsimp only
    split
    · rw [Std.HashMap.getElem?_insert]
      have hbeq : (id == k) = false := beq_false_of_ne (Ne.symm hne)
      simp [hbeq]
    · rfl

theorem advanceSub_of_none (t : Topic) (id : ReqId) (cur : Int64)
    (h : t.subCursor? id = none) :
    t.advanceSub id cur = t := by
  unfold subCursor? at h
  unfold advanceSub
  rw [h]

theorem subCursor?_join_lagged (t : Topic) (id : ReqId) (initCursor : Int64)
    (hlag : initCursor < t.floorCursor) :
    (t.join id initCursor).1.subCursor? id = none ∧
      (t.join id initCursor).2 = [.lagged id] := by
  unfold join subCursor?
  simp [hlag]

theorem subCursor?_join_ok (t : Topic) (id : ReqId) (initCursor : Int64)
    (hok : ¬ initCursor < t.floorCursor) :
    ∃ newCur, initCursor ≤ newCur ∧ (t.join id initCursor).1.subCursor? id = some newCur := by
  unfold join subCursor?
  simp only [hok, ↓reduceIte, Std.HashMap.getElem?_insert, beq_self_eq_true]
  cases hlast : (t.ring.filter (fun b => decide (initCursor < b.cursor))).getLast? with
  | none => exact ⟨initCursor, Int64.le_refl _, rfl⟩
  | some last =>
    have hmem : last ∈ t.ring.filter (fun b => decide (initCursor < b.cursor)) :=
      List.mem_of_getLast? hlast
    have hlt : initCursor < last.cursor := by simpa using (List.mem_filter.mp hmem).2
    exact ⟨last.cursor, Int64.le_of_lt hlt, rfl⟩

theorem subCursor?_join_ne (t : Topic) {id k : ReqId} (initCursor : Int64) (hne : k ≠ id) :
    (t.join id initCursor).1.subCursor? k = t.subCursor? k := by
  have hbeq : (id == k) = false := beq_false_of_ne (Ne.symm hne)
  unfold join subCursor?
  split
  · simp [Std.HashMap.getElem?_erase, hbeq]
  · simp [Std.HashMap.getElem?_insert, hbeq]

/-! ### `fanOut` lemmas for `no_duplicate_delivery`, `no_silent_drop`, and `no_duplicate_push_pairs` -/

private theorem foldr_push_eq_map_append (id : ReqId) (bs : List WsTopicBatch) (acc : List Action) :
    bs.foldr (fun b rest => Action.push id b.cursor b.frames :: rest) acc =
      (bs.map fun b => Action.push id b.cursor b.frames) ++ acc := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [ih]

private theorem toList_map_fst_nodup (m : Std.HashMap ReqId Int64) :
    (m.toList.map Prod.fst).Nodup := by
  have hdist := Std.HashMap.distinct_keys_toList (m := m)
  rw [List.Nodup, List.pairwise_map]
  exact hdist.imp fun hne heq => by simp [heq] at hne

private theorem fanOut_foldl_getElem?_of_not_mem {floor : Int64} {ring : List WsTopicBatch}
    (l : List (ReqId × Int64)) (m0 : Std.HashMap ReqId Int64) (acts0 : List Action)
    {id : ReqId} (hnotmem : id ∉ l.map Prod.fst) :
    (l.foldl (fun acc p => fanOutStep floor ring acc p.1 p.2) (m0, acts0)).1[id]? = m0[id]? := by
  induction l generalizing m0 acts0 with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, subCur⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnotmem
    simp only [List.foldl_cons]
    rcases hnext : fanOutStep floor ring (m0, acts0) k subCur with ⟨m1, acts1⟩
    rw [ih m1 acts1 hnotmem.2]
    by_cases hlag : subCur < floor
    · simp only [fanOutStep, hlag, ↓reduceIte, Prod.mk.injEq] at hnext
      rw [← hnext.1]
    · simp only [fanOutStep, hlag, ↓reduceIte, Prod.mk.injEq] at hnext
      rw [← hnext.1, Std.HashMap.getElem?_insert]
      have hbeq : (k == id) = false := beq_false_of_ne (Ne.symm hnotmem.1)
      simp [hbeq]

private theorem fanOut_foldl_acts_subset {floor : Int64} {ring : List WsTopicBatch}
    (l : List (ReqId × Int64)) (m0 : Std.HashMap ReqId Int64) (acts0 : List Action)
    {a : Action} (ha : a ∈ acts0) :
    a ∈ (l.foldl (fun acc p => fanOutStep floor ring acc p.1 p.2) (m0, acts0)).2 := by
  induction l generalizing m0 acts0 with
  | nil => exact ha
  | cons p rest ih =>
    rcases p with ⟨k, subCur⟩
    simp only [List.foldl_cons]
    rcases hnext : fanOutStep floor ring (m0, acts0) k subCur with ⟨m1, acts1⟩
    apply ih m1 acts1
    by_cases hlag : subCur < floor
    · simp only [fanOutStep, hlag, ↓reduceIte, Prod.mk.injEq] at hnext
      rw [← hnext.2]
      exact List.mem_cons_of_mem _ ha
    · simp only [fanOutStep, hlag, ↓reduceIte, foldr_push_eq_map_append, Prod.mk.injEq] at hnext
      rw [← hnext.2]
      exact List.mem_append_right _ ha

private theorem fanOut_foldl_push_mem {floor hi : Int64} {ring : List WsTopicBatch}
    (hs : StrictlyBetween floor hi ring)
    (l : List (ReqId × Int64)) (hnd : (l.map Prod.fst).Nodup)
    (m0 : Std.HashMap ReqId Int64) (acts0 : List Action)
    {id : ReqId} {c : Int64} {frames : List WebSocket.Message}
    (hpush : Action.push id c frames ∈
      (l.foldl (fun acc p => fanOutStep floor ring acc p.1 p.2) (m0, acts0)).2) :
    Action.push id c frames ∈ acts0 ∨
      ∃ oldCur newCur, (id, oldCur) ∈ l ∧ oldCur < c ∧
        (l.foldl (fun acc p => fanOutStep floor ring acc p.1 p.2) (m0, acts0)).1[id]? = some newCur ∧
        c ≤ newCur := by
  induction l generalizing m0 acts0 with
  | nil => exact Or.inl hpush
  | cons p rest ih =>
    rcases p with ⟨k, subCur⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons] at hpush ⊢
    rcases hnext : fanOutStep floor ring (m0, acts0) k subCur with ⟨m1, acts1⟩
    rw [hnext] at hpush
    rcases ih hnd.2 m1 acts1 hpush with hstep | ⟨oldCur, newCur, hmem, hlt, hget, hle⟩
    · by_cases hlag : subCur < floor
      · simp only [fanOutStep, hlag, ↓reduceIte, Prod.mk.injEq] at hnext
        rw [← hnext.2] at hstep
        rcases List.mem_cons.mp hstep with h | h
        · cases h
        · exact Or.inl h
      · simp only [fanOutStep, hlag, ↓reduceIte, foldr_push_eq_map_append, Prod.mk.injEq] at hnext
        rw [← hnext.2] at hstep
        rcases List.mem_append.mp hstep with hlocal | hold
        · rw [List.mem_map] at hlocal
          obtain ⟨b, hb, heq⟩ := hlocal
          cases heq
          have hb' := List.mem_filter.mp hb
          have hlt : subCur < b.cursor := by simpa using hb'.2
          have hfilt := hs.filter (fun x => decide (subCur < x.cursor))
          have hne : (ring.filter (fun x => decide (subCur < x.cursor))) ≠ [] :=
            List.ne_nil_of_mem hb
          cases hlast : (ring.filter (fun x => decide (subCur < x.cursor))).getLast? with
          | none =>
            exfalso
            exact hne (List.getLast?_eq_none_iff.mp hlast)
          | some last =>
            have hle : b.cursor ≤ last.cursor := hfilt.getLast_ge hb hlast
            have hget : (rest.foldl (fun acc p => fanOutStep floor ring acc p.1 p.2) (m1, acts1)).1[id]? =
                some last.cursor := by
              rw [fanOut_foldl_getElem?_of_not_mem rest m1 acts1 hnd.1, ← hnext.1]
              simp [hlast]
            exact Or.inr ⟨subCur, last.cursor, List.mem_cons_self .., hlt, hget, hle⟩
        · exact Or.inl hold
    · exact Or.inr ⟨oldCur, newCur, List.mem_cons_of_mem _ hmem, hlt, hget, hle⟩

theorem fanOut_push_mem {floor hi : Int64} {ring : List WsTopicBatch}
    (hs : StrictlyBetween floor hi ring)
    (subs : Std.HashMap ReqId Int64) {id : ReqId} {c : Int64} {frames : List WebSocket.Message}
    (hpush : Action.push id c frames ∈ (fanOut floor ring subs).2) :
    ∃ oldCur newCur, subs[id]? = some oldCur ∧ oldCur < c ∧
      (fanOut floor ring subs).1[id]? = some newCur ∧ c ≤ newCur := by
  unfold fanOut at hpush ⊢
  rw [Std.HashMap.fold_eq_foldl_toList] at hpush ⊢
  rcases fanOut_foldl_push_mem hs subs.toList (toList_map_fst_nodup subs) _ [] hpush with hnil | h
  · cases hnil
  · obtain ⟨oldCur, newCur, hmem, hlt, hget, hle⟩ := h
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some] at hmem
    exact ⟨oldCur, newCur, hmem, hlt, hget, hle⟩

private theorem fanOut_foldl_no_silent_drop {floor : Int64} {ring : List WsTopicBatch}
    (l : List (ReqId × Int64)) (m0 : Std.HashMap ReqId Int64) (acts0 : List Action)
    {id : ReqId} {oldCur : Int64}
    (hmem : (id, oldCur) ∈ l)
    (hnolag : Action.lagged id ∉
      (l.foldl (fun acc p => fanOutStep floor ring acc p.1 p.2) (m0, acts0)).2) :
    ¬ oldCur < floor ∧
      ∀ b ∈ ring, oldCur < b.cursor →
        Action.push id b.cursor b.frames ∈
          (l.foldl (fun acc p => fanOutStep floor ring acc p.1 p.2) (m0, acts0)).2 := by
  induction l generalizing m0 acts0 with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨k, subCur⟩
    simp only [List.foldl_cons] at hnolag ⊢
    rcases List.mem_cons.mp hmem with heq | hrest
    · cases heq
      by_cases hlag : oldCur < floor
      · exfalso
        apply hnolag
        have hstep : Action.lagged id ∈ (fanOutStep floor ring (m0, acts0) id oldCur).2 := by
          simp [fanOutStep, hlag]
        exact fanOut_foldl_acts_subset rest _ _ hstep
      · refine ⟨hlag, fun b hb hlt => ?_⟩
        have hstep : Action.push id b.cursor b.frames ∈ (fanOutStep floor ring (m0, acts0) id oldCur).2 := by
          simp only [fanOutStep, hlag, ↓reduceIte, foldr_push_eq_map_append]
          apply List.mem_append_left
          rw [List.mem_map]
          exact ⟨b, List.mem_filter.mpr ⟨hb, by simpa using hlt⟩, rfl⟩
        exact fanOut_foldl_acts_subset rest _ _ hstep
    · exact ih _ _ hrest hnolag

theorem fanOut_no_silent_drop {floor : Int64} {ring : List WsTopicBatch}
    (subs : Std.HashMap ReqId Int64) {id : ReqId} {oldCur : Int64}
    (hmem : subs[id]? = some oldCur)
    (hnolag : Action.lagged id ∉ (fanOut floor ring subs).2) :
    ¬ oldCur < floor ∧
      ∀ b ∈ ring, oldCur < b.cursor → Action.push id b.cursor b.frames ∈ (fanOut floor ring subs).2 := by
  unfold fanOut at hnolag ⊢
  rw [Std.HashMap.fold_eq_foldl_toList] at hnolag ⊢
  have hmem' : (id, oldCur) ∈ subs.toList :=
    Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hmem
  exact fanOut_foldl_no_silent_drop subs.toList _ [] hmem' hnolag

/-- **No duplicate delivery**: every `.push id c frames` emitted by `Topic.applyPoll` has
`oldCur < c` for a subscriber `t.subs[id]? = some oldCur`, and advances that subscriber's cursor
in the resulting topic to `newCur ≥ c` (strictly above `oldCur`). -/
theorem no_duplicate_delivery (cfg : Config) (t : Topic) (rawBatches : List WsTopicBatch)
    (hs : RingSorted t) {id : ReqId} {c : Int64} {frames : List WebSocket.Message}
    (hpush : Action.push id c frames ∈ (t.applyPoll cfg rawBatches).2) :
    ∃ oldCur newCur, t.subs[id]? = some oldCur ∧ oldCur < c ∧
      (t.applyPoll cfg rawBatches).1.subs[id]? = some newCur ∧ c ≤ newCur := by
  have hsorted' : RingSorted (t.applyPoll cfg rawBatches).1 := ring_sorted cfg t rawBatches hs
  unfold applyPoll at hpush ⊢
  exact fanOut_push_mem hsorted' t.subs hpush

/-- **No silent drop**: if `t.subs[id]? = some oldCur` and `Topic.applyPoll` does not emit
`.lagged id`, then for every accepted batch `b` (in
`(acceptBatches t.headCursor (rawBatches.take cfg.batch_max)).2`) with `oldCur < b.cursor`,
`Action.push id b.cursor b.frames` is emitted. -/
theorem no_silent_drop (cfg : Config) (t : Topic) (rawBatches : List WsTopicBatch)
    (hs : RingSorted t) {id : ReqId} {oldCur : Int64}
    (hmem : t.subs[id]? = some oldCur)
    (hnolag : Action.lagged id ∉ (t.applyPoll cfg rawBatches).2)
    {b : WsTopicBatch}
    (hb : b ∈ (acceptBatches t.headCursor (rawBatches.take cfg.batch_max)).2)
    (hlt : oldCur < b.cursor) :
    Action.push id b.cursor b.frames ∈ (t.applyPoll cfg rawBatches).2 := by
  unfold applyPoll at hnolag ⊢
  have ⟨hnotlt, hsend⟩ := fanOut_no_silent_drop t.subs hmem hnolag
  have hacc := acceptBatches_spec t.headCursor (rawBatches.take cfg.batch_max)
  have hcomb : StrictlyBetween t.floorCursor
      (acceptBatches t.headCursor (rawBatches.take cfg.batch_max)).1
      (t.ring ++ (acceptBatches t.headCursor (rawBatches.take cfg.batch_max)).2) :=
    hs.append hacc.2
  have hfloor_le : (evict cfg t.floorCursor
      (t.ring ++ (acceptBatches t.headCursor (rawBatches.take cfg.batch_max)).2)).1 ≤ oldCur :=
    Int64.not_lt.mp hnotlt
  have hgt : (evict cfg t.floorCursor
      (t.ring ++ (acceptBatches t.headCursor (rawBatches.take cfg.batch_max)).2)).1 < b.cursor :=
    Int64.lt_of_le_of_lt hfloor_le hlt
  have hkept := evict_keeps_above_floor cfg hcomb (List.mem_append_right _ hb) hgt
  exact hsend b hkept hlt

/-! ### Unique `(subscriber, cursor)` push pairs -/

/-- All `(subscriber, cursor)` pairs emitted as `.push` actions. -/
def pushedPairs (acts : List Action) : List (ReqId × Int64) :=
  acts.filterMap fun
    | .push k c _ => some (k, c)
    | .lagged _ | .full _ => none

@[simp] theorem pushedPairs_nil : pushedPairs [] = [] := rfl
@[simp] theorem pushedPairs_cons_lagged (id : ReqId) (rest : List Action) :
    pushedPairs (Action.lagged id :: rest) = pushedPairs rest := rfl
@[simp] theorem pushedPairs_append (a b : List Action) :
    pushedPairs (a ++ b) = pushedPairs a ++ pushedPairs b := by
  simp [pushedPairs, List.filterMap_append]

private theorem cursors_nodup {lo hi : Int64} {bs : List WsTopicBatch}
    (hs : StrictlyBetween lo hi bs) : (bs.map (·.cursor)).Nodup := by
  induction bs generalizing lo with
  | nil => simp
  | cons b rest ih =>
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hs.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨x, hx, heq⟩ := hmem
    have hlt := hs.2.mem_gt hx
    rw [heq] at hlt
    exact Int64.lt_irrefl hlt

private theorem pushedPairs_map_push (id : ReqId) (bs : List WsTopicBatch) :
    pushedPairs (bs.map fun b => Action.push id b.cursor b.frames) =
      bs.map fun b => (id, b.cursor) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [pushedPairs, List.map_cons, List.filterMap_cons] at ih ⊢
    exact congrArg _ ih

private theorem fanOut_foldl_pushedPairs_nodup {floor hi : Int64} {ring : List WsTopicBatch}
    (hs : StrictlyBetween floor hi ring)
    (l : List (ReqId × Int64)) (hnd : (l.map Prod.fst).Nodup)
    (m0 : Std.HashMap ReqId Int64) (acts0 : List Action)
    (hacts : (pushedPairs acts0).Nodup)
    (hdisj : ∀ k c, (k, c) ∈ pushedPairs acts0 → k ∉ l.map Prod.fst) :
    (pushedPairs (l.foldl (fun acc p => fanOutStep floor ring acc p.1 p.2) (m0, acts0)).2).Nodup := by
  induction l generalizing m0 acts0 with
  | nil => exact hacts
  | cons p rest ih =>
    rcases p with ⟨id, subCur⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons, fanOutStep]
    split
    · apply ih hnd.2 m0 _
      · simpa using hacts
      · intro k c hmem hrest
        simp only [pushedPairs_cons_lagged] at hmem
        exact hdisj k c hmem (List.mem_cons_of_mem _ hrest)
    · rw [foldr_push_eq_map_append]
      apply ih hnd.2 _ _
      · rw [pushedPairs_append, pushedPairs_map_push, List.nodup_append]
        refine ⟨?_, hacts, ?_⟩
        · have hfilt := cursors_nodup (hs.filter (fun b => decide (subCur < b.cursor)))
          have hmap : ((ring.filter (fun b => decide (subCur < b.cursor))).map fun b => (id, b.cursor)) =
              ((ring.filter (fun b => decide (subCur < b.cursor))).map (·.cursor)).map (fun c => (id, c)) := by
            rw [List.map_map]; rfl
          rw [hmap]
          exact List.pairwise_map.mpr (hfilt.imp fun hne heq => hne (Prod.mk.inj heq).2)
        · intro a ha b hb heq
          subst heq
          rw [List.mem_map] at ha
          obtain ⟨x, _, rfl⟩ := ha
          exact hdisj id x.cursor hb (List.mem_cons_self ..)
      · intro k c hmem hrest
        rw [pushedPairs_append, pushedPairs_map_push, List.mem_append] at hmem
        rcases hmem with hlocal | hold
        · rw [List.mem_map] at hlocal
          obtain ⟨x, _, heq⟩ := hlocal
          cases heq
          exact hnd.1 hrest
        · exact hdisj k c hold (List.mem_cons_of_mem _ hrest)

private theorem fanOut_pushedPairs_nodup {floor hi : Int64} {ring : List WsTopicBatch}
    (hs : StrictlyBetween floor hi ring) (subs : Std.HashMap ReqId Int64) :
    (pushedPairs (fanOut floor ring subs).2).Nodup := by
  unfold fanOut
  rw [Std.HashMap.fold_eq_foldl_toList]
  exact fanOut_foldl_pushedPairs_nodup hs subs.toList (toList_map_fst_nodup subs) _ []
    (by simp) (by simp)

/-- **Unique `(subscriber, cursor)` delivery**: under `RingSorted t`, `Topic.applyPoll` never
emits two `.push` actions with the same `(subscriber, cursor)` pair (subscriber key uniqueness is
enforced structurally by `Std.HashMap`). -/
theorem no_duplicate_push_pairs (cfg : Config) (t : Topic) (rawBatches : List WsTopicBatch)
    (hs : RingSorted t) :
    (pushedPairs (t.applyPoll cfg rawBatches).2).Nodup := by
  have hsorted' : RingSorted (t.applyPoll cfg rawBatches).1 := ring_sorted cfg t rawBatches hs
  unfold applyPoll at hsorted' ⊢
  exact fanOut_pushedPairs_nodup hsorted' t.subs

end Topic

/-! ### `Hub` theorems: `topics_bounded` and `leave_last_erases` -/

namespace Hub

theorem eraseTopic_length_le (key : TopicKey) (ts : List (TopicKey × Topic)) :
    (eraseTopic key ts).length ≤ ts.length := by
  induction ts with
  | nil => simp [eraseTopic]
  | cons p rest ih =>
    rcases p with ⟨k, t⟩
    simp only [eraseTopic]
    split
    · exact Nat.le_succ_of_le ih
    · simp only [List.length_cons]
      exact Nat.succ_le_succ ih

theorem upsertTopic_length_of_mem {key : TopicKey} {t : Topic} {ts : List (TopicKey × Topic)}
    (h : (ts.find? (fun p => p.1 == key)).isSome = true) :
    (upsertTopic key t ts).length = ts.length := by
  induction ts with
  | nil => simp at h
  | cons p rest ih =>
    rcases p with ⟨k, old⟩
    simp only [upsertTopic, List.find?_cons] at h ⊢
    cases hk : (k == key)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      simp only [hk] at h
      exact congrArg Nat.succ (ih h)
    · simp

theorem eraseTopic_find?_none (key : TopicKey) (ts : List (TopicKey × Topic)) :
    ((eraseTopic key ts).find? (fun p => p.1 == key)) = none := by
  induction ts with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, old⟩
    simp only [eraseTopic]
    cases hk : (k == key)
    · simp [hk, ih]
    · simp [ih]

/-- **Topics bounded**: `Hub.join` preserves `h.topics.length ≤ cfg.topics_max`. -/
theorem topics_bounded (cfg : Config) (h : Hub) (key : TopicKey) (id : ReqId) (initCursor : Int64)
    (hb : h.topics.length ≤ cfg.topics_max) :
    (h.join cfg key id initCursor).1.topics.length ≤ cfg.topics_max := by
  unfold join topic?
  cases hfind : h.topics.find? (fun p => p.1 == key) with
  | none =>
    simp only [Option.map_none]
    split
    · exact hb
    · rename_i hlt
      simp only [List.length_cons]
      omega
  | some p =>
    simp only [Option.map_some]
    split
    · exact Nat.le_trans (eraseTopic_length_le key h.topics) hb
    · have hisSome : (h.topics.find? (fun p => p.1 == key)).isSome = true := by simp [hfind]
      rw [upsertTopic_length_of_mem hisSome]
      exact hb

/-- `Hub.leave` preserves `h.topics.length ≤ cfg.topics_max`. -/
theorem leave_topics_bounded (cfg : Config) (h : Hub) (key : TopicKey) (id : ReqId)
    (hb : h.topics.length ≤ cfg.topics_max) :
    (h.leave key id).1.topics.length ≤ cfg.topics_max := by
  unfold leave topic?
  cases hfind : h.topics.find? (fun p => p.1 == key) with
  | none => exact hb
  | some p =>
    simp only [Option.map_some]
    split
    · exact Nat.le_trans (eraseTopic_length_le key h.topics) hb
    · have hisSome : (h.topics.find? (fun p => p.1 == key)).isSome = true := by simp [hfind]
      rw [upsertTopic_length_of_mem hisSome]
      exact hb

/-- `Hub.applyPoll` preserves `h.topics.length ≤ cfg.topics_max`. -/
theorem applyPoll_topics_bounded (cfg : Config) (h : Hub) (key : TopicKey)
    (rawBatches : List WsTopicBatch) (hb : h.topics.length ≤ cfg.topics_max) :
    (h.applyPoll cfg key rawBatches).1.topics.length ≤ cfg.topics_max := by
  unfold applyPoll topic?
  cases hfind : h.topics.find? (fun p => p.1 == key) with
  | none => exact hb
  | some p =>
    simp only [Option.map_some]
    split
    · exact Nat.le_trans (eraseTopic_length_le key h.topics) hb
    · have hisSome : (h.topics.find? (fun p => p.1 == key)).isSome = true := by simp [hfind]
      rw [upsertTopic_length_of_mem hisSome]
      exact hb

/-- **Last subscriber cleanup**: when `id` is the only subscriber on topic `key`, `Hub.leave`
erases `key` from the hub and reports `erased = true`. -/
theorem leave_last_erases (h : Hub) (key : TopicKey) (t : Topic) (id : ReqId)
    (hfind : h.topic? key = some t) (honly : t.subs.size = 1) (hmem : id ∈ t.subs) :
    (h.leave key id).2 = true ∧ (h.leave key id).1.topic? key = none := by
  unfold leave
  rw [hfind]
  have hempty : (t.subs.erase id).isEmpty = true := by
    rw [Std.HashMap.isEmpty_eq_size_eq_zero, Std.HashMap.size_erase]
    simp [hmem, honly]
  simp only [Topic.leave, hempty, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  unfold topic?
  simp [eraseTopic_find?_none]

end Hub

/-! ### `ChangeQueue` and `ChangeHub` soundness -/

namespace ChangeQueue

/-- `ChangeQueue.push` preserves `Bounded cap`. -/
theorem push_bounded (cap : Nat) (q : ChangeQueue) (h : Db.Heard) (hb : q.Bounded cap) :
    (q.push cap h).Bounded cap := by
  cases q with
  | lost => simp [push, Bounded]
  | ready cur =>
    cases h with
    | lost _ => simp [push, Bounded]
    | commit _ cs =>
      unfold push
      split
      · next hle =>
        simp only [Bounded, List.length_append]
        exact hle
      · simp [Bounded]

/-- `.lost` is sticky: pushing any announcement onto `.lost` stays `.lost`. -/
@[simp] theorem push_lost_sticky (cap : Nat) (h : Db.Heard) :
    ChangeQueue.lost.push cap h = .lost := rfl

/-- Any `Db.Heard.lost` event fails closed to `.lost`. -/
@[simp] theorem push_heard_lost (cap : Nat) (q : ChangeQueue) (v : Db.Version) :
    q.push cap (.lost v) = .lost := by
  cases q <;> rfl

/-- Pushing a commit whose combined length exceeds `cap` fails closed to `.lost`. -/
theorem push_over_lost (cap : Nat) (cur : List Db.Change) (v : Db.Version) (cs : List Db.Change)
    (hover : cur.length + cs.length > cap) :
    (ChangeQueue.ready cur).push cap (.commit v cs) = .lost := by
  have hnot : ¬ (cur.length + cs.length ≤ cap) := by omega
  simp [push, hnot]

/-- Pushing a commit within `cap` preserves every previously queued and newly committed change
in order. -/
theorem push_commit_mem (cap : Nat) (cur : List Db.Change) (v : Db.Version) (cs : List Db.Change)
    (hle : cur.length + cs.length ≤ cap) :
    (ChangeQueue.ready cur).push cap (.commit v cs) = .ready (cur ++ cs) := by
  simp [push, hle]

end ChangeQueue

namespace ChangeHub

private theorem upsertTopic_length_of_mem {key : TopicKey} {t : ChangeTopic}
    {ts : List (TopicKey × ChangeTopic)}
    (hmem : (ts.find? (fun p => p.1 == key)).isSome = true) :
    (upsertTopic key t ts).length = ts.length := by
  induction ts with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨k, old⟩
    simp only [upsertTopic, List.find?_cons] at hmem ⊢
    cases hk : (k == key)
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hmem ⊢
      exact congrArg (· + 1) (ih hmem)
    · simp

private theorem eraseTopic_length_le (key : TopicKey) (ts : List (TopicKey × ChangeTopic)) :
    (eraseTopic key ts).length ≤ ts.length := by
  induction ts with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    rcases hd with ⟨k, old⟩
    simp only [eraseTopic]
    split
    · exact Nat.le_trans ih (Nat.le_succ _)
    · simp only [List.length_cons]; omega

private theorem eraseTopic_find?_none (key : TopicKey) (ts : List (TopicKey × ChangeTopic)) :
    (eraseTopic key ts).find? (fun p => p.1 == key) = none := by
  induction ts with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, old⟩
    simp only [eraseTopic]
    cases hk : (k == key)
    · simp [hk, ih]
    · simp [ih]

/-- `ChangeHub.join` preserves `h.topics.length ≤ cfg.topics_max`. -/
theorem join_topics_bounded (cfg : Config) (h : ChangeHub) (key : TopicKey) (id : ReqId)
    (hb : h.topics.length ≤ cfg.topics_max) :
    (h.join cfg key id).1.topics.length ≤ cfg.topics_max := by
  unfold join topic?
  cases hfind : h.topics.find? (fun p => p.1 == key) with
  | none =>
    simp only [Option.map_none]
    split
    · exact hb
    · next hnot =>
      simp only [List.length_cons]
      omega
  | some p =>
    simp only [Option.map_some]
    have hisSome : (h.topics.find? (fun p => p.1 == key)).isSome = true := by simp [hfind]
    rw [upsertTopic_length_of_mem hisSome]
    exact hb

/-- `ChangeHub.leave` preserves `h.topics.length ≤ cfg.topics_max`. -/
theorem leave_topics_bounded (cfg : Config) (h : ChangeHub) (key : TopicKey) (id : ReqId)
    (hb : h.topics.length ≤ cfg.topics_max) :
    (h.leave key id).1.topics.length ≤ cfg.topics_max := by
  unfold leave topic?
  cases hfind : h.topics.find? (fun p => p.1 == key) with
  | none => exact hb
  | some p =>
    simp only [Option.map_some]
    split
    · exact Nat.le_trans (eraseTopic_length_le key h.topics) hb
    · have hisSome : (h.topics.find? (fun p => p.1 == key)).isSome = true := by simp [hfind]
      rw [upsertTopic_length_of_mem hisSome]
      exact hb

/-- `ChangeHub.pushAll` preserves `h.topics.length ≤ cfg.topics_max`. -/
theorem pushAll_topics_bounded (cfg : Config) (h : ChangeHub) (heard : Db.Heard)
    (hb : h.topics.length ≤ cfg.topics_max) :
    (h.pushAll cfg heard).topics.length ≤ cfg.topics_max := by
  simp [pushAll, hb]

/-- Leaving the last subscriber on `key` erases `key` from the hub and reports `erased = true`. -/
theorem leave_last_erases (h : ChangeHub) (key : TopicKey) (t : ChangeTopic) (id : ReqId)
    (hfind : h.topic? key = some t) (honly : t.subs.size = 1) (hmem : id ∈ t.subs) :
    (h.leave key id).2 = true ∧ (h.leave key id).1.topic? key = none := by
  unfold leave
  rw [hfind]
  have hempty : (t.subs.erase id).isEmpty = true := by
    rw [Std.HashMap.isEmpty_eq_size_eq_zero, Std.HashMap.size_erase]
    simp [hmem, honly]
  simp only [hempty, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  unfold topic?
  simp [eraseTopic_find?_none]

end ChangeHub

end Lanes.Http.WsTopic
