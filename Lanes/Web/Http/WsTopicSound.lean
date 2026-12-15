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

/-! ### `fanOut` lemmas for `no_duplicate_delivery` and `no_silent_drop` -/

theorem fanOut_push_mem {floor hi : Int64} {ring : List WsTopicBatch}
    (hs : StrictlyBetween floor hi ring)
    (subs : List (ReqId × Int64)) {id : ReqId} {c : Int64} {frames : List WebSocket.Message}
    (hpush : Action.push id c frames ∈ (fanOut floor ring subs).2) :
    ∃ oldCur newCur, (id, oldCur) ∈ subs ∧ oldCur < c ∧
      (id, newCur) ∈ (fanOut floor ring subs).1 ∧ c ≤ newCur := by
  induction subs with
  | nil => simp [fanOut] at hpush
  | cons p rest ih =>
    rcases p with ⟨k, subCur⟩
    simp only [fanOut] at hpush ⊢
    split at hpush
    · rename_i hlag
      simp only [hlag, ↓reduceIte]
      rcases List.mem_cons.mp hpush with h | h
      · cases h
      · obtain ⟨oldCur, newCur, hmem, hlt, hmem', hle⟩ := ih h
        exact ⟨oldCur, newCur, List.mem_cons_of_mem _ hmem, hlt, hmem', hle⟩
    · rename_i hok
      simp only [hok, ↓reduceIte]
      rcases List.mem_append.mp hpush with hlocal | hrest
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
          exact ⟨subCur, last.cursor, List.mem_cons_self .., hlt,
            by simp, hle⟩
      · obtain ⟨oldCur, newCur, hmem, hlt, hmem', hle⟩ := ih hrest
        exact ⟨oldCur, newCur, List.mem_cons_of_mem _ hmem, hlt,
          List.mem_cons_of_mem _ hmem', hle⟩

theorem fanOut_no_silent_drop {floor : Int64} {ring : List WsTopicBatch}
    (subs : List (ReqId × Int64)) {id : ReqId} {oldCur : Int64}
    (hmem : (id, oldCur) ∈ subs)
    (hnolag : Action.lagged id ∉ (fanOut floor ring subs).2) :
    ¬ oldCur < floor ∧
      ∀ b ∈ ring, oldCur < b.cursor → Action.push id b.cursor b.frames ∈ (fanOut floor ring subs).2 := by
  induction subs with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨k, subCur⟩
    simp only [fanOut] at hnolag ⊢
    rcases List.mem_cons.mp hmem with heq | hrest
    · cases heq
      split at hnolag
      · exfalso; exact hnolag (List.mem_cons_self ..)
      · rename_i hok
        refine ⟨hok, fun b hb hlt => ?_⟩
        simp only [hok, ↓reduceIte]
        apply List.mem_append_left
        rw [List.mem_map]
        exact ⟨b, List.mem_filter.mpr ⟨hb, by simpa using hlt⟩, rfl⟩
    · split at hnolag
      · rename_i hlag
        simp only [hlag, ↓reduceIte]
        have hnolag' : Action.lagged id ∉ (fanOut floor ring rest).2 :=
          fun h => hnolag (List.mem_cons_of_mem _ h)
        have ⟨h1, h2⟩ := ih hrest hnolag'
        exact ⟨h1, fun b hb hlt => List.mem_cons_of_mem _ (h2 b hb hlt)⟩
      · rename_i hok
        simp only [hok, ↓reduceIte]
        have hnolag' : Action.lagged id ∉ (fanOut floor ring rest).2 :=
          fun h => hnolag (List.mem_append_right _ h)
        have ⟨h1, h2⟩ := ih hrest hnolag'
        exact ⟨h1, fun b hb hlt => List.mem_append_right _ (h2 b hb hlt)⟩

/-- **No duplicate delivery**: every `.push id c frames` emitted by `Topic.applyPoll` has
`oldCur < c` for a subscriber `(id, oldCur) ∈ t.subs`, and advances that subscriber's cursor
in the resulting topic to `newCur ≥ c` (strictly above `oldCur`). -/
theorem no_duplicate_delivery (cfg : Config) (t : Topic) (rawBatches : List WsTopicBatch)
    (hs : RingSorted t) {id : ReqId} {c : Int64} {frames : List WebSocket.Message}
    (hpush : Action.push id c frames ∈ (t.applyPoll cfg rawBatches).2) :
    ∃ oldCur newCur, (id, oldCur) ∈ t.subs ∧ oldCur < c ∧
      (id, newCur) ∈ (t.applyPoll cfg rawBatches).1.subs ∧ c ≤ newCur := by
  have hsorted' : RingSorted (t.applyPoll cfg rawBatches).1 := ring_sorted cfg t rawBatches hs
  unfold applyPoll at hpush ⊢
  exact fanOut_push_mem hsorted' t.subs hpush

/-- **No silent drop**: if `(id, oldCur) ∈ t.subs` and `Topic.applyPoll` does not emit `.lagged id`,
then for every accepted batch `b` (in `(acceptBatches t.headCursor (rawBatches.take cfg.batch_max)).2`)
with `oldCur < b.cursor`, `Action.push id b.cursor b.frames` is emitted. -/
theorem no_silent_drop (cfg : Config) (t : Topic) (rawBatches : List WsTopicBatch)
    (hs : RingSorted t) {id : ReqId} {oldCur : Int64}
    (hmem : (id, oldCur) ∈ t.subs)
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

/-! ### Subscriber uniqueness (`SubsNodup`) and unique `(subscriber, cursor)` push pairs -/

/-- Subscriber uniqueness invariant: each `ReqId` appears at most once in `t.subs`. -/
def SubsNodup (t : Topic) : Prop :=
  (t.subs.map Prod.fst).Nodup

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

private theorem mem_eraseSub_fst {id k : ReqId} {subs : List (ReqId × Int64)}
    (h : k ∈ (eraseSub id subs).map Prod.fst) : k ∈ subs.map Prod.fst ∧ k ≠ id := by
  induction subs with
  | nil => simp [eraseSub] at h
  | cons p rest ih =>
    rcases p with ⟨x, c⟩
    simp only [eraseSub] at h
    split at h
    · rename_i heq
      have ⟨hm, hne⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hne⟩
    · rename_i hne
      simp only [List.map_cons, List.mem_cons] at h ⊢
      rcases h with rfl | hrest
      · exact ⟨Or.inl rfl, by simpa using hne⟩
      · have ⟨hm, hne'⟩ := ih hrest
        exact ⟨Or.inr hm, hne'⟩

private theorem eraseSub_nodup (id : ReqId) {subs : List (ReqId × Int64)}
    (h : (subs.map Prod.fst).Nodup) : ((eraseSub id subs).map Prod.fst).Nodup := by
  induction subs with
  | nil => simp [eraseSub]
  | cons p rest ih =>
    rcases p with ⟨x, c⟩
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [eraseSub]
    split
    · exact ih h.2
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => h.1 (mem_eraseSub_fst hm).1, ih h.2⟩

private theorem mem_upsertSub_fst {id k : ReqId} {cur : Int64} {subs : List (ReqId × Int64)}
    (h : k ∈ (upsertSub id cur subs).map Prod.fst) : k = id ∨ k ∈ subs.map Prod.fst := by
  induction subs with
  | nil =>
    simp [upsertSub] at h
    exact Or.inl h
  | cons p rest ih =>
    rcases p with ⟨x, c⟩
    simp only [upsertSub] at h
    split at h
    · exact Or.inr h
    · simp only [List.map_cons, List.mem_cons] at h ⊢
      rcases h with rfl | hrest
      · exact Or.inr (Or.inl rfl)
      · rcases ih hrest with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hm)

private theorem upsertSub_nodup (id : ReqId) (cur : Int64) {subs : List (ReqId × Int64)}
    (h : (subs.map Prod.fst).Nodup) : ((upsertSub id cur subs).map Prod.fst).Nodup := by
  induction subs with
  | nil => simp [upsertSub]
  | cons p rest ih =>
    rcases p with ⟨x, c⟩
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [upsertSub]
    split
    · simp only [List.map_cons, List.nodup_cons]
      exact h
    · rename_i hne
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih h.2⟩
      rcases mem_upsertSub_fst hm with heq | hmem
      · exact hne (by simpa using heq)
      · exact h.1 hmem

private theorem advanceSubList_map_fst (id : ReqId) (cur : Int64) (subs : List (ReqId × Int64)) :
    (advanceSubList id cur subs).map Prod.fst = subs.map Prod.fst := by
  induction subs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, c⟩
    simp only [advanceSubList]
    split <;> simp [ih]

private theorem mem_fanOut_subs_fst {floor : Int64} {ring : List WsTopicBatch}
    {subs : List (ReqId × Int64)} {k : ReqId}
    (h : k ∈ (fanOut floor ring subs).1.map Prod.fst) : k ∈ subs.map Prod.fst := by
  induction subs with
  | nil => simp [fanOut] at h
  | cons p rest ih =>
    rcases p with ⟨x, c⟩
    simp only [fanOut] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · simp only [List.map_cons, List.mem_cons] at h ⊢
      rcases h with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (ih hrest)

private theorem fanOut_subs_nodup (floor : Int64) (ring : List WsTopicBatch)
    {subs : List (ReqId × Int64)} (h : (subs.map Prod.fst).Nodup) :
    ((fanOut floor ring subs).1.map Prod.fst).Nodup := by
  induction subs with
  | nil => simp [fanOut]
  | cons p rest ih =>
    rcases p with ⟨x, c⟩
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [fanOut]
    split
    · exact ih h.2
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => h.1 (mem_fanOut_subs_fst hm), ih h.2⟩

theorem init_subsNodup (id : ReqId) (initCursor : Int64) :
    SubsNodup (Topic.init id initCursor) := by
  simp [SubsNodup, Topic.init]

theorem join_subsNodup (t : Topic) (id : ReqId) (initCursor : Int64) (h : SubsNodup t) :
    SubsNodup (t.join id initCursor).1 := by
  unfold join SubsNodup at *
  split
  · exact eraseSub_nodup id h
  · exact upsertSub_nodup id _ h

theorem leave_subsNodup (t : Topic) (id : ReqId) (h : SubsNodup t) :
    SubsNodup (t.leave id) :=
  eraseSub_nodup id h

theorem advanceSub_subsNodup (t : Topic) (id : ReqId) (cur : Int64) (h : SubsNodup t) :
    SubsNodup (t.advanceSub id cur) := by
  unfold advanceSub SubsNodup at *
  rw [advanceSubList_map_fst]
  exact h

theorem applyPoll_subsNodup (cfg : Config) (t : Topic) (rawBatches : List WsTopicBatch)
    (h : SubsNodup t) :
    SubsNodup (t.applyPoll cfg rawBatches).1 := by
  unfold applyPoll SubsNodup at *
  exact fanOut_subs_nodup _ _ h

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

private theorem mem_fanOut_pushedPairs_fst {floor : Int64} {ring : List WsTopicBatch}
    {subs : List (ReqId × Int64)} {k : ReqId} {c : Int64}
    (h : (k, c) ∈ pushedPairs (fanOut floor ring subs).2) : k ∈ subs.map Prod.fst := by
  induction subs with
  | nil => simp [fanOut] at h
  | cons p rest ih =>
    rcases p with ⟨x, subCur⟩
    simp only [fanOut] at h
    split at h
    · simp only [pushedPairs_cons_lagged] at h
      exact List.mem_cons_of_mem _ (ih h)
    · simp only [pushedPairs_append, pushedPairs_map_push, List.mem_append, List.mem_map] at h
      rcases h with ⟨b, _, heq⟩ | hrest
      · cases heq
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hrest)

private theorem fanOut_pushedPairs_nodup {floor hi : Int64} {ring : List WsTopicBatch}
    (hs : StrictlyBetween floor hi ring) {subs : List (ReqId × Int64)}
    (hnd : (subs.map Prod.fst).Nodup) :
    (pushedPairs (fanOut floor ring subs).2).Nodup := by
  induction subs with
  | nil => simp [fanOut]
  | cons p rest ih =>
    rcases p with ⟨id, subCur⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [fanOut]
    split
    · simp only [pushedPairs_cons_lagged]
      exact ih hnd.2
    · simp only [pushedPairs_append, pushedPairs_map_push]
      rw [List.nodup_append]
      refine ⟨?_, ih hnd.2, ?_⟩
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
        exact hnd.1 (mem_fanOut_pushedPairs_fst hb)

/-- **Unique `(subscriber, cursor)` delivery**: under `RingSorted t` and `SubsNodup t`,
`Topic.applyPoll` never emits two `.push` actions with the same `(subscriber, cursor)` pair. -/
theorem no_duplicate_push_pairs (cfg : Config) (t : Topic) (rawBatches : List WsTopicBatch)
    (hs : RingSorted t) (hnd : SubsNodup t) :
    (pushedPairs (t.applyPoll cfg rawBatches).2).Nodup := by
  have hsorted' : RingSorted (t.applyPoll cfg rawBatches).1 := ring_sorted cfg t rawBatches hs
  unfold applyPoll at hsorted' ⊢
  exact fanOut_pushedPairs_nodup hsorted' hnd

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
theorem leave_last_erases (h : Hub) (key : TopicKey) (t : Topic) (id : ReqId) (c : Int64)
    (hfind : h.topic? key = some t) (honly : t.subs = [(id, c)]) :
    (h.leave key id).2 = true ∧ (h.leave key id).1.topic? key = none := by
  unfold leave
  rw [hfind]
  simp only [Topic.leave, honly, Topic.eraseSub, beq_self_eq_true, ↓reduceIte, List.isEmpty_nil]
  refine ⟨trivial, ?_⟩
  unfold topic?
  simp [eraseTopic_find?_none]

end Hub

end Lanes.Http.WsTopic
