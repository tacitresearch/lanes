/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.LiveState

/-! Soundness of `Live.StreamTable` upsert rollback and SSE disconnect transitions. -/

@[expose] public section

namespace Lanes.Http.Live.StreamTable

open Lanes.Runtime (ReqId)
open Shell

theorem undoUpsert_other (st : StreamTable) (u : UpsertUndo) (sent : List Nat) (c : Nat)
    (h : c ≠ u.c) : (st.undoUpsert u sent).active.get? c = st.active.get? c := by
  unfold undoUpsert
  split
  · rfl
  · simp only [Std.HashMap.get?_insert]
    have : (u.c == c) = false := by simpa [beq_iff_eq] using Ne.symm h
    simp [this]

theorem upsertSub_undo_other {st st' : StreamTable} {watches_max token_s now now_s : Nat}
    {handle : String} {session : Option String} {verified : List (Nat × Watch × Nat)} {l : SubLookup}
    {sub : StatelessSub} {exp : Nat} {u : UpsertUndo} (sent : List Nat) (c : Nat)
    (hrun : st.upsertSub watches_max token_s now now_s handle session verified =
      ((l, some (sub, exp, u)), st'))
    (h : c ≠ u.c) : (st'.undoUpsert u sent).active.get? c = st.active.get? c := by
  rw [undoUpsert_other _ _ _ _ h]
  unfold upsertSub at hrun
  split at hrun
  · simp at hrun
  · rename_i c0 _
    split at hrun
    · simp at hrun
    · split at hrun
      · simp at hrun
      · split at hrun
        · simp at hrun
        · dsimp only at hrun
          split at hrun
          · simp at hrun
          · simp only [Prod.mk.injEq, Option.some.injEq] at hrun
            obtain ⟨⟨-, -, -, rfl⟩, rfl⟩ := hrun
            simp only [Std.HashMap.get?_insert]
            have : (c0 == c) = false := by simpa [beq_iff_eq] using Ne.symm h
            simp [this]

theorem undoUpsert_index (st : StreamTable) (u : UpsertUndo) (sent : List Nat) :
    (st.undoUpsert u sent).handles = st.handles ∧ (st.undoUpsert u sent).byHead = st.byHead ∧
      (st.undoUpsert u sent).gone = st.gone := by
  unfold undoUpsert
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- A stream whose socket closed is let go at once, handle and all: its connection waits in `gone`
for `.gone`. -/
theorem disconnect_releases (st : StreamTable) (headId : ReqId) (c : Nat) (slot : StreamSlot)
    (hHead : st.byHead[headId]? = some c) (hAct : st.active[c]? = some slot) :
    (st.disconnect headId).1 = some c ∧ ((st.disconnect headId).2).gone.contains c = true ∧
      ((st.disconnect headId).2).active[c]? = none ∧
      ((st.disconnect headId).2).byHead[headId]? = none ∧
      (slot.handle.all fun h => !((st.disconnect headId).2).handles.contains h) := by
  have hc : st.active.contains c = true := by simp [Std.HashMap.contains_eq_isSome_getElem?, hAct]
  simp only [disconnect, Std.HashMap.get?_eq_getElem?, hHead, hc, ↓reduceIte]
  simp only [evict, Std.HashMap.get?_eq_getElem?, hAct]
  refine ⟨trivial, by simp, by simp, ?_, ?_⟩
  · split <;> simp
  · cases slot.handle <;> simp

/-- `.gone` is sent for a connection at most once: one not active is not let go again. -/
theorem evict_absent (st : StreamTable) (c : Nat) (h : st.active[c]? = none) : st.evict c = st := by
  simp [evict, Std.HashMap.get?_eq_getElem?, h]

/-- `.gone c` sent: `c` is not waited on, the machine holds it no more, and it counts against its
client no more. -/
theorem told_releases (st : StreamTable) (c : Nat) :
    (st.told c).owners[c]? = none ∧ (st.told c).gone.contains c = false ∧
      ∀ k, st.owners[c]? = some k → (st.told c).clientConns k = st.clientConns k - 1 := by
  unfold told disown clientConns
  dsimp only
  cases hk : st.owners[c]? with
  | none => simp [hk]
  | some k =>
    refine ⟨by simp, by simp, fun k' hk' => ?_⟩
    cases hk'
    by_cases hn : st.held.getD k 0 ≤ 1
    · simp [hn]
    · simp [hn]

/-- `.gone c` has one sender: once a sender claims `c`, no other claims it until it is told or
unclaimed. -/
theorem claim_once (st : StreamTable) (c : Nat) (h : (st.claim c).1 = true) :
    ((st.claim c).2.claim c).1 = false := by
  unfold claim at h ⊢
  cases hc : st.gone[c]? with
  | none => simp [hc] at h
  | some t => cases t <;> simp [hc] at h ⊢

theorem startKey_postgres_watched_refused :
    ∃ why, startKey .postgres true false = .refused why :=
  ⟨_, rfl⟩

theorem startKey_given (choice : Db.Choice) (watched : Bool) :
    startKey choice watched true = .given := rfl

theorem evict_erases_active (st : StreamTable) (c : Nat) :
    (st.evict c).active[c]? = none := by
  cases h : st.active[c]? <;> simp [evict, Std.HashMap.get?_eq_getElem?, h]

theorem evict_marks_gone (st : StreamTable) (c : Nat) (h : (st.active[c]?).isSome = true) :
    (st.evict c).gone.contains c = true := by
  cases h' : st.active[c]? with
  | none => simp [h'] at h
  | some _ => simp [evict, Std.HashMap.get?_eq_getElem?, h']

theorem takeOut_revoked_noop (st : StreamTable) (out : Out) (slot : StreamSlot)
    (hAct : st.active[out.conn]? = some slot)
    (hRev : slot.revoked = true) :
    st.takeOut out = (none, st) := by
  unfold takeOut
  cases out <;> simp_all

theorem takeOut_absent_noop (st : StreamTable) (out : Out)
    (hAct : st.active[out.conn]? = none) :
    st.takeOut out = (none, st) := by
  unfold takeOut
  cases out <;> simp_all

/-- A stream is let in only under `conns_max` and its client's share. -/
theorem room_ok {st : StreamTable} {cfg : Db.Live.Config} {k : Client} (h : st.room cfg k = .ok) :
    st.size < cfg.conns_max ∧
      (∀ cap why, cfg.connsShare k = some (cap, why) → st.clientConns k < cap) := by
  unfold room at h
  split at h
  · cases h
  · next hfull =>
    refine ⟨by omega, fun cap why hs => ?_⟩
    rw [hs] at h
    dsimp only at h
    split at h
    · cases h
    · omega

/-- **One client cannot stop another**: a client under its share is let in whatever others hold,
while the instance is under `conns_max`. -/
theorem room_of_under {st : StreamTable} {cfg : Db.Live.Config} {k : Client}
    (hall : st.size < cfg.conns_max)
    (hk : ∀ cap why, cfg.connsShare k = some (cap, why) → st.clientConns k < cap) :
    st.room cfg k = .ok := by
  unfold room
  simp only [Nat.not_le.mpr hall, ↓reduceIte]
  cases hs : cfg.connsShare k with
  | none => rfl
  | some p =>
    obtain ⟨cap, why⟩ := p
    have := hk cap why hs
    simp [Nat.not_le.mpr this]

/-- A client at its share is answered with the limit it is at. -/
theorem room_share {st : StreamTable} {cfg : Db.Live.Config} {k : Client} {cap : Nat}
    {why : Db.Live.Limit} (hs : cfg.connsShare k = some (cap, why))
    (hall : st.size < cfg.conns_max) (hk : cap ≤ st.clientConns k) :
    st.room cfg k = .over why := by
  simp [room, Nat.not_le.mpr hall, hs, hk]

theorem createSub_bounded {st st' : StreamTable} {cfg : Db.Live.Config} {c now expires_s : Nat}
    {handle : String} {session : Option String} {k : Client} {watchMap : Std.HashMap Nat (Watch × Nat)}
    (h : st.createSub cfg c handle session k now expires_s watchMap = (.ok, st')) :
    st.size < cfg.conns_max ∧
      (∀ cap why, cfg.connsShare k = some (cap, why) → st.clientConns k < cap) ∧
      st.handles.contains handle = false ∧
      st'.handles[handle]? = some c ∧
      (st'.active[c]?).isSome = true := by
  unfold createSub at h
  split at h
  · next hroom =>
    split at h
    · cases h
    · next hfree =>
      simp only [Prod.mk.injEq, true_and] at h
      subst h
      exact ⟨(room_ok hroom).1, (room_ok hroom).2, by simpa using hfree, by simp [own], by simp [own]⟩
  · simp only [Prod.mk.injEq, reduceCtorEq, false_and] at h

theorem hydrateStateless_bounded {st st' : StreamTable} {cfg : Db.Live.Config} {c now now_s token_s : Nat}
    {sub : StatelessSub} {session : Option String} {k : Client} {headId : Option ReqId} {reg : Bool}
    (h : st.hydrateStateless cfg c sub session k now now_s token_s headId reg = (.ok, st')) :
    st.size < cfg.conns_max ∧
      (∀ cap why, cfg.connsShare k = some (cap, why) → st.clientConns k < cap) ∧
      (st'.active[c]?).isSome = true := by
  unfold hydrateStateless at h
  split at h
  · next hroom =>
    simp only [Prod.mk.injEq, true_and] at h
    subst h
    exact ⟨(room_ok hroom).1, (room_ok hroom).2, by simp [own]⟩
  · next refused hne =>
    simp only [Prod.mk.injEq] at h
    exact absurd h.1 hne

theorem closeSub_mismatch_noop (st : StreamTable) (handle : String) (session : Option String)
    (c : Nat) (slot : StreamSlot)
    (hH : st.handles[handle]? = some c) (hA : st.active[c]? = some slot)
    (hMis : slot.session ≠ session) (hNotRev : slot.revoked = false) :
    st.closeSub handle session = (none, st) := by
  have hbeq : (slot.session == session) = false := by simpa [beq_iff_eq] using hMis
  simp [closeSub, hH, hA, hbeq, hNotRev]

theorem pull_absent_finished (st : StreamTable) (c now : Nat) (now_s? : Option Nat)
    (session : Option String) (headId : Option ReqId) (h : st.active[c]? = none) :
    st.pull c now now_s? session headId = (.finished, st) := by
  simp [pull, h]

theorem pull_revoked_expired (st : StreamTable) (c now : Nat) (now_s? : Option Nat)
    (session : Option String) (headId : Option ReqId) (slot : StreamSlot)
    (hA : st.active[c]? = some slot) (hOwn : slot.headId = headId) (hRev : slot.revoked = true) :
    st.pull c now now_s? session headId = (.expired, st.evict c) := by
  simp [pull, hA, hOwn, hRev]

/-- A pull that names a connection another stream is attached to, as any client can in
`Last-Event-ID`, is answered `finished` and changes nothing: it reads no event of that
connection, does not take it over and does not evict it. -/
theorem pull_foreign_finished (st : StreamTable) (c now : Nat) (now_s? : Option Nat)
    (session : Option String) (headId : Option ReqId) (slot : StreamSlot)
    (hA : st.active[c]? = some slot) (hOther : slot.headId ≠ headId) :
    st.pull c now now_s? session headId = (.finished, st) := by
  have hne : (slot.headId != headId) = true := by simpa [bne_iff_ne] using hOther
  simp [pull, hA, hne]

theorem pull_mismatch_denied (st : StreamTable) (c now : Nat) (now_s? : Option Nat)
    (session : Option String) (headId : Option ReqId) (slot : StreamSlot)
    (hA : st.active[c]? = some slot) (hOwn : slot.headId = headId) (hNotRev : slot.revoked = false)
    (hMis : session ≠ slot.session) :
    st.pull c now now_s? session headId = (.denied, st.evict c) := by
  have hne : (session != slot.session) = true := by simpa [bne_iff_ne] using hMis
  simp [pull, hA, hOwn, hNotRev, hne]

end Lanes.Http.Live.StreamTable

/-! ### Lease min-heap ordering and watch expiry bounds -/

namespace Lanes.Http.Live.Shell

/-- Min-heap invariant on `(dueAt, connId)` pairs: every non-root node's due time is at least its
parent's. -/
def HeapOrdered (h : Array (Nat × Nat)) : Prop :=
  ∀ i (hi : i < h.size), 0 < i → (h[(i - 1) / 2]'(by omega)).1 ≤ (h[i]).1

theorem HeapOrdered.empty : HeapOrdered #[] := by
  intro i hi; simp at hi

/-- The root of a non-empty min-heap is minimal across all entries. -/
theorem HeapOrdered.min_le {h : Array (Nat × Nat)} (ho : HeapOrdered h) (hpos : 0 < h.size)
    (i : Nat) (hi : i < h.size) : (h[0]).1 ≤ (h[i]).1 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => exact Nat.le_refl _
    | succ k =>
      have hp : (k + 1 - 1) / 2 < k + 1 := by omega
      have h1 := ih ((k + 1 - 1) / 2) hp (by omega)
      have h2 := ho (k + 1) hi (by omega)
      exact Nat.le_trans h1 h2

/-- Heap invariant holding everywhere except possibly between `k` and its parent `(k - 1) / 2`. -/
private def AlmostUp (a : Array (Nat × Nat)) (k : Nat) : Prop :=
  (∀ i (hi : i < a.size), 0 < i → i ≠ k → (a[(i - 1) / 2]'(by omega)).1 ≤ (a[i]).1) ∧
  (∀ c (hc : c < a.size) (hk0 : 0 < k) (hck : (c - 1) / 2 = k),
    (a[(k - 1) / 2]'(by omega)).1 ≤ (a[c]).1)

/-- Heap invariant holding everywhere except possibly between `k` and its children. -/
private def AlmostDown (a : Array (Nat × Nat)) (k : Nat) : Prop :=
  (∀ i (hi : i < a.size), 0 < i → (i - 1) / 2 ≠ k → (a[(i - 1) / 2]'(by omega)).1 ≤ (a[i]).1) ∧
  (∀ c (hc : c < a.size) (hk0 : 0 < k) (hck : (c - 1) / 2 = k),
    (a[(k - 1) / 2]'(by omega)).1 ≤ (a[c]).1)

private theorem getElem_swapIfInBounds_cases (a : Array (Nat × Nat)) (i j k : Nat)
    (hi : i < a.size) (hj : j < a.size) (hk : k < a.size) :
    (a.swapIfInBounds i j)[k]'(by simp [Array.size_swapIfInBounds, hk]) =
      if k = i then a[j] else if k = j then a[i] else a[k] := by
  simp only [Array.swapIfInBounds, dite_eq_left, hi, hj]
  exact Array.getElem_swap hi hj (by simp [hk])

private theorem siftUp_size : ∀ (fuel : Nat) (a : Array (Nat × Nat)) (i : Nat),
    (heapPush.siftUp fuel a i).size = a.size
  | 0, _, _ => rfl
  | fuel + 1, a, i => by
    unfold heapPush.siftUp
    split
    · rfl
    · dsimp only
      split
      · rw [siftUp_size fuel, Array.size_swapIfInBounds]
      · rfl

private theorem siftDown_size : ∀ (fuel : Nat) (a : Array (Nat × Nat)) (i : Nat),
    (heapPop.siftDown fuel a i).size = a.size
  | 0, _, _ => rfl
  | fuel + 1, a, i => by
    unfold heapPop.siftDown
    by_cases hl : 2 * i + 1 < a.size
    · simp only [hl, ↓reduceIte]
      split <;> split <;> simp [siftDown_size, Array.size_swapIfInBounds]
    · simp only [hl, ↓reduceIte]

private theorem almostUp_swap_parent {a : Array (Nat × Nat)} {i : Nat}
    (hi : i < a.size) (h0 : 0 < i) (h : AlmostUp a i)
    (hlt : (a[i]).1 < (a[(i - 1) / 2]'(by omega)).1) :
    AlmostUp (a.swapIfInBounds i ((i - 1) / 2)) ((i - 1) / 2) := by
  let p := (i - 1) / 2
  have hp : p < a.size := by omega
  have hpi : p ≠ i := by omega
  have hltp : (a[i]).1 < (a[p]).1 := hlt
  obtain ⟨hmain, hgrand⟩ := h
  refine ⟨fun j hj hj0 hjp => ?_, fun c hc hp0 hcp => ?_⟩
  · have hjsz : j < a.size := by simpa [Array.size_swapIfInBounds] using hj
    rw [getElem_swapIfInBounds_cases a i p ((j - 1) / 2) hi hp (by omega),
        getElem_swapIfInBounds_cases a i p j hi hp hjsz]
    by_cases h1 : (j - 1) / 2 = i
    · by_cases h2 : j = i
      · omega
      · by_cases h3 : j = p
        · omega
        · simp only [h1, h2, h3, ↓reduceIte]
          have := hgrand j hjsz h0 h1
          omega
    · by_cases h1p : (j - 1) / 2 = p
      · by_cases h2 : j = i
        · simp only [h1p, hpi, ↓reduceIte]
          simp only [h2, ↓reduceIte]
          exact Nat.le_of_lt hltp
        · by_cases h3 : j = p
          · omega
          · simp only [h1p, hpi, ↓reduceIte]
            simp only [h2, h3, ↓reduceIte]
            have hm := hmain j hjsz hj0 h2
            have hidx : a[(j - 1) / 2]'(by omega) = a[p]'hp := by congr 1
            rw [hidx] at hm
            omega
      · by_cases h2 : j = i
        · omega
        · by_cases h3 : j = p
          · exact absurd h3 hjp
          · simp only [h1, h1p, h2, h3, ↓reduceIte]
            exact hmain j hjsz hj0 h2
  · have hcsz : c < a.size := by simpa [Array.size_swapIfInBounds] using hc
    have hgp : (p - 1) / 2 < a.size := by omega
    rw [getElem_swapIfInBounds_cases a i p ((p - 1) / 2) hi hp hgp,
        getElem_swapIfInBounds_cases a i p c hi hp hcsz]
    have hgp_ne_i : (p - 1) / 2 ≠ i := by omega
    have hgp_ne_p : (p - 1) / 2 ≠ p := by omega
    have hc_ne_p : c ≠ p := by omega
    by_cases hci : c = i
    · simp only [hgp_ne_i, hgp_ne_p, hci, ↓reduceIte]
      exact hmain p hp hp0 hpi
    · simp only [hgp_ne_i, hgp_ne_p, hci, hc_ne_p, ↓reduceIte]
      have h1 := hmain p hp hp0 hpi
      have h2 := hmain c hcsz (by omega) hci
      have hidx : a[(c - 1) / 2]'(by omega) = a[p]'hp := by congr 1
      rw [hidx] at h2
      omega

private theorem siftUp_ordered : ∀ (fuel : Nat) (a : Array (Nat × Nat)) (i : Nat),
    i < a.size → i ≤ fuel → AlmostUp a i → HeapOrdered (heapPush.siftUp fuel a i)
  | 0, a, i, _, hfuel, h => by
    have hi0 : i = 0 := by omega
    subst hi0
    intro j hj hj0
    exact h.1 j hj hj0 (by omega)
  | fuel + 1, a, i, hi, hfuel, h => by
    unfold heapPush.siftUp
    by_cases hi0 : i = 0
    · subst hi0
      simp only [beq_self_eq_true, ↓reduceIte]
      intro j hj hj0
      exact h.1 j hj hj0 (by omega)
    · have hbeq : (i == 0) = false := by simpa [beq_iff_eq] using hi0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hp : (i - 1) / 2 < a.size := by omega
      have hbang_i : a[i]! = a[i] := getElem!_pos a i hi
      have hbang_p : a[(i - 1) / 2]! = a[(i - 1) / 2]'hp := getElem!_pos a ((i - 1) / 2) hp
      rw [hbang_i, hbang_p]
      split
      · rename_i hlt
        exact siftUp_ordered fuel (a.swapIfInBounds i ((i - 1) / 2)) ((i - 1) / 2)
          (by simpa [Array.size_swapIfInBounds] using hp) (by omega)
          (almostUp_swap_parent hi (by omega) h hlt)
      · rename_i hge
        intro j hj hj0
        by_cases hji : j = i
        · subst hji; omega
        · exact h.1 j hj hj0 hji

/-- Pushing an entry into a min-heap preserves `HeapOrdered` and increases `size` by 1. -/
theorem heapPush_ordered {h : Array (Nat × Nat)} (ho : HeapOrdered h) (item : Nat × Nat) :
    HeapOrdered (heapPush h item) ∧ (heapPush h item).size = h.size + 1 := by
  unfold heapPush
  dsimp only
  refine ⟨siftUp_ordered h.size (h.push item) h.size (by simp) (Nat.le_refl _) ?_, ?_⟩
  · refine ⟨fun i hi hi0 hne => ?_, fun c hc _ hcp => ?_⟩
    · have hilt : i < h.size := by simp at hi; omega
      have hplt : (i - 1) / 2 < h.size := by omega
      simp only [Array.getElem_push_lt hilt, Array.getElem_push_lt hplt]
      exact ho i hilt hi0
    · simp at hc; omega
  · rw [siftUp_size]; simp

private theorem almostDown_swap_child {a : Array (Nat × Nat)} {i best : Nat}
    (hi : i < a.size) (hbest : best < a.size) (h : AlmostDown a i)
    (hparent : (best - 1) / 2 = i) (hibest : i < best)
    (hbest_le : ∀ j (hj : j < a.size), 0 < j → (j - 1) / 2 = i → (a[best]).1 ≤ (a[j]).1)
    (hlt : (a[best]).1 < (a[i]).1) :
    AlmostDown (a.swapIfInBounds i best) best := by
  obtain ⟨hmain, hgrand⟩ := h
  refine ⟨fun j hj hj0 hjnb => ?_, fun c hc hbest0 hcb => ?_⟩
  · have hjsz : j < a.size := by simpa [Array.size_swapIfInBounds] using hj
    rw [getElem_swapIfInBounds_cases a i best ((j - 1) / 2) hi hbest (by omega),
        getElem_swapIfInBounds_cases a i best j hi hbest hjsz]
    by_cases h1 : (j - 1) / 2 = i
    · by_cases h2 : j = i
      · omega
      · by_cases h3 : j = best
        · have hbi : best ≠ i := by omega
          simp only [h1, ↓reduceIte]
          simp only [h3, hbi, ↓reduceIte]
          exact Nat.le_of_lt hlt
        · simp only [h1, h2, h3, ↓reduceIte]
          exact hbest_le j hjsz hj0 h1
    · by_cases h1b : (j - 1) / 2 = best
      · exact absurd h1b hjnb
      · by_cases h2 : j = i
        · simp only [h1, h1b, ↓reduceIte]
          simp only [h2, ↓reduceIte]
          exact hgrand best hbest (by omega) hparent
        · by_cases h3 : j = best
          · omega
          · simp only [h1, h1b, h2, h3, ↓reduceIte]
            exact hmain j hjsz hj0 h1
  · have hcsz : c < a.size := by simpa [Array.size_swapIfInBounds] using hc
    rw [getElem_swapIfInBounds_cases a i best ((best - 1) / 2) hi hbest (by omega),
        getElem_swapIfInBounds_cases a i best c hi hbest hcsz]
    have hc_ne_i : c ≠ i := by omega
    have hc_ne_best : c ≠ best := by omega
    simp only [hparent, hc_ne_i, hc_ne_best, ↓reduceIte]
    have hm := hmain c hcsz (by omega) (by omega)
    have hidx : a[(c - 1) / 2]'(by omega) = a[best]'hbest := by congr 1
    rw [hidx] at hm
    exact hm

private theorem siftDown_ordered : ∀ (fuel : Nat) (a : Array (Nat × Nat)) (i : Nat),
    i < a.size → a.size - i ≤ fuel → AlmostDown a i → HeapOrdered (heapPop.siftDown fuel a i)
  | 0, a, i, hi, hfuel, _ => by omega
  | fuel + 1, a, i, hi, hfuel, h => by
    unfold heapPop.siftDown
    by_cases hl : 2 * i + 1 < a.size
    · simp only [hl, ↓reduceIte]
      let l := 2 * i + 1
      let r := l + 1
      let best := if r < a.size && a[r]!.1 < a[l]!.1 then r else l
      have hbest : best < a.size := by
        dsimp only [best]
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          exact hcond.1
        · exact hl
      have hparent : (best - 1) / 2 = i := by
        dsimp only [best, l, r]; split <;> omega
      have hibest : i < best := by
        dsimp only [best, l, r]; split <;> omega
      have hbest_le : ∀ j (hj : j < a.size), 0 < j → (j - 1) / 2 = i → (a[best]).1 ≤ (a[j]).1 := by
        intro j hj hj0 hji
        have hlr : j = l ∨ j = r := by omega
        dsimp only [best]
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨hr, hlt_rl⟩ := hcond
          have hlt_rl' : (a[r]'hr).1 < (a[l]'hl).1 := by
            rwa [getElem!_pos a r hr, getElem!_pos a l hl] at hlt_rl
          rcases hlr with rfl | rfl
          · exact Nat.le_of_lt hlt_rl'
          · exact Nat.le_refl _
        · rename_i hcond
          rcases hlr with rfl | rfl
          · exact Nat.le_refl _
          · have hnot : ¬ (a[r]'hj).1 < (a[l]'hl).1 := fun hlt => by
              apply hcond
              simp [hj, getElem!_pos a l hl, hlt]
            omega
      have hbang_best : a[best]! = a[best]'hbest := getElem!_pos a best hbest
      have hbang_i : a[i]! = a[i]'hi := getElem!_pos a i hi
      change HeapOrdered (if a[best]!.1 < a[i]!.1 then
        heapPop.siftDown fuel (a.swapIfInBounds i best) best else a)
      rw [hbang_best, hbang_i]
      split
      · rename_i hlt
        exact siftDown_ordered fuel (a.swapIfInBounds i best) best
          (by simpa [Array.size_swapIfInBounds] using hbest)
          (by rw [Array.size_swapIfInBounds]; omega)
          (almostDown_swap_child hi hbest h hparent hibest hbest_le hlt)
      · rename_i hge
        intro j hj hj0
        by_cases hji : (j - 1) / 2 = i
        · have := hbest_le j hj hj0 hji
          have hidx : a[(j - 1) / 2]'(by omega) = a[i]'hi := by congr 1
          rw [hidx]; omega
        · exact h.1 j hj hj0 hji
    · simp only [hl, ↓reduceIte]
      intro j hj hj0
      exact h.1 j hj hj0 (by omega)

theorem heapPop_empty : heapPop #[] = none := by
  simp [heapPop]

/-- Popping a non-empty min-heap returns its minimal root `h[0]` and a heap-ordered remainder of
size `h.size - 1`. -/
theorem heapPop_ordered {h : Array (Nat × Nat)} (ho : HeapOrdered h) (hne : 0 < h.size) :
    ∃ h', heapPop h = some (h[0], h') ∧
      (∀ i (hi : i < h.size), (h[0]).1 ≤ (h[i]).1) ∧
      HeapOrdered h' ∧ h'.size = h.size - 1 := by
  unfold heapPop
  have hneB : h.isEmpty = false := by
    cases h' : h.isEmpty with
    | false => rfl
    | true =>
      have : h = #[] := by simpa using h'
      subst this; simp at hne
  simp only [hneB, Bool.false_eq_true, ↓reduceIte]
  have hbang0 : h[0]! = h[0] := getElem!_pos h 0 hne
  have hbangLast : h[h.size - 1]! = h[h.size - 1]'(by omega) := getElem!_pos h (h.size - 1) (by omega)
  rw [hbang0, hbangLast]
  by_cases hrest : h.pop.isEmpty
  · simp only [hrest, ↓reduceIte]
    refine ⟨h.pop, rfl, fun i hi => ho.min_le hne i hi, ?_, by simp⟩
    intro i hi
    have hsz0 : h.pop.size = 0 := by
      have : h.pop = #[] := by simpa using hrest
      rw [this]; rfl
    omega
  · simp only [hrest, Bool.false_eq_true, ↓reduceIte]
    have hrestPos : 0 < h.pop.size := by
      have hne_pop : h.pop ≠ #[] := by simpa using hrest
      exact Nat.pos_of_ne_zero (fun h0 => hne_pop (Array.eq_empty_of_size_eq_zero h0))
    let last := h[h.size - 1]'(by omega)
    have ha0_size : (h.pop.set! 0 last).size = h.pop.size := by simp
    refine ⟨heapPop.siftDown h.pop.size (h.pop.set! 0 last) 0, rfl, fun i hi => ho.min_le hne i hi, ?_, ?_⟩
    · apply siftDown_ordered h.pop.size (h.pop.set! 0 last) 0 (by omega) (by omega)
      refine ⟨fun j hj hj0 hjp => ?_, fun _ _ hk0 _ => by omega⟩
      have hj_pop : j < h.pop.size := by omega
      have hj_h : j < h.size := by simp at hj_pop; omega
      have hp_pop : (j - 1) / 2 < h.pop.size := by omega
      have hp_h : (j - 1) / 2 < h.size := by omega
      have hj_ne0 : j ≠ 0 := by omega
      have hp_ne0 : (j - 1) / 2 ≠ 0 := hjp
      have get_set : ∀ (k : Nat) (hk : k < (h.pop.set! 0 last).size) (hk_h : k < h.size), k ≠ 0 →
          (h.pop.set! 0 last)[k]'hk = h[k]'hk_h := by
        intro k hk hk_h hk0
        have hk' : k < (h.pop.setIfInBounds 0 last).size := by simpa using hk
        have hstep : (h.pop.set! 0 last)[k]'hk = (h.pop.setIfInBounds 0 last)[k]'hk' := rfl
        rw [hstep, Array.getElem_setIfInBounds]
        · simp [hk0.symm]; rw [Array.getElem_pop]
        · omega
      rw [get_set ((j - 1) / 2) (by omega) hp_h hp_ne0, get_set j hj hj_h hj_ne0]
      exact ho j hj_h hj0
    · rw [siftDown_size, ha0_size, Array.size_pop]

/-! ### `minExpiry` bounds -/

private def minExpiryStep (acc : Option Nat) (p : Nat × (Watch × Nat)) : Option Nat :=
  match p.2 with
  | (_, exp) =>
    match acc with
    | none => some exp
    | some cur => some (min cur exp)

private theorem foldl_minExpiryStep_le_acc :
    ∀ (l : List (Nat × (Watch × Nat))) (cur : Nat),
      ∃ m, l.foldl minExpiryStep (some cur) = some m ∧ m ≤ cur
  | [], cur => ⟨cur, rfl, Nat.le_refl _⟩
  | p :: ps, cur => by
    obtain ⟨m, hm, hle⟩ := foldl_minExpiryStep_le_acc ps (min cur p.2.2)
    exact ⟨m, hm, Nat.le_trans hle (Nat.min_le_left _ _)⟩

private theorem foldl_minExpiryStep_mem :
    ∀ (l : List (Nat × (Watch × Nat))) (init : Option Nat) (id : Nat) (w : Watch) (exp : Nat),
      (id, (w, exp)) ∈ l →
      ∃ m, l.foldl minExpiryStep init = some m ∧ m ≤ exp
  | [], _, _, _, _, hmem => by cases hmem
  | p :: ps, init, id, w, exp, hmem => by
    cases hmem with
    | head =>
      cases init with
      | none =>
        simpa [minExpiryStep] using foldl_minExpiryStep_le_acc ps exp
      | some cur =>
        obtain ⟨m, hm, hle⟩ := foldl_minExpiryStep_le_acc ps (min cur exp)
        exact ⟨m, hm, Nat.le_trans hle (Nat.min_le_right _ _)⟩
    | tail _ htail =>
      exact foldl_minExpiryStep_mem ps (minExpiryStep init p) id w exp htail

theorem minExpiry_empty (fallback : Nat) :
    minExpiry ({} : Std.HashMap Nat (Watch × Nat)) fallback = fallback := by
  unfold minExpiry
  rw [Std.HashMap.fold_eq_foldl_toList]
  simp

theorem minExpiry_eq_fallback_of_isEmpty (ws : Std.HashMap Nat (Watch × Nat)) (fallback : Nat)
    (he : ws.isEmpty = true) : minExpiry ws fallback = fallback := by
  unfold minExpiry
  rw [Std.HashMap.fold_eq_foldl_toList]
  have hnil : ws.toList = [] := by
    cases h : ws.toList with
    | nil => rfl
    | cons p ps =>
      have hsz : ws.size = 0 := by
        rw [Std.HashMap.isEmpty_eq_size_eq_zero, beq_iff_eq] at he; exact he
      have hlen : ws.toList.length = ws.size := Std.HashMap.length_toList
      rw [h] at hlen; simp at hlen; omega
  simp [hnil]

theorem minExpiry_le (ws : Std.HashMap Nat (Watch × Nat)) (fallback : Nat)
    (id : Nat) (w : Watch) (exp : Nat) (h : ws[id]? = some (w, exp)) :
    minExpiry ws fallback ≤ exp := by
  unfold minExpiry
  rw [Std.HashMap.fold_eq_foldl_toList]
  have hmem : (id, (w, exp)) ∈ ws.toList :=
    Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h
  obtain ⟨m, hm, hle⟩ := foldl_minExpiryStep_mem ws.toList none id w exp hmem
  change (match ws.toList.foldl minExpiryStep none with | some m => m | none => fallback) ≤ exp
  rw [hm]
  exact hle

end Lanes.Http.Live.Shell

/-! ### `StreamTable` revocation, subscription, lease expiry, and accounting invariants -/

namespace Lanes.Http.Live.StreamTable

open Lanes.Runtime (ReqId)
open Shell

/-! #### `revokeSession` -/

private def revokeStep (session : String)
    (acc : Nat × Array ReqId × Std.HashMap Nat StreamSlot)
    (p : Nat × StreamSlot) : Nat × Array ReqId × Std.HashMap Nat StreamSlot :=
  match acc with
  | (n, ws, m) =>
    if p.2.session == some session && !p.2.revoked then
      let ws' := match p.2.headId with | some hid => ws.push hid | none => ws
      (n + 1, ws', m.insert p.1 { p.2 with revoked := true, pending := {} })
    else (n, ws, m)

private theorem revokeStep_wakeIds_mono (session : String) (l : List (Nat × StreamSlot))
    (n : Nat) (ws : Array ReqId) (m : Std.HashMap Nat StreamSlot) (hid : ReqId)
    (hmem : hid ∈ ws.toList) :
    hid ∈ (l.foldl (revokeStep session) (n, ws, m)).2.1.toList := by
  induction l generalizing n ws m with
  | nil => exact hmem
  | cons p ps ih =>
    simp only [List.foldl_cons, revokeStep]
    split
    · apply ih
      cases p.2.headId with
      | none => exact hmem
      | some h => simp [Array.toList_push, hmem]
    · exact ih n ws m hmem

private theorem revokeStep_preserves_key (session : String) (l : List (Nat × StreamSlot))
    (n : Nat) (ws : Array ReqId) (m : Std.HashMap Nat StreamSlot) (c : Nat)
    (hno : ∀ p ∈ l, p.1 = c → !(p.2.session == some session && !p.2.revoked)) :
    (l.foldl (revokeStep session) (n, ws, m)).2.2[c]? = m[c]? := by
  induction l generalizing n ws m with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, revokeStep]
    have htail : ∀ q ∈ ps, q.1 = c → !(q.2.session == some session && !q.2.revoked) :=
      fun q hq => hno q (List.mem_cons_of_mem p hq)
    split
    · rename_i hcond
      have hne : p.1 ≠ c := by
        intro heq
        have := hno p List.mem_cons_self heq
        simp [hcond] at this
      rw [ih _ _ _ htail]
      simp [Std.HashMap.getElem?_insert, hne]
    · exact ih _ _ _ htail

private theorem revokeStep_sets_matching (session : String) (l : List (Nat × StreamSlot))
    (n : Nat) (ws : Array ReqId) (m : Std.HashMap Nat StreamSlot) (c : Nat) (slot : StreamSlot)
    (hagree : ∀ p ∈ l, p.1 = c → p.2 = slot)
    (hmem : (c, slot) ∈ l)
    (hsess : slot.session = some session) (hrev : slot.revoked = false) :
    (l.foldl (revokeStep session) (n, ws, m)).2.2[c]? =
      some { slot with revoked := true, pending := {} } ∧
    (∀ hid, slot.headId = some hid → hid ∈ (l.foldl (revokeStep session) (n, ws, m)).2.1.toList) := by
  induction l generalizing n ws m with
  | nil => cases hmem
  | cons p ps ih =>
    have htail_agree : ∀ q ∈ ps, q.1 = c → q.2 = slot :=
      fun q hq => hagree q (List.mem_cons_of_mem p hq)
    cases hmem with
    | head =>
      have hcond : (slot.session == some session && !slot.revoked) = true := by
        simp [hsess, hrev]
      simp only [List.foldl_cons, revokeStep, hcond, ↓reduceIte]
      have hwake : ∀ hid, slot.headId = some hid →
          hid ∈ (ps.foldl (revokeStep session)
            (n + 1, match slot.headId with | some hid => ws.push hid | none => ws,
              m.insert c { slot with revoked := true, pending := {} })).2.1.toList := by
        intro hid hhid
        apply revokeStep_wakeIds_mono
        simp [hhid, Array.toList_push]
      refine ⟨?_, hwake⟩
      have hconst : ∀ (l' : List (Nat × StreamSlot)) (n' : Nat) (ws' : Array ReqId)
          (m' : Std.HashMap Nat StreamSlot),
          (∀ q ∈ l', q.1 = c → q.2 = slot) →
          m'[c]? = some { slot with revoked := true, pending := {} } →
          (l'.foldl (revokeStep session) (n', ws', m')).2.2[c]? =
            some { slot with revoked := true, pending := {} } := by
        intro l'
        induction l' with
        | nil => intro _ _ _ _ hm; exact hm
        | cons q qs ihq =>
          intro n' ws' m' hag hm
          simp only [List.foldl_cons, revokeStep]
          have hag' : ∀ r ∈ qs, r.1 = c → r.2 = slot := fun r hr => hag r (List.mem_cons_of_mem q hr)
          split
          · apply ihq _ _ _ hag'
            by_cases hqc : q.1 = c
            · have hqs := hag q List.mem_cons_self hqc
              subst hqc; subst hqs
              simp
            · simp [Std.HashMap.getElem?_insert, hqc, hm]
          · exact ihq _ _ _ hag' hm
      exact hconst ps _ _ _ htail_agree (by simp)
    | tail _ htail =>
      simp only [List.foldl_cons, revokeStep]
      split
      · exact ih _ _ _ htail_agree htail
      · exact ih _ _ _ htail_agree htail

theorem revokeSession_preserves_meta (st : StreamTable) (session : String) :
    (st.revokeSession session).2.handles = st.handles ∧
    (st.revokeSession session).2.byHead = st.byHead ∧
    (st.revokeSession session).2.gone = st.gone ∧
    (st.revokeSession session).2.owners = st.owners ∧
    (st.revokeSession session).2.held = st.held :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `revokeSession` marks every non-revoked slot matching `session` as revoked, clears its
pending queue, and collects its attached `headId` into `wakeIds`. -/
theorem revokeSession_marks_matching (st : StreamTable) (session : String)
    (c : Nat) (slot : StreamSlot)
    (hAct : st.active[c]? = some slot) (hsess : slot.session = some session)
    (hNotRev : slot.revoked = false) :
    (st.revokeSession session).2.active[c]? = some { slot with revoked := true, pending := {} } ∧
    (∀ hid, slot.headId = some hid → hid ∈ (st.revokeSession session).1.2.toList) := by
  unfold revokeSession
  rw [Std.HashMap.fold_eq_foldl_toList]
  have hagree : ∀ p ∈ st.active.toList, p.1 = c → p.2 = slot := by
    intro p hp heq
    have hget := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp
    rw [heq, hAct] at hget
    exact Option.some.inj hget.symm
  have hmem : (c, slot) ∈ st.active.toList :=
    Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hAct
  exact revokeStep_sets_matching session st.active.toList 0 #[] st.active c slot hagree hmem hsess hNotRev

/-- After `revokeSession`, every active slot belonging to `session` (whether already revoked or
newly revoked) is marked `revoked = true`. -/
theorem revokeSession_all_matching_revoked (st : StreamTable) (session : String)
    (c : Nat) (slot : StreamSlot)
    (hAct : st.active[c]? = some slot) (hsess : slot.session = some session) :
    ∃ slot', (st.revokeSession session).2.active[c]? = some slot' ∧ slot'.revoked = true := by
  cases hrev : slot.revoked with
  | false =>
    obtain ⟨hget, _⟩ := revokeSession_marks_matching st session c slot hAct hsess hrev
    exact ⟨{ slot with revoked := true, pending := {} }, hget, rfl⟩
  | true =>
    refine ⟨slot, ?_, hrev⟩
    unfold revokeSession
    rw [Std.HashMap.fold_eq_foldl_toList]
    have hno : ∀ p ∈ st.active.toList, p.1 = c → !(p.2.session == some session && !p.2.revoked) := by
      intro p hp heq
      have hget := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp
      rw [heq, hAct] at hget
      have hps := Option.some.inj hget.symm
      rw [hps, hrev]; simp
    exact (revokeStep_preserves_key session st.active.toList 0 #[] st.active c hno).trans hAct

/-- `revokeSession` leaves every active slot with a different session untouched. -/
theorem revokeSession_preserves_other (st : StreamTable) (session : String)
    (c : Nat) (slot : StreamSlot)
    (hAct : st.active[c]? = some slot) (hOther : slot.session ≠ some session) :
    (st.revokeSession session).2.active[c]? = some slot := by
  unfold revokeSession
  rw [Std.HashMap.fold_eq_foldl_toList]
  have hno : ∀ p ∈ st.active.toList, p.1 = c → !(p.2.session == some session && !p.2.revoked) := by
    intro p hp heq
    have hget := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp
    rw [heq, hAct] at hget
    have hps := Option.some.inj hget.symm
    have hbeq : (slot.session == some session) = false := by simpa [beq_iff_eq] using hOther
    rw [hps, hbeq]; simp
  exact (revokeStep_preserves_key session st.active.toList 0 #[] st.active c hno).trans hAct

/-- `revokeSession` never creates new active connections. -/
theorem revokeSession_preserves_absent (st : StreamTable) (session : String) (c : Nat)
    (hNone : st.active[c]? = none) :
    (st.revokeSession session).2.active[c]? = none := by
  unfold revokeSession
  rw [Std.HashMap.fold_eq_foldl_toList]
  have hno : ∀ p ∈ st.active.toList, p.1 = c → !(p.2.session == some session && !p.2.revoked) := by
    intro p hp heq
    have hget := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp
    rw [heq, hNone] at hget
    cases hget
  exact (revokeStep_preserves_key session st.active.toList 0 #[] st.active c hno).trans hNone

/-! #### `attachSub` -/

theorem attachSub_missing (st : StreamTable) (handle : String) (session : Option String)
    (now now_s : Nat) (headId : Option ReqId) (hH : st.handles[handle]? = none) :
    st.attachSub handle session now now_s headId = (.missing, st) := by
  simp [attachSub, Std.HashMap.get?_eq_getElem?, hH]

theorem attachSub_stale_handle (st : StreamTable) (handle : String) (session : Option String)
    (now now_s : Nat) (headId : Option ReqId) (c : Nat)
    (hH : st.handles[handle]? = some c) (hA : st.active[c]? = none) :
    st.attachSub handle session now now_s headId =
      (.missing, { st with handles := st.handles.erase handle }) := by
  simp [attachSub, Std.HashMap.get?_eq_getElem?, hH, hA]

theorem attachSub_revoked (st : StreamTable) (handle : String) (session : Option String)
    (now now_s : Nat) (headId : Option ReqId) (c : Nat) (slot : StreamSlot)
    (hH : st.handles[handle]? = some c) (hA : st.active[c]? = some slot)
    (hRev : slot.revoked = true) :
    st.attachSub handle session now now_s headId = (.revoked c, st.evict c) := by
  simp [attachSub, Std.HashMap.get?_eq_getElem?, hH, hA, hRev]

theorem attachSub_mismatch (st : StreamTable) (handle : String) (session : Option String)
    (now now_s : Nat) (headId : Option ReqId) (c : Nat) (slot : StreamSlot)
    (hH : st.handles[handle]? = some c) (hA : st.active[c]? = some slot)
    (hNotRev : slot.revoked = false) (hMis : session ≠ slot.session) :
    st.attachSub handle session now now_s headId = (.denied c, st.evict c) := by
  have hne : (session != slot.session) = true := by simpa [bne_iff_ne] using hMis
  simp [attachSub, Std.HashMap.get?_eq_getElem?, hH, hA, hNotRev, hne]

theorem attachSub_expired (st : StreamTable) (handle : String) (session : Option String)
    (now now_s : Nat) (headId : Option ReqId) (c : Nat) (slot : StreamSlot)
    (hH : st.handles[handle]? = some c) (hA : st.active[c]? = some slot)
    (hNotRev : slot.revoked = false) (hNonEmpty : slot.watches.isEmpty = false)
    (hExp : slot.expires_s ≤ now_s) :
    st.attachSub handle session now now_s headId = (.denied c, st.evict c) := by
  have hnotlt : ¬ (now_s < slot.expires_s) := by omega
  simp [attachSub, Std.HashMap.get?_eq_getElem?, hH, hA, hNotRev, hNonEmpty, hnotlt]

/-- Attaching an SSE stream to a valid, non-revoked, unexpired subscription handle updates
`lastPulled_ms`, `lastEvent`, `headId`, and `byHead` (erasing any prior head), while leaving
every other connection and table metadata untouched. -/
theorem attachSub_ok (st : StreamTable) (handle : String) (session : Option String)
    (now now_s : Nat) (headId : Option ReqId) (c : Nat) (slot : StreamSlot)
    (hH : st.handles[handle]? = some c) (hA : st.active[c]? = some slot)
    (hNotRev : slot.revoked = false) (hSess : session = slot.session)
    (hValid : slot.watches.isEmpty = true ∨ now_s < slot.expires_s) :
    let (out, st') := st.attachSub handle session now now_s headId
    out = .ok c (slot.lastEvent + 1) slot.watches.size ∧
    st'.active[c]? = some { slot with lastPulled_ms := now, lastEvent := slot.lastEvent + 1, headId } ∧
    (∀ c', c' ≠ c → st'.active[c']? = st.active[c']?) ∧
    (∀ hid, headId = some hid → st'.byHead[hid]? = some c) ∧
    (∀ old, slot.headId = some old → headId ≠ some old → st'.byHead[old]? = none) ∧
    st'.handles = st.handles ∧ st'.gone = st.gone ∧ st'.owners = st.owners ∧ st'.held = st.held := by
  have hcond : (session != slot.session || (!slot.watches.isEmpty && !(now_s < slot.expires_s))) = false := by
    subst hSess
    rcases hValid with hempty | hlt
    · simp [hempty]
    · simp [hlt]
  simp only [attachSub, Std.HashMap.get?_eq_getElem?, hH, hA, hNotRev, Bool.false_eq_true,
    ↓reduceIte, hcond]
  refine ⟨trivial, by simp, fun c' hc' => ?_, fun hid hhid => ?_, fun old hold hne => ?_,
    trivial, trivial, trivial, trivial⟩
  · simp [Std.HashMap.getElem?_insert, Ne.symm hc']
  · simp [hhid]
  · cases headId with
    | none => simp [hold]
    | some hid =>
      have hne' : hid ≠ old := fun h => hne (congrArg some h)
      simp [hold, hne']

/-! #### `removeSub` -/

private theorem foldl_erase_mem (ids : List Nat) (m : Std.HashMap Nat (Watch × Nat)) (id : Nat)
    (hmem : id ∈ ids) :
    (ids.foldl (fun acc k => acc.erase k) m)[id]? = none := by
  induction ids generalizing m with
  | nil => cases hmem
  | cons x xs ih =>
    cases hmem with
    | head =>
      simp only [List.foldl_cons]
      have hkeep : ∀ (l : List Nat) (m' : Std.HashMap Nat (Watch × Nat)),
          m'[id]? = none → (l.foldl (fun acc k => acc.erase k) m')[id]? = none := by
        intro l
        induction l with
        | nil => intro _ hm; exact hm
        | cons y ys ihl =>
          intro m' hm
          simp only [List.foldl_cons]
          apply ihl
          by_cases h : y = id
          · subst h; simp
          · simp [Std.HashMap.getElem?_erase, h, hm]
      exact hkeep xs _ (by simp)
    | tail _ htail =>
      exact ih (m.erase x) htail

private theorem foldl_erase_not_mem (ids : List Nat) (m : Std.HashMap Nat (Watch × Nat)) (id : Nat)
    (hnot : id ∉ ids) :
    (ids.foldl (fun acc k => acc.erase k) m)[id]? = m[id]? := by
  induction ids generalizing m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hne : x ≠ id := fun h => hnot (h ▸ List.mem_cons_self)
    have htail : id ∉ xs := fun h => hnot (List.mem_cons_of_mem x h)
    rw [ih (m.erase x) htail]
    simp [Std.HashMap.getElem?_erase, hne]

theorem removeSub_missing (st : StreamTable) (token_s now now_s : Nat)
    (handle : String) (session : Option String) (ids : List Nat)
    (hH : st.handles[handle]? = none) :
    st.removeSub token_s now now_s handle session ids = ((.missing, none), st) := by
  simp [removeSub, Std.HashMap.get?_eq_getElem?, hH]

theorem removeSub_revoked (st : StreamTable) (token_s now now_s : Nat)
    (handle : String) (session : Option String) (ids : List Nat) (c : Nat) (slot : StreamSlot)
    (hH : st.handles[handle]? = some c) (hA : st.active[c]? = some slot)
    (hRev : slot.revoked = true) :
    st.removeSub token_s now now_s handle session ids = ((.revoked c, none), st.evict c) := by
  simp [removeSub, Std.HashMap.get?_eq_getElem?, hH, hA, hRev]

theorem removeSub_mismatch (st : StreamTable) (token_s now now_s : Nat)
    (handle : String) (session : Option String) (ids : List Nat) (c : Nat) (slot : StreamSlot)
    (hH : st.handles[handle]? = some c) (hA : st.active[c]? = some slot)
    (hNotRev : slot.revoked = false) (hMis : slot.session ≠ session) :
    st.removeSub token_s now now_s handle session ids = ((.mismatch, none), st) := by
  have hne : (slot.session != session) = true := by simpa [bne_iff_ne] using hMis
  simp [removeSub, Std.HashMap.get?_eq_getElem?, hH, hA, hNotRev, hne]

/-- Removing watch ids from a valid subscription erases exactly `ids`, recomputes `expires_s` via
`minExpiry`, refreshes `lastPulled_ms`, and leaves every other connection and table index
unchanged. -/
theorem removeSub_ok (st : StreamTable) (token_s now now_s : Nat)
    (handle : String) (session : Option String) (ids : List Nat) (c : Nat) (slot : StreamSlot)
    (hH : st.handles[handle]? = some c) (hA : st.active[c]? = some slot)
    (hNotRev : slot.revoked = false) (hSess : slot.session = session) :
    let (res, st') := st.removeSub token_s now now_s handle session ids
    ∃ watches' expires_s,
      res = (.ok c watches'.size, some (statelessSubOf handle watches', expires_s)) ∧
      (∀ id ∈ ids, watches'[id]? = none) ∧
      (∀ id, id ∉ ids → watches'[id]? = slot.watches[id]?) ∧
      expires_s = minExpiry watches' (now_s + token_s) ∧
      st'.active[c]? = some { slot with lastPulled_ms := now, watches := watches', expires_s } ∧
      (∀ c', c' ≠ c → st'.active[c']? = st.active[c']?) ∧
      st'.handles = st.handles ∧ st'.byHead = st.byHead ∧ st'.gone = st.gone ∧
      st'.owners = st.owners ∧ st'.held = st.held := by
  subst hSess
  simp only [removeSub, Std.HashMap.get?_eq_getElem?, hH, hA, hNotRev, Bool.false_eq_true,
    ↓reduceIte, bne_self_eq_false]
  refine ⟨ids.foldl (fun m id => m.erase id) slot.watches,
    minExpiry (ids.foldl (fun m id => m.erase id) slot.watches) (now_s + token_s),
    rfl,
    fun id hid => foldl_erase_mem ids slot.watches id hid,
    fun id hnot => foldl_erase_not_mem ids slot.watches id hnot,
    rfl,
    by simp,
    fun c' hc' => by simp [Std.HashMap.getElem?_insert, Ne.symm hc'],
    trivial, trivial, trivial, trivial, trivial⟩

/-! #### `expireCandidates` -/

private def expireStep (lease_ms now : Nat)
    (acc : Array Nat × Array (Nat × Nat) × StreamTable) (c : Nat) :
    Array Nat × Array (Nat × Nat) × StreamTable :=
  match acc with
  | (stale, renew, tbl) =>
    match tbl.active.get? c with
    | none => (stale, renew, tbl)
    | some slot =>
      if slot.lastPulled_ms + lease_ms < now then
        (stale.push c, renew, tbl.evict c)
      else
        (stale, renew.push (slot.lastPulled_ms + lease_ms, c), tbl)

private theorem evict_other_active (st : StreamTable) (c c' : Nat) (hne : c' ≠ c) :
    (st.evict c).active[c']? = st.active[c']? := by
  unfold evict
  cases h : st.active.get? c with
  | none => rfl
  | some _ => simp [Std.HashMap.getElem?_erase, Ne.symm hne]

private theorem evict_other_gone (st : StreamTable) (c c' : Nat) (hne : c' ≠ c) :
    (st.evict c).gone[c']? = st.gone[c']? := by
  unfold evict
  cases h : st.active.get? c with
  | none => rfl
  | some _ => simp [Std.HashMap.getElem?_insert, Ne.symm hne]

private theorem evict_preserves_owners (st : StreamTable) (c : Nat) :
    (st.evict c).owners = st.owners ∧ (st.evict c).held = st.held := by
  unfold evict
  cases st.active.get? c <;> exact ⟨rfl, rfl⟩

private theorem evict_gone_mono (st : StreamTable) (c c' : Nat)
    (h : st.gone.contains c' = true) : (st.evict c).gone.contains c' = true := by
  unfold evict
  cases st.active.get? c with
  | none => exact h
  | some _ =>
    by_cases heq : c = c'
    · subst heq; simp
    · simp [Std.HashMap.contains_insert, h]

private theorem evict_active_none_mono (st : StreamTable) (c c' : Nat)
    (h : st.active[c']? = none) : (st.evict c).active[c']? = none := by
  by_cases heq : c' = c
  · subst heq; exact evict_erases_active st c'
  · rw [evict_other_active st c c' heq]; exact h

private theorem expireStep_foldl_inv (lease_ms now : Nat) (l : List Nat)
    (stale : Array Nat) (renew : Array (Nat × Nat)) (tbl : StreamTable) :
    let (stale', renew', tbl') := l.foldl (expireStep lease_ms now) (stale, renew, tbl)
    (∀ (c : Nat), c ∈ stale.toList → c ∈ stale'.toList) ∧
    (∀ (p : Nat × Nat), p ∈ renew.toList → p ∈ renew'.toList) ∧
    (∀ (c : Nat), tbl.gone.contains c = true → tbl'.gone.contains c = true) ∧
    (∀ (c : Nat), tbl.active[c]? = none → tbl'.active[c]? = none) ∧
    (tbl'.owners = tbl.owners ∧ tbl'.held = tbl.held) ∧
    (∀ (c : Nat), c ∉ l → tbl'.active[c]? = tbl.active[c]? ∧ tbl'.gone[c]? = tbl.gone[c]? ∧
      (c ∈ stale'.toList → c ∈ stale.toList)) ∧
    (∀ (c : Nat) (slot : StreamSlot), tbl.active[c]? = some slot → now ≤ slot.lastPulled_ms + lease_ms →
      tbl'.active[c]? = some slot ∧ (c ∈ stale'.toList → c ∈ stale.toList) ∧
      (c ∈ l → (slot.lastPulled_ms + lease_ms, c) ∈ renew'.toList)) ∧
    (∀ (c : Nat) (slot : StreamSlot), c ∈ l → tbl.active[c]? = some slot → slot.lastPulled_ms + lease_ms < now →
      c ∈ stale'.toList ∧ tbl'.active[c]? = none ∧ tbl'.gone.contains c = true) ∧
    (∀ (c : Nat), c ∈ stale'.toList → c ∈ stale.toList ∨
      (c ∈ l ∧ (∃ slot, tbl.active[c]? = some slot ∧ slot.lastPulled_ms + lease_ms < now) ∧
        tbl'.active[c]? = none ∧ tbl'.gone.contains c = true)) := by
  induction l generalizing stale renew tbl with
  | nil =>
    refine ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, ⟨rfl, rfl⟩,
      fun _ _ => ⟨rfl, rfl, id⟩,
      fun _ _ h _ => ⟨h, id, (fun hc => by cases hc)⟩,
      (fun _ _ hc => by cases hc),
      fun _ h => Or.inl h⟩
  | cons x xs ih =>
    simp only [List.foldl_cons, expireStep]
    cases hx : tbl.active.get? x with
    | none =>
      have hx' : tbl.active[x]? = none := by simpa [Std.HashMap.get?_eq_getElem?] using hx
      obtain ⟨hs_m, hr_m, hg_m, ha_m, hown, hout, hfresh, hover, hstale⟩ := ih stale renew tbl
      refine ⟨hs_m, hr_m, hg_m, ha_m, hown, ?_, ?_, ?_, ?_⟩
      · intro c hc
        exact hout c (fun hm => hc (List.mem_cons_of_mem x hm))
      · intro c slot hA hle
        obtain ⟨h1, h2, h3⟩ := hfresh c slot hA hle
        refine ⟨h1, h2, fun hmem => ?_⟩
        cases hmem with
        | head => rw [hx'] at hA; cases hA
        | tail _ ht => exact h3 ht
      · intro c slot hmem hA hlt
        cases hmem with
        | head => rw [hx'] at hA; cases hA
        | tail _ ht => exact hover c slot ht hA hlt
      · intro c hc
        rcases hstale c hc with h0 | ⟨h1, h2, h3, h4⟩
        · exact Or.inl h0
        · exact Or.inr ⟨List.mem_cons_of_mem x h1, h2, h3, h4⟩
    | some xslot =>
      have hx' : tbl.active[x]? = some xslot := by simpa [Std.HashMap.get?_eq_getElem?] using hx
      by_cases hdue : xslot.lastPulled_ms + lease_ms < now
      · simp only [hdue, ↓reduceIte]
        obtain ⟨hs_m, hr_m, hg_m, ha_m, hown, hout, hfresh, hover, hstale⟩ :=
          ih (stale.push x) renew (tbl.evict x)
        refine ⟨fun c hc => hs_m c (by simp [Array.toList_push, hc]),
          hr_m,
          fun c hc => hg_m c (evict_gone_mono tbl x c hc),
          fun c hc => ha_m c (evict_active_none_mono tbl x c hc),
          ⟨hown.1.trans (evict_preserves_owners tbl x).1,
           hown.2.trans (evict_preserves_owners tbl x).2⟩,
          ?_, ?_, ?_, ?_⟩
        · intro c hc
          have hcx : c ≠ x := fun h => hc (h ▸ List.mem_cons_self)
          have hcxs : c ∉ xs := fun h => hc (List.mem_cons_of_mem x h)
          obtain ⟨h1, h2, h3⟩ := hout c hcxs
          refine ⟨h1.trans (evict_other_active tbl x c hcx),
            h2.trans (evict_other_gone tbl x c hcx), fun hcs => ?_⟩
          have := h3 hcs
          simp only [Array.toList_push, List.mem_append, List.mem_singleton, hcx, or_false] at this
          exact this
        · intro c slot hA hle
          have hcx : c ≠ x := by
            intro heq; subst heq; rw [hx'] at hA; cases hA; omega
          have hA' : (tbl.evict x).active[c]? = some slot := by
            rw [evict_other_active tbl x c hcx]; exact hA
          obtain ⟨h1, h2, h3⟩ := hfresh c slot hA' hle
          refine ⟨h1, fun hcs => ?_, fun hmem => ?_⟩
          · have := h2 hcs
            simp only [Array.toList_push, List.mem_append, List.mem_singleton, hcx, or_false] at this
            exact this
          · cases hmem with
            | head => exact absurd rfl hcx
            | tail _ ht => exact h3 ht
        · intro c slot hmem hA hlt
          cases hmem with
          | head =>
            refine ⟨hs_m x (by simp [Array.toList_push]),
              ha_m x (evict_erases_active tbl x),
              hg_m x (evict_marks_gone tbl x (by simp [hx']))⟩
          | tail _ ht =>
            by_cases hcx : c = x
            · subst hcx
              refine ⟨hs_m c (by simp [Array.toList_push]),
                ha_m c (evict_erases_active tbl c),
                hg_m c (evict_marks_gone tbl c (by simp [hx']))⟩
            · exact hover c slot ht (by rw [evict_other_active tbl x c hcx]; exact hA) hlt
        · intro c hc
          rcases hstale c hc with h0 | ⟨h1, ⟨slot, h2a, h2b⟩, h3, h4⟩
          · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h0
            rcases h0 with h0 | rfl
            · exact Or.inl h0
            · exact Or.inr ⟨List.mem_cons_self, ⟨xslot, hx', hdue⟩,
                ha_m c (evict_erases_active tbl c),
                hg_m c (evict_marks_gone tbl c (by simp [hx']))⟩
          · have hcx : c ≠ x := by
              intro heq; subst heq; rw [evict_erases_active] at h2a; cases h2a
            rw [evict_other_active tbl x c hcx] at h2a
            exact Or.inr ⟨List.mem_cons_of_mem x h1, ⟨slot, h2a, h2b⟩, h3, h4⟩
      · simp only [hdue, ↓reduceIte]
        obtain ⟨hs_m, hr_m, hg_m, ha_m, hown, hout, hfresh, hover, hstale⟩ :=
          ih stale (renew.push (xslot.lastPulled_ms + lease_ms, x)) tbl
        refine ⟨hs_m, fun p hp => hr_m p (by simp [Array.toList_push, hp]), hg_m, ha_m, hown,
          ?_, ?_, ?_, ?_⟩
        · intro c hc
          exact hout c (fun hm => hc (List.mem_cons_of_mem x hm))
        · intro c slot hA hle
          obtain ⟨h1, h2, h3⟩ := hfresh c slot hA hle
          refine ⟨h1, h2, fun hmem => ?_⟩
          cases hmem with
          | head =>
            rw [hx'] at hA; cases hA
            exact hr_m _ (by simp [Array.toList_push])
          | tail _ ht => exact h3 ht
        · intro c slot hmem hA hlt
          cases hmem with
          | head => rw [hx'] at hA; cases hA; omega
          | tail _ ht => exact hover c slot ht hA hlt
        · intro c hc
          rcases hstale c hc with h0 | ⟨h1, h2, h3, h4⟩
          · exact Or.inl h0
          · exact Or.inr ⟨List.mem_cons_of_mem x h1, h2, h3, h4⟩

/-- An active overdue candidate is evicted: added to `stale`, erased from `active`, and marked
`gone`. -/
theorem expireCandidates_overdue (st : StreamTable) (candidates : Array Nat) (lease_ms now : Nat)
    (c : Nat) (slot : StreamSlot)
    (hMem : c ∈ candidates.toList) (hAct : st.active[c]? = some slot)
    (hDue : slot.lastPulled_ms + lease_ms < now) :
    let ((stale, _), st') := st.expireCandidates candidates lease_ms now
    c ∈ stale.toList ∧ st'.active[c]? = none ∧ st'.gone.contains c = true := by
  unfold expireCandidates
  rw [← Array.foldl_toList]
  exact (expireStep_foldl_inv lease_ms now candidates.toList #[] #[] st).2.2.2.2.2.2.2.1
    c slot hMem hAct hDue

/-- An active non-overdue slot is preserved unchanged by `expireCandidates` (never added to
`stale`), and if listed in `candidates` its renewed deadline is returned in `renew`. -/
theorem expireCandidates_fresh (st : StreamTable) (candidates : Array Nat) (lease_ms now : Nat)
    (c : Nat) (slot : StreamSlot)
    (hAct : st.active[c]? = some slot) (hFresh : now ≤ slot.lastPulled_ms + lease_ms) :
    let ((stale, renew), st') := st.expireCandidates candidates lease_ms now
    st'.active[c]? = some slot ∧ c ∉ stale.toList ∧
      (c ∈ candidates.toList → (slot.lastPulled_ms + lease_ms, c) ∈ renew.toList) := by
  unfold expireCandidates
  rw [← Array.foldl_toList]
  obtain ⟨h1, h2, h3⟩ :=
    (expireStep_foldl_inv lease_ms now candidates.toList #[] #[] st).2.2.2.2.2.2.1
      c slot hAct hFresh
  exact ⟨h1, fun hc => by simpa using h2 hc, h3⟩

/-- Any connection not in `candidates` is completely untouched by `expireCandidates`. -/
theorem expireCandidates_outside (st : StreamTable) (candidates : Array Nat) (lease_ms now : Nat)
    (c : Nat) (hOut : c ∉ candidates.toList) :
    let ((stale, _), st') := st.expireCandidates candidates lease_ms now
    st'.active[c]? = st.active[c]? ∧ st'.gone[c]? = st.gone[c]? ∧ c ∉ stale.toList := by
  unfold expireCandidates
  rw [← Array.foldl_toList]
  obtain ⟨h1, h2, h3⟩ :=
    (expireStep_foldl_inv lease_ms now candidates.toList #[] #[] st).2.2.2.2.2.1 c hOut
  exact ⟨h1, h2, fun hc => by simpa using h3 hc⟩

/-- Every connection returned in `stale` was an active, overdue entry of `candidates` and is now
erased from `active` and marked `gone`. -/
theorem expireCandidates_stale_sound (st : StreamTable) (candidates : Array Nat)
    (lease_ms now : Nat) (c : Nat)
    (hStale : c ∈ (st.expireCandidates candidates lease_ms now).1.1.toList) :
    let (_, st') := st.expireCandidates candidates lease_ms now
    c ∈ candidates.toList ∧
      (∃ slot, st.active[c]? = some slot ∧ slot.lastPulled_ms + lease_ms < now) ∧
      st'.active[c]? = none ∧ st'.gone.contains c = true := by
  unfold expireCandidates at hStale ⊢
  rw [← Array.foldl_toList] at hStale ⊢
  have h := (expireStep_foldl_inv lease_ms now candidates.toList #[] #[] st).2.2.2.2.2.2.2.2 c hStale
  rcases h with h0 | h1
  · simp at h0
  · exact h1

theorem expireCandidates_preserves_owners (st : StreamTable) (candidates : Array Nat)
    (lease_ms now : Nat) :
    (st.expireCandidates candidates lease_ms now).2.owners = st.owners ∧
    (st.expireCandidates candidates lease_ms now).2.held = st.held := by
  unfold expireCandidates
  rw [← Array.foldl_toList]
  exact (expireStep_foldl_inv lease_ms now candidates.toList #[] #[] st).2.2.2.2.1

/-! #### `StreamTable` accounting invariants (`WellFormed`) -/

/-- No connection is both `active` and `gone`. -/
def ActiveGoneDisjoint (st : StreamTable) : Prop :=
  ∀ c, st.active.contains c = true → st.gone.contains c = false

/-- `owners` tracks exactly the connections that are either `active` or `gone`. -/
def OwnersCover (st : StreamTable) : Prop :=
  ∀ c, st.owners.contains c = (st.active.contains c || st.gone.contains c)

/-- Combined connection-accounting invariant for `StreamTable`. -/
def WellFormed (st : StreamTable) : Prop :=
  ActiveGoneDisjoint st ∧ OwnersCover st

theorem WellFormed.empty : WellFormed {} := by
  refine ⟨fun c h => by simp at h, fun c => by simp⟩

theorem own_clientConns (st : StreamTable) (c : Nat) (k : Client) :
    (st.own c k).clientConns k = st.clientConns k + 1 ∧
    (∀ k', k' ≠ k → (st.own c k).clientConns k' = st.clientConns k') := by
  unfold own clientConns
  refine ⟨by simp, fun k' hk' => ?_⟩
  simp [Std.HashMap.getD_insert, Ne.symm hk']

theorem disown_own_clientConns (st : StreamTable) (c : Nat) (k : Client) :
    ∀ k', ((st.own c k).disown c).clientConns k' = st.clientConns k' := by
  intro k'
  unfold own disown clientConns
  simp only [Std.HashMap.getElem?_insert, beq_self_eq_true, ↓reduceIte,
    Std.HashMap.getD_insert]
  by_cases hk : k' = k
  · subst hk
    by_cases h0 : st.held.getD k' 0 = 0
    · simp [h0]
    · have hge : ¬ (st.held.getD k' 0 + 1 ≤ 1) := by omega
      simp [hge]
  · have hne : (k == k') = false := by simpa [beq_iff_eq] using Ne.symm hk
    split
    · simp [Std.HashMap.getD_erase, hne, Std.HashMap.getD_insert]
    · simp [Std.HashMap.getD_insert, hne]

private theorem wellFormed_update_active {st : StreamTable} (hwf : st.WellFormed)
    (c : Nat) (slot : StreamSlot) (hAc : st.active.contains c = true)
    (hs : Std.HashMap String Nat) (bh : Std.HashMap ReqId Nat) :
    ({ st with active := st.active.insert c slot, handles := hs, byHead := bh } : StreamTable).WellFormed := by
  refine ⟨fun c' hc' => ?_, fun c' => ?_⟩
  · by_cases heq : c' = c
    · subst heq; exact hwf.1 c' hAc
    · have hne : (c == c') = false := by simpa [beq_iff_eq] using Ne.symm heq
      rw [Std.HashMap.contains_insert, hne, Bool.false_or] at hc'
      exact hwf.1 c' hc'
  · by_cases heq : c' = c
    · subst heq
      have hown := hwf.2 c'
      simp [hAc] at hown
      simp [hown]
    · have hne : (c == c') = false := by simpa [beq_iff_eq] using Ne.symm heq
      have hown := hwf.2 c'
      simp [Std.HashMap.contains_insert, hne, hown]

theorem WellFormed.evict {st : StreamTable} (hwf : st.WellFormed) (c : Nat) :
    (st.evict c).WellFormed := by
  unfold StreamTable.evict
  cases hA : st.active.get? c with
  | none => exact hwf
  | some _ =>
    have hAc : st.active.contains c = true := by
      simp [Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, hA]
    refine ⟨fun c' hc' => ?_, fun c' => ?_⟩
    · by_cases heq : c' = c
      · subst heq; simp at hc'
      · have hne : (c == c') = false := by simpa [beq_iff_eq] using Ne.symm heq
        rw [Std.HashMap.contains_erase, hne, Bool.not_false, Bool.true_and] at hc'
        rw [Std.HashMap.contains_insert, hne, Bool.false_or]
        exact hwf.1 c' hc'
    · by_cases heq : c' = c
      · subst heq
        have hown := hwf.2 c'
        simp [hAc] at hown
        simp [hown]
      · have hne : (c == c') = false := by simpa [beq_iff_eq] using Ne.symm heq
        have hown := hwf.2 c'
        simp [Std.HashMap.contains_erase, Std.HashMap.contains_insert, hne, hown]

theorem WellFormed.told {st : StreamTable} (hwf : st.WellFormed) (c : Nat)
    (hNotAct : st.active.contains c = false) :
    (st.told c).WellFormed := by
  unfold StreamTable.told StreamTable.disown
  dsimp only
  cases hk : st.owners[c]? with
  | none =>
    have hNotOwn : st.owners.contains c = false := by
      simp [Std.HashMap.contains_eq_isSome_getElem?, hk]
    refine ⟨fun c' hc' => ?_, fun c' => ?_⟩
    · by_cases heq : c' = c
      · subst heq; simp
      · have hne : (c == c') = false := by simpa [beq_iff_eq] using Ne.symm heq
        simp [Std.HashMap.contains_erase, hne, hwf.1 c' hc']
    · by_cases heq : c' = c
      · subst heq; simp [hNotOwn, hNotAct]
      · have hne : (c == c') = false := by simpa [beq_iff_eq] using Ne.symm heq
        simp [Std.HashMap.contains_erase, hne, hwf.2 c']
  | some k =>
    refine ⟨fun c' hc' => ?_, fun c' => ?_⟩
    · by_cases heq : c' = c
      · subst heq; simp
      · have hne : (c == c') = false := by simpa [beq_iff_eq] using Ne.symm heq
        simp [Std.HashMap.contains_erase, hne, hwf.1 c' hc']
    · by_cases heq : c' = c
      · subst heq; simp [hNotAct]
      · have hne : (c == c') = false := by simpa [beq_iff_eq] using Ne.symm heq
        simp [Std.HashMap.contains_erase, hne, hwf.2 c']

theorem WellFormed.createSub {st st' : StreamTable} {cfg : Db.Live.Config}
    {c now expires_s : Nat} {handle : String} {session : Option String} {k : Client}
    {watchMap : Std.HashMap Nat (Watch × Nat)} {a : Admit}
    (hwf : st.WellFormed) (hNotGone : st.gone.contains c = false)
    (h : st.createSub cfg c handle session k now expires_s watchMap = (a, st')) :
    st'.WellFormed := by
  unfold StreamTable.createSub at h
  split at h
  · split at h
    · cases h; exact hwf
    · cases h
      unfold own
      refine ⟨fun c' hc' => ?_, fun c' => ?_⟩
      · by_cases heq : c' = c
        · subst heq; exact hNotGone
        · have hne : (c == c') = false := by simpa [beq_iff_eq] using Ne.symm heq
          rw [Std.HashMap.contains_insert, hne, Bool.false_or] at hc'
          exact hwf.1 c' hc'
      · by_cases heq : c' = c
        · subst heq; simp
        · have hne : (c == c') = false := by simpa [beq_iff_eq] using Ne.symm heq
          simp [Std.HashMap.contains_insert, hne, hwf.2 c']
  · cases h; exact hwf

theorem WellFormed.rollbackSub {st : StreamTable} (hwf : st.WellFormed)
    (c : Nat) (handle : String) (hNotGone : st.gone.contains c = false) :
    (st.rollbackSub c handle).WellFormed := by
  unfold StreamTable.rollbackSub StreamTable.disown
  dsimp only
  cases hk : st.owners[c]? with
  | none =>
    have hNotOwn : st.owners.contains c = false := by
      simp [Std.HashMap.contains_eq_isSome_getElem?, hk]
    refine ⟨fun c' hc' => ?_, fun c' => ?_⟩
    · by_cases heq : c' = c
      · subst heq; simp at hc'
      · have hne : (c == c') = false := by simpa [beq_iff_eq] using Ne.symm heq
        rw [Std.HashMap.contains_erase, hne, Bool.not_false, Bool.true_and] at hc'
        exact hwf.1 c' hc'
    · by_cases heq : c' = c
      · subst heq; simp [hNotOwn, hNotGone]
      · have hne : (c == c') = false := by simpa [beq_iff_eq] using Ne.symm heq
        simp [Std.HashMap.contains_erase, hne, hwf.2 c']
  | some k =>
    refine ⟨fun c' hc' => ?_, fun c' => ?_⟩
    · by_cases heq : c' = c
      · subst heq; simp at hc'
      · have hne : (c == c') = false := by simpa [beq_iff_eq] using Ne.symm heq
        rw [Std.HashMap.contains_erase, hne, Bool.not_false, Bool.true_and] at hc'
        exact hwf.1 c' hc'
    · by_cases heq : c' = c
      · subst heq; simp [hNotGone]
      · have hne : (c == c') = false := by simpa [beq_iff_eq] using Ne.symm heq
        simp [Std.HashMap.contains_erase, hne, hwf.2 c']

theorem WellFormed.revokeSession {st : StreamTable} (hwf : st.WellFormed) (session : String) :
    (st.revokeSession session).2.WellFormed := by
  have hmeta := revokeSession_preserves_meta st session
  have hdom : ∀ c, (st.revokeSession session).2.active.contains c = st.active.contains c := by
    intro c
    simp only [Std.HashMap.contains_eq_isSome_getElem?]
    cases hA : st.active[c]? with
    | none => simp [revokeSession_preserves_absent st session c hA]
    | some slot =>
      by_cases hs : slot.session = some session
      · obtain ⟨slot', hget, _⟩ := revokeSession_all_matching_revoked st session c slot hA hs
        simp [hget]
      · simp [revokeSession_preserves_other st session c slot hA hs]
  refine ⟨fun c hc => ?_, fun c => ?_⟩
  · rw [hmeta.2.2.1]; rw [hdom] at hc; exact hwf.1 c hc
  · rw [hmeta.2.2.2.1, hmeta.2.2.1, hdom]; exact hwf.2 c

theorem WellFormed.expireCandidates {st : StreamTable} (hwf : st.WellFormed)
    (candidates : Array Nat) (lease_ms now : Nat) :
    (st.expireCandidates candidates lease_ms now).2.WellFormed := by
  unfold StreamTable.expireCandidates
  rw [← Array.foldl_toList]
  suffices ∀ (l : List Nat) (stale : Array Nat) (renew : Array (Nat × Nat)) (tbl : StreamTable),
      tbl.WellFormed → (l.foldl (expireStep lease_ms now) (stale, renew, tbl)).2.2.WellFormed from
    this candidates.toList #[] #[] st hwf
  intro l
  induction l with
  | nil => intro _ _ _ h; exact h
  | cons x xs ih =>
    intro stale renew tbl h
    simp only [List.foldl_cons, expireStep]
    cases hx : tbl.active.get? x with
    | none => exact ih _ _ _ h
    | some slot =>
      by_cases hdue : slot.lastPulled_ms + lease_ms < now
      · simp only [hdue, ↓reduceIte]; exact ih _ _ _ (h.evict x)
      · simp only [hdue, ↓reduceIte]; exact ih _ _ _ h

theorem WellFormed.attachSub {st : StreamTable} (hwf : st.WellFormed)
    (handle : String) (session : Option String) (now now_s : Nat) (headId : Option ReqId) :
    (st.attachSub handle session now now_s headId).2.WellFormed := by
  unfold StreamTable.attachSub
  cases hH : st.handles.get? handle with
  | none => exact hwf
  | some c =>
    dsimp only
    cases hA : st.active.get? c with
    | none => exact hwf
    | some slot =>
      have hAc : st.active.contains c = true := by
        simp [Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, hA]
      dsimp only
      by_cases hrev : slot.revoked = true
      · simp only [hrev, ↓reduceIte]; exact hwf.evict c
      · simp only [hrev]
        by_cases hbad : (session != slot.session || (!slot.watches.isEmpty && !(now_s < slot.expires_s))) = true
        · simp only [hbad, ↓reduceIte]; exact hwf.evict c
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
          exact wellFormed_update_active hwf c _ hAc st.handles _

theorem WellFormed.removeSub {st : StreamTable} (hwf : st.WellFormed)
    (token_s now now_s : Nat) (handle : String) (session : Option String) (ids : List Nat) :
    (st.removeSub token_s now now_s handle session ids).2.WellFormed := by
  unfold StreamTable.removeSub
  cases hH : st.handles.get? handle with
  | none => exact hwf
  | some c =>
    dsimp only
    cases hA : st.active.get? c with
    | none => exact hwf
    | some slot =>
      have hAc : st.active.contains c = true := by
        simp [Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, hA]
      dsimp only
      by_cases hrev : slot.revoked = true
      · simp only [hrev, ↓reduceIte]; exact hwf.evict c
      · simp only [hrev]
        by_cases hmis : (slot.session != session) = true
        · simp only [hmis, ↓reduceIte]; exact hwf
        · simp only [hmis, Bool.false_eq_true, ↓reduceIte]
          exact wellFormed_update_active hwf c _ hAc st.handles st.byHead

theorem WellFormed.disconnect {st : StreamTable} (hwf : st.WellFormed) (headId : ReqId) :
    (st.disconnect headId).2.WellFormed := by
  unfold StreamTable.disconnect
  cases st.byHead.get? headId with
  | none => exact hwf
  | some c =>
    have hwf' : ({ st with byHead := st.byHead.erase headId } : StreamTable).WellFormed := hwf
    dsimp only
    split
    · exact WellFormed.evict hwf' c
    · exact hwf'

end Lanes.Http.Live.StreamTable


