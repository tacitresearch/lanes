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
