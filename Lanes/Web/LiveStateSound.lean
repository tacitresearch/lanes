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
  · -- A detached handle: only it changes.
    split at hrun
    · simp at hrun
    · split at hrun
      · simp at hrun
      · dsimp only at hrun
        split at hrun
        · simp at hrun
        · simp only [Prod.mk.injEq, Option.some.injEq] at hrun
          obtain ⟨⟨-, -, -, rfl⟩, rfl⟩ := hrun
          rfl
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

/-- A stream whose socket closed is let go at once: its connection waits in `gone` for `.gone`. -/
theorem disconnect_releases (st : StreamTable) (headId : ReqId) (c : Nat) (slot : StreamSlot)
    (hHead : st.byHead[headId]? = some c) (hAct : st.active[c]? = some slot) :
    (st.disconnect headId).1 = some c ∧ ((st.disconnect headId).2).gone.contains c = true ∧
      ((st.disconnect headId).2).active[c]? = none ∧
      ((st.disconnect headId).2).byHead[headId]? = none := by
  simp only [disconnect, Std.HashMap.get?_eq_getElem?, hHead]
  simp only [hAct]
  split <;> simp [evict, Std.HashMap.get?_eq_getElem?, hAct] <;> split <;> simp

/-- A POST subscription's handle is parked with its connection, to be kept detached once `.gone`
is sent. -/
theorem disconnect_parks (st : StreamTable) (headId : ReqId) (c : Nat) (slot : StreamSlot) (h : String)
    (hHead : st.byHead[headId]? = some c) (hAct : st.active[c]? = some slot)
    (hHandle : slot.handle = some h) (hLive : slot.revoked = false) :
    (((st.disconnect headId).2).parked[c]?).map (·.1) = some h := by
  simp [disconnect, Std.HashMap.get?_eq_getElem?, hHead, hAct, hHandle, hLive]

/-- `.gone` is sent for a connection at most once: one not active is not let go again. -/
theorem evict_absent (st : StreamTable) (c : Nat) (h : st.active[c]? = none) : st.evict c = st := by
  simp [evict, Std.HashMap.get?_eq_getElem?, h]

/-- `.gone c` sent: `c` is not waited on, and the machine holds it no more. -/
theorem told_releases (st : StreamTable) (c now : Nat) :
    (st.told c now).owners[c]? = none ∧ (st.told c now).gone.contains c = false := by
  unfold told
  dsimp only
  cases hk : st.owners[c]? with
  | none => simp [hk]
  | some k =>
    cases hp : st.parked[c]? with
    | none => simp [release]
    | some p =>
      obtain ⟨h, d⟩ := p
      dsimp only
      split <;> simp [release]

/-- A parked handle is kept detached once `.gone` is sent, still counted against its client. -/
theorem told_detaches (st : StreamTable) (c now : Nat) (k : Client) (h : String) (d : Detached)
    (hk : st.owners[c]? = some k) (hp : st.parked[c]? = some (h, d))
    (hFree : st.handles.contains h = false) (hNew : st.detached.contains h = false) :
    (st.told c now).detached[h]? = some { d with at_ms := now } ∧ (st.told c now).held = st.held := by
  simp [told, hk, hp, hFree, hNew]

/-- A detached handle with no room to open again, once its own stream is taken from its client's
count, is refused and kept as it was. -/
theorem reopen_refused {st : StreamTable} {cfg : Db.Live.Config} {handle : String} {d : Detached}
    {c : Nat} {k : Client} {now : Nat} {headId : Option ReqId}
    (hroom : (st.dropDetached handle).room cfg k ≠ .ok) :
    st.reopen cfg handle d c k now headId = (.refused ((st.dropDetached handle).room cfg k), st) := by
  unfold reopen
  dsimp only
  cases hr : (st.dropDetached handle).room cfg k with
  | ok => exact absurd hr hroom
  | full | share | taken => rfl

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
      (k.shared → st.clientConns k < cfg.conns_per_client_max) := by
  unfold room at h
  split at h
  · cases h
  · split at h
    · cases h
    · next h1 h2 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_le] at h2
      exact ⟨by omega, h2⟩

/-- **One client cannot stop another**: a client under its share is let in whatever others hold,
while the instance is under `conns_max`. -/
theorem room_of_under {st : StreamTable} {cfg : Db.Live.Config} {k : Client}
    (hall : st.size < cfg.conns_max) (hk : st.clientConns k < cfg.conns_per_client_max) :
    st.room cfg k = .ok := by
  simp [room, Nat.not_le.mpr hall, Nat.not_le.mpr hk]

/-- A client whose shares are applied, at its share, is answered `share`. -/
theorem room_share {st : StreamTable} {cfg : Db.Live.Config} {k : Client} (hs : k.shared = true)
    (hall : st.size < cfg.conns_max) (hk : cfg.conns_per_client_max ≤ st.clientConns k) :
    st.room cfg k = .share := by
  simp [room, Nat.not_le.mpr hall, hk, hs]

theorem createSub_bounded {st st' : StreamTable} {cfg : Db.Live.Config} {c now expires_s : Nat}
    {handle : String} {session : Option String} {k : Client} {watchMap : Std.HashMap Nat (Watch × Nat)}
    (h : st.createSub cfg c handle session k now expires_s watchMap = (.ok, st')) :
    st.size < cfg.conns_max ∧ (k.shared → st.clientConns k < cfg.conns_per_client_max) ∧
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
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hfree
      exact ⟨(room_ok hroom).1, (room_ok hroom).2, hfree.1, by simp [own, hold], by simp [own, hold]⟩
  · next refused hne =>
    simp only [Prod.mk.injEq] at h
    exact absurd h.1 hne

theorem hydrateStateless_bounded {st st' : StreamTable} {cfg : Db.Live.Config} {c now now_s token_s : Nat}
    {sub : StatelessSub} {session : Option String} {k : Client} {headId : Option ReqId} {reg : Bool}
    (h : st.hydrateStateless cfg c sub session k now now_s token_s headId reg = (.ok, st')) :
    st.size < cfg.conns_max ∧ (k.shared → st.clientConns k < cfg.conns_per_client_max) ∧
      (st'.active[c]?).isSome = true := by
  unfold hydrateStateless at h
  split at h
  · next hroom =>
    simp only [Prod.mk.injEq, true_and] at h
    subst h
    exact ⟨(room_ok hroom).1, (room_ok hroom).2, by simp [own, hold]⟩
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
