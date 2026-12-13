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

theorem disconnect_handle_keeps (st : StreamTable) (headId : ReqId) (c : Nat) (slot : StreamSlot)
    (h : String) (hHead : st.byHead[headId]? = some c) (hAct : st.active[c]? = some slot)
    (hHandle : slot.handle = some h) :
    (st.disconnect headId).1 = none ∧
      ((st.disconnect headId).2).byHead[headId]? = none ∧
      ((st.disconnect headId).2).handles[h]? = st.handles[h]? ∧
      ((st.disconnect headId).2).active[c]? = some { slot with headId := none } := by
  simp [disconnect, hHead, hAct, hHandle]

theorem disconnect_stateless_evicts (st : StreamTable) (headId : ReqId) (c : Nat)
    (slot : StreamSlot) (hHead : st.byHead[headId]? = some c) (hAct : st.active[c]? = some slot)
    (hHandle : slot.handle = none) :
    st.disconnect headId = (some c, st.evict c) := by
  simp [disconnect, hHead, hAct, hHandle]

theorem startKey_postgres_watched_refused :
    ∃ why, startKey .postgres true false = .refused why :=
  ⟨_, rfl⟩

theorem startKey_given (choice : Db.Choice) (watched : Bool) :
    startKey choice watched true = .given := rfl

theorem evict_erases_active (st : StreamTable) (c : Nat) :
    (st.evict c).active[c]? = none := by
  simp [evict]

theorem evict_marks_gone (st : StreamTable) (c : Nat) :
    (st.evict c).gone.contains c = true := by
  simp [evict]

theorem takeOut_revoked_noop (st : StreamTable) (out : Out) (slot : StreamSlot)
    (hAct : st.active[match out with | .changed c _ | .resync c | .refused c _ | .full c => c]? = some slot)
    (hRev : slot.revoked = true) :
    st.takeOut out = (none, st) := by
  unfold takeOut
  cases out <;> simp_all

theorem takeOut_absent_noop (st : StreamTable) (out : Out)
    (hAct : st.active[match out with | .changed c _ | .resync c | .refused c _ | .full c => c]? = none) :
    st.takeOut out = (none, st) := by
  unfold takeOut
  cases out <;> simp_all

theorem createSub_bounded {st st' : StreamTable} {conns_max c now expires_s : Nat}
    {handle : String} {session : Option String} {watchMap : Std.HashMap Nat (Watch × Nat)}
    (h : st.createSub conns_max c handle session now expires_s watchMap = (true, st')) :
    st.active.size + st.gone.size < conns_max ∧
      st.handles.contains handle = false ∧
      st'.handles[handle]? = some c ∧
      (st'.active[c]?).isSome = true := by
  unfold createSub at h
  split at h
  · next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
    simp only [Prod.mk.injEq, true_and] at h
    subst h
    refine ⟨hcond.1, hcond.2, by simp, by simp⟩
  · simp at h

theorem hydrateStateless_bounded {st st' : StreamTable} {conns_max c now now_s token_s : Nat}
    {sub : StatelessSub} {session : Option String} {headId : Option ReqId} {reg : Bool}
    (h : st.hydrateStateless conns_max c sub session now now_s token_s headId reg = (true, st')) :
    st.active.size + st.gone.size < conns_max ∧
      (st'.active[c]?).isSome = true := by
  unfold hydrateStateless at h
  split at h
  · next hlt =>
    simp only [Prod.mk.injEq, true_and] at h
    subst h
    exact ⟨hlt, by simp⟩
  · simp at h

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
