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

end Lanes.Http.Live.StreamTable
