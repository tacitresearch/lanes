/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Gate
import Std.Data.TreeSet.Lemmas

/-! Soundness of the ordered-set `Gate.Pending` against the list reference `Gate`. -/

@[expose] public section

namespace Lanes.Http.Gate.Pending

open Lanes.Runtime (ReqId)

variable {α : Type}

/-- The set holds the ids of the list, which has no repeats, and as many. -/
def Holds (set : Gate.Pending) (pending : List ReqId) : Prop :=
  pending.Nodup ∧ set.size = pending.length ∧ ∀ id, id ∈ set ↔ id ∈ pending

theorem holds_empty : Holds {} [] :=
  ⟨List.nodup_nil, by simp, fun _ => by simp⟩

theorem Holds.insert {set : Gate.Pending} {pending : List ReqId} (h : Holds set pending)
    {id : ReqId} (hnew : id ∉ pending) : Holds (set.insert id) (id :: pending) := by
  obtain ⟨hnodup, hsize, hmem⟩ := h
  have hout : id ∉ set := mt (hmem id).1 hnew
  refine ⟨List.nodup_cons.mpr ⟨hnew, hnodup⟩, ?_, fun a => ?_⟩
  · simp [Std.TreeSet.size_insert, hout, hsize]
  · rw [Std.TreeSet.mem_insert, hmem a, Nat.compare_eq_eq, List.mem_cons, eq_comm]

theorem Holds.erase {set : Gate.Pending} {pending : List ReqId} (h : Holds set pending)
    {id : ReqId} (hin : id ∈ pending) : Holds (set.erase id) (pending.erase id) := by
  obtain ⟨hnodup, hsize, hmem⟩ := h
  have hmember : id ∈ set := (hmem id).2 hin
  refine ⟨hnodup.erase id, ?_, fun a => ?_⟩
  · simp [Std.TreeSet.size_erase, hmember, hsize, List.length_erase_of_mem hin]
  · rw [Std.TreeSet.mem_erase, hnodup.mem_erase_iff, hmem a, ne_eq, Nat.compare_eq_eq, ne_eq, eq_comm]

/-- On an arrival the set decides what the gate decides on the list it holds. -/
theorem admit_holds (config : GateConfig) {set : Gate.Pending}
    {pending : List ReqId} (h : Holds set pending) (id : ReqId) (decoded : Except Response α) :
    (Pending.admit config set id decoded).2 = (Gate.admit config pending id decoded).2
      ∧ Holds (Pending.admit config set id decoded).1 (Gate.admit config pending id decoded).1 := by
  unfold Pending.admit Gate.admit
  by_cases hin : id ∈ pending
  · simp only [(h.2.2 id).2 hin, hin, ↓reduceIte]
    exact ⟨trivial, h⟩
  · simp only [mt (h.2.2 id).1 hin, hin, ↓reduceIte, h.2.1]
    split
    · exact ⟨rfl, h⟩
    · cases decoded with
      | error response => exact ⟨rfl, h⟩
      | ok x => exact ⟨rfl, h.insert hin⟩

/-- On an answer the set decides what the gate decides on the list it holds. -/
theorem receive_holds {set : Gate.Pending} {pending : List ReqId}
    (h : Holds set pending) (answer : ReqId × Response) :
    (receive (α := α) set answer).2 = (Gate.receive (α := α) pending answer).2
      ∧ Holds (receive (α := α) set answer).1 (Gate.receive (α := α) pending answer).1 := by
  unfold receive Gate.receive
  by_cases hin : answer.1 ∈ pending
  · simp only [(h.2.2 _).2 hin, hin, ↓reduceIte]
    exact ⟨trivial, h.erase hin⟩
  · simp only [mt (h.2.2 _).1 hin, hin, ↓reduceIte]
    exact ⟨trivial, h⟩

/-- At a deadline the set decides what the gate decides on the list it holds. -/
theorem expire_holds {set : Gate.Pending} {pending : List ReqId}
    (h : Holds set pending) (id : ReqId) :
    (expire (α := α) set id).2 = (Gate.expire (α := α) pending id).2
      ∧ Holds (expire (α := α) set id).1 (Gate.expire (α := α) pending id).1 := by
  unfold expire Gate.expire
  by_cases hin : id ∈ pending
  · simp only [(h.2.2 _).2 hin, hin, ↓reduceIte]
    exact ⟨trivial, h.erase hin⟩
  · simp only [mt (h.2.2 _).1 hin, hin, ↓reduceIte]
    exact ⟨trivial, h⟩

/-- When the core stops the set disarms the deadlines the gate disarms on the list it holds, in
its own order, and both are left empty. -/
theorem stop_holds {set : Gate.Pending} {pending : List ReqId}
    (h : Holds set pending) :
    (stop (α := α) set).2.Perm (Gate.stop (α := α) pending).2
      ∧ Holds (stop (α := α) set).1 (Gate.stop (α := α) pending).1 := by
  refine ⟨List.Perm.map _ ?_, holds_empty⟩
  have hnodup : set.toList.Nodup :=
    Std.TreeSet.distinct_toList.imp fun hne heq => hne (Nat.compare_eq_eq.mpr heq)
  exact (List.perm_ext_iff_of_nodup hnodup h.1).2 fun a => by rw [Std.TreeSet.mem_toList, h.2.2 a]

/-- A set that holds a list within `pending_max` holds no more ids than that. -/
theorem Holds.size_le {set : Gate.Pending} {pending : List ReqId} (h : Holds set pending)
    {config : GateConfig} (hle : pending.length ≤ config.pending_max) : set.size ≤ config.pending_max :=
  h.2.1 ▸ hle

end Lanes.Http.Gate.Pending
