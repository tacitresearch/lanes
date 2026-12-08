/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes
public import Lanes.Proofs

/-! A jobs table on its own as a database of one table, for the tests of the queue and the worker. -/

@[expose] public section

namespace LanesTests.Standalone

open Lanes Lanes.Db Lanes.Db.Jobs

structure JobsDb (_name : String) where
  jobs : TableMap Int64 JobRow := ∅
  deriving DecidableEq, Repr, Hashable

instance {name : String} : EmptyCollection (JobsDb name) := ⟨⟨∅⟩⟩
instance {name : String} : Inhabited (JobsDb name) := ⟨⟨∅⟩⟩
instance {name : String} : Tables (JobsDb name) :=
  ⟨fun db raw => (JobRow.tableCodec name).Represents db.jobs raw⟩

def jobsRef (name : String) : TableRef (JobsDb name) Int64 JobRow where
  codec := JobRow.tableCodec name
  getMap db := db.jobs
  setMap _ m := { jobs := m }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl
  rep_get _ _ h := h
  rep_set _ _ _ _ _ hm _ _ := hm

theorem jobs_keyIndexed {W : Type} (name : String) (payload : Payload W) :
    Queue.KeyIndexed ({ ref := jobsRef name, payload } : Queue (JobsDb name) W) := by
  intro m v
  simp only [TableRef.clashes, Table.clashes, jobsRef, JobRow.tableCodec,
    JobRow.table, byKey, byDue, List.any_map, Table.keyOf, JobRow.toRow, Index.project,
    List.any_cons, List.any_nil, Bool.true_and, Bool.false_and, Bool.or_false]
  congr 1; funext kv
  rw [Bool.eq_iff_iff]
  simp [bne_iff_ne]

end LanesTests.Standalone
