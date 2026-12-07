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

abbrev JobsDb (name : String) := OneTable (JobRow.tableCodec name)

def jobsRef (name : String) : TableRef (JobsDb name) Int64 JobRow :=
  OneTable.ref (JobRow.tableCodec name)

theorem jobs_keyIndexed (name : String) : Queue.KeyIndexed (jobsRef name) := by
  intro m v
  simp only [TableRef.clashes, Table.clashes, jobsRef, OneTable.ref, JobRow.tableCodec,
    JobRow.tableOf, JobRow.table, byKey, byDue, List.any_map, Table.keyOf, JobRow.toRow, Index.project,
    List.any_cons, List.any_nil, Bool.true_and, Bool.false_and, Bool.or_false]
  congr 1; funext kv
  rw [Bool.eq_iff_iff]
  simp [bne_iff_ne]

end LanesTests.Standalone
