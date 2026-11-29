/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.ReadOnly

/-! What an application gives a store to run, whichever store it is. -/

@[expose] public section

namespace Lanes.Db

/-- The sequence of a store that a program's ids are drawn from, a block at a time. -/
structure Ids.Sequence where
  name : String := "lanes_ids"
  block : Nat := 1024
  deriving DecidableEq, Repr

structure Program (Q A : Type) where
  schema : Schema
  handler : Handler Q A
  ids : Option Ids.Sequence := none
  fits : handler.ids ≤ (ids.map (·.block)).getD 0 := by exact Nat.le_of_ble_eq_true rfl
  /-- The requests a store may run read only. -/
  queries : Queries handler := fun _ => none
  /-- The name a request's calls are counted under: one of a few, never the request's data. -/
  kind : Q → String := fun _ => "all"

end Lanes.Db
