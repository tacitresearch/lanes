/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.DbM

/-! Steps over a state no raw database stores, for test harnesses that drive raw `SqlOp`s. -/

@[expose] public section

namespace Lanes.Db

/-- No raw database stores an `S`: steps over it claim no agreement with SQL, and
`DbM.runViaSql_eq_run` says nothing about them. -/
@[reducible] def Tables.unstored (S : Type) : Tables S where
  Rep _ _ := False
  rep_clearUnlogged h := h.elim

instance : Tables Schema := .unstored _
instance : Tables Lanes.Db.Raw := .unstored _
instance {K V : Type} : Tables (TableMap K V) := .unstored _

def ReadOp.unstored {S β : Type} (spec : ReadSpec S β) : @ReadOp S β (.unstored S) :=
  @ReadOp.mk S β (.unstored S) spec (fun _ _ h => h.elim)

def WriteOp.unstored {S β : Type} (spec : WriteSpec S β) : @WriteOp S β (.unstored S) :=
  @WriteOp.mk S β (.unstored S) spec (fun _ _ h => h.elim)

end Lanes.Db
