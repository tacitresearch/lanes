/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.DbM

/-! Steps over a state no raw database stores, for test harnesses that drive raw `Sql.Op`s. -/

@[expose] public section

namespace Lanes.Db

/-- No raw database stores an `S`: steps over it claim no agreement with SQL, and
`DbM.runViaSql_eq_run` says nothing about them. -/
@[reducible] def DbState.vacuous (S : Type) : DbState S where
  Stores _ _ := False
  stores_clearUnlogged h := h.elim

def ReadOp.vacuous {S β : Type} (spec : ReadSpec S β) : @ReadOp S β (.vacuous S) :=
  @ReadOp.mk S β (.vacuous S) spec (fun _ _ h => h.elim)

def WriteOp.vacuous {S β : Type} (spec : WriteSpec S β) : @WriteOp S β (.vacuous S) :=
  @WriteOp.mk S β (.vacuous S) spec (fun _ _ h => h.elim)

end Lanes.Db

namespace Lanes.Testing.VacuousDb

open Lanes.Db

scoped instance : DbState Sql.Schema := .vacuous _
scoped instance : DbState Lanes.Db.Sql.State := .vacuous _
scoped instance {K V : Type} : DbState (TableMap K V) := .vacuous _

end Lanes.Testing.VacuousDb
