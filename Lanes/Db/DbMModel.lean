/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.DbM
public import Lanes.Model.Spec

/-! The `SERIALIZABLE` store as a minimal step relation: from the initial database, any command of
`h` that commits advances the durable state, and a database crash resets `unlogged` tables;
aborted, failed, or refused calls leave the database unchanged. -/

@[expose] public section

namespace Lanes.Db.DbM

open Lanes.Db.Sql

open Lanes.Model

namespace Semantics

/-! ## Polymorphic GADT `SERIALIZABLE` store specification (`Semantics.spec` & `Semantics.sqlSpec`) -/

/-- Durable committed database state. -/
structure Snapshot (D : Type) where
  db : D

/-- Store transition event: one committed command at moment `m` with id supply `ids`, or a
database crash resetting `unlogged` tables. -/
inductive Event (Cmd : Type → Type) : Type 1 where
  | commit {R : Type} (cmd : Cmd R) (m : Moment) (ids : Nat → Int64)
  | crash

/-- How a store runs one command from database `D`: its answer and next database, its typed
abort, or `none` when it runs neither. -/
abbrev Exec (D E : Type) (Cmd : Type → Type) :=
  ∀ {R : Type}, Cmd R → Moment → (Nat → Int64) → D → Option (Except E (R × D))

/-- Single-step relation of a `SERIALIZABLE` store: any committed command advances `db`, and a
database crash resets `unlogged` tables via `clear`. Aborted, failed, or refused attempts leave
`db` unchanged, and a lost `COMMIT` that takes effect later is simply another `.commit` step. -/
inductive Step {D E : Type} {Cmd : Type → Type} (exec : Exec D E Cmd) (clear : D → D) :
    Snapshot D → Event Cmd → Snapshot D → Prop where
  | commit {w : Snapshot D} {R : Type} {cmd : Cmd R} {m : Moment} {ids : Nat → Int64}
      {a : R} {db' : D} :
      exec cmd m ids w.db = some (.ok (a, db')) →
      Step exec clear w (.commit cmd m ids) { db := db' }
  | crash {w : Snapshot D} :
      Step exec clear w .crash { db := clear w.db }

/-- Commands of `h` run by `DbM.run` on the typed state. -/
def leanExec {S E : Type} [DbState S] {Cmd : Type → Type} (h : CmdHandler S E Cmd) :
    Exec S E Cmd := fun cmd m ids db =>
  some (((h.run cmd).run m ids 0 db).map fun (a, db', _) => (a, db'))

/-- Commands of `h` run by `DbM.runViaSql` on the raw database; a refused or failed run is
neither a commit nor a typed abort. -/
def sqlExec {S E : Type} [DbState S] {Cmd : Type → Type} (h : CmdHandler S E Cmd) :
    Exec Sql.State E Cmd := fun cmd m ids raw =>
  match (h.run cmd).runViaSql m ids 0 raw with
  | .ok (a, raw', _) => some (.ok (a, raw'))
  | .error (.aborted e) => some (.error e)
  | .error (.sql _) => none

/-- Store-level `Lanes.Model.Spec` for `h : CmdHandler S E Cmd` starting from `initDb`. -/
def spec {S E : Type} [DbState S] {Cmd : Type → Type} (h : CmdHandler S E Cmd) (initDb : S) :
    Spec (Snapshot S) (Event Cmd) where
  init w := w = { db := initDb }
  Tr := Step (leanExec h) DbState.clearUnlogged

/-- SQL-level store `Spec` running every `DbM` command via `DbM.runViaSql` from raw `initRaw`. -/
def sqlSpec {S E : Type} [DbState S] {Cmd : Type → Type} (h : CmdHandler S E Cmd) (initRaw : Sql.State) :
    Spec (Snapshot Sql.State) (Event Cmd) where
  init w := w = { db := initRaw }
  Tr := Step (sqlExec h) (·.clearUnlogged (DbState.schema S))

end Semantics

end Lanes.Db.DbM
