/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.DbM
public import Lanes.Model.Spec

/-! The `SERIALIZABLE` store as a step relation: commands interleave, fail, abort, are lost and commit late or never, and a crash keeps what committed. -/

@[expose] public section

namespace Lanes.Db.DbM

open Lanes.Model

namespace Store

/-! ## Polymorphic GADT `SERIALIZABLE` store specification (`Store.spec` & `Store.sqlSpec`) -/

/-- A submitted command of arbitrary return type `R`, tagged with its call id. -/
inductive PackedCmd (Cmd : Type → Type) : Type 1 where
  | mk {R : Type} (id : Nat) (cmd : Cmd R) : PackedCmd Cmd

/-- A completed command's outcome waiting to be delivered to its caller. -/
inductive PackedOutcome (E : Type) : Type 1 where
  | mk {R : Type} (id : Nat) (outcome : Outcome E R) : PackedOutcome E

/-- Store state across concurrent callers, retries, lost commits, and crashes. -/
structure Snapshot (S E : Type) (Cmd : Type → Type) : Type 1 where
  /-- Durable committed database state (survives crashes and restarts). -/
  db : S
  /-- Commands sent and not yet committed, aborted, failed, or lost. -/
  pending : List (PackedCmd Cmd) := []
  /-- Commands that have already committed or aborted, awaiting reply delivery. -/
  done : List (PackedOutcome E) := []
  /-- Commands answered `.unknown` before taking effect (may still commit later, or never). -/
  lost : List (PackedCmd Cmd) := []
  /-- Number of crashes/restarts observed so far. -/
  crashes : Nat := 0

/-- Store transition events for an indexed GADT `Cmd : Type → Type`. -/
inductive Event (E : Type) (Cmd : Type → Type) : Type 1 where
  | send {R : Type} (id : Nat) (cmd : Cmd R)
  | commitPending {R : Type} (id : Nat) (cmd : Cmd R) (m : Moment) (ids : Nat → Int64)
  | abortPending {R : Type} (id : Nat) (cmd : Cmd R) (m : Moment) (ids : Nat → Int64) (e : E)
  | failPending {R : Type} (id : Nat) (cmd : Cmd R) (why : Failure)
  | losePending {R : Type} (id : Nat) (cmd : Cmd R)
  | commitLost {R : Type} (id : Nat) (cmd : Cmd R) (m : Moment) (ids : Nat → Int64)
  | dropLost {R : Type} (id : Nat) (cmd : Cmd R)
  | deliver {R : Type} (id : Nat) (outcome : Outcome E R)
  | loseReply {R : Type} (id : Nat) (outcome : Outcome E R)
  | crash (inFlightLost : List (PackedCmd Cmd))

/-- Nondeterministic removal of one matching element from a list. -/
inductive RemoveOne {α : Type u} (x : α) : List α → List α → Prop where
  | head (xs : List α) : RemoveOne x (x :: xs) xs
  | tail (y : α) {xs ys : List α} : RemoveOne x xs ys → RemoveOne x (y :: xs) (y :: ys)

/-- How a store runs one command from database `D`: its answer and next database, its typed
abort, or `none` when it runs neither. -/
abbrev Exec (D E : Type) (Cmd : Type → Type) :=
  ∀ {R : Type}, Cmd R → Moment → (Nat → Int64) → D → Option (Except E (R × D))

/-- Single-step relation of a `SERIALIZABLE` store running commands with `exec`, admitting
concurrent interleavings, retries/failures, typed aborts, lost commits, and crashes. -/
inductive Step {D E : Type} {Cmd : Type → Type} (exec : Exec D E Cmd) :
    Snapshot D E Cmd → Event E Cmd → Snapshot D E Cmd → Prop where
  | send {w : Snapshot D E Cmd} {R : Type} (id : Nat) (cmd : Cmd R) :
      Step exec w (.send id cmd) { w with pending := w.pending ++ [.mk id cmd] }
  | commitPending {w : Snapshot D E Cmd} {R : Type} {id : Nat} {cmd : Cmd R}
      {m : Moment} {ids : Nat → Int64} {rest : List (PackedCmd Cmd)} {a : R} {db' : D} :
      RemoveOne (.mk id cmd) w.pending rest →
      exec cmd m ids w.db = some (.ok (a, db')) →
      Step exec w (.commitPending id cmd m ids)
        { w with db := db', pending := rest, done := w.done ++ [.mk id (.ok a)] }
  | abortPending {w : Snapshot D E Cmd} {R : Type} {id : Nat} {cmd : Cmd R}
      {m : Moment} {ids : Nat → Int64} {rest : List (PackedCmd Cmd)} {e : E} :
      RemoveOne (.mk id cmd) w.pending rest →
      exec cmd m ids w.db = some (.error e) →
      Step exec w (.abortPending id cmd m ids e)
        { w with pending := rest, done := w.done ++ [.mk id (.aborted e : Outcome E R)] }
  | failPending {w : Snapshot D E Cmd} {R : Type} {id : Nat} {cmd : Cmd R}
      {why : Failure} {rest : List (PackedCmd Cmd)} :
      RemoveOne (.mk id cmd) w.pending rest →
      Step exec w (.failPending id cmd why) { w with pending := rest }
  | losePending {w : Snapshot D E Cmd} {R : Type} {id : Nat} {cmd : Cmd R}
      {rest : List (PackedCmd Cmd)} :
      RemoveOne (.mk id cmd) w.pending rest →
      Step exec w (.losePending id cmd)
        { w with pending := rest, lost := w.lost ++ [.mk id cmd] }
  | commitLost {w : Snapshot D E Cmd} {R : Type} {id : Nat} {cmd : Cmd R}
      {m : Moment} {ids : Nat → Int64} {rest : List (PackedCmd Cmd)} {a : R} {db' : D} :
      RemoveOne (.mk id cmd) w.lost rest →
      exec cmd m ids w.db = some (.ok (a, db')) →
      Step exec w (.commitLost id cmd m ids) { w with db := db', lost := rest }
  | dropLost {w : Snapshot D E Cmd} {R : Type} {id : Nat} {cmd : Cmd R}
      {rest : List (PackedCmd Cmd)} :
      RemoveOne (.mk id cmd) w.lost rest →
      Step exec w (.dropLost id cmd) { w with lost := rest }
  | deliver {w : Snapshot D E Cmd} {R : Type} {id : Nat} {outcome : Outcome E R}
      {rest : List (PackedOutcome E)} :
      RemoveOne (.mk id outcome) w.done rest →
      Step exec w (.deliver id outcome) { w with done := rest }
  | loseReply {w : Snapshot D E Cmd} {R : Type} {id : Nat} {outcome : Outcome E R}
      {rest : List (PackedOutcome E)} :
      RemoveOne (.mk id outcome) w.done rest →
      Step exec w (.loseReply id outcome) { w with done := rest }
  | crash {w : Snapshot D E Cmd} (inFlightLost : List (PackedCmd Cmd)) :
      (∀ c, c ∈ inFlightLost → c ∈ w.pending) →
      Step exec w (.crash inFlightLost)
        { db := w.db, pending := [], done := [], lost := w.lost ++ inFlightLost,
          crashes := w.crashes + 1 }

/-- Commands of `h` run by `DbM.run` on the typed state. -/
def leanExec {S E : Type} [Tables S] {Cmd : Type → Type} (h : CmdHandlerE S E Cmd) :
    Exec S E Cmd := fun cmd m ids db =>
  some (((h.run cmd).run m ids 0 db).map fun (a, db', _) => (a, db'))

/-- Commands of `h` run by `DbM.runViaSql` on the raw database; a refused or failed run is
neither a commit nor a typed abort. -/
def sqlExec {S E : Type} [Tables S] {Cmd : Type → Type} (h : CmdHandlerE S E Cmd) :
    Exec Db E Cmd := fun cmd m ids raw =>
  match (h.run cmd).runViaSql m ids 0 raw with
  | .ok (a, raw', _) => some (.ok (a, raw'))
  | .error (.aborted e) => some (.error e)
  | .error (.sql _) => none

/-- Store-level `Lanes.Model.Spec` for `h : CmdHandlerE S E Cmd` starting from `initDb`. -/
def spec {S E : Type} [Tables S] {Cmd : Type → Type} (h : CmdHandlerE S E Cmd) (initDb : S) :
    Spec (Snapshot S E Cmd) (Event E Cmd) where
  init w := w = { db := initDb }
  Tr := Step (leanExec h)

/-- SQL-level store `Spec` running every `DbM` command via `DbM.runViaSql` from raw `initRaw`. -/
def sqlSpec {S E : Type} [Tables S] {Cmd : Type → Type} (h : CmdHandlerE S E Cmd) (initRaw : Db) :
    Spec (Snapshot Db E Cmd) (Event E Cmd) where
  init w := w = { db := initRaw }
  Tr := Step (sqlExec h)

end Store

end Lanes.Db.DbM
