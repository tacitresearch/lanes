/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Model
public import Lanes.Db.ReadOnly

/-! The store in memory: every call is one step of one state. Theorems: `Lanes/Db/MemorySound.lean`. -/

@[expose] public section

namespace Lanes.Db.Memory

/-- The ids between the first of one call and the first of another. -/
def block : Nat := 1024

/-- Which block the call numbered `n` has. Calls take the blocks of each eight in reverse, so
that their ids are in no order of time and are not dense, as those of several instances are. -/
def slot (n : Nat) : Nat := n / 8 * 8 + (7 - n % 8)

def first (n : Nat) : Nat := 1 + slot n * block

structure State where
  db : Db
  /-- The calls that were given ids. -/
  drawn : Nat := 0

def context (moment : Moment) (n ids : Nat) : Handler.Ctx ids := Ids.context moment (first n) ids

variable {Q A : Type}

/-- A call, at once: a query on the database, or the call's transaction. -/
def step (h : Handler Q A) (queries : Queries h) (moment : Moment) (q : Q) (s : State) :
    Result A × State :=
  match queries q with
  | some r =>
    match r.val.run s.db with
    | .ok a => (.committed a, { s with drawn := s.drawn + 1 })
    | .error why => (.failed (.aborted why), { s with drawn := s.drawn + 1 })
  | none =>
    let (result, db) := h.call (context moment s.drawn h.ids) q s.db
    (result, { db, drawn := s.drawn + 1 })

end Lanes.Db.Memory
