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
def block : Nat := 256

/-- A process begins below this: its ids are then below 2^53, and exact as JSON numbers. -/
def begin_max : Nat := 2 ^ 44

/-- Which block the call numbered `n` has. Calls take the blocks of each eight in reverse, so
that their ids are in no order of time and are not dense, as those of several instances are. -/
def slot (n : Nat) : Nat := n / 8 * 8 + (7 - n % 8)

def first (n : Nat) : Nat := 1 + slot n * block

/-- The number of the first call answered `unavailable`: from it on, a call's ids would pass
2^63 and wrap, as `(next_max + 8) * block = 2^63`. -/
def next_max : Nat := 2 ^ 55 - 8

structure State where
  db : Db
  /-- The number of the next call. A process's calls are numbered from where it begins, so that
  no other process gives their ids. -/
  next : Nat

def context (moment : Moment) (n ids : Nat) : Handler.Ctx ids := Ids.context moment (first n) ids

variable {Q A : Type}

/-- A call, at once: a query on the database, or the call's transaction. A handler is stepped
only with a proof that a block holds its ids; a call numbered from `next_max` on is answered
`unavailable` and given no ids. -/
def step (h : Handler Q A) (_fits : h.ids ≤ block) (queries : Queries h) (moment : Moment) (q : Q)
    (s : State) : Result A × State :=
  if s.next < next_max then
    match queries q with
    | some r =>
      match r.val.run s.db with
      | .ok a => (.committed a, { s with next := s.next + 1 })
      | .error why => (.failed (.aborted why), { s with next := s.next + 1 })
    | none =>
      let (result, db) := h.call (context moment s.next h.ids) q s.db
      (result, { db, next := s.next + 1 })
  else (.failed .unavailable, { s with next := s.next + 1 })

end Lanes.Db.Memory
