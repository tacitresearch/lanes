/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes
public import Lanes.Testing.FindDb

/-! Stories and the votes on them, whose rows an invariant links: what `LanesTests/Find.lean` searches. -/

@[expose] public section

namespace LanesTests.Find

open Lanes Lanes.Db Lanes.Find

lanes_data structure Story where
  id : Int64
  score : Int64
  deriving DecidableEq, Repr
  table stories key id

lanes_data structure Vote where
  story : Int64
  voter : String
  deriving DecidableEq, Repr
  table votes key story, voter

lanes_data inductive Request where
  | submit
  | vote (story : Int64) (voter : String)
  | remove (story : Int64)
  | front
  deriving DecidableEq, Repr, Sample

inductive Answer where
  | done
  | refused
  | front (stories : List Story)
  deriving DecidableEq, Repr

structure Faults where
  /-- A vote is added without looking for its story's. -/
  voteTwice : Bool := false
  /-- A story with votes is removed. -/
  removeVoted : Bool := false

def submit (id : Int64) : Txn Answer := do
  if ← stories.insert { id, score := 0 } then return .done else return .refused

def vote (f : Faults) (story : Int64) (voter : String) : Txn Answer := do
  match ← stories.get [.int story] with
  | none => return .refused
  | some s =>
    let added ← votes.insert { story, voter }
    if !added && !f.voteTwice then return .refused
    let _ ← stories.update { s with score := s.score + 1 }
    return .done

def remove (f : Faults) (story : Int64) : Txn Answer := do
  let found ← votes.scan { table := votes.table, eq := [.int story], limit := 1 }
  if !found.isEmpty && !f.removeVoted then return .refused
  if ← stories.delete [.int story] then return .done else return .refused

def handler (f : Faults) : Handler Request Answer where
  ids := 1
  txnAt c
    | .submit => submit (c.id 0)
    | .vote story voter => vote f story voter
    | .remove story => remove f story
    | .front => .front <$> stories.scan { table := stories.table, limit := 10 }

def storiesOf (db : Db) : List Story := (db.rows stories.table.name).filterMap stories.ofRow
def votesOf (db : Db) : List Vote := (db.rows votes.table.name).filterMap votes.ofRow

/-- A vote's story exists. -/
def Linked : Clause Db where
  name := "a vote's story exists"
  holds db := ∀ v ∈ votesOf db, ∃ s ∈ storiesOf db, s.id = v.story
  dec _ := inferInstance

/-- A story's score is the number of its votes. -/
def Counted : Clause Db where
  name := "a story's score is the number of its votes"
  holds db := ∀ s ∈ storiesOf db,
    s.score = Int64.ofNat ((votesOf db).filter (·.story == s.id)).length
  dec _ := inferInstance

end LanesTests.Find
