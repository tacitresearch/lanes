/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes
public import Lanes.Testing.FindDb

/-! Stories and votes in a `lanes_data schema` with a `DbM` handler: what `LanesTests/Find.lean` searches. -/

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

lanes_data schema ForumDb where
  stories : Int64 => Story := stories
  votes : (Int64 × String) => Vote := votes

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
  /-- A vote is counted even when already present. -/
  voteTwice : Bool := false
  /-- A story with votes is removed. -/
  removeVoted : Bool := false
  /-- A seed-dependent bug sets a negative score. -/
  seedBug : Bool := false

def submit (f : Faults) (m : Moment) : TxnM ForumDb String Answer := do
  let id ← DbM.freshId
  let score : Int64 := if f.seedBug && m.seed != 0 then -1 else 0
  if ← ForumDb.storiesRef.insert { id, score } then return .done else return .refused

def vote (f : Faults) (story : Int64) (voter : String) : TxnM ForumDb String Answer := do
  match ← ForumDb.storiesRef.get story with
  | none => return .refused
  | some s =>
    let added ← ForumDb.votesRef.insert { story, voter }
    if !added && !f.voteTwice then return .refused
    discard <| ForumDb.storiesRef.replace { s with score := s.score + 1 }
    return .done

def remove (f : Faults) (story : Int64) : TxnM ForumDb String Answer := do
  let found ← ForumDb.votesRef.scanWhere (votes.col.story.eq story) (limit := 1)
  if !found.isEmpty && !f.removeVoted then return .refused
  if ← ForumDb.storiesRef.delete story then return .done else return .refused

def handler (f : Faults) (m : Moment) : Request → TxnM ForumDb String Answer
  | .submit => submit f m
  | .vote story voter => vote f story voter
  | .remove story => remove f story
  | .front => .front <$> ForumDb.storiesRef.scanWhere WhereClause.true_ (limit := 10)

/-- A vote's story exists. -/
def Linked : Clause ForumDb where
  name := "a vote's story exists"
  holds db := ∀ v ∈ db.votes.rows, ∃ s ∈ db.stories.rows, s.id = v.story
  dec _ := inferInstance

/-- A story's score is the number of its votes. -/
def Counted : Clause ForumDb where
  name := "a story's score is the number of its votes"
  holds db := ∀ s ∈ db.stories.rows,
    s.score = Int64.ofNat (db.votes.rows.filter (·.story == s.id)).length
  dec _ := inferInstance

end LanesTests.Find
