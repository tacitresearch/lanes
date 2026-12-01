/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! Footprints (`Lanes/Db/Footprint.lean`): which writes touch which reads, by key and index range, and that a write that touches nothing leaves every answer as it was, on every small database. -/

namespace Tests.Footprint

open Lanes Lanes.Db

def byAuthor : Index := { name := "posts_by_author", columns := [1] }

def posts : Table :=
  { name := "posts", key := 1, indexes := [byAuthor]
    columns := [{ name := "id", ty := .int }, { name := "author", ty := .int }, { name := "body", ty := .text }] }

def row (id author : Int64) (body : String := "b") : Row := [.int id, .int author, .text body]

def ofAuthor (author : Int64) : Query (List Row) := Query.lookup posts byAuthor [.int author] 10

def byId (id : Int64) : Query (Option Row) := Query.get posts [.int id]

def after (id : Int64) : Query (List Row) :=
  Query.scan { table := posts, lower := some { value := .int id, inclusive := false }, limit := 10 }

def db (rows : List Row) : Db := (Db.empty [posts]).setRows posts.name rows

def changes (t : Txn Unit) (d : Db) : List Change :=
  match t.runChanges d with
  | .ok (_, _, cs) => cs
  | .error _ => []

def touches {α : Type} (t : Txn Unit) (q : Query α) (d : Db) : Bool := Change.touches (changes t d) (q.reads d)

def base : Db := db [row 1 5, row 2 6]

def unitTests : List (String × Bool) :=
  let ins (id author : Int64) : Txn Unit := discard <| Txn.insert posts (row id author)
  [("footprint: an insert touches a lookup of its index's value and a range of keys it falls in, and "
      ++ "not a lookup of another value, a key it is not, or a range it is outside",
      touches (ins 3 5) (ofAuthor 5) base && touches (ins 3 5) (after 2) base && touches (ins 3 5) (byId 3) base
        && !touches (ins 3 7) (ofAuthor 5) base && !touches (ins 3 7) (byId 1) base
        && !touches (ins 0 7) (after 1) base),
    ("footprint: an update or a delete of a key touches every lookup of the table's index, since the "
      ++ "row before is not known, and not another key",
      touches (discard <| Txn.update posts (row 2 7)) (ofAuthor 5) base
        && touches (discard <| Txn.delete posts [.int 2]) (ofAuthor 5) base
        && !touches (discard <| Txn.delete posts [.int 2]) (byId 1) base),
    ("footprint: a change names the key's and the indexes' columns, and not the others",
      changes (ins 3 5) base == [{ table := "posts", cells := [some (.int 3), some (.int 5), none] }])]

def ids : List Int64 := [1, 2, 3]
def authors : List Int64 := [5, 6]

/-- Every database of rows with ids and authors from the pools, at most one row an id. -/
def dbs : List Db :=
  let choices := ids.map fun id => none :: authors.map fun a => some (row id a)
  let rows := choices.foldr (fun cs acc => cs.flatMap fun c => acc.map (c.toList ++ ·)) [[]]
  rows.map db

def txns : List (Txn Unit) :=
  ids.flatMap fun id => [discard <| Txn.delete posts [.int id]]
    ++ authors.flatMap fun a => [discard <| Txn.insert posts (row id a), discard <| Txn.update posts (row id a),
      discard <| Txn.upsert posts (row id a "c")]

/-- On every small database, every write that touches none of a query's reads leaves its answer;
and some write does change an answer, so the check is not vacuous. -/
def exhaustive : Bool × Bool := Id.run do
  let mut ok := true
  let mut changedOne := false
  for d in dbs do
    for t in txns do
      let some d' := (t.run d).toOption.map (·.2) | continue
      let check {α : Type} [BEq α] (q : Query α) : Bool × Bool :=
        let same := (q.run d').toOption == (q.run d).toOption
        (touches t q d || same, !same)
      for (good, moved) in authors.map (fun a => check (ofAuthor a)) ++ ids.map (fun i => check (byId i))
          ++ ids.map (fun i => check (after i)) do
        ok := ok && good
        changedOne := changedOne || moved
  return (ok, changedOne)

def tests : List (String × Bool) :=
  let (ok, changed) := exhaustive
  unitTests ++
    [(s!"footprint: on each of {dbs.length} databases, each insert, update, upsert and delete that touches none "
        ++ "of a lookup's, key read's or range's reads leaves its answer, and some write changes one", ok && changed)]

end Tests.Footprint
