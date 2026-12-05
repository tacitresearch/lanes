/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! Footprints (`Lanes/Db/Footprint.lean`): which writes touch which reads, by key and index range, and that a write that touches nothing leaves every answer as it was, on every small database. -/

namespace LanesTests.Footprint

open Lanes Lanes.Db

def byAuthor : Index := { name := "posts_by_author", columns := [1] }

def byBody : Index := { name := "posts_by_body", columns := [2], unique := true }

def posts : Table :=
  { name := "posts", key := 1, indexes := [byAuthor, byBody]
    columns := [{ name := "id", ty := .int }, { name := "author", ty := .int }, { name := "body", ty := .text }] }

def row (id author : Int64) (body : String := s!"p{id}") : Row := [.int id, .int author, .text body]

def ofAuthor (author : Int64) (limit : Nat := 10) : Query (List Row) := Query.lookup posts byAuthor [.int author] limit

def byId (id : Int64) : Query (Option Row) := Query.get posts [.int id]

def after (id : Int64) : Query (List Row) :=
  Query.scan { table := posts, lower := some { value := .int id, inclusive := false }, limit := 10 }

/-- The newest post below `id`, by a scan down the key. -/
def newestBelow (id : Int64) : Query (List Row) :=
  Query.scan { table := posts, upper := some { value := .int id, inclusive := false }, order := .desc, limit := 1 }

/-- Authors from `author` on, by a range on the index. -/
def authorsFrom (author : Int64) : Query (List Row) :=
  Query.scan { table := posts, index := some byAuthor, lower := some { value := .int author }, limit := 2 }

/-- Post 1's author's posts, or the posts after 0: a second read that depends on the first. -/
def sameAuthor : Query (List Row) := do
  match ← byId 1 with
  | some [_, author, _] => Query.scan { table := posts, index := some byAuthor, eq := [author], limit := 10 }
  | _ => after 0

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
    ("footprint: an update or a delete of a key touches the lookups of the row's index values before "
      ++ "and after, and not another value's or another key",
      touches (discard <| Txn.update posts (row 2 7)) (ofAuthor 6) base
        && touches (discard <| Txn.update posts (row 2 7)) (ofAuthor 7) base
        && !touches (discard <| Txn.update posts (row 2 7)) (ofAuthor 5) base
        && touches (discard <| Txn.delete posts [.int 2]) (ofAuthor 6) base
        && !touches (discard <| Txn.delete posts [.int 2]) (ofAuthor 5) base
        && !touches (discard <| Txn.delete posts [.int 2]) (byId 1) base),
    ("footprint: on a table that holds two rows of a key, an update or a delete of it touches every "
      ++ "lookup of the index",
      let twice := db [row 1 5, row 2 6, row 2 7]
      touches (discard <| Txn.update posts (row 2 7)) (ofAuthor 5) twice
        && touches (discard <| Txn.delete posts [.int 2]) (ofAuthor 5) twice),
    ("footprint: a change names the key's and the indexes' columns, and a write that did nothing, here "
      ++ "one a unique index refused, changes nothing",
      changes (ins 3 5) base == [{ table := "posts", cells := [some (.int 3), some (.int 5), some (.text "p3")] }]
        && changes (discard <| Txn.insert posts (row 3 5 "p1")) base == []),
    ("footprint: Span.wholeTable matches any change on its table and none on another, and shares buckets",
      let cPost := Change.ofRow posts (row 1 5)
      let cOther : Change := { table := "other", cells := [some (.int 1)] }
      cPost.meets (.wholeTable "posts") && !cOther.meets (.wholeTable "posts")
        && (cPost.buckets.any (Span.wholeTable "posts").buckets.contains)
        && (cPost.buckets.any (Span.key "posts" [.int 1]).buckets.contains)
        && !(cOther.buckets.any (Span.key "posts" [.int 1]).buckets.contains)),
    ("footprint: SQL RETURNING captures exact before/after secondary-index changes without blind-write storms",
      let updRet : Returning := { before := [row 2 6], after := [row 2 7] }
      let delRet : Returning := { before := [row 2 6], after := [] }
      let csUpd := Returning.changes posts updRet
      let csDel := Returning.changes posts delRet
      let opUpd := Op.changesReturning (some [row 2 6]) (fun _ => none) (.update posts (row 2 7)) true
      let opDel := Op.changesReturning (some [row 2 6]) (fun _ => none) (.delete posts [.int 2]) true
      let opBlind := Op.changesReturning none (fun _ => none) (.delete posts [.int 2]) true
      Change.touches csUpd (ofAuthor 6 |>.reads base)
        && Change.touches csUpd (ofAuthor 7 |>.reads base)
        && !Change.touches csUpd (ofAuthor 5 |>.reads base)
        && Change.touches csDel (ofAuthor 6 |>.reads base)
        && !Change.touches csDel (ofAuthor 5 |>.reads base)
        && Change.touches opUpd (ofAuthor 6 |>.reads base)
        && Change.touches opUpd (ofAuthor 7 |>.reads base)
        && !Change.touches opUpd (ofAuthor 5 |>.reads base)
        && Change.touches opDel (ofAuthor 6 |>.reads base)
        && !Change.touches opDel (ofAuthor 5 |>.reads base)
        && Change.touches opBlind (ofAuthor 5 |>.reads base))]

def ids : List Int64 := [1, 2, 3]
def authors : List Int64 := [5, 6]

/-- Every database of rows with ids and authors from the pools, at most one row an id. -/
def dbs : List Db :=
  let choices := ids.map fun id => none :: authors.map fun a => some (row id a)
  let rows := choices.foldr (fun cs acc => cs.flatMap fun c => acc.map (c.toList ++ ·)) [[]]
  rows.map db

def txns : List (Txn Unit) :=
  let one := ids.flatMap fun id => [discard <| Txn.delete posts [.int id]]
    ++ authors.flatMap fun a => [discard <| Txn.insert posts (row id a), discard <| Txn.update posts (row id a),
      discard <| Txn.upsert posts (row id a "c")]
  one ++ [do discard <| Txn.insert posts (row 3 5 "c"); discard <| Txn.delete posts [.int 1],
    do discard <| Txn.update posts (row 1 6); discard <| Txn.upsert posts (row 2 5 "c"),
    do discard <| Txn.insert posts (row 3 6); .abort "after a write"]

/-- On every small database, every write that touches none of a query's reads leaves its answer,
and some write does change an answer; and an insert never touches a lookup of another author. -/
def exhaustive : Bool × Bool × Bool := Id.run do
  let mut ok := true
  let mut changedOne := false
  let mut precise := true
  for d in dbs do
    for t in txns do
      let some d' := (t.run d).toOption.map (·.2) | continue
      let check {α : Type} [BEq α] (q : Query α) : Bool × Bool :=
        let same := (q.run d').toOption == (q.run d).toOption
        (touches t q d || same, !same)
      let queries := authors.map (fun a => check (ofAuthor a)) ++ authors.map (fun a => check (ofAuthor a 1))
        ++ ids.map (fun i => check (byId i)) ++ ids.map (fun i => check (after i))
        ++ ids.map (fun i => check (newestBelow (i + 1))) ++ authors.map (fun a => check (authorsFrom a))
        ++ [check sameAuthor]
      for (good, moved) in queries do
        ok := ok && good
        changedOne := changedOne || moved
  for d in dbs do
    for id in ids do
      precise := precise && !touches (discard <| Txn.insert posts (row id 5)) (ofAuthor 6) d
      for a in authors do
        let other := authors.filter (· != a)
        let held := ((byId id).run d).toOption.join.any fun r => r.getD 1 .null == .int a
        if held then
          for b in other do
            precise := precise && !touches (discard <| Txn.delete posts [.int id]) (ofAuthor b) d
              && !touches (discard <| Txn.update posts (row id a)) (ofAuthor b) d
  return (ok, changedOne, precise)

def tests : List (String × Bool) :=
  let (ok, changed, precise) := exhaustive
  unitTests ++
    [(s!"footprint: on each of {dbs.length} databases, each insert, update, upsert and delete, and each of "
        ++ "three transactions of two writes, one aborting, that touches none of a query's reads leaves its "
        ++ "answer: lookups with limits of 10 and 1, key reads, key ranges up and down, an index range, and a "
        ++ "query whose second read depends on its first; and some write changes one", ok && changed),
     (s!"footprint: on each of {dbs.length} databases, an insert touches no lookup of another author, and "
        ++ "a delete of a post or an update that keeps its author none of an author it was not", precise)]

end LanesTests.Footprint
