/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! Footprints (`Lanes/Db/Footprint.lean`): which `Sql.Op` writes touch which `Sql.Op` read spans,
`RETURNING` precision, and `Span.wholeTable` bucket sharing on every small database. -/

namespace LanesTests.Footprint

open Lanes Lanes.Db Lanes.Db.Sql

def byAuthor : Index := { name := "posts_by_author", columns := [1] }

def byBody : Index := { name := "posts_by_body", columns := [2], unique := true }

def posts : Table :=
  { name := "posts", key := 1, indexes := [byAuthor, byBody]
    columns := [{ name := "id", ty := .int }, { name := "author", ty := .int }, { name := "body", ty := .text }] }

def row (id author : Int64) (body : String := s!"p{id}") : Row := [.int id, .int author, .text body]

def ofAuthor (author : Int64) (limit : Nat := 10) : Sql.Op :=
  .scan { table := posts, where_ := .atom 1 (.eq (.int author)), limit }

def byId (id : Int64) : Sql.Op := .get posts [.int id]

def after (id : Int64) : Sql.Op :=
  .scan { table := posts, where_ := .atom 0 (.gt (.int id)), limit := 10 }

def newestBelow (id : Int64) : Sql.Op :=
  .scan { table := posts, where_ := .atom 0 (.lt (.int id)), orderBy := [{ column := 0, order := .desc }], limit := 1 }

def authorsFrom (author : Int64) : Sql.Op :=
  .scan { table := posts, where_ := .atom 1 (.ge (.int author)), limit := 2 }

def db (rows : List Row) : Sql.State := (Sql.State.empty [posts]).setRows posts.name rows

def changesOf (ops : List Sql.Op) (d : Sql.State) : List Change × Sql.State :=
  ops.foldl (fun (acc, cur) o =>
    match o.exec cur with
    | .ok (res, next) =>
      let old (t : Table) (key : Row) := (t.only (cur.rows t.name) key).map (Change.ofRow t)
      (acc ++ o.changes old res (o.returned cur), next)
    | .error _ => (acc, cur)) ([], d)

def touches (ops : List Sql.Op) (q : Sql.Op) (d : Sql.State) : Bool :=
  Change.touches (changesOf ops d).1 q.spans

def base : Sql.State := db [row 1 5, row 2 6]

def unitTests : List (String × Bool) :=
  let ins (id author : Int64) : List Sql.Op := [.insert posts (row id author)]
  [("footprint: an insert touches a lookup of its index's value and a range of keys it falls in, and "
      ++ "not a lookup of another value, a key it is not, or a range it is outside",
      touches (ins 3 5) (ofAuthor 5) base && touches (ins 3 5) (after 2) base && touches (ins 3 5) (byId 3) base
        && !touches (ins 3 7) (ofAuthor 5) base && !touches (ins 3 7) (byId 1) base
        && !touches (ins 0 7) (after 1) base),
    ("footprint: an update or a delete of a key touches the lookups of the row's index values before "
      ++ "and after, and not another value's or another key",
      touches [.update posts (row 2 7)] (ofAuthor 6) base
        && touches [.update posts (row 2 7)] (ofAuthor 7) base
        && !touches [.update posts (row 2 7)] (ofAuthor 5) base
        && touches [.delete posts [.int 2]] (ofAuthor 6) base
        && !touches [.delete posts [.int 2]] (ofAuthor 5) base
        && !touches [.delete posts [.int 2]] (byId 1) base),
    ("footprint: on a table that holds two rows of a key, an update or a delete touches every lookup of the index",
      let twice := db [row 1 5, row 2 6, row 2 7]
      touches [.update posts (row 2 7)] (ofAuthor 5) twice
        && touches [.delete posts [.int 2]] (ofAuthor 5) twice),
    ("footprint: a change names the key's and the indexes' columns, and a write that did nothing changes nothing",
      (changesOf (ins 3 5) base).1 == [{ table := "posts", cells := [some (.int 3), some (.int 5), some (.text "p3")] }]
        && (changesOf [.insert posts (row 3 5 "p1")] base).1 == []),
    ("footprint: Span.wholeTable matches any change on its table and none on another, and shares buckets",
      let cPost := Change.ofRow posts (row 1 5)
      let cOther : Change := { table := "other", cells := [some (.int 1)] }
      cPost.meets (.wholeTable "posts") && !cOther.meets (.wholeTable "posts")
        && (cPost.buckets.any (Span.wholeTable "posts").buckets.contains)
        && (cPost.buckets.any (Span.key "posts" [.int 1]).buckets.contains)
        && !(cOther.buckets.any (Span.key "posts" [.int 1]).buckets.contains))]

def ids : List Int64 := [1, 2, 3]
def authors : List Int64 := [5, 6]

def dbs : List Sql.State :=
  let choices := ids.map fun id => none :: authors.map fun a => some (row id a)
  let rows := choices.foldr (fun cs acc => cs.flatMap fun c => acc.map (c.toList ++ ·)) [[]]
  rows.map db

def txns : List (List Sql.Op) :=
  let one := ids.flatMap fun id => [[Sql.Op.delete posts [.int id]]]
    ++ authors.flatMap fun a =>
      [[Sql.Op.insert posts (row id a)], [Sql.Op.update posts (row id a)],
       [Sql.Op.upsert posts (row id a "c")]]
  one ++ [[.insert posts (row 3 5 "c"), .delete posts [.int 1]],
    [.update posts (row 1 6), .upsert posts (row 2 5 "c")]]

def exhaustive : Bool × Bool × Bool := Id.run do
  let mut ok := true
  let mut changedOne := false
  let mut precise := true
  let queries : List Sql.Op :=
    authors.map (ofAuthor ·) ++ authors.map (ofAuthor · 1)
      ++ ids.map byId ++ ids.map after
      ++ ids.map (fun i => newestBelow (i + 1)) ++ authors.map authorsFrom
  for d in dbs do
    for t in txns do
      let (cs, d') := changesOf t d
      for q in queries do
        let beforeRes := (q.exec d).toOption.map (·.1)
        let afterRes := (q.exec d').toOption.map (·.1)
        let same := beforeRes == afterRes
        ok := ok && (Change.touches cs q.spans || same)
        changedOne := changedOne || !same
  for d in dbs do
    for id in ids do
      precise := precise && !touches [.insert posts (row id 5)] (ofAuthor 6) d
      for a in authors do
        let other := authors.filter (· != a)
        let held : Bool := match (byId id).exec d with
          | .ok (.row (some r), _) => r.getD 1 .null == .int a
          | _ => false
        if held then
          for b in other do
            precise := precise && !touches [.delete posts [.int id]] (ofAuthor b) d
              && !touches [.update posts (row id a)] (ofAuthor b) d
  return (ok, changedOne, precise)

def followsTbl : Table :=
  { name := "follows", key := 2,
    columns := [{ name := "follower", ty := .int }, { name := "followee", ty := .int }] }

def semiJoinTests : List (String × Bool) :=
  let d0 : Sql.State :=
    ((Sql.State.empty [posts, followsTbl]).setRows posts.name [row 1 5, row 2 6]).setRows
      followsTbl.name [[.int 10, .int 5]]
  let subFor (who : Int64) : Sql.Subquery :=
    { table := followsTbl, col := 1, where_ := .atom 0 (.eq (.int who)) }
  let timelineOp : Sql.Op :=
    .scanFilter { table := posts, limit := 10 }
      (.or (.base (.atom 1 (.eq (.int 10)))) (.inSubquery 1 (subFor 10)))
  let outerRangeOp : Sql.Op :=
    .countFilter { table := posts, where_ := .atom 1 (.eq (.int 5)), limit := 0 }
      (.inSubquery 1 (subFor 10))
  let existsOp : Sql.Op :=
    .existsFilter { table := posts, limit := 1 } (.inSubquery 1 (subFor 10))
  let follow10 : List Sql.Op := [.insert followsTbl [.int 10, .int 6]]
  let follow20 : List Sql.Op := [.insert followsTbl [.int 20, .int 6]]
  let post5 : List Sql.Op := [.insert posts (row 3 5)]
  let post6 : List Sql.Op := [.insert posts (row 4 6)]
  [ ("footprint: scanFilter/existsFilter touches matching inner-table range and outer table, not unrelated inner rows",
      touches follow10 timelineOp d0
        && !touches follow20 timelineOp d0
        && touches post6 timelineOp d0
        && touches follow10 existsOp d0
        && !touches follow20 existsOp d0),
    ("footprint: countFilter with conjunctive outer where_ uses range span on both outer and inner tables",
      touches post5 outerRangeOp d0
        && !touches post6 outerRangeOp d0
        && touches follow10 outerRangeOp d0
        && !touches follow20 outerRangeOp d0) ]

def countByTests : List (String × Bool) :=
  let d0 : Sql.State := (Sql.State.empty [posts]).setRows posts.name [row 1 5 "a", row 2 6 "b"]
  let wholeOp : Sql.Op := .countBy { table := posts, limit := 10 } 1 .countDesc
  let rangeOp : Sql.Op :=
    .countBy { table := posts, where_ := .atom 1 (.eq (.int 5)), limit := 10 } 2 .keyAsc
  let orOp : Sql.Op :=
    .countBy { table := posts, where_ := .or (.atom 1 (.eq (.int 5))) (.atom 1 (.eq (.int 7))), limit := 10 }
      2 .keyDesc
  let post5 : List Sql.Op := [.insert posts (row 3 5 "c")]
  let post6 : List Sql.Op := [.insert posts (row 4 6 "d")]
  [ ("footprint: countBy with conjunctive where_ uses range span, while unfiltered/OR falls back to wholeTable",
      touches post5 wholeOp d0
        && touches post6 wholeOp d0
        && touches post5 rangeOp d0
        && !touches post6 rangeOp d0
        && touches post6 orOp d0) ]

def tests : List (String × Bool) :=
  let (ok, changed, precise) := exhaustive
  unitTests ++ semiJoinTests ++ countByTests ++
    [(s!"footprint: on each of {dbs.length} databases, every Sql.Op write that touches none of a query's "
        ++ "spans leaves its answer unchanged, and some write changes one", ok && changed),
     (s!"footprint: on each of {dbs.length} databases, an insert touches no lookup of another author, and "
        ++ "a delete or same-author update touches no other author", precise)]

end LanesTests.Footprint
