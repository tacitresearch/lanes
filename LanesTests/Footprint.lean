/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! Footprints (`Lanes/Db/Footprint.lean`): which `SqlOp` writes touch which `SqlOp` read spans,
`RETURNING` precision, and `Span.wholeTable` bucket sharing on every small database. -/

namespace LanesTests.Footprint

open Lanes Lanes.Db

def byAuthor : Index := { name := "posts_by_author", columns := [1] }

def byBody : Index := { name := "posts_by_body", columns := [2], unique := true }

def posts : Table :=
  { name := "posts", key := 1, indexes := [byAuthor, byBody]
    columns := [{ name := "id", ty := .int }, { name := "author", ty := .int }, { name := "body", ty := .text }] }

def row (id author : Int64) (body : String := s!"p{id}") : Row := [.int id, .int author, .text body]

def ofAuthor (author : Int64) (limit : Nat := 10) : SqlOp :=
  .scan { table := posts, conds := [(1, .eq (.int author))], limit }

def byId (id : Int64) : SqlOp := .get posts [.int id]

def after (id : Int64) : SqlOp :=
  .scan { table := posts, conds := [(0, .gt (.int id))], limit := 10 }

def newestBelow (id : Int64) : SqlOp :=
  .scan { table := posts, conds := [(0, .lt (.int id))], orderBy := [{ column := 0, order := .desc }], limit := 1 }

def authorsFrom (author : Int64) : SqlOp :=
  .scan { table := posts, conds := [(1, .ge (.int author))], limit := 2 }

def db (rows : List Row) : Db := (Db.empty [posts]).setRows posts.name rows

def changesOf (ops : List SqlOp) (d : Db) : List Change × Db :=
  ops.foldl (fun (acc, cur) o =>
    match o.exec cur with
    | .ok (res, next) => (acc ++ Memory.sqlOpChanges cur o res, next)
    | .error _ => (acc, cur)) ([], d)

def touches (ops : List SqlOp) (q : SqlOp) (d : Db) : Bool :=
  Change.touches (changesOf ops d).1 q.spans

def base : Db := db [row 1 5, row 2 6]

def unitTests : List (String × Bool) :=
  let ins (id author : Int64) : List SqlOp := [.insert posts (row id author)]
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
        && !(cOther.buckets.any (Span.key "posts" [.int 1]).buckets.contains)),
    ("footprint: SQL RETURNING captures exact before/after secondary-index changes without blind-write storms",
      let updRet : Returning := { before := [row 2 6], after := [row 2 7] }
      let delRet : Returning := { before := [row 2 6], after := [] }
      let csUpd := Returning.changes posts updRet
      let csDel := Returning.changes posts delRet
      Change.touches csUpd (ofAuthor 6).spans
        && Change.touches csUpd (ofAuthor 7).spans
        && !Change.touches csUpd (ofAuthor 5).spans
        && Change.touches csDel (ofAuthor 6).spans
        && !Change.touches csDel (ofAuthor 5).spans)]

def ids : List Int64 := [1, 2, 3]
def authors : List Int64 := [5, 6]

def dbs : List Db :=
  let choices := ids.map fun id => none :: authors.map fun a => some (row id a)
  let rows := choices.foldr (fun cs acc => cs.flatMap fun c => acc.map (c.toList ++ ·)) [[]]
  rows.map db

def txns : List (List SqlOp) :=
  let one := ids.flatMap fun id => [[SqlOp.delete posts [.int id]]]
    ++ authors.flatMap fun a =>
      [[SqlOp.insert posts (row id a)], [SqlOp.update posts (row id a)],
       [SqlOp.upsert posts (row id a "c")]]
  one ++ [[.insert posts (row 3 5 "c"), .delete posts [.int 1]],
    [.update posts (row 1 6), .upsert posts (row 2 5 "c")]]

def exhaustive : Bool × Bool × Bool := Id.run do
  let mut ok := true
  let mut changedOne := false
  let mut precise := true
  let queries : List SqlOp :=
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

def tests : List (String × Bool) :=
  let (ok, changed, precise) := exhaustive
  unitTests ++
    [(s!"footprint: on each of {dbs.length} databases, every SqlOp write that touches none of a query's "
        ++ "spans leaves its answer unchanged, and some write changes one", ok && changed),
     (s!"footprint: on each of {dbs.length} databases, an insert touches no lookup of another author, and "
        ++ "a delete or same-author update touches no other author", precise)]

end LanesTests.Footprint
