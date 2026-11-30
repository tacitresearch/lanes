/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Sqlite.IO.Session
import Tests.Oracle.Service.Db

/-!
The SQL of `Lanes/Services/Sqlite/Sql.lean` against the SQLite it links: the tables `create`
makes, and transactions generated at random over two tables that use every column type,
nullable columns, a composite key and a unique and a non-unique index
(`Tests/Oracle/Service/Db.lean`'s), one attempt each (`Session.attempt`). Every answer is
compared with the Lean meaning (`Txn.run`) on the database the earlier calls left, and a last
call reads every row of both tables, so the two databases are compared too. Then what an
attempt does when SQLite answers busy at `BEGIN`, at an operation and at `COMMIT`.
-/

namespace Tests.Sqlite.Sql

open Lanes Lanes.Db Lanes.Sqlite
open Tests.Oracle.Service.Typed (Step Out handler schema everything Gen)

def fresh (path : String := ":memory:") : IO Session := do
  let s ← Session.open path 0
  if path != ":memory:" then discard <| s.exec (.statement { sql := "PRAGMA journal_mode = WAL" })
  for t in schema do
    for sql in Sql.create t do
      let .rows _ ← s.exec (.statement { sql }) | throw (IO.userError s!"sqlite: {sql}")
  return s

def attempt (s : Session) (steps : List Step) : IO (Attempt (List Out)) :=
  s.attempt (Stage.begin false (handler.txn steps))

/-- One attempt a call, each answer compared with the meaning; the calls whose answers differ. -/
def sequential (seed calls : Nat) : IO (List String) := do
  let s ← fresh
  let g : Gen := { gen := ← IO.mkRef (mkStdGen seed) }
  let mut db := Db.empty schema
  let mut wrong : List String := []
  for id in [0:calls + 1] do
    let steps ← if id == calls then pure everything else g.call
    let got ← attempt s steps
    match (handler.txn steps).run db, got with
    | .ok (outs, db'), .committed outs' =>
      if outs == outs' then db := db' else wrong := wrong ++ [s!"{repr steps}: {repr outs'}, not {repr outs}"]
    | .error _, .aborted _ => pure ()
    | expected, _ => wrong := wrong ++ [s!"{repr steps}: {repr got}, not {repr (expected.map (·.1))}"]
    unless ← s.conn.autocommit do wrong := wrong ++ [s!"{repr steps}: a transaction is left open"]
  return wrong

def generated : IO (List (String × Bool)) := do
  let mut results := []
  for seed in [0:20] do
    let wrong ← sequential seed 25
    for w in wrong.take 3 do IO.println s!"  differs: {w}"
    results := results ++ [(s!"sqlite sql, seed {seed}: every answer is the meaning's, and the tables agree at the end",
      wrong.isEmpty)]
  return results

def ofAnswer : Answer → Bool
  | .rows _ => true
  | .error .. => false

/-- A writer holds the file's lock while the session under test runs an attempt. -/
def busy : IO (List (String × Bool)) := do
  let path := (← IO.FS.createTempDir) / "busy.db"
  let s ← fresh path.toString
  let other ← Session.open path.toString 0
  let held ← other.exec (.begin false)
  let atBegin ← attempt s [.insert 1 [.int 1, .text "a", .null]]
  let open1 ← s.conn.autocommit
  discard <| other.exec .rollback
  -- A reader's snapshot taken before a write is let go: the reader's own write is then busy.
  let r ← Session.open path.toString 0
  discard <| r.exec (.begin true)
  discard <| r.exec (.statement { sql := "SELECT count(*) FROM lanes_pairs" })
  let wrote ← attempt s [.insert 1 [.int 2, .text "a", .null]]
  let late ← r.exec (.statement (Sql.statement (.insert Tests.Oracle.Service.Typed.pairs [.int 3, .text "a", .null])))
  discard <| r.exec .rollback
  -- A statement answered busy inside a transaction is rolled back, and the attempt is a conflict.
  let midway := Stage.next (A := List Out) (.op (.get Tests.Oracle.Service.Typed.pairs [.int 1, .text "a"]) fun _ => .pure [])
    (.error "database is locked" 5)
  let atCommit := Stage.next (A := Nat) (.commit 1) (.error "database is locked" 5)
  let lostCommit := Stage.next (A := Nat) (.commit 1) (.error "disk I/O error" 10)
  return [("sqlite attempt: BEGIN answered busy is a conflict, and leaves no transaction open",
      ofAnswer held && atBegin matches .conflict && open1),
    ("sqlite attempt: a write from a snapshot older than the last commit is answered busy",
      wrote matches .committed _ && match late with | .error _ code => Lanes.Sqlite.Sql.busy code | .rows _ => false),
    ("sqlite attempt: an operation answered busy is rolled back as a conflict",
      midway matches .send .rollback (.rollback .conflict)),
    ("sqlite attempt: COMMIT answered busy is rolled back as a conflict",
      atCommit matches .send .rollback (.rollback .conflict)),
    ("sqlite attempt: COMMIT answered an I/O error is unknown, and rolled back if still open",
      lostCommit matches .send .rollback (.rollback .unknown))]

def live : IO (List (String × Bool)) := return (← generated) ++ (← busy)

end Tests.Sqlite.Sql
