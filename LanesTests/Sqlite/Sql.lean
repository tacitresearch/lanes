/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Sqlite.IO.Session
import Lanes.Services.Sqlite.IO.Database
import LanesTests.Oracle.Service.Db

/-!
The SQL of `Lanes/Services/Sqlite/Sql.lean` against the SQLite it links: the tables `create`
makes, and transactions generated at random over two tables that use every column type,
nullable columns, a composite key and a unique and a non-unique index
(`LanesTests/Oracle/Service/Db.lean`'s), one attempt each (`Session.attempt`). Every answer is
compared with the Lean meaning (`Txn.run`) on the database the earlier calls left, and a last
call reads every row of both tables, so the two databases are compared too. Then what an
attempt does when SQLite answers busy at `BEGIN`, at an operation and at `COMMIT`.
-/

namespace LanesTests.Sqlite.Sql

open Lanes Lanes.Db Lanes.Sqlite
open LanesTests.Oracle.Service.Typed (Step Out handler schema everything Gen)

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

/-- A table whose secondary index repeats: scans by it meet ties, which the key orders. -/
def notes : Table :=
  { name := "notes", key := 1,
    columns := [{ name := "id", ty := .int }, { name := "owner", ty := .int }, { name := "tag", ty := .text }],
    indexes := [{ name := "by_owner", columns := [1] }, { name := "by_tag", columns := [2], unique := true }] }

def note (g : Gen) : IO Row := do
  return [.int (Int64.ofNat (← g.below 6)), .int (Int64.ofNat (← g.below 2)), .text (← g.pick ["a", "b", "c", "d"])]

def noteOp (g : Gen) : IO Op := do
  let r ← note g
  match ← g.below 6 with
  | 0 => return .insert notes r
  | 1 => return .update notes r
  | 2 => return .upsert notes r
  | 3 => return .delete notes (r.take 1)
  | _ =>
    let byOwner := (← g.below 3) != 0
    let index : Option Index := if byOwner then notes.indexes[0]? else none
    let eq : Row := if (← g.below 2) == 0 then [] else [r.getD (if byOwner then 1 else 0) .null]
    let order : Order := if (← g.below 2) == 0 then .asc else .desc
    return .scan { table := notes, index, eq, order, limit := ← g.below 7 }

/-- An operation as a transaction answering its answer's text. -/
def opTxn : Op → Txn String
  | .get t k => (fun r => (repr r).pretty) <$> Txn.get t k
  | .getForUpdate t k => (fun r => (repr r).pretty) <$> Txn.getForUpdate t k
  | .scan sc => (fun r => (repr r).pretty) <$> Txn.scan sc
  | .count sc => toString <$> Txn.count sc
  | .scanCols sc cs => (fun r => (repr r).pretty) <$> Txn.scanCols sc cs
  | .insert t r => toString <$> Txn.insert t r
  | .update t r => toString <$> Txn.update t r
  | .upsert t r => toString <$> Txn.upsert t r
  | .delete t k => toString <$> Txn.delete t k

/-- Operations on `notes`, one a transaction, each answer compared with its meaning. -/
def ties (seed n : Nat) : IO Bool := do
  let s ← Session.open ":memory:" 0
  for sql in Sql.create notes do discard <| s.exec (.statement { sql })
  let g : Gen := { gen := ← IO.mkRef (mkStdGen seed) }
  let mut db := Db.empty [notes]
  let mut same := true
  for _ in [0:n] do
    let o ← noteOp g
    let got ← s.attempt (Stage.begin false (opTxn o))
    match (opTxn o).run db with
    | .ok (r, db') =>
      same := same && got == .committed r
      db := db'
    | .error _ => same := same && got matches .aborted _
  return same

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
  let late ← r.exec (.statement (Sql.statement (.insert LanesTests.Oracle.Service.Typed.pairs [.int 3, .text "a", .null])))
  discard <| r.exec .rollback
  -- A statement answered busy inside a transaction is rolled back, and the attempt is a conflict.
  let midway := Stage.next (A := List Out) (.op (.get LanesTests.Oracle.Service.Typed.pairs [.int 1, .text "a"]) fun _ => .pure [])
    (.error "database is locked" 5)
  let get1 : Op := .get LanesTests.Oracle.Service.Typed.pairs [.int 1, .text "a"]
  let unavailableCodes : List UInt32 := [10, 13, 7, 14, 15, 266]
  let opDropped := unavailableCodes.all fun code =>
    Stage.next (A := List Out) (.op get1 fun _ => .pure []) (.error "" code) matches .send .rollback (.rollback .dropped)
  let beginDropped := unavailableCodes.all fun code =>
    Stage.next (A := List Out) (.begun get1 fun _ => .pure []) (.error "" code) matches .done .dropped
  let beginBusy := Stage.next (A := List Out) (.begun get1 fun _ => .pure []) (.error "" 5) matches .done .conflict
  let opError := Stage.next (A := List Out) (.op get1 fun _ => .pure []) (.error "no such table" 1)
    matches .send .rollback (.rollback (.error "1"))
  let atCommit := Stage.next (A := Nat) (.commit 1) (.error "database is locked" 5)
  let lostCommit := Stage.next (A := Nat) (.commit 1) (.error "disk I/O error" 10)
  return [("sqlite attempt: BEGIN answered busy is a conflict, and leaves no transaction open",
      ofAnswer held && atBegin matches .conflict && open1),
    ("sqlite attempt: a write from a snapshot older than the last commit is answered busy",
      wrote matches .committed _ && match late with | .error _ code => Lanes.Sqlite.Sql.busy code | .rows _ => false),
    ("sqlite attempt: an operation answered busy is rolled back as a conflict",
      midway matches .send .rollback (.rollback .conflict)),
    ("sqlite attempt: an operation answered an I/O error, a full disk, no memory, a file that cannot be opened or a lock protocol error is rolled back and tried again",
      opDropped),
    ("sqlite attempt: BEGIN answered so is tried again with no ROLLBACK, and BEGIN answered busy is a conflict",
      beginDropped && beginBusy),
    ("sqlite attempt: an operation answered another error is rolled back, and ends the call with its code",
      opError),
    ("sqlite attempt: COMMIT answered busy is rolled back as a conflict",
      atCommit matches .send .rollback (.rollback .conflict)),
    ("sqlite attempt: COMMIT answered an I/O error is unknown, and rolled back if still open",
      lostCommit matches .send .rollback (.rollback .unknown))]

def tied : IO (List (String × Bool)) := do
  let mut ok := true
  for seed in [0:10] do ok := ok && (← ties seed 60)
  return [("sqlite sql: 600 operations on a table whose non-unique index repeats answer what Op.apply answers, ties ordered by the key", ok)]

def hygiene : List (String × Bool) :=
  let quoted := Sqlite.Sql.quote "a\"b"
  let tbl : Table := { name := "t\"1", key := 1, columns := [{ name := "k", ty := .int }] }
  let stmt := Sqlite.Sql.statement (.scan { table := tbl, limit := 5 })
  let clamped := Sqlite.Sql.statement (.scan { table := tbl, limit := 2 ^ 64 })
  [ ("sqlite sql: quote escapes embedded double quotes as doubled quotes",
      quoted == "\"a\"\"b\""),
    ("sqlite sql: scanOrderSql parameterizes LIMIT and clamps Nat past Int64 max",
      stmt.sql.contains "LIMIT ?"
        && stmt.params == #[Sqlite.Value.int 5]
        && clamped.params == #[Sqlite.Value.int (Int64.ofNat (2 ^ 63 - 1))]) ]

def foreignKeysAndMigrations : IO (List (String × Bool)) := do
  -- 1. PRAGMA foreign_keys = ON enforced on every opened SQLite session, with schema-generated FK DDL
  let s ← Session.open ":memory:" 0
  let fkPragma ← s.exec (.statement { sql := "PRAGMA foreign_keys" })
  let parents : Table :=
    { name := "parents", key := 1, columns := [{ name := "id", ty := .int }, { name := "name", ty := .text }] }
  let restrictChildren : Table :=
    { name := "r_children", key := 1,
      columns := [{ name := "id", ty := .int }, { name := "parent_id", ty := .int }],
      foreignKeys := [{ columns := [1], refTable := "parents", refColumns := ["id"], onDelete := .restrict }] }
  let cascadeChildren : Table :=
    { name := "c_children", key := 1,
      columns := [{ name := "id", ty := .int }, { name := "parent_id", ty := .int }],
      foreignKeys := [{ columns := [1], refTable := "parents", refColumns := ["id"], onDelete := .cascade }] }
  let mut ddlOk := true
  for t in [parents, restrictChildren, cascadeChildren] do
    for sql in Db.Ddl.sqliteTableStmts t do
      match ← s.exec (.statement { sql }) with
      | .rows _ => pure ()
      | .error _ _ => ddlOk := false
  let orphanInsert ← s.exec (.statement { sql := "INSERT INTO \"r_children\" (\"id\", \"parent_id\") VALUES (1, 999)" })
  let insParent ← s.exec (.statement { sql := "INSERT INTO \"parents\" (\"id\", \"name\") VALUES (10, 'p1')" })
  let insRChild ← s.exec (.statement { sql := "INSERT INTO \"r_children\" (\"id\", \"parent_id\") VALUES (1, 10)" })
  let insCChild ← s.exec (.statement { sql := "INSERT INTO \"c_children\" (\"id\", \"parent_id\") VALUES (2, 10)" })
  let delRestricted ← s.exec (.statement { sql := "DELETE FROM \"parents\" WHERE \"id\" = 10" })
  let delRChild ← s.exec (.statement { sql := "DELETE FROM \"r_children\" WHERE \"id\" = 1" })
  let delCascaded ← s.exec (.statement { sql := "DELETE FROM \"parents\" WHERE \"id\" = 10" })
  let cChildrenLeft ← s.exec (.statement { sql := "SELECT count(*) FROM \"c_children\"" })

  -- 2. Live SQLite rolling-deploy allowExtraColumns & strict indexesDiff
  let s2 ← Session.open ":memory:" 0
  let v1 : Table :=
    { name := "items", key := 1,
      columns := [{ name := "id", ty := .int }, { name := "owner", ty := .int }, { name := "tag", ty := .text }],
      indexes := [{ name := "by_owner", columns := [1], unique := false }] }
  for sql in Sql.create v1 do discard <| s2.exec (.statement { sql })
  discard <| s2.exec (.statement { sql := "ALTER TABLE \"items\" ADD COLUMN \"extra_note\" TEXT COLLATE BINARY" })
  let strictDiff ← Sqlite.Database.checkTables s2 [v1] false
  let rollingDiff ← Sqlite.Database.checkTables s2 [v1] true
  -- Adding an undeclared expression unique index must be rejected even with allowExtraColumns := true
  discard <| s2.exec (.statement { sql := "CREATE UNIQUE INDEX \"items_expr_tag\" ON \"items\" (lower(\"tag\"))" })
  let exprUniqDiff ← Sqlite.Database.checkTables s2 [v1] true

  -- 3. Live SQLite execution of compiled MigrationOp sequence
  let s3 ← Session.open ":memory:" 0
  let baseTbl : Table :=
    { name := "notes", key := 1, columns := [{ name := "id", ty := .int }, { name := "body", ty := .text }] }
  let ops : List MigrationOp :=
    [ .createTable baseTbl,
      .addColumn "notes" { name := "stars", ty := .int } (.int 3),
      .addIndex "notes" { name := "by_stars", columns := [2] } (concurrently := true),
      .dropIndex "notes" "by_stars" (concurrently := true),
      .renameTable "notes" "articles",
      .dropColumn "articles" "body",
      .addIndex "articles" { name := "by_stars", columns := [1] } ]
  let compiled := MigrationOp.compileSqlite ops
  let mut opsOk := true
  for sql in compiled.statements do
    match ← s3.exec (.statement { sql }) with
    | .rows _ => pure ()
    | .error _ _ => opsOk := false
  let expectedSchema := MigrationOp.applySchemaAll ops []
  let afterOpsDiff ← Sqlite.Database.checkTables s3 expectedSchema

  return [
    ("sqlite foreign keys: PRAGMA foreign_keys = ON is enabled automatically on Session.open",
      match fkPragma with | .rows r => r == #[#[.int 1]] | .error _ _ => false),
    ("sqlite foreign keys: missing parent insert fails, RESTRICT blocks parent delete, CASCADE deletes children",
      ddlOk
        && (match orphanInsert with | .error _ _ => true | .rows _ => false)
        && ofAnswer insParent && ofAnswer insRChild && ofAnswer insCChild
        && (match delRestricted with | .error _ _ => true | .rows _ => false)
        && ofAnswer delRChild && ofAnswer delCascaded
        && (match cChildrenLeft with | .rows r => r == #[#[.int 0]] | .error _ _ => false)),
    ("sqlite rolling deploy & strict indexesDiff: allowExtraColumns accepts extra nullable col while still rejecting undeclared expression UNIQUE index",
      !strictDiff.isEmpty && rollingDiff.isEmpty && exprUniqDiff.any (·.contains "unique index not declared")),
    ("sqlite migration ops: compiled MigrationOp sequence executes cleanly and matches applySchemaAll",
      opsOk && afterOpsDiff.isEmpty) ]

def live : IO (List (String × Bool)) :=
  return hygiene ++ (← foreignKeysAndMigrations) ++ (← generated) ++ (← tied) ++ (← busy)

end LanesTests.Sqlite.Sql
