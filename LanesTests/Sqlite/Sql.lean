/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Sqlite.IO.Session
import Lanes.Services.Sqlite.IO.Database
import LanesTests.Oracle.Service.Db
import Lanes.Testing.Unstored

/-!
The SQL of `Lanes/Services/Sqlite/Sql.lean` against the SQLite it links: the tables `create`
makes, and transactions generated at random over two tables that use every column type,
nullable columns, a composite key and a unique and a non-unique index
(`LanesTests/Oracle/Service/Db.lean`'s), one attempt each (`Session.attemptDbM`). Every answer is
compared with the Lean meaning (`DbM.run`) on the database the earlier calls left, and a last
call reads every row of both tables, so the two databases are compared too. Then what an
attempt does when SQLite answers busy at `BEGIN`, at an operation and at `COMMIT`.
-/

namespace LanesTests.Sqlite.Sql

open scoped Lanes.Testing.VacuousDb

open Lanes Lanes.Db Lanes.Db.Sql Lanes.Sqlite
open LanesTests.Oracle.Service.Typed (Step Out stepsTxn schema everything Gen)

def fresh (path : String := ":memory:") : IO Session := do
  let s ← Session.open path 0
  if path != ":memory:" then discard <| s.ask (.statement { sql := "PRAGMA journal_mode = WAL" })
  for t in schema do
    for sql in Sql.create t do
      let .rows _ ← s.ask (.statement { sql }) | throw (IO.userError s!"sqlite: {sql}")
  return s

def attemptTxn {α : Type} (s : Session) (t : TxnM Sql.State String α) : IO (Attempt String α) := do
  let memo ← IO.mkRef ({} : CallFlow.RetryState)
  match ← s.attemptDbM false false {} memo (pure none) (Stage.begin false false {} t) with
  | .done a => return a.map (·.1)
  | .needRefill => return .dropped

def attempt (s : Session) (steps : List Step) : IO (Attempt String (List Out)) :=
  attemptTxn s (stepsTxn steps)

/-- One attempt a call, each answer compared with the meaning; the calls whose answers differ. -/
def sequential (seed calls : Nat) : IO (List String) := do
  let s ← fresh
  let g : Gen := { gen := ← IO.mkRef (mkStdGen seed) }
  let mut db := Sql.State.empty schema
  let mut wrong : List String := []
  for id in [0:calls + 1] do
    let steps ← if id == calls then pure everything else g.call
    let got ← attempt s steps
    match (stepsTxn steps).run {} (fun i => Int64.ofNat i) 0 db, got with
    | .ok (outs, db', _), .committed outs' =>
      if outs == outs' then db := db' else wrong := wrong ++ [s!"{repr steps}: {repr outs'}, not {repr outs}"]
    | .error _, .aborted _ | .error _, .refused _ => pure ()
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

def noteOp (g : Gen) : IO Sql.Op := do
  let r ← note g
  match ← g.below 6 with
  | 0 => return .insert notes r
  | 1 => return .update notes r false
  | 2 => return .upsert notes r
  | 3 => return .delete notes (r.take 1) false
  | _ =>
    let byOwner := (← g.below 3) != 0
    let col := if byOwner then 1 else 0
    let where_ : Sql.Where := if (← g.below 2) == 0 then .true_ else .atom col (.eq (r.getD col .null))
    let order : Order := if (← g.below 2) == 0 then .asc else .desc
    let orderBy : List OrderSpec :=
      if byOwner then [{ column := 1, order }, { column := 0, order }] else [{ column := 0, order }]
    return .scan { table := notes, where_, orderBy, limit := ← g.below 7 }

/-- A `Sql.Op` as a `TxnM Sql.State String` answering its result's text. -/
def opTxn (o : Sql.Op) : TxnM Sql.State String String :=
  if o.valid then
    if o.writes then
      DbM.write rfl (.vacuous {
        sql := o
        decode := fun res => .ok (reprStr res)
        eval := fun db =>
          let (r, rows') := o.onState db
          (reprStr (o.toResult r), db.setRows o.table.name rows') }) .pure
    else
      DbM.read (.vacuous {
        sql := o
        decode := fun res => .ok (reprStr res)
        eval := fun db =>
          let (r, _) := o.onState db
          reprStr (o.toResult r) }) .pure
  else DbM.abort "invalid op"

/-- Operations on `notes`, one a transaction, each answer compared with its meaning. -/
def ties (seed n : Nat) : IO Bool := do
  let s ← Session.open ":memory:" 0
  for sql in Sql.create notes do discard <| s.ask (.statement { sql })
  let g : Gen := { gen := ← IO.mkRef (mkStdGen seed) }
  let mut db := Sql.State.empty [notes]
  let mut same := true
  for _ in [0:n] do
    let o ← noteOp g
    let got ← attemptTxn s (opTxn o)
    match (opTxn o).run {} (fun i => Int64.ofNat i) 0 db with
    | .ok (r, db', _) =>
      same := same && got == .committed r
      db := db'
    | .error _ => same := same && (got matches .aborted _ || got matches .refused _)
  return same

def ofAnswer : Answer → Bool
  | .rows _ => true
  | .error .. => false

/-- A writer holds the file's lock while the session under test runs an attempt. -/
def busy : IO (List (String × Bool)) := do
  let path := (← IO.FS.createTempDir) / "busy.db"
  let s ← fresh path.toString
  let other ← Session.open path.toString 0
  let held ← other.ask (.begin false)
  let atBegin ← attempt s [.insert 1 [.int 1, .text "a", .null]]
  let open1 ← s.conn.autocommit
  discard <| other.ask .rollback
  -- A reader's snapshot taken before a write is let go: the reader's own write is then busy.
  let r ← Session.open path.toString 0
  discard <| r.ask (.begin true)
  discard <| r.ask (.statement { sql := "SELECT count(*) FROM lanes_pairs" })
  let wrote ← attempt s [.insert 1 [.int 2, .text "a", .null]]
  let late ← r.ask (.statement (Sql.sqlOpStatement (.insert LanesTests.Oracle.Service.Typed.pairs [.int 3, .text "a", .null])))
  discard <| r.ask .rollback
  -- A statement answered busy inside a transaction is rolled back, and the attempt is a conflict.
  let get1 : Sql.Op := .get LanesTests.Oracle.Service.Typed.pairs [.int 1, .text "a"]
  let decRow : Sql.Result → Except String (Option Row) := fun | .row r => .ok r | _ => .error "row"
  let kDone : Option Row → TxnM Sql.State String (List Out) := fun _ => .pure []
  let opStage : Stage .write Sql.State String (List Out) := .op get1 decRow kDone 0 [] [] []
  let begunStage : Stage .write Sql.State String (List Out) := .begun get1 decRow kDone 0 [] [] []
  let midway := opStage.next false false {} (.error "database is locked" 5)
  let unavailableCodes : List UInt32 := [10, 13, 7, 14, 15, 266]
  let opDropped := unavailableCodes.all fun code =>
    opStage.next false false {} (.error "" code) matches .send .rollback (.rollback .dropped)
  let beginDropped := unavailableCodes.all fun code =>
    begunStage.next false false {} (.error "" code) matches .done .dropped
  let beginBusy := begunStage.next false false {} (.error "" 5) matches .done .conflict
  let opError := opStage.next false false {} (.error "no such table" 1)
    matches .send .rollback (.rollback (.error "1"))
  let commitStage : Stage .write Sql.State String Nat := .commit 1 [] []
  let atCommit := commitStage.next false false {} (.error "database is locked" 5)
  let lostCommit := commitStage.next false false {} (.error "disk I/O error" 10)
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
  for seed in [0:10] do
    let tiesOk ← ties seed 60
    ok := ok && tiesOk
  return [("sqlite sql: 600 operations on a table whose non-unique index repeats answer what Sql.Op.exec answers, ties ordered by the key", ok)]

def overflow : IO (List (String × Bool)) := do
  let s ← Session.open ":memory:" 0
  for sql in Sql.create notes do discard <| s.ask (.statement { sql })
  let agg (fn : AggFn) : Sql.Op := .aggregate { table := notes, limit := 0 } fn 1
  let agrees (owners : List Int64) : IO Bool := do
    discard <| s.ask (.statement { sql := "DELETE FROM notes" })
    let rows : List Row := owners.zipIdx.map fun (o, i) => [.int (Int64.ofNat i), .int o, .text s!"t{i}"]
    for r in rows do discard <| attemptTxn s (opTxn (.insert notes r))
    let db := (Sql.State.empty [notes]).setRows notes.name rows
    [AggFn.sum, .avg].allM fun fn => do
      let got ← attemptTxn s (opTxn (agg fn))
      return match (agg fn).exec db with
        | .ok (r, _) => got == .committed (reprStr r)
        | .error _ => !(got matches .committed _)
  let cases : List (List Int64) :=
    [[Int64.maxValue - 1, 1], [Int64.maxValue, 1], [Int64.maxValue, 1, -1], [Int64.minValue + 1, -1],
     [Int64.minValue, -1], [Int64.minValue, Int64.maxValue], []]
  let ok ← cases.allM agrees
  let exact := Sqlite.Sql.exactSum (-1) 4294967295 == some (-1)
    && Sqlite.Sql.exactSum 2147483647 4294967295 == some Int64.maxValue
    && Sqlite.Sql.exactSum 2147483647 4294967296 == none
    && Sqlite.Sql.exactSum (-2147483648) 0 == some Int64.minValue
    && Sqlite.Sql.exactSum (-2147483648) (-1) == none
  return [("sqlite sql: SUM and AVG answer what Sql.Op.exec answers at each Int64 bound, and fail one past it (#939)",
    ok && exact)]

def hygiene : List (String × Bool) :=
  let quoted := Sqlite.Sql.quote "a\"b"
  let tbl : Table := { name := "t\"1", key := 1, columns := [{ name := "k", ty := .int }] }
  let stmt := Sqlite.Sql.sqlOpStatement (.scan { table := tbl, limit := 5 })
  let clamped := Sqlite.Sql.sqlOpStatement (.scan { table := tbl, limit := 2 ^ 64 })
  [ ("sqlite sql: quote escapes embedded double quotes as doubled quotes",
      quoted == "\"a\"\"b\""),
    ("sqlite sql: scanOrderSql parameterizes LIMIT and clamps Nat past Int64 max",
      stmt.sql.contains "LIMIT ?"
        && stmt.params == #[Sqlite.Value.int 5]
        && clamped.params == #[Sqlite.Value.int (Int64.ofNat (2 ^ 63 - 1))]) ]

def foreignKeysAndMigrations : IO (List (String × Bool)) := do
  -- 1. PRAGMA foreign_keys = ON enforced on every opened SQLite session
  let s ← Session.open ":memory:" 0
  let fkPragma ← s.ask (.statement { sql := "PRAGMA foreign_keys" })

  -- 2. Live SQLite rolling-deploy allowExtraColumns & strict indexesDiff
  let s2 ← Session.open ":memory:" 0
  let v1 : Table :=
    { name := "items", key := 1,
      columns := [{ name := "id", ty := .int }, { name := "owner", ty := .int }, { name := "tag", ty := .text }],
      indexes := [{ name := "by_owner", columns := [1], unique := false }] }
  for sql in Sql.create v1 do discard <| s2.ask (.statement { sql })
  discard <| s2.ask (.statement { sql := "ALTER TABLE \"items\" ADD COLUMN \"extra_note\" TEXT COLLATE BINARY" })
  let strictDiff ← Sqlite.Database.checkTables s2 [v1] false
  let rollingDiff ← Sqlite.Database.checkTables s2 [v1] true
  -- Adding an undeclared expression unique index must be rejected even with allowExtraColumns := true
  discard <| s2.ask (.statement { sql := "CREATE UNIQUE INDEX \"items_expr_tag\" ON \"items\" (lower(\"tag\"))" })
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
    match ← s3.ask (.statement { sql }) with
    | .rows _ => pure ()
    | .error _ _ => opsOk := false
  let expectedSchema := MigrationOp.applySchemaAll ops []
  let afterOpsDiff ← Sqlite.Database.checkTables s3 expectedSchema

  return [
    ("sqlite foreign keys: PRAGMA foreign_keys = ON is enabled automatically on Session.open",
      match fkPragma with | .rows r => r == #[#[.int 1]] | .error _ _ => false),
    ("sqlite rolling deploy & strict indexesDiff: allowExtraColumns accepts extra nullable col while still rejecting undeclared expression UNIQUE index",
      !strictDiff.isEmpty && rollingDiff.isEmpty && exprUniqDiff.any (·.contains "unique index not declared")),
    ("sqlite migration ops: compiled MigrationOp sequence executes cleanly and matches applySchemaAll",
      opsOk && afterOpsDiff.isEmpty) ]

def sqlOpAndFkChecks : IO (List (String × Bool)) := do
  -- LIKE/ILIKE GLOB escaping + NOT on NULL + unique-index guards on patch & updateWhere
  let s2 ← Session.open ":memory:" 0
  let items : Table :=
    { name := "sq_items", key := 1,
      columns := [{ name := "id", ty := .int }, { name := "name", ty := .text },
                  { name := "tag", ty := .text }, { name := "note", ty := .text, nullable := true }],
      indexes := [{ name := "by_tag", columns := [2], unique := true }] }
  for sql in Sql.create items do discard <| s2.ask (.statement { sql })
  let runOp (o : Sql.Op) : IO (Option Sql.Result) := do
    match ← s2.ask (.statement (Sql.sqlOpStatement o)) with
    | .rows rs => return (Sql.decodeSqlOp o false rs).map (·.1)
    | .error _ _ => return none
  discard <| runOp (.insert items [.int 1, .text "a*b?c[0]", .text "t1", .text "Alpha"])
  discard <| runOp (.insert items [.int 2, .text "aXbYc0", .text "t2", .null])
  discard <| runOp (.insert items [.int 3, .text "alpha_row", .text "t3", .text "beta"])
  -- LIKE must be case-sensitive and escape *, ?, [
  let likeEsc ← runOp (.scan { table := items, where_ := .atom 1 (.like "a*b?c[0]"), limit := 10 })
  let likeCase ← runOp (.scan { table := items, where_ := .atom 1 (.like "Alpha%"), limit := 10 })
  let ilikeCase ← runOp (.scan { table := items, where_ := .atom 1 (.ilike "ALPHA%"), limit := 10 })
  -- NOT on nullable column must include NULL rows (matching Lean 2-valued !(w.holds r))
  let notOnNull ← runOp (.scan { table := items, where_ := .not (.atom 3 (.eq (.text "Alpha"))), limit := 10 })
  -- patch unique clash rejected without modifying row
  let patchClash ← runOp (.patch items [.int 2] [(2, .text "t1")] true)
  let patchOk ← runOp (.patch items [.int 2] [(2, .text "t2_new")] true)
  -- updateWhere unique clash (two rows colliding with each other) rejected cleanly
  let uwClashBoth ← runOp (.updateWhere items [(2, .text "dup")] true (.atom 0 (.anyOf [.int 1, .int 2])))
  let uwClashOther ← runOp (.updateWhere items [(2, .text "t1")] true (.atom 0 (.eq (.int 2))))
  let anyStmt := Sql.sqlOpStatement (.scan { table := items, where_ := .atom 0 (.anyOf [.int 1, .int 2]), limit := 10 })
  let getStmt := Sql.sqlOpStatement (.get items [.int 1])
  return [
    ("sqlite Sql.Op: LIKE is case-sensitive with GLOB escaping (*, ?, [), ILIKE is case-insensitive",
      (match likeEsc with | some (.rows [r]) => r[0]? == some (.int 1) | _ => false)
        && (match likeCase with | some (.rows []) => true | _ => false)
        && (match ilikeCase with | some (.rows [r]) => r[0]? == some (.int 3) | _ => false)),
    ("sqlite Sql.Op: NOT over nullable column matches NULL rows (2-valued parity)",
      match notOnNull with
      | some (.rows rs) => rs.map (·[0]?) == [some (.int 2), some (.int 3)]
      | _ => false),
    ("sqlite Sql.Op: patch and updateWhere reject unique-index clashes without modifying rows",
      patchClash == some (.row none)
        && (match patchOk with | some (.row (some r)) => r[2]? == some (.text "t2_new") | _ => false)
        && uwClashBoth == some (.rows [])
        && uwClashOther == some (.rows [])),
    ("sqlite Sql.Op: variable-arity anyOf disables statement caching while plain get keeps caching",
      !anyStmt.prepare && getStmt.prepare) ]

def countByCollationCheck : IO (List (String × Bool)) := do
  -- Unindexed TEXT column with COLLATE NOCASE (allowed by TRUST.md for migrated columns):
  -- countBy must still group & order with COLLATE BINARY so "A" and "a" stay distinct.
  let s ← Session.open ":memory:" 0
  let tbl : Table :=
    { name := "nocase_tbl", key := 1,
      columns := [{ name := "id", ty := .int }, { name := "label", ty := .text, nullable := true }] }
  discard <| s.ask (.statement
    { sql := "CREATE TABLE \"nocase_tbl\" (\"id\" INTEGER NOT NULL PRIMARY KEY, \"label\" TEXT COLLATE NOCASE) STRICT" })
  let rows : List Row :=
    [ [.int 1, .text "a"],
      [.int 2, .text "A"],
      [.int 3, .text "a"],
      [.int 4, .null] ]
  for r in rows do
    discard <| s.ask (.statement (Sql.sqlOpStatement (.insert tbl r)))
  let db := (Sql.State.empty [tbl]).setRows tbl.name rows
  let orders : List GroupOrder := [.keyAsc, .keyDesc, .countDesc, .countAsc]
  let mut allMatch := true
  for ord in orders do
    let op : Sql.Op := .countBy { table := tbl, limit := 10 } 1 ord
    let got ← match ← s.ask (.statement (Sql.sqlOpStatement op)) with
      | .rows rs => pure ((Sql.decodeSqlOp op false rs).map (·.1))
      | .error _ _ => pure none
    let expected := (op.exec db).toOption.map (·.1)
    allMatch := allMatch && (got == expected)
  let textSql := (Sql.sqlOpStatement (.countBy { table := tbl, limit := 10 } 1 .keyAsc)).sql
  let intSql := (Sql.sqlOpStatement (.countBy { table := tbl, limit := 10 } 0 .keyAsc)).sql
  return [
    ("sqlite Sql.Op.countBy: explicit COLLATE BINARY preserves case-sensitive grouping and ordering on unindexed COLLATE NOCASE text columns",
      allMatch && textSql.contains "GROUP BY \"nocase_tbl\".\"label\" COLLATE BINARY"
        && textSql.contains "ORDER BY \"nocase_tbl\".\"label\" COLLATE BINARY ASC NULLS FIRST"
        && !intSql.contains "COLLATE BINARY") ]

def live : IO (List (String × Bool)) :=
  return hygiene ++ (← overflow) ++ (← foreignKeysAndMigrations) ++ (← sqlOpAndFkChecks) ++ (← countByCollationCheck) ++ (← generated) ++ (← tied) ++ (← busy)

end LanesTests.Sqlite.Sql
