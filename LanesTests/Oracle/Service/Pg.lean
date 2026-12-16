/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Oracle.Service.Db
import LanesTests.Oracle.Service.Wire
import Lanes.Db.Jobs
import Lanes.Testing.Unstored

/-!
What the oracles of the typed store's model share (`oracles/postgres`): a schema with every
column type as a key, an index column and a nullable column; the steps of a call; calls at
random over values at the edges of each type; a run as JSON; and a call run on a `Wire` one
round trip at a time, by the pure functions the driver follows (`Postgres.LiveStage.begin`,
`Postgres.LiveStage.next`, `Postgres.LiveStage.advance`, `Retry.next`).

A call is a list of steps: an operation of the query subset, or a transaction that writes what
depends on what it read (`incr`, `tally`, `branch`, and the outbox's `enqueue`, `claim`,
`finish` and `cancel`).
-/

namespace LanesTests.Oracle.Service.Pg

open scoped Lanes.Testing.VacuousDb

open Lanes.Db Lanes.Db.Sql
open Lanes (Json)
open LanesTests.Oracle.Service.Typed (Bound Out Gen valueJson readValue rowJson readRow boundJson readBound
  runGet runScan runWriteBool outcomeJson readOutcome)

/-! ## The schema -/

def col (name : String) (ty : Ty) (nullable : Bool := false) : Column := { name, ty, nullable }

def ints : Table :=
  { name := "pg_ints", key := 1,
    columns := [col "k" .int, col "a" .int, col "b" .int true, col "t" .text true, col "y" .bytes true,
      col "f" .bool true],
    indexes := [{ name := "by_a", columns := [1] }] }

def texts : Table :=
  { name := "pg_texts", key := 1, columns := [col "k" .text, col "s" .text, col "n" .int true],
    indexes := [{ name := "by_s", columns := [1] }] }

def blobs : Table :=
  { name := "pg_blobs", key := 1, columns := [col "k" .bytes, col "y" .bytes, col "f" .bool],
    indexes := [{ name := "by_y", columns := [1] }, { name := "by_f", columns := [2, 1] }] }

/-- Only key columns: its update sets a key column to itself. -/
def mixed : Table :=
  { name := "pg_mixed", key := 4, columns := [col "a" .text, col "b" .bytes, col "c" .bool, col "d" .int],
    indexes := [{ name := "by_dcba", columns := [3, 2, 1, 0] }] }

def uniques : Table :=
  { name := "pg_uniques", key := 1,
    columns := [col "k" .int, col "u" .text, col "v" .bytes, col "w" .bool, col "x" .int],
    indexes := [{ name := "u_u", columns := [1], unique := true },
      { name := "u_vw", columns := [2, 3], unique := true }, { name := "by_x", columns := [4] }] }

private def pgJobsRef : TableRef (TableMap Int64 Jobs.JobRow) Int64 Jobs.JobRow where
  codec := Jobs.JobRow.tableCodec "pg_jobs"
  getMap := id
  setMap _ m := m
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl
  stores_get _ _ h := h.elim
  stores_set _ _ _ _ h _ _ _ := h.elim

def queue : Jobs.Queue (TableMap Int64 Jobs.JobRow) String :=
  { ref := pgJobsRef, payload := .text }

def jobs : Jobs.Config := { attempts_max := 2 }

instance : Inhabited Table := ⟨ints⟩

def tables : List Table := [ints, texts, blobs, mixed, uniques]

def schema : Schema := tables ++ [queue.table]

/-! ## Oracle scan & operation AST (compiled to v0.1 `Sql.Op` / `DbM`) -/

structure Scan where
  table : Table
  index : Option Index := none
  eq : Row := []
  lower : Option Bound := none
  upper : Option Bound := none
  order : Order := .asc
  limit : Nat
  deriving DecidableEq, Repr, Hashable

def Scan.columns (s : Scan) : List Nat :=
  match s.index with
  | some ix => ix.columns
  | none => List.range s.table.key

def Scan.toRichScan (s : Scan) : Sql.Scan :=
  let cols := s.columns
  let eqConds := (cols.take s.eq.length).zip s.eq |>.map fun (c, v) => Sql.Where.atom c (.eq v)
  let loCond := match cols[s.eq.length]?, s.lower with
    | some c, some b => [Sql.Where.atom c (if b.inclusive then .ge b.value else .gt b.value)]
    | _, _ => []
  let hiCond := match cols[s.eq.length]?, s.upper with
    | some c, some b => [Sql.Where.atom c (if b.inclusive then .le b.value else .lt b.value)]
    | _, _ => []
  let where_ := (eqConds ++ loCond ++ hiCond).foldl Sql.Where.and .true_
  let keyTail := (List.range s.table.key).filter (!cols.contains ·)
  let orderBy := (cols ++ keyTail).map fun c => { column := c, order := s.order }
  { table := s.table, where_, orderBy, limit := s.limit }

def Scan.valid (s : Scan) : Bool :=
  s.index.all (s.table.indexes.contains ·)
    && s.eq.length ≤ s.columns.length
    && (s.lower.isNone && s.upper.isNone || s.eq.length < s.columns.length)
    && (Sql.Op.scan s.toRichScan).valid

inductive Op where
  | get (table : Table) (key : Row)
  | getForUpdate (table : Table) (key : Row)
  | scan (s : Scan)
  | count (s : Scan)
  | scanCols (s : Scan) (cols : List Nat)
  | insert (table : Table) (row : Row)
  | update (table : Table) (row : Row)
  | upsert (table : Table) (row : Row)
  | delete (table : Table) (key : Row)
  deriving DecidableEq, Repr, Hashable

def Op.writes : Op → Bool
  | .get .. | .scan _ | .count _ | .scanCols .. => false
  | .getForUpdate .. | .insert .. | .update .. | .upsert .. | .delete .. => true

def Op.valid : Op → Bool
  | .get t k => (Sql.Op.get t k).valid
  | .getForUpdate t k => (Sql.Op.get t k).valid
  | .scan s | .count s => s.valid
  | .scanCols s cols => s.valid && cols.all (· < s.table.columns.length)
  | .insert t r => (Sql.Op.insert t r).valid
  | .update t r => (Sql.Op.update t r false).valid
  | .upsert t r => (Sql.Op.upsert t r).valid
  | .delete t k => (Sql.Op.delete t k false).valid

/-! ## Steps -/

inductive JobStep where
  | enqueue (id : Int64) (key : String) (due_ms : Int64)
  | due (now_ms : Int64) (limit : Nat)
  | claim (id now_ms : Int64)
  | finish (id lease now_ms : Int64) (ok : Bool)
  | cancel (key : String)
  deriving DecidableEq, Repr, Hashable

inductive Step where
  | op (o : Op)
  /-- Read the row `key` of `ints` and add one to its `a`; insert it with 0 if it is not there. -/
  | incr (key : Int64)
  /-- Count the rows a scan answers, and write the count as `a` of the row `key` of `ints`. -/
  | tally (s : Scan) (key : Int64)
  /-- A write, and a second operation only if the first answered `expect`. -/
  | branch (first : Op) (expect : Bool) (second : Op)
  | job (j : JobStep)
  deriving DecidableEq, Repr, Hashable

def runOp : Op → TxnM Sql.State String Out
  | .get t k => .row <$> runGet t k
  | .getForUpdate t k =>
    let sql := Sql.Op.get t k
    if sql.valid then
      DbM.write rfl (.vacuous {
        sql, decode := fun | .row r => .ok r | _ => .error "row"
        eval := fun db => (sql.onState db).1 |> fun r => (r, db) }) fun r => .pure (.row r)
    else DbM.abort s!"a SQL operation on {t.name} that the schema does not admit"
  | .scan s =>
    if s.valid then .rows <$> runScan s.toRichScan
    else DbM.abort s!"a SQL operation on {s.table.name} that the schema does not admit"
  | .count s =>
    if s.valid then
      let sql := Sql.Op.count s.toRichScan
      DbM.read (.vacuous {
        sql, decode := fun | .count n => .ok n | _ => .error "count"
        eval := fun db => (sql.onState db).1 }) fun n =>
        .pure (.row (some [.int (Int64.ofNat n)]))
    else DbM.abort s!"a SQL operation on {s.table.name} that the schema does not admit"
  | .scanCols s cols =>
    if s.valid && cols.all (· < s.table.columns.length) then do
      let rs ← runScan s.toRichScan
      return .rows (rs.map fun r => cols.map fun c => r.getD c .null)
    else DbM.abort s!"a SQL operation on {s.table.name} that the schema does not admit"
  | .insert t r => .flag <$> runWriteBool (.insert t r) rfl
  | .update t r => .flag <$> runWriteBool (.update t r false) rfl
  | .upsert t r => .flag <$> runWriteBool (.upsert t r) rfl
  | .delete t k => .flag <$> runWriteBool (.delete t k false) rfl

def intRow (key a : Int64) : Row := [.int key, .int a, .null, .null, .null, .null]

def JobStep.run : JobStep → TxnM Sql.State String (List Out)
  | .enqueue id key due_ms => do
    let job : Jobs.Job String :=
      { id, key, work := "w", due_ms, status := .pending, attempts := 0, lease := 0 }
    if queue.fitsHeadroom job then
      if ← runWriteBool (.insert queue.table (Jobs.JobRow.toRow (queue.encodeJobRow job))) rfl then
        return [.row (some [.int id, .bool true])]
      else
        let sc : Sql.Scan :=
          { table := queue.table, where_ := Sql.Where.atom 1 (.eq (.text key)),
            orderBy := [{ column := 0, order := .asc }], limit := 1 }
        match ← runScan sc with
        | r :: _ => return [.row (some [r.getD 0 (.int 0), .bool false])]
        | [] => DbM.abort "the job's id is taken"
    else DbM.abort "the job row leaves no headroom for a failure note"
  | .due now_ms limit => do
    let sc : Sql.Scan :=
      { table := queue.table
        where_ := (Sql.Where.atom 4 (.eq (.int Jobs.Status.pending.code))).and
          (Sql.Where.atom 3 (.le (.int now_ms)))
        orderBy := [{ column := 3, order := .asc }, { column := 0, order := .asc }]
        limit := min limit Lanes.Db.Sql.Scan.limit_max }
    let rs ← runScan sc
    return [.rows (rs.map fun r => [r.getD 0 (.int 0)])]
  | .claim id now_ms => do
    match ← runGet queue.table [.int id] with
    | none => return [.row none]
    | some raw =>
      match ((Jobs.JobRow.tableCodec "").ofRow raw).bind queue.decodeJobRow with
      | some j =>
        if j.status == .pending && j.due_ms ≤ now_ms then
          let j' := jobs.claimed now_ms j
          discard <| runWriteBool (.update queue.table (Jobs.JobRow.toRow (queue.encodeJobRow j')) false) rfl
          return [.row (if j'.status == .pending then some (Jobs.JobRow.toRow (queue.encodeJobRow j')) else none)]
        else return [.row none]
      | none => return [.row none]
  | .finish id lease now_ms ok => do
    match ← runGet queue.table [.int id] with
    | none => return [.flag false]
    | some raw =>
      match ((Jobs.JobRow.tableCodec "").ofRow raw).bind queue.decodeJobRow with
      | none => return [.flag false]
      | some j =>
        if j.status == .pending && j.lease == lease then
          let j' := jobs.finished now_ms j (if ok then .ok else .retry "no")
          return [.flag (← runWriteBool (.update queue.table (Jobs.JobRow.toRow (queue.encodeJobRow j')) false) rfl)]
        else return [.flag false]
  | .cancel key => do
    let sc : Sql.Scan :=
      { table := queue.table, where_ := .atom 1 (.eq (.text key)),
        orderBy := [{ column := 0, order := .asc }], limit := 1 }
    match ← runScan sc with
    | r :: _ =>
      match ((Jobs.JobRow.tableCodec "").ofRow r).bind queue.decodeJobRow with
      | some j =>
        if j.status == .pending then
          let j' := { j with status := .cancelled }
          return [.flag (← runWriteBool (.update queue.table (Jobs.JobRow.toRow (queue.encodeJobRow j')) false) rfl)]
        else return [.flag false]
      | none => return [.flag false]
    | [] => return [.flag false]

def Step.run : Step → TxnM Sql.State String (List Out)
  | .op o => do return [← runOp o]
  | .incr key => do
    match ← runGet ints [.int key] with
    | some r =>
      let a := match r[1]? with
        | some (Value.int a) => a + 1
        | _ => 0
      return [.row (some r), .flag (← runWriteBool (.update ints (r.set 1 (.int a)) false) rfl)]
    | none => return [.row none, .flag (← runWriteBool (.insert ints (intRow key 0)) rfl)]
  | .tally s key => do
    if !s.valid then
      DbM.abort s!"a SQL operation on {s.table.name} that the schema does not admit"
    let rows ← runScan s.toRichScan
    return [.rows rows, .flag (← runWriteBool (.upsert ints (intRow key (Int64.ofNat rows.length))) rfl)]
  | .branch first expect second => do
    let a ← runOp first
    if a == .flag expect then return [a, ← runOp second] else return [a]
  | .job j => j.run

def stepsTxn (steps : List Step) : TxnM Sql.State String (List Out) :=
  List.flatten <$> steps.mapM Step.run

def runSteps (steps : List Step) (db : Sql.State) : Except String (List Out × Sql.State) :=
  ((stepsTxn steps).run {} (fun _ => 0) 0 db).map fun (outs, db', _) => (outs, db')

/-- Whether every step only reads, so that its call may run read only. -/
def Step.reads : Step → Bool
  | .op o => !o.writes
  | .job (.due ..) => true
  | _ => false

/-- Whether a step may abort its call: one the schema does not admit, or an enqueue, whose id
may be taken. -/
def aborts : Step → Bool
  | .op o => !o.valid
  | .tally scan _ => !scan.valid
  | .branch first _ second => !first.valid || !second.valid
  | .job (.enqueue ..) => true
  | _ => false

/-! ## Values at the edges -/

/-- The first four are far apart, so that with `filler` between them they are on different pages
of a table and of its indexes. -/
def intPool : List Int64 :=
  [0, 5000, 10000, 15000, 1, -1, 2, 9, 10, 255, 256, 2147483647, 2147483648, -2147483649, 4294967296,
    9223372036854775807, 9223372036854775806, -9223372036854775808, -9223372036854775807]

/-- The last sixteen are given by their code points: a tab, a line feed, U+0001, U+007F, U+0080,
U+00E9, `e` with U+0301, U+00DF, U+00FF, U+0100, U+E000, U+FEFF, U+FFFF, U+10000, U+1F600 and
U+10FFFF. UTF-8 puts U+FFFF before U+10000, and UTF-16 after. -/
def textPool : List String :=
  ["", "a", "b", "A", "ab", "a b", " a", "a ", "Z", "z", "'", "\"", "\\", "\\x00", "$1", "NULL", "%_"]
    ++ [[9], [10], [1], [0x7f], [0x80], [0xe9], [0x65, 0x301], [0xdf], [0xff], [0x100], [0xe000], [0xfeff],
      [0xffff], [0x10000], [0x1f600], [0x10ffff]].map fun codes => String.ofList (codes.map Char.ofNat)

def bytesPool : List ByteArray :=
  [.empty, ⟨#[0]⟩, ⟨#[1]⟩, ⟨#[0, 0]⟩, ⟨#[0x5c]⟩, ⟨#[0x27]⟩, ⟨#[0x78]⟩, ⟨#[0x7f]⟩, ⟨#[0x80]⟩, ⟨#[0xff]⟩,
    ⟨#[0xff, 0]⟩, ⟨#[0xff, 0xff]⟩, ⟨#[0xc3, 0x28]⟩, ⟨#[0, 0xff]⟩, ⟨(List.range 256).toArray.map Nat.toUInt8⟩]

/-- A value of the type: of the whole pool, or of its first four when `narrow`, so that keys
meet. -/
def value (g : Gen) (ty : Ty) (narrow : Bool) : IO Value := do
  let of {α : Type} [Inhabited α] (pool : List α) : IO α := g.pick (if narrow then pool.take 4 else pool)
  match ty with
  | .int => return .int (← of intPool)
  | .text => return .text (← of textPool)
  | .bytes => return .bytes (← of bytesPool)
  | .bool => return .bool ((← g.below 2) == 0)

def chance (g : Gen) (n : Nat) : IO Bool := do return (← g.below n) == 0

def row (g : Gen) (t : Table) (narrow_in : Nat := 4) : IO Row :=
  t.columns.mapM fun c => do
    let null ← chance g 4
    if c.nullable && null then return .null
    value g c.ty (!(← chance g narrow_in))

def scan (g : Gen) (t : Table) : IO Scan := do
  let index ← g.pick (none :: t.indexes.map some)
  let like ← row g t
  let cols := ({ table := t, index, limit := 0 } : Scan).columns
  let n ← g.below (cols.length + 1)
  let bound : IO (Option Bound) := do
    match cols[n]?.bind (t.columns[·]?) with
    | none => return none
    | some col =>
      if ← chance g 2 then return none
      let v ← value g col.ty (← chance g 2)
      return some { value := v, inclusive := ← chance g 2 }
  return { table := t, index, eq := (cols.take n).map (like.getD · .null), lower := ← bound, upper := ← bound,
           order := if ← chance g 2 then .desc else .asc, limit := ← g.pick [0, 1, 1, 2, 3, 5, 100, Scan.limit_max] }

def op (g : Gen) (t : Table) : IO Op := do
  let r ← row g t
  match ← g.below 8 with
  | 0 => return .get t (t.keyOf r)
  | 1 | 2 => return .scan (← scan g t)
  | 3 | 4 => return .insert t r
  | 5 => return .update t r
  | 6 => return .upsert t r
  | _ => return .delete t (t.keyOf r)

def nul : Value := .text "a\x00b"

/-- An operation the schema does not admit, which aborts its call before it is sent. A NUL in a
text is one in a row, in a key, in a scan's equality and in a bound. -/
def refused (g : Gen) (t : Table) : IO Op := do
  let r ← row g t
  match ← g.below 11 with
  | 0 => return .insert texts [nul, .text "s", .null]
  | 1 => return .upsert texts [.text "k", nul, .null]
  | 2 => return .get texts [nul]
  | 3 => return .delete texts [nul]
  | 4 => return .scan { table := texts, eq := [nul], limit := 1 }
  | 5 => return .scan { table := texts, index := texts.indexes.head?, upper := some { value := nul }, limit := 1 }
  | 6 => return .upsert t (r.set 0 .null)
  | 7 => return .update t (r.dropLast)
  | 8 => return .get t (t.keyOf r ++ [.int 0])
  | 9 => return .scan { table := t, limit := Scan.limit_max + 1 }
  | _ => return .scan { table := t, index := some { name := "by_none", columns := [0] }, limit := 1 }

def smallInt (g : Gen) : IO Int64 := g.pick (intPool.take 4)

def jobStep (g : Gen) : IO JobStep := do
  let id ← smallInt g
  let now ← g.pick [0, 5, 100000]
  match ← g.below 6 with
  | 0 | 1 => return .enqueue id (← g.pick ["x", "y", "é"]) (← g.pick [0, 5, 10])
  | 2 => return .due now (← g.pick [0, 1, 5])
  | 3 => return .claim id now
  | 4 => return .finish id (← g.pick [1, 2, 3]) now (← chance g 2)
  | _ => return .cancel (← g.pick ["x", "y", "é"])

/-- A step on one of `on`, or on the queue when `withJobs`. -/
def step (g : Gen) (on : List Table) (withJobs : Bool := true) : IO Step := do
  let t ← g.pick on
  match ← g.below 40 with
  | 0 => return .op (← refused g t)
  | 1 | 2 | 3 => return .incr (← smallInt g)
  | 4 | 5 | 6 => return .tally (← scan g t) (← smallInt g)
  | 7 | 8 | 9 => return .branch (← op g t) (← chance g 2) (← op g (← g.pick on))
  | 10 | 11 | 12 | 13 | 14 => if withJobs then return .job (← jobStep g) else return .op (← op g t)
  | _ => return .op (← op g t)

def call (g : Gen) (on : List Table) (steps_max : Nat := 4) (withJobs : Bool := true) : IO (List Step) := do
  (List.range ((← g.below steps_max) + 1)).mapM fun _ => step g on withJobs

/-! ## A run, as JSON -/

def intJson (i : Int64) : Json := .str (toString i.toInt)

def int? (j : Json) (name : String) : Option Int64 := (str? j name).bind Lanes.Postgres.Sql.decodeInt

def obj (j : Json) (name : String) : Option Json := (j.getObjVal? name).toOption

def bool? (j : Json) (name : String) : Option Bool := (j.getObjVal? name >>= Json.getBool?).toOption

/-- An index by its name, with its columns too, so that one its table does not declare reads
back. -/
def indexJson (i : Index) : Json :=
  Json.mkObj [("name", i.name), ("columns", .arr (i.columns.map fun (n : Nat) => (n : Json)).toArray), ("unique", i.unique)]

def readIndex (j : Json) : Option Index := do
  let columns ← (← (j.getObjVal? "columns" >>= Json.getArr?).toOption).toList.mapM (·.getNat?.toOption)
  return { name := ← str? j "name", columns, unique := ← bool? j "unique" }

def opJson : Op → Json
  | .get t k => Json.mkObj [("op", "get"), ("table", t.name), ("key", rowJson k)]
  | .getForUpdate t k => Json.mkObj [("op", "getForUpdate"), ("table", t.name), ("key", rowJson k)]
  | .scan s => Json.mkObj [("op", "scan"), ("table", s.table.name),
      ("index", (s.index.map indexJson).getD .null), ("eq", rowJson s.eq),
      ("lower", boundJson s.lower), ("upper", boundJson s.upper), ("desc", s.order == .desc), ("limit", s.limit)]
  | .count s => Json.mkObj [("op", "count"), ("table", s.table.name),
      ("index", (s.index.map indexJson).getD .null), ("eq", rowJson s.eq),
      ("lower", boundJson s.lower), ("upper", boundJson s.upper), ("desc", s.order == .desc), ("limit", s.limit)]
  | .scanCols s cols => Json.mkObj [("op", "scanCols"), ("table", s.table.name),
      ("index", (s.index.map indexJson).getD .null), ("eq", rowJson s.eq),
      ("lower", boundJson s.lower), ("upper", boundJson s.upper), ("desc", s.order == .desc), ("limit", s.limit),
      ("cols", .arr (cols.map fun (n : Nat) => (n : Json)).toArray)]
  | .insert t r => Json.mkObj [("op", "insert"), ("table", t.name), ("row", rowJson r)]
  | .update t r => Json.mkObj [("op", "update"), ("table", t.name), ("row", rowJson r)]
  | .upsert t r => Json.mkObj [("op", "upsert"), ("table", t.name), ("row", rowJson r)]
  | .delete t k => Json.mkObj [("op", "delete"), ("table", t.name), ("key", rowJson k)]

def readOp (j : Json) : Option Op := do
  let t ← schema.find? (·.name == (str? j "table").getD "")
  let cells := fun (name : String) => obj j name >>= readRow
  let readScan : Option Scan := do
    let index ← match ← obj j "index" with
      | .null => some none
      | i => (readIndex i).map some
    return { table := t, index, eq := ← cells "eq", lower := ← obj j "lower" >>= readBound,
             upper := ← obj j "upper" >>= readBound,
             order := if ← bool? j "desc" then .desc else .asc, limit := ← nat? j "limit" }
  match ← str? j "op" with
  | "get" => return .get t (← cells "key")
  | "getForUpdate" => return .getForUpdate t (← cells "key")
  | "scan" => return .scan (← readScan)
  | "count" => return .count (← readScan)
  | "scanCols" =>
    let cols ← (← (j.getObjVal? "cols" >>= Json.getArr?).toOption).toList.mapM (·.getNat?.toOption)
    return .scanCols (← readScan) cols
  | "insert" => return .insert t (← cells "row")
  | "update" => return .update t (← cells "row")
  | "upsert" => return .upsert t (← cells "row")
  | "delete" => return .delete t (← cells "key")
  | _ => none

def jobJson : JobStep → Json
  | .enqueue id key due_ms => Json.mkObj [("op", "enqueue"), ("id", intJson id), ("key", key), ("due", intJson due_ms)]
  | .due now_ms limit => Json.mkObj [("op", "due"), ("now", intJson now_ms), ("limit", limit)]
  | .claim id now_ms => Json.mkObj [("op", "claim"), ("id", intJson id), ("now", intJson now_ms)]
  | .finish id lease now_ms ok => Json.mkObj [("op", "finish"), ("id", intJson id), ("lease", intJson lease),
      ("now", intJson now_ms), ("ok", ok)]
  | .cancel key => Json.mkObj [("op", "cancel"), ("key", key)]

def stepJson : Step → Json
  | .op o => opJson o
  | .incr key => Json.mkObj [("op", "incr"), ("key", intJson key)]
  | .tally s key => Json.mkObj [("op", "tally"), ("scan", opJson (.scan s)), ("key", intJson key)]
  | .branch first expect second => Json.mkObj [("op", "branch"), ("first", opJson first), ("expect", expect),
      ("second", opJson second)]
  | .job j => jobJson j

def readStep (j : Json) : Option Step := do
  match ← str? j "op" with
  | "incr" => return .incr (← int? j "key")
  | "tally" =>
    let .scan s ← obj j "scan" >>= readOp | none
    return .tally s (← int? j "key")
  | "branch" => return .branch (← obj j "first" >>= readOp) (← bool? j "expect") (← obj j "second" >>= readOp)
  | "enqueue" => return .job (.enqueue (← int? j "id") (← str? j "key") (← int? j "due"))
  | "due" => return .job (.due (← int? j "now") (← nat? j "limit"))
  | "claim" => return .job (.claim (← int? j "id") (← int? j "now"))
  | "finish" => return .job (.finish (← int? j "id") (← int? j "lease") (← int? j "now") (← bool? j "ok"))
  | "cancel" => return .job (.cancel (← str? j "key"))
  | _ => .op <$> readOp j

abbrev Event := StoreTrace.Event String (List Step) (List Out)

def eventJson : Event → Json
  | .inl c => Json.mkObj [("call", c.id), ("steps", .arr (c.request.map stepJson).toArray)]
  | .inr r => Json.mkObj [("reply", r.id), ("result", outcomeJson r.outcome)]

def readEvent (j : Json) : Option Event :=
  match nat? j "call", nat? j "reply" with
  | some id, _ => do return .inl { id, request := ← (← (j.getObjVal? "steps" >>= Json.getArr?).toOption).toList.mapM readStep }
  | none, some id => do return .inr { id, outcome := ← obj j "result" >>= readOutcome }
  | none, none => none

def runJson (name : String) (events : List Event) : Json :=
  Json.mkObj [("run", name), ("events", .arr (events.map eventJson).toArray)]

def readRun (j : Json) : Option (String × List Event) := do
  return (← str? j "run", ← (← (j.getObjVal? "events" >>= Json.getArr?).toOption).toList.mapM readEvent)

/-- Whether the model allows the run, from the database `start`. -/
def allowsFrom (start : Sql.State) (events : List Event) : Bool :=
  StoreTrace.allows stepsTxn start <| events.map fun
    | .inl c => .inl c
    | .inr r => .inr { id := r.id, outcome := match r.outcome with
      | .ok a => .ok a
      | .aborted _ | .failed _ => .failed .unavailable
      | .unknown why => .unknown why }

/-- Whether the model allows the run, from the empty tables. -/
def allows (events : List Event) : Bool := allowsFrom (Sql.State.empty schema) events

/-! ## Tables of several pages -/

def fillerRows : Nat := 2000

def fillerKey (g : Nat) : Int64 := Int64.ofNat (10 * g + 5)

/-- `fillerRows` rows in `ints` and in `uniques`, under keys no generated step uses. -/
def filler : Sql.State :=
  let gs := List.range fillerRows
  ((Sql.State.empty schema).setRows ints.name (gs.map fun g => intRow (fillerKey g) (Int64.ofNat (g % 7)))).setRows
    uniques.name (gs.map fun g => [.int (fillerKey g), .text s!"f{g}",
      .bytes ⟨#[(g / 16777216).toUInt8, (g / 65536).toUInt8, (g / 256).toUInt8, g.toUInt8]⟩, .bool true,
      .int (Int64.ofNat (g % 7))])

def fill (w : Wire) : IO Unit := do
  let series := s!"generate_series(0, {fillerRows - 1}) AS g"
  discard <| w.rows s!"INSERT INTO pg_ints (k, a) SELECT 10 * g + 5, g % 7 FROM {series}"
  discard <| w.rows s!"INSERT INTO pg_uniques (k, u, v, w, x) SELECT 10 * g + 5, 'f' || g, int4send(g), true, g % 7 FROM {series}"

/-- Every row of every table, by its key. -/
def everything : List Step := schema.map fun t => .op (.scan { table := t, limit := Lanes.Db.Sql.Scan.limit_max })

/-! ## A call on a wire, one round trip at a time (`Postgres.LiveStage`) -/

/-- Type-erased `Postgres.LiveStage` stepper (`Type 0`) so `Client` can hold it in an `IO.Ref`. -/
inductive WireStep where
  | send (request : Lanes.Postgres.Request) (onReply : Lanes.Postgres.Reply → WireStep) (isCommit : Bool)
  | ended (a : Attempt String (List Out))

def eraseStep (iso : Lanes.Postgres.Isolation) :
    Nat → Lanes.Postgres.LiveStage.Step .write Sql.State String (List Out) → WireStep
  | 0, _ => .ended (.refused "step fuel exhausted")
  | _fuel + 1, .done a => .ended (a.map (·.1))
  | fuel + 1, .needId _ k inTx changed seen spans version =>
    eraseStep iso fuel
      (Lanes.Postgres.LiveStage.advance iso {} [] false inTx 0 changed seen spans version (k 0))
  | fuel + 1, .send req stage =>
    .send req (fun reply => eraseStep iso fuel (stage.next iso {} [] false false reply)) stage.isCommit

def beginStep (readOnly : Bool) (steps : List Step)
    (weaker : Option Lanes.Postgres.Isolation := none) : WireStep :=
  let iso := weaker.getD (if readOnly then .serializableReadOnly else .serializable)
  eraseStep iso 1024 (Lanes.Postgres.LiveStage.begin iso {} [] (stepsTxn steps))

inductive Doing where
  | idle
  | ready (r : Lanes.Postgres.Request) (onReply : Lanes.Postgres.Reply → WireStep) (isCommit : Bool)
  | sent (id : Nat) (onReply : Lanes.Postgres.Reply → WireStep) (isCommit : Bool)

structure Running where
  steps : List Step
  readOnly : Bool
  attempts_max : Nat
  attempt : Nat := 0
  doing : Doing := .idle
  /-- The requests sent so far, over every attempt. -/
  sent : Nat := 0
  /-- The SQLSTATE of each error met. -/
  met : List String := []
  /-- The kind of each reply, in order. -/
  replies : List String := []
  result : Option (Outcome String (List Out)) := none

structure Client where
  host : String
  port : UInt16
  database : String
  weaker : Option Lanes.Postgres.Isolation := none
  wire : IO.Ref (Option Wire)
  running : IO.Ref (Option Running)

namespace Client

def new (host : String) (port : UInt16) (database : String := "lanes_test") : IO Client :=
  return { host, port, database, wire := ← IO.mkRef none, running := ← IO.mkRef none }

/-- The client's connection, a new one if it has none open. -/
def connection (c : Client) : IO Wire := do
  if let some w ← c.wire.get then
    unless ← w.closed do return w
  let w ← Wire.connect c.host c.port c.database
  c.wire.set (some w)
  return w

def start (c : Client) (steps : List Step) (readOnly : Bool := false) (attempts_max : Nat := 1) : IO Unit :=
  c.running.set (some { steps, readOnly, attempts_max })

def result (c : Client) : IO (Option (Outcome String (List Out))) := return (← c.running.get).bind (·.result)

def ended (r : Running) (a : Attempt String (List Out)) : Running :=
  match Retry.next r.attempts_max r.attempt a with
  | some result => { r with result := some result, doing := .idle }
  | none => { r with attempt := r.attempt + 1, doing := .idle }

/-- An attempt ended. One that was dropped leaves its connection, as a pool does: the server
may still hold its transaction open. -/
def attempted (c : Client) (r : Running) (a : Attempt String (List Out)) : IO Unit := do
  if a matches .dropped then
    if let some w ← c.wire.get then w.cut
  c.running.set (some (ended r a))

/-- Send the call's next request, if it has one to send. -/
def send (c : Client) : IO Unit := do
  let some r ← c.running.get | return
  if r.result.isSome then return
  -- Only an attempt's first request may open a connection: a later one sent on a new
  -- connection would run outside the attempt's transaction.
  let next ← match r.doing with
    | .idle => pure (some (beginStep r.readOnly r.steps c.weaker, ← c.connection))
    | .ready request onReply isCommit => pure ((← c.wire.get).map fun w => (.send request onReply isCommit, w))
    | .sent .. => pure none
  match next with
  | none => pure ()
  | some (.ended a, _) => c.attempted r a
  | some (.send request onReply isCommit, w) =>
    let id ← w.submit request
    c.running.set (some { r with doing := .sent id onReply isCommit, sent := r.sent + 1 })

/-- Take the reply to the request in flight, waited for at most `wait_ms`. -/
def receive (c : Client) (wait_ms : Nat) : IO Unit := do
  let some r ← c.running.get | return
  let .sent id onReply _ := r.doing | return
  let some w ← c.wire.get | return
  let some reply ← w.await id wait_ms | return
  let kind := match reply with
    | .rows rows => s!"rows {rows.tag}"
    | .batchRows rs => s!"batch {rs.length}"
    | .batchCommitted rs => s!"batchCommitted {rs.length}"
    | .error fields => Lanes.Postgres.Sql.sqlstate fields
    | .committed => "committed"
    | .rolledBack => "rolled back"
    | .tooLarge => "too large"
    | .stale _ => "stale"
    | .refused _ => "refused"
    | .unknown => "unknown"
  let r := { r with replies := r.replies ++ [kind] }
  let r := match reply with
    | .error fields => { r with met := r.met ++ [Lanes.Postgres.Sql.sqlstate fields] }
    | _ => r
  match onReply reply with
  | .send request onReply' isCommit' =>
    c.running.set (some { r with doing := .ready request onReply' isCommit' })
  | .ended a => c.attempted r a

/-- Whether the server holds the client's request behind a lock of another transaction, asked on
the connection `control`. -/
def blocked (c : Client) (control : Wire) : IO Bool := do
  let some w ← c.wire.get | return false
  let some pid ← w.backendPid | return false
  return !(← control.rows "SELECT 1 WHERE cardinality(pg_blocking_pids($1::int)) > 0" [some (toString pid)]).isEmpty

def inFlight (c : Client) : IO (Option Nat) := do
  let some r ← c.running.get | return none
  let .sent id _ _ := r.doing | return none
  return some id

def answer_ms : Nat := 60000

/-- Wait until the reply to the request in flight has come or the server holds the request
behind a lock: whichever, it is the server's word, and no time passed decides it. -/
def settle (c : Client) (control : Wire) : IO Unit := do
  let some id ← c.inFlight | return
  let some w ← c.wire.get | return
  let start ← IO.monoNanosNow
  repeat
    if ← w.arrived id then return
    let waited := (← IO.monoNanosNow) - start
    if 1000000 ≤ waited then
      if ← c.blocked control then return
      if answer_ms * 1000000 ≤ waited then
        throw (IO.userError "a request was neither answered nor held behind a lock")
      IO.sleep 1

/-- One round trip of the call, or less if the server holds its request behind a lock. -/
def advance (c : Client) (control : Wire) : IO Unit := do
  c.send
  c.settle control
  c.receive 0

def finish (c : Client) : IO (Outcome String (List Out)) := do
  repeat
    if let some result ← c.result then return result
    c.send
    c.receive answer_ms
  return .unknown Outcome.lostCommit

def call (c : Client) (steps : List Step) (readOnly : Bool := false) (attempts_max : Nat := 1) :
    IO (Outcome String (List Out)) := do
  c.start steps readOnly attempts_max
  c.finish

def close (c : Client) : IO Unit := do
  if let some w ← c.wire.get then w.close

end Client

/-- The schema's tables made anew, empty; the errors, if any. -/
def create (w : Wire) : IO (List String) := do
  let mut errors := []
  let drops := schema.map fun t => ({ sql := s!"DROP TABLE IF EXISTS {Lanes.Postgres.Sql.quote t.name}" } : Lanes.Postgres.Statement)
  for stmt in drops ++ schema.flatMap Lanes.Postgres.Sql.create do
    match ← w.exec (.statement stmt) with
    | .rows _ => pure ()
    | other => errors := errors ++ [s!"{stmt.sql}: {repr other}"]
  return errors

def empty (w : Wire) : IO Unit :=
  discard <| w.rows s!"TRUNCATE {", ".intercalate (schema.map (Lanes.Postgres.Sql.quote ·.name))}"

def serverVersion (w : Wire) : IO String := do
  return (((← w.rows "SHOW server_version").head?.bind (·.head?)).join).getD "?"

/-- How many generated cases an oracle runs: `LANES_ORACLE_CASES`, or `default`. -/
def cases (default : Nat) : IO Nat := do
  return ((← IO.getEnv "LANES_ORACLE_CASES").bind (·.toNat?)).getD default

end LanesTests.Oracle.Service.Pg
