/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Oracle.Service.Db
import LanesTests.Oracle.Service.Wire
import Lanes.Db.Jobs

/-!
What the oracles of the typed store's model share (`oracles/postgres`): a schema with every
column type as a key, an index column and a nullable column; the steps of a call; calls at
random over values at the edges of each type; a run as JSON; and a call run on a `Wire` one
round trip at a time, by the pure functions the driver follows (`Sql.start`, `Sql.reply`,
`Sql.committed`, `Retry.next`).

A call is a list of steps: an operation of the query subset, or a transaction that writes what
depends on what it read (`incr`, `tally`, `branch`, and the outbox's `enqueue`, `claim`,
`finish` and `cancel`).
-/

namespace LanesTests.Oracle.Service.Pg

open Lanes.Db
open Lanes (Json)
open LanesTests.Oracle.Service.Typed (Out Gen valueJson readValue rowJson readRow boundJson readBound)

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

def queue : Jobs.Queue String := { name := "pg_jobs", payload := .text }

def jobs : Jobs.Config := { attempts_max := 2 }

instance : Inhabited Table := ⟨ints⟩

def tables : List Table := [ints, texts, blobs, mixed, uniques]

def schema : Schema := tables ++ [queue.table]

/-! ## Steps -/

inductive JobStep where
  | enqueue (id : Int64) (key : String) (due_ms : Int64)
  | due (now_ms : Int64) (limit : Nat)
  | claim (id now_ms : Int64)
  | finish (id lease now_ms : Int64) (ok : Bool)
  | cancel (key : String)
  deriving DecidableEq, Repr

inductive Step where
  | op (o : Op)
  /-- Read the row `key` of `ints` and add one to its `a`; insert it with 0 if it is not there. -/
  | incr (key : Int64)
  /-- Count the rows a scan answers, and write the count as `a` of the row `key` of `ints`. -/
  | tally (s : Scan) (key : Int64)
  /-- A write, and a second operation only if the first answered `expect`. -/
  | branch (first : Op) (expect : Bool) (second : Op)
  | job (j : JobStep)
  deriving DecidableEq, Repr

def Out.of : (o : Op) → o.Ret → Out
  | .get .., r | .getForUpdate .., r => .row r
  | .scan _, rs | .scanCols .., rs => .rows rs
  | .count _, n => .row (some [.int (Int64.ofNat n)])
  | .insert .., b | .update .., b | .upsert .., b | .delete .., b => .flag b

def runOp (o : Op) : Txn Out := .op o fun r => .pure (Out.of o r)

def intRow (key a : Int64) : Row := [.int key, .int a, .null, .null, .null, .null]

def JobStep.run : JobStep → Txn (List Out)
  | .enqueue id key due_ms => do
    match ← queue.enqueue id key "w" due_ms with
    | .added i => return [.row (some [.int i, .bool true])]
    | .already i => return [.row (some [.int i, .bool false])]
  | .due now_ms limit => do return [.rows ((← (queue.listDue now_ms limit).txn).map fun i => [.int i])]
  | .claim id now_ms => do return [.row ((← queue.claim jobs id now_ms).map queue.toRow)]
  | .finish id lease now_ms ok => do
    return [.flag (← queue.finish jobs id lease now_ms (if ok then .ok else .retry "no"))]
  | .cancel key => do return [.flag (← queue.cancel key)]

def Step.run : Step → Txn (List Out)
  | .op o => do return [← runOp o]
  | .incr key => do
    match ← Txn.get ints [.int key] with
    | some r =>
      let a := match r[1]? with
        | some (Value.int a) => a + 1
        | _ => 0
      return [.row (some r), .flag (← Txn.update ints (r.set 1 (.int a)))]
    | none => return [.row none, .flag (← Txn.insert ints (intRow key 0))]
  | .tally s key => do
    let rows ← Txn.scan s
    return [.rows rows, .flag (← Txn.upsert ints (intRow key (Int64.ofNat rows.length)))]
  | .branch first expect second => do
    let a ← runOp first
    if a == .flag expect then return [a, ← runOp second] else return [a]
  | .job j => j.run

def handler : Handler (List Step) (List Out) where
  txn steps := List.flatten <$> steps.mapM Step.run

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
    if c.nullable && (← chance g 4) then return .null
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

abbrev Event := Call (List Step) ⊕ Reply (List Out)

def eventJson : Event → Json
  | .inl c => Json.mkObj [("call", c.id), ("steps", .arr (c.request.map stepJson).toArray)]
  | .inr r => Json.mkObj [("reply", r.id), ("result", Typed.resultJson r.result)]

def readEvent (j : Json) : Option Event :=
  match nat? j "call", nat? j "reply" with
  | some id, _ => do return .inl { id, request := ← (← (j.getObjVal? "steps" >>= Json.getArr?).toOption).toList.mapM readStep }
  | none, some id => do return .inr { id, result := ← obj j "result" >>= Typed.readResult }
  | none, none => none

def runJson (name : String) (events : List Event) : Json :=
  Json.mkObj [("run", name), ("events", .arr (events.map eventJson).toArray)]

def readRun (j : Json) : Option (String × List Event) := do
  return (← str? j "run", ← (← (j.getObjVal? "events" >>= Json.getArr?).toOption).toList.mapM readEvent)

/-- Whether the model allows the run, from the database `start`. -/
def allowsFrom (start : Db) (events : List Event) : Bool :=
  (({ worlds := [{ db := start }] } : State (List Step) (List Out)).run { calls_max := 4 } handler
    (fun _ => [{}]) events).isSome

/-- Whether the model allows the run, from the empty tables. -/
def allows (events : List Event) : Bool := allowsFrom (Db.empty schema) events

/-! ## Tables of several pages -/

def fillerRows : Nat := 2000

def fillerKey (g : Nat) : Int64 := Int64.ofNat (10 * g + 5)

/-- `fillerRows` rows in `ints` and in `uniques`, under keys no generated step uses. -/
def filler : Db :=
  let gs := List.range fillerRows
  ((Db.empty schema).setRows ints.name (gs.map fun g => intRow (fillerKey g) (Int64.ofNat (g % 7)))).setRows
    uniques.name (gs.map fun g => [.int (fillerKey g), .text s!"f{g}",
      .bytes ⟨#[(g / 16777216).toUInt8, (g / 65536).toUInt8, (g / 256).toUInt8, g.toUInt8]⟩, .bool true,
      .int (Int64.ofNat (g % 7))])

def fill (w : Wire) : IO Unit := do
  let series := s!"generate_series(0, {fillerRows - 1}) AS g"
  discard <| w.rows s!"INSERT INTO pg_ints (k, a) SELECT 10 * g + 5, g % 7 FROM {series}"
  discard <| w.rows s!"INSERT INTO pg_uniques (k, u, v, w, x) SELECT 10 * g + 5, 'f' || g, int4send(g), true, g % 7 FROM {series}"

/-- Every row of every table, by its key. -/
def everything : List Step := schema.map fun t => .op (.scan { table := t, limit := Scan.limit_max })

/-! ## A call on a wire, one round trip at a time -/

open Lanes.Postgres (Request Reply Sql.start Sql.reply Sql.committed Sql.statement Sql.isolation)

/-- What the reply awaited is to. -/
inductive Stage where
  | op (o : Op) (k : o.Ret → Txn (List Out))
  | commit (outs : List Out)
  | rollback (stop : Attempt (List Out))

/-- What an attempt does next: a request and what its reply is to, or how it ended. -/
inductive Next where
  | send (r : Request) (stage : Stage)
  | ended (a : Attempt (List Out))

/-- How an attempt begins: at the driver's isolation (`Sql.isolation`), or at `weaker`, for the
runs that show the checks refuse a server that is not serializable. -/
def Next.begin (readOnly : Bool) (t : Txn (List Out)) (weaker : Option Lanes.Postgres.Isolation := none) : Next :=
  match Sql.start t with
  | .done a => .ended a
  | .first o k => .send (.beginThen (weaker.getD (Sql.isolation readOnly)) (Sql.statement o)) (.op o k)

def Next.within : Txn (List Out) → Next
  | .pure outs => .send .commit (.commit outs)
  | .abort why => .send .rollback (.rollback (.aborted why))
  | .op o k =>
    if o.valid then .send (.statement (Sql.statement o)) (.op o k)
    else .send .rollback (.rollback (.aborted s!"an operation on {o.table.name} that the schema does not admit"))

def Stage.next : Stage → Reply → Next
  | .op o k, r =>
    match Sql.reply o r with
    | .ok ret => Next.within (k ret)
    | .error .dropped => .ended .dropped
    | .error stop => .send .rollback (.rollback stop)
  | .commit outs, r => .ended (Sql.committed outs r)
  | .rollback stop, _ => .ended stop

inductive Doing where
  | idle
  | ready (r : Request) (stage : Stage)
  | sent (id : Nat) (stage : Stage)

structure Running where
  txn : Txn (List Out)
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
  result : Option (Result (List Out)) := none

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
  c.running.set (some { txn := handler.txn steps, readOnly, attempts_max })

def result (c : Client) : IO (Option (Result (List Out))) := return (← c.running.get).bind (·.result)

def ended (r : Running) (a : Attempt (List Out)) : Running :=
  match Retry.next r.attempts_max r.attempt a with
  | some result => { r with result := some result, doing := .idle }
  | none => { r with attempt := r.attempt + 1, doing := .idle }

/-- An attempt ended. One that was dropped leaves its connection, as a pool does: the server
may still hold its transaction open. -/
def attempted (c : Client) (r : Running) (a : Attempt (List Out)) : IO Unit := do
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
    | .idle => pure (some (Next.begin r.readOnly r.txn c.weaker, ← c.connection))
    | .ready request stage => pure ((← c.wire.get).map fun w => (.send request stage, w))
    | .sent .. => pure none
  match next with
  | none => pure ()
  | some (.ended a, _) => c.attempted r a
  | some (.send request stage, w) =>
    let id ← w.submit request
    c.running.set (some { r with doing := .sent id stage, sent := r.sent + 1 })

/-- Take the reply to the request in flight, waited for at most `wait_ms`. -/
def receive (c : Client) (wait_ms : Nat) : IO Unit := do
  let some r ← c.running.get | return
  let .sent id stage := r.doing | return
  let some w ← c.wire.get | return
  let some reply ← w.await id wait_ms | return
  let kind := match reply with
    | .rows rows => s!"rows {rows.tag}"
    | .batchRows rs => s!"batch {rs.length}"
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
  match stage.next reply with
  | .send request stage => c.running.set (some { r with doing := .ready request stage })
  | .ended a => c.attempted r a

/-- One round trip of the call, or less if its reply does not come within `wait_ms`. -/
def advance (c : Client) (wait_ms : Nat) : IO Unit := do
  c.send
  c.receive wait_ms

def finish (c : Client) : IO (Result (List Out)) := do
  repeat
    if let some result ← c.result then return result
    c.advance 60000
  return .unknown

def call (c : Client) (steps : List Step) (readOnly : Bool := false) (attempts_max : Nat := 1) :
    IO (Result (List Out)) := do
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
