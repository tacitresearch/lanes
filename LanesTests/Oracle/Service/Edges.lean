/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Oracle.Service.Pg

/-!
Every operation on every column type against a real PostgreSQL, one call at a time
(`oracles/postgres`, the oracle `edges`). The schema and the values are
`LanesTests/Oracle/Service/Pg.lean`'s.

- **Calls at random.** Every answer is compared with the Lean meaning (`Pg.runSteps`) on the
  database the earlier calls left. After the last call the rows are read by SQL the store does
  not write, text and bytes as the hex of their bytes, and compared with the model's rows.
- **The largest values.** The longest text and the longest bytes whose insert fits one message
  (`Conn.Config.message_max`) are written and read back. One byte more fails and writes nothing:
  the model admits a value of any size, and the driver does not.
- **The largest scan.** Scans with the limit `Scan.limit_max` over a table that holds more rows.

The first runs are kept in `oracles/postgres/edges.jsonl`, and `lake test` compares them with
the meaning again.
-/

namespace LanesTests.Oracle.Service.Edges

open Lanes.Db LanesTests.Oracle.Service.Pg
open Lanes.Db.Sql hiding Op Scan State
open Lanes (Json)
open LanesTests.Oracle.Service.Typed (Out Gen)

def sqlText (c : Column) : String :=
  let name := Lanes.Postgres.Sql.quote c.name
  match c.ty with
  | .int | .bool => s!"{name}::text"
  | .text => s!"encode(convert_to({name}, 'UTF8'), 'hex')"
  | .bytes => s!"encode({name}, 'hex')"

def modelText : Value → Option String
  | .null => none
  | .int i => some (toString i.toInt)
  | .text s => some (Lanes.Bytes.hex s.toUTF8)
  | .bytes b => some (Lanes.Bytes.hex b)
  | .bool b => some (if b then "true" else "false")

def sorted (rows : List (List (Option String))) : List String :=
  (rows.map fun r => "|".intercalate (r.map (·.getD "~"))).mergeSort (fun a b => decide (a ≤ b))

/-- The tables whose rows in PostgreSQL, read by SQL the store does not write, are not the
model's. -/
def differing (w : Wire) (db : Sql.State) : IO (List String) :=
  schema.filterMapM fun t => do
    let stored ← w.rows s!"SELECT {", ".intercalate (t.columns.map sqlText)} FROM {Lanes.Postgres.Sql.quote t.name}"
    return if sorted stored == sorted ((db.rows t.name).map (·.map modelText)) then none else some t.name

/-- One call compared with its meaning on `db`: the database after it, or how it differs. A
record keeps of a failure only that it is one, so a record is compared with `recorded`. -/
def compare (db : Sql.State) (steps : List Step) (result : Outcome String (List Out)) (recorded : Bool := false) :
    Except String Sql.State :=
  match runSteps steps db, result with
  | .ok (outs, db'), .ok outs' =>
    if outs == outs' then .ok db' else .error s!"{repr steps}: {repr outs'}, not {repr outs}"
  | .error _, .aborted _ | .error _, .failed (.refused _) => .ok db
  | .error _, .failed _ => if recorded then .ok db else .error s!"{repr steps}: {repr result}, not aborted"
  | expected, _ => .error s!"{repr steps}: {repr result}, not {repr (expected.map (·.1))}"

/-- Whether each call of a run answered as its meaning says, from the empty tables. -/
def exact (events : List Event) : Bool :=
  let rec go (db : Sql.State) : List Event → Bool
    | .inl c :: .inr r :: rest =>
      match compare db c.request r.outcome (recorded := true) with
      | .ok db' => c.id == r.id && go db' rest
      | .error _ => false
    | [] => true
    | _ => false
  go (Sql.State.empty schema) events

/-- `calls` calls at random, one at a time: the run, and what differed. -/
def sequential (c : Client) (seed calls : Nat) : IO (List Event × List String) := do
  let g : Gen := { gen := ← IO.mkRef (mkStdGen seed) }
  empty (← c.connection)
  let mut db := Sql.State.empty schema
  let mut events : List Event := []
  let mut wrong : List String := []
  for id in [0:calls] do
    let steps ← call g tables
    let result ← c.call steps
    events := events ++ [.inl { id, request := steps }, .inr { id, outcome := result }]
    match compare db steps result with
    | .ok db' => db := db'
    | .error e => wrong := wrong ++ [e]
  let differ ← differing (← c.connection) db
  return (events, wrong ++ differ.map (s!"the rows of {·} are not the model's"))

/-! ## Every value of the pools -/

def everyValue : List Step :=
  let scans := [texts, blobs, ints].flatMap fun t => (none :: t.indexes.map some).flatMap fun index =>
    [Order.asc, .desc].map fun order => Step.op (.scan { table := t, index, order, limit := 100 })
  textPool.map (fun s => Step.op (.insert texts [.text s, .text s, .null]))
    ++ bytesPool.map (fun b => .op (.insert blobs [.bytes b, .bytes b, .bool true]))
    ++ intPool.map (fun i => .op (.insert ints (intRow i i)))
    ++ scans

/-- The pools hold what the README says: a character of four UTF-8 bytes on each side of the
place where UTF-8's order and UTF-16's part, and both ends of the integers. -/
def poolsWitnessed : Bool :=
  let at_ := fun (n : Nat) => String.singleton (Char.ofNat n)
  textPool.length == 33 && intPool.length == 19 && bytesPool.length == 15
    && [0xffff, 0x10000, 0x10ffff].all (fun n => textPool.contains (at_ n))
    && Value.compare (.text (at_ 0xffff)) (.text (at_ 0x10000)) == .lt
    && Value.compare (.text (at_ 0xe000)) (.text (at_ 0x10000)) == .lt
    && intPool.contains 9223372036854775807 && intPool.contains (-9223372036854775808)

/-- Every value of the pools as a key and as an index value, each table then scanned by its key
and by each index, both ways. -/
def allValues (c : Client) : IO (List (String × Bool)) := do
  empty (← c.connection)
  let result ← c.call everyValue
  let rows := match result with
    | .ok outs => (outs.map fun | .rows rs => rs.length | _ => 0).sum
    | _ => 0
  return [(s!"edges: every value of the pools is a key and an index value, {textPool.length} texts through U+10FFFF, {bytesPool.length} byte strings and {intPool.length} integers, and scans by key and by index, both ways, answer {rows} rows in the model's order",
    poolsWitnessed && 0 < rows && (compare (Sql.State.empty schema) everyValue result).isOk)]

/-! ## The largest values -/

/-- The largest `n` up to `most` for which `fits n`, when `fits` holds up to some size and not
past it. -/
def largest (fits : Nat → Bool) (most : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := most
  for _ in [0:64] do
    if lo == hi then break
    let mid := (lo + hi + 1) / 2
    if fits mid then lo := mid else hi := mid - 1
  return lo

/-- Whether the connection sends the operation as a transaction's first statement: a statement
it keeps parsed is bound by its name, which is part of the message. -/
def toSqlOp : Op → Sql.Op
  | .get t k => .get t k
  | .getForUpdate t k => .get t k
  | .scan s => .scan s.toRichScan
  | .count s => .count s.toRichScan
  | .scanCols s _ => .scan s.toRichScan
  | .insert t r => .insert t r
  | .update t r => .update t r false
  | .upsert t r => .upsert t r
  | .delete t k => .delete t k false

def sendable (conn : Lanes.Postgres.Conn) (o : Op) : Bool :=
  let cfg : Lanes.Postgres.Conn.Config := { user := "", database := "" }
  let request := Lanes.Postgres.Request.beginThen .serializable (Lanes.Postgres.Sql.sqlOpStatement (toSqlOp o))
  Lanes.Postgres.Conn.valid cfg request (Lanes.Postgres.Conn.use cfg conn request)

def longText (unit : String) (n : Nat) : Row :=
  [.int 1, .int 0, .null, .text (String.join (List.replicate n unit)), .null, .null]

def longBytes (n : Nat) : Row := [.int 1, .int 0, .null, .null, .bytes ⟨Array.replicate n 0xa5⟩, .null]

/-- The longest row of the shape `shape` that `Table.admits` accepts fits one wire message, is
written and read back, and PostgreSQL holds the value `stored` builds; one unit longer is refused
by both the model and the driver before anything is sent, and leaves the table as it was. -/
def atBound (c : Client) (what : String) (shape : Nat → Row) (stored : Nat → String) :
    IO (List (String × Bool)) := do
  empty (← c.connection)
  let conn ← (← c.connection).conn.get
  let n := largest (fun n => ints.admits (shape n)) 2000000
  let row := shape n
  let fitsWire := sendable conn (.insert ints row)
  let written ← c.call [.op (.insert ints row), .op (.get ints (ints.keyOf row))]
  let overStep : List Step := [.op (.insert ints (shape (n + 1)))]
  let over ← c.call overStep
  let held ← (← c.connection).rows s!"SELECT count(*)::text, count(*) FILTER (WHERE {stored n})::text FROM pg_ints"
  let dbAfter := (Sql.State.empty schema).setRows ints.name [row]
  return [(s!"edges: {what} of {n} units, the longest Table.admits accepts, fits a message and is written and read back",
      fitsWire && written == .ok [.flag true, .row (some row)]),
    (s!"edges: {what} one unit longer is refused by Table.admits before sending, matching the model, and nothing is written",
      !ints.admits (shape (n + 1)) && (over matches .aborted _ | .failed (.refused _))
        && (compare dbAfter overStep over).isOk && held == [[some "1", some "1"]])]

/-! ## The largest key -/

/-- `n` letters that do not compress. -/
def noise (n : Nat) : String :=
  String.ofList (((List.range n).foldl (fun (acc : List Char × Nat) _ =>
    let x := (acc.2 * 1103515245 + 12345) % 2147483648
    (Char.ofNat (97 + x / 65536 % 26) :: acc.1, x)) ([], 1)).1)

def keyed (n : Nat) : Row := [.text (noise n), .text "s", .null]

/-- `Table.admits` bounds key and index columns to PostgreSQL's B-tree page limit (`BTMaxItemSize`).
The longest key it admits (2,692 incompressible bytes) is written and read back on PostgreSQL, and
one byte longer is refused by both the model and the driver before anything is sent. -/
def atIndexBound (c : Client) : IO (List (String × Bool)) := do
  empty (← c.connection)
  let lo := largest (fun n => texts.admits (keyed n)) 8000
  let written ← c.call [.op (.upsert texts (keyed lo))]
  let overStep : List Step := [.op (.insert texts (keyed (lo + 1)))]
  let over ← c.call overStep
  let read ← c.call [.op (.get texts [.text (noise lo)]), .op (.get texts [.text (noise (lo + 1))])]
  let dbAfter := (Sql.State.empty schema).setRows texts.name [keyed lo]
  return [(s!"edges: a key of {lo} bytes that do not compress is the longest Table.admits accepts, and PostgreSQL writes and reads it back",
      lo == 2692 && written == .ok [.flag true]
        && read == .ok [.row (some (keyed lo)), .row none]),
    ("edges: a key one byte longer is refused by Table.admits before sending, matching the model, and writes nothing",
      !texts.admits (keyed (lo + 1)) && (over matches .aborted _ | .failed (.refused _))
        && (compare dbAfter overStep over).isOk)]

/-! ## Settings of the server the model assumes -/

def catalogDiff (w : Wire) : IO (List String) := do
  return Lanes.Postgres.Sql.tablesDiff schema (← w.rows Lanes.Postgres.Sql.columnsQuery.sql)
    (← w.rows Lanes.Postgres.Sql.keysQuery.sql)

/-- In a database whose encoding is not UTF-8, `COLLATE "C"` sorts text by the bytes of that
encoding: U+3042 is before U+FF71 in UTF-8 and after it in EUC_JP. The catalog's comparison
with the schema names each text column there, so an application refuses to start. -/
def otherEncoding (host : String) (port : UInt16) (ours : Client) : IO (List (String × Bool)) := do
  let c ← Client.new host port "lanes_eucjp"
  let w ← c.connection
  let errors ← create w
  let first : Row := [.text "\u3042", .text "s", .null]
  let second : Row := [.text "\uFF71", .text "s", .null]
  let steps := [Step.op (.insert texts first), .op (.insert texts second), .op (.scan { table := texts, limit := 10 })]
  let result ← c.call steps
  let diff ← catalogDiff w
  c.close
  let ourDiff ← catalogDiff (← ours.connection)
  return [("edges: in a database encoded in EUC_JP a scan orders text by that encoding's bytes, and not as the model does",
      errors.isEmpty && result == .ok [.flag true, .flag true, .rows [second, first]]
        && (runSteps steps (Sql.State.empty schema)).toOption.map (·.1) == some [.flag true, .flag true, .rows [first, second]]),
    ("edges: the catalog's comparison with the schema refuses that database, and takes the one encoded in UTF-8",
      diff.any (· == "column not declared: pg_texts, k, text, NO, C, EUC_JP") && ourDiff.isEmpty)]

/-- With `bytea_output` set to `escape`, bytes are not read as other bytes: the read fails. -/
def escapedBytes (c : Client) : IO (List (String × Bool)) := do
  let w ← c.connection
  empty w
  let row : Row := [.bytes ⟨#[0x5c, 0x78, 0x41]⟩, .bytes ⟨#[0, 0xff]⟩, .bool true]
  let written ← c.call [.op (.insert blobs row)]
  discard <| w.rows "SET bytea_output = 'escape'"
  let read ← c.call [.op (.get blobs (blobs.keyOf row))]
  discard <| w.rows "RESET bytea_output"
  let again ← c.call [.op (.get blobs (blobs.keyOf row))]
  return [("edges: with bytea_output set to escape a read of bytes fails, and answers no other bytes",
    written == .ok [.flag true] && (read matches .failed _) && again == .ok [.row (some row)])]

/-! ## The largest scan -/

def manyRows : Nat := Scan.limit_max + 50

def many : List Row := (List.range manyRows).map fun i => intRow (Int64.ofNat (i + 1)) (Int64.ofNat ((i + 1) % 7))

def manyScans : List Scan :=
  [{ table := ints, limit := Scan.limit_max }, { table := ints, order := .desc, limit := Scan.limit_max },
   { table := ints, index := ints.indexes.head?, limit := Scan.limit_max },
   { table := ints, index := ints.indexes.head?, order := .desc, limit := Scan.limit_max },
   { table := ints, index := ints.indexes.head?, eq := [.int 3], limit := Scan.limit_max },
   { table := ints, lower := some { value := .int 40, inclusive := false }, limit := Scan.limit_max },
   { table := ints, upper := some { value := .int 10000 }, order := .desc, limit := 1 }]

def atLimit (c : Client) : IO (List (String × Bool)) := do
  let w ← c.connection
  empty w
  discard <| w.rows s!"INSERT INTO pg_ints (k, a) SELECT g, g % 7 FROM generate_series(1, {manyRows}) AS g"
  let db := (Sql.State.empty schema).setRows ints.name many
  let steps := manyScans.map fun s => Step.op (.scan s)
  let result ← c.call steps
  return [(s!"edges: scans with the limit {Scan.limit_max} over {manyRows} rows answer as the meaning says",
    (compare db steps result).isOk)]

/-! ## The oracle -/

def recorded : Nat := 12

def run (host : String) (port : UInt16) : IO (List (String × Bool) × List Json) := do
  let c ← Client.new host port
  let w ← c.connection
  let errors ← create w
  unless errors.isEmpty do return ([(s!"edges: the schema is created: {errors}", false)], [])
  let seeds ← cases 40
  let start ← IO.monoMsNow
  let mut lines := []
  let mut wrong := 0
  let mut steps := 0
  for seed in [0:seeds] do
    let (events, differ) ← sequential c seed 40
    for d in differ.take 3 do IO.println s!"  seed {seed} differs: {d}"
    unless differ.isEmpty do wrong := wrong + 1
    steps := steps + (events.map fun | .inl call => call.request.length | .inr _ => 0).sum
    if seed < recorded then lines := lines ++ [runJson s!"one at a time, seed {seed}" events]
  let took := (← IO.monoMsNow) - start
  let checks := [(s!"edges on PostgreSQL {← serverVersion w}: {seeds * 40} calls of {steps} steps in {took} ms, every answer and every row is the meaning's ({wrong} runs differ)", wrong == 0)]
    ++ (← allValues c)
    ++ (← atBound c "an ASCII text" (longText "x") (s!"t = repeat('x', {·})"))
    ++ (← atBound c "a text of two-byte characters" (longText "é") (s!"t = repeat('é', {·})"))
    ++ (← atBound c "a byte string" longBytes (s!"y = decode(repeat('a5', {·}), 'hex')"))
    ++ (← atIndexBound c)
    ++ (← atLimit c)
    ++ (← escapedBytes c)
    ++ (← otherEncoding host port c)
  c.close
  return (checks, lines)

def replay (lines : List Json) : List (String × Bool) :=
  let read := lines.filterMap readRun
  [ (s!"edges, recorded: {read.length} runs read", read.length == lines.length && !lines.isEmpty),
    ("edges, recorded: every answer is the meaning's", read.all fun (_, events) => exact events),
    ("edges, recorded: every run is one the model allows", read.all fun (_, events) => allows events),
    ("edges: the pools hold the edges the README names", poolsWitnessed) ]

def oracle : Oracle where
  name := "edges"
  reference := "postgres"
  envVar := "LANES_POSTGRES"
  live spec := postgres spec fun cfg => run cfg.host cfg.port
  replay := replay

end LanesTests.Oracle.Service.Edges
