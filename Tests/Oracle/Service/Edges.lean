/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Service.Pg

/-!
Every operation on every column type against a real PostgreSQL, one call at a time
(`oracles/postgres`, the oracle `edges`). The schema and the values are
`Tests/Oracle/Service/Pg.lean`'s.

- **Calls at random.** Every answer is compared with the Lean meaning (`Txn.run`) on the
  database the earlier calls left. After the last call the rows are read by SQL the store does
  not write, text and bytes as the hex of their bytes, and compared with the model's rows.
- **The bounds of size.** A row of `rowBytes_max` bytes, in bytes and in text, is inserted,
  updated, upserted and read back. A key and the values of an index of `entryBytes_max` bytes,
  in every shape of the schema, are written and read by that index. One byte more is not
  admitted: the call aborts before anything is sent, and nothing is written.
- **The largest scan.** Scans with the limit `Scan.limit_max` over a table that holds more rows.

The first runs are kept in `oracles/postgres/edges.jsonl`, and `lake test` compares them with
the meaning again.
-/

namespace Tests.Oracle.Service.Edges

open Lanes.Db Tests.Oracle.Service.Pg
open Lanes (Json)
open Tests.Oracle.Service.Typed (Out Gen)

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
def differing (w : Wire) (db : Db) : IO (List String) :=
  schema.filterMapM fun t => do
    let stored ← w.rows s!"SELECT {", ".intercalate (t.columns.map sqlText)} FROM {Lanes.Postgres.Sql.quote t.name}"
    return if sorted stored == sorted ((db.rows t.name).map (·.map modelText)) then none else some t.name

/-- One call compared with its meaning on `db`: the database after it, or how it differs. A
record keeps of a failure only that it is one, so a record is compared with `recorded`. -/
def compare (db : Db) (steps : List Step) (result : Result (List Out)) (recorded : Bool := false) :
    Except String Db :=
  match (handler.txn steps).run db, result with
  | .ok (outs, db'), .committed outs' =>
    if outs == outs' then .ok db' else .error s!"{repr steps}: {repr outs'}, not {repr outs}"
  | .error _, .failed (.aborted _) => .ok db
  | .error _, .failed _ => if recorded then .ok db else .error s!"{repr steps}: {repr result}, not aborted"
  | expected, _ => .error s!"{repr steps}: {repr result}, not {repr (expected.map (·.1))}"

/-- Whether each call of a run answered as its meaning says, from the empty tables. -/
def exact (events : List Event) : Bool :=
  let rec go (db : Db) : List Event → Bool
    | .inl c :: .inr r :: rest =>
      match compare db c.request r.result (recorded := true) with
      | .ok db' => c.id == r.id && go db' rest
      | .error _ => false
    | [] => true
    | _ => false
  go (Db.empty schema) events

/-- `calls` calls at random, one at a time: the run, and what differed. -/
def sequential (c : Client) (seed calls : Nat) : IO (List Event × List String) := do
  let g : Gen := { gen := ← IO.mkRef (mkStdGen seed) }
  empty (← c.connection)
  let mut db := Db.empty schema
  let mut events : List Event := []
  let mut wrong : List String := []
  for id in [0:calls] do
    let steps ← call g tables
    let result ← c.call steps
    events := events ++ [.inl { id, request := steps }, .inr { id, result }]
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
    | .committed outs => (outs.map fun | .rows rs => rs.length | _ => 0).sum
    | _ => 0
  return [(s!"edges: every value of the pools is a key and an index value, {textPool.length} texts through U+10FFFF, {bytesPool.length} byte strings and {intPool.length} integers, and scans by key and by index, both ways, answer {rows} rows in the model's order",
    poolsWitnessed && 0 < rows && (compare (Db.empty schema) everyValue result).isOk)]

/-! ## The bounds of size -/

/-- `n` letters that do not compress. -/
def noise (n : Nat) : String :=
  String.ofList (((List.range n).foldl (fun (acc : List Char × Nat) _ =>
    let x := (acc.2 * 1103515245 + 12345) % 2147483648
    (Char.ofNat (97 + x / 65536 % 26) :: acc.1, x)) ([], 1)).1)

def noiseBytes (n : Nat) : ByteArray := (noise n).toUTF8

/-- A row of `ints` whose values hold `n` bytes, the integers' 16 and the rest in `big`. -/
def bigRow (a : Int64) (big : Nat → Row) (n : Nat) : Row := [.int 1, .int a, .null] ++ big (n - 16) ++ [.null]

def bigBytes (n : Nat) : Row := [.null, .bytes ⟨Array.replicate n 0xa5⟩]

def bigText (n : Nat) : Row := [.text (String.ofList (List.replicate (n / 2) 'é')), .null]

/-- A row of `rowBytes_max` bytes is inserted, updated, upserted and read back, and PostgreSQL
holds a value of the size `stored` reads; a row one unit longer is not admitted, so its call
aborts before anything is sent. -/
def atRowBound (c : Client) (what : String) (big : Nat → Row) (stored : String) (unit : Nat) :
    IO (List (String × Bool)) := do
  empty (← c.connection)
  let row (a : Int64) := bigRow a big rowBytes_max
  let steps := [Step.op (.insert ints (row 0)), .op (.update ints (row 1)), .op (.upsert ints (row 2)),
    .op (.get ints [.int 1])]
  let written ← c.call steps
  let over ← c.call [.op (.insert ints (bigRow 0 big (rowBytes_max + unit)))]
  let held ← (← c.connection).rows s!"SELECT count(*)::text, max({stored})::text FROM pg_ints"
  return [(s!"edges: a row of {rowBytes_max} bytes, {what}, is inserted, updated, upserted and read back",
      rowBytes (row 0) == rowBytes_max && written == .committed [.flag true, .flag true, .flag true, .row (some (row 2))]
        && held == [[some "1", some (toString (rowBytes_max - 16))]]),
    (s!"edges: a row {unit} more, which the schema does not admit, aborts its call and nothing is written",
      (over matches .failed (.aborted _)) && (compare (Db.empty schema) [.op (.insert ints (bigRow 0 big (rowBytes_max + unit)))] over).isOk)]

/-- Rows whose key, or whose values of one index, are `entryBytes_max` bytes as `entryBytes`
counts them when `more` is 0, each with the scan that reads it by that key or index. The values
do not compress. Integers come first in `mixed`'s index and last in its key, so both paddings
are met. -/
def atEntry (more : Nat) : List (Table × Row × Scan) :=
  let one := entryBytes_max - 7 + more
  let afterBool := entryBytes_max - 8 - 7 + more
  let four := entryBytes_max - 8 - 15 - 14 + more
  [ (texts, [.text (noise one), .text "s", .null], { table := texts, limit := 10 }),
    (texts, [.text "k", .text (noise one), .null], { table := texts, index := texts.indexes[0]?, limit := 10 }),
    (blobs, [.bytes (noiseBytes one), .bytes ⟨#[1]⟩, .bool true], { table := blobs, limit := 10 }),
    (blobs, [.bytes ⟨#[1]⟩, .bytes (noiseBytes afterBool), .bool true],
      { table := blobs, index := blobs.indexes[1]?, limit := 10 }),
    (mixed, [.text (noise (four / 2)), .bytes (noiseBytes (four - four / 2)), .bool true, .int 5],
      { table := mixed, index := mixed.indexes[0]?, limit := 10 }),
    (uniques, [.int 1, .text (noise one), .bytes ⟨#[1]⟩, .bool true, .int 0],
      { table := uniques, index := uniques.indexes[0]?, limit := 10 }),
    (uniques, [.int 2, .text "u", .bytes (noiseBytes afterBool), .bool true, .int 0],
      { table := uniques, index := uniques.indexes[1]?, limit := 10 }) ]

/-- Whether a new connection of the default configuration sends the operation as a
transaction's first statement, each message within `message_max`. -/
def sendable (o : Op) : Bool :=
  let cfg : Lanes.Postgres.Conn.Config := { user := "", database := "" }
  let request := Lanes.Postgres.Request.beginThen (Lanes.Postgres.Sql.isolation false) (Lanes.Postgres.Sql.statement o)
  Lanes.Postgres.Conn.valid cfg request (Lanes.Postgres.Conn.use cfg {} request)

/-- Every write of a row at a bound, and every read by a key or a condition at one. -/
def atBounds : List Op :=
  ([bigBytes, bigText].flatMap fun big =>
    [Op.insert ints (bigRow 0 big rowBytes_max), .update ints (bigRow 0 big rowBytes_max),
      .upsert ints (bigRow 0 big rowBytes_max)])
    ++ (atEntry 0).flatMap fun (t, row, scan) =>
      [.insert t row, .update t row, .upsert t row, .get t (t.keyOf row), .delete t (t.keyOf row), .scan scan,
        .scan { scan with eq := (scan.columns.map (row.getD · .null)) }]

/-- Operations one past a bound of size. -/
def pastBounds : List Op :=
  [.insert ints (bigRow 0 bigBytes (rowBytes_max + 1)), .update ints (bigRow 0 bigText (rowBytes_max + 2)),
    .get texts [tooLong], .delete texts [tooLong], .scan { table := texts, eq := [tooLong], limit := 1 },
    .scan { table := texts, upper := some { value := tooLong }, limit := 1 }]
    ++ (atEntry 1).flatMap fun (t, row, _) => [.insert t row, .update t row, .upsert t row]

/-- Each operation one past a bound aborts its call, on a connection that goes on. -/
def past (c : Client) : IO (List (String × Bool)) := do
  empty (← c.connection)
  let results ← pastBounds.mapM fun o => c.call [.op o]
  let after ← c.call [.op (.insert texts [.text "k", .text "s", .null])]
  return [(s!"edges: each of {pastBounds.length} operations one past a bound aborts its call, and the next call commits",
    results.all (· matches .failed (.aborted _)) && after == .committed [.flag true])]

/-- PostgreSQL refuses a B-tree entry over a third of a page. A key, and the values of an
index, at `entryBytes_max` are written, updated and read by that index; one byte more is not
admitted in a row, and read finds no row. -/
def atEntryBound (c : Client) : IO (List (String × Bool)) := do
  empty (← c.connection)
  let steps := (atEntry 0).flatMap fun (t, row, scan) =>
    [Step.op (.insert t row), .op (.update t row), .op (.get t (t.keyOf row)), .op (.scan scan)]
  let written ← c.call steps
  let atBound := (atEntry 0).all fun (t, row, _) => t.admits row
    && (entryBytes (t.keyOf row) == entryBytes_max
      || t.indexes.any fun i => entryBytes (i.project row) == entryBytes_max)
  let wrote := match written with
    | .committed outs => (outs.filter (· == .flag true)).length == 2 * (atEntry 0).length
    | _ => false
  let mut refused := true
  for (t, row, _) in atEntry 1 do
    let over ← c.call [.op (.upsert t row)]
    refused := refused && (over matches .failed (.aborted _))
  let long := Value.text (noise (entryBytes_max - 6))
  let reads := [Op.get texts [long], .delete texts [long], .scan { table := texts, eq := [long], limit := 1 },
    .scan { table := texts, index := texts.indexes[0]?, lower := some { value := long },
            upper := some { value := long }, limit := 1 }].map Step.op
  let read ← c.call reads
  let held ← (← c.connection).rows "SELECT (SELECT count(*) FROM pg_texts)::text, (SELECT count(*) FROM pg_blobs)::text, (SELECT count(*) FROM pg_mixed)::text, (SELECT count(*) FROM pg_uniques)::text"
  return [(s!"edges: a key and the values of an index of {entryBytes_max} bytes as a B-tree entry, in {(atEntry 0).length} shapes of text, bytes, booleans and integers that do not compress, are written, updated and read by that index",
      atBound && wrote && (compare (Db.empty schema) steps written).isOk),
    ("edges: one byte more in a row's key or index values is not admitted: the call aborts and nothing is written",
      refused && held == [[some "2", some "2", some "1", some "2"]]),
    ("edges: a key one byte longer than an index takes is read, deleted and scanned for, and no row has it",
      (read matches .committed _) && (compare (((handler.txn steps).run (Db.empty schema)).toOption.elim (Db.empty schema) (·.2)) reads read).isOk)]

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
  return [("edges: in a database encoded in EUC_JP a scan orders text by that encoding's bytes, and not as the model does",
      errors.isEmpty && result == .committed [.flag true, .flag true, .rows [second, first]]
        && ((handler.txn steps).run (Db.empty schema)).toOption.map (·.1) == some [.flag true, .flag true, .rows [first, second]]),
    ("edges: the catalog's comparison with the schema refuses that database, and takes the one encoded in UTF-8",
      diff.any (· == "column not declared: pg_texts, k, text, NO, C, EUC_JP") && (← catalogDiff (← ours.connection)).isEmpty)]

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
    written == .committed [.flag true] && (read matches .failed _) && again == .committed [.row (some row)])]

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
  let db := (Db.empty schema).setRows ints.name many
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
    ++ (← atRowBound c "all but 16 in a byte string" bigBytes "octet_length(y)" 1)
    ++ (← atRowBound c "all but 16 in a text of two-byte characters" bigText "octet_length(t)" 2)
    ++ (← atEntryBound c)
    ++ (← past c)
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
    ("edges: the pools hold the edges the README names", poolsWitnessed),
    (s!"edges: each of {atBounds.length} operations at a bound of size is admitted, and the driver sends it",
      atBounds.all fun o => o.valid && sendable o),
    (s!"edges: none of {pastBounds.length} operations one past a bound of size is admitted",
      pastBounds.all fun o => !o.valid) ]

def oracle : Oracle where
  name := "edges"
  reference := "postgres"
  envVar := "LANES_POSTGRES"
  live := run
  replay := replay

end Tests.Oracle.Service.Edges
