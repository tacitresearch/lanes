/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Oracle.Service.Basic
import LanesTests.PostgresLive
import Lanes.Db.Model
import Lanes.Services.Postgres.IO.Database

/-!
The typed store against a real PostgreSQL (`oracles/postgres`): transactions generated at random
over two tables that use every column type, nullable columns, a composite primary key, and a
unique and a non-unique index, run through the driver (`Lanes/Services/Postgres/IO/Core.lean`).

- **One call at a time**, every answer is compared with the Lean meaning (`Txn.run`) on the
  database the earlier calls left, and a last call reads every row of both tables, so the two
  databases are compared too.
- **Three calls at once**, on the same few keys, so that PostgreSQL meets serialization failures
  and the driver retries; the run is checked against the model (`State.run`, what
  `Db.outside` allows).
- **An insert that finds its key, beside a delete of its row** (`claimBesideDelete`). One call
  inserts an item that is there and records that it is. Another reads no such record and
  deletes the item. Their transactions are open at once, so no order of the two gives both
  answers: one must not commit, and the run is checked against the model.

- **Migrations.** `LanesTests/Fixtures/migrations/` run in a schema of their own leave exactly the
  tables, columns and keys of the schema (`Postgres.Sql.catalogDiff`).

Each run is kept in `oracles/postgres/db.jsonl`, one run a line, and `lake test` checks the
record against the model again.

A call is a list of steps (`Step`), each an operation of the query subset or `bump`, which reads
a row and writes what depends on what it read.
-/

namespace LanesTests.Oracle.Service.Typed

open Lanes.Db
open Lanes (Json)

/-! ## The schema and the calls -/

def items : Table :=
  { name := "lanes_items", key := 1,
    columns := [{ name := "id", ty := .int }, { name := "tag", ty := .text },
      { name := "owner", ty := .int }, { name := "data", ty := .bytes, nullable := true },
      { name := "flag", ty := .bool, nullable := true }, { name := "note", ty := .text, nullable := true }],
    indexes := [{ name := "by_owner", columns := [2, 1] }, { name := "by_tag", columns := [1], unique := true }] }

def pairs : Table :=
  { name := "lanes_pairs", key := 2,
    columns := [{ name := "a", ty := .int }, { name := "b", ty := .text }, { name := "v", ty := .int, nullable := true }] }

def schema : Schema := [items, pairs]

def table (n : Nat) : Table := if n == 0 then items else pairs

inductive Step where
  | get (tbl : Nat) (key : Row)
  | scan (tbl : Nat) (index : Option Nat) (eq : Row) (lower upper : Option Bound) (desc : Bool) (limit : Nat)
  | insert (tbl : Nat) (row : Row)
  | update (tbl : Nat) (row : Row)
  | upsert (tbl : Nat) (row : Row)
  | delete (tbl : Nat) (key : Row)
  /-- Read the item `id`: flip its flag if it is there, insert it if not. -/
  | bump (id : Int64)
  /-- Insert the item `id`, whether it was free; if it was not, record that in `pairs`. -/
  | claim (id : Int64)
  deriving DecidableEq, Repr

def Step.scanOf (tbl : Nat) (index : Option Nat) (eq : Row) (lower upper : Option Bound) (desc : Bool)
    (limit : Nat) : Scan :=
  { table := table tbl, index := index.bind fun n => (table tbl).indexes[n]?, eq, lower, upper,
    order := if desc then .desc else .asc, limit }

/-- The record that the item `id` was there. -/
def taken (id : Int64) : Row := [.int id, .text "taken", .null]

inductive Out where
  | row (r : Option Row)
  | rows (rs : List Row)
  | flag (b : Bool)
  deriving DecidableEq, Repr

def Step.run : Step → Txn Out
  | .get t k => .row <$> Txn.get (table t) k
  | .scan t i eq lo hi desc limit => .rows <$> Txn.scan (Step.scanOf t i eq lo hi desc limit)
  | .insert t r => .flag <$> Txn.insert (table t) r
  | .update t r => .flag <$> Txn.update (table t) r
  | .upsert t r => .flag <$> Txn.upsert (table t) r
  | .delete t k => .flag <$> Txn.delete (table t) k
  | .bump id => do
    match ← Txn.get items [.int id] with
    | some r =>
      let flag := match r[4]? with
        | some (Value.bool b) => !b
        | _ => true
      .flag <$> Txn.update items (r.set 4 (.bool flag))
    | none => .flag <$> Txn.insert items [.int id, .text s!"b{id}", .int 0, .null, .null, .null]
  | .claim id => do
    if ← Txn.insert items [.int id, .text s!"c{id}", .int 0, .null, .null, .null] then return .flag true
    discard <| Txn.upsert pairs (taken id)
    return .flag false

def handler : Handler (List Step) (List Out) where
  txn steps := steps.mapM Step.run

/-! ## Calls at random -/

structure Gen where
  gen : IO.Ref StdGen

def Gen.below (g : Gen) (n : Nat) : IO Nat := g.gen.modifyGet fun s => let (x, s) := randNat s 0 (n - 1); (x, s)

def Gen.pick {α : Type} [Inhabited α] (g : Gen) (xs : List α) : IO α := do return xs[← g.below xs.length]!

def ints : List Int64 := [0, 1, 2, 3, -1, 9223372036854775807, -9223372036854775808]
def texts : List String := ["a", "b", "ab", "", "é", "Z", "a b"]
def blobs : List ByteArray := [.empty, ⟨#[0]⟩, ⟨#[255, 1]⟩, ⟨#[0, 0]⟩]

def Gen.key (g : Gen) : IO Int64 := do return Int64.ofNat (← g.below 4)
def Gen.int (g : Gen) : IO Value := do return .int (← g.pick ints)
def Gen.text (g : Gen) : IO Value := do return .text (← g.pick texts)
def Gen.small (g : Gen) : IO Value := do return .int (Int64.ofNat (← g.below 3))
def Gen.maybe (g : Gen) (v : IO Value) : IO Value := do if (← g.below 3) == 0 then return .null else v

def Gen.item (g : Gen) : IO Row := do
  return [.int (← g.key), ← g.text, ← g.small, ← g.maybe (do return .bytes (← g.pick blobs)),
    ← g.maybe (do return .bool ((← g.below 2) == 0)), ← g.maybe g.text]

def Gen.pair (g : Gen) : IO Row := do return [← g.small, ← g.pick [Value.text "a", .text "b", .text "c"], ← g.maybe g.int]

def Gen.row (g : Gen) (tbl : Nat) : IO Row := if tbl == 0 then g.item else g.pair

def Gen.bound (g : Gen) (v : IO Value) : IO (Option Bound) := do
  if (← g.below 2) == 0 then return none
  return some { value := ← v, inclusive := (← g.below 2) == 0 }

def Gen.step (g : Gen) : IO Step := do
  let tbl ← g.below 2
  let row ← g.row tbl
  let key := row.take (table tbl).key
  match ← g.below 9 with
  | 0 => return .get tbl key
  | 1 | 2 =>
    let index ← if tbl == 0 then g.pick [none, some 0, some 1] else pure none
    let cols := (Step.scanOf tbl index [] none none false 0).columns
    let n ← g.below (cols.length + 1)
    let eq := (cols.take n).map (row.getD · .null)
    let next := cols[n]?.map (row.getD · .null)
    let (lo, hi) ← match next with
      | none => pure (none, none)
      | some (.int _) =>
        let near := do if (← g.below 2) == 0 then g.small else g.int
        pure (← g.bound near, ← g.bound near)
      | some (.text _) => pure (← g.bound g.text, ← g.bound g.text)
      | _ => pure (← g.bound g.small, ← g.bound g.small)
    return .scan tbl index eq lo hi ((← g.below 2) == 0) (← g.below 5)
  | 3 => return .insert tbl row
  | 4 => return .update tbl row
  | 5 => return .upsert tbl row
  | 6 => return .delete tbl key
  | 7 => return .bump (← g.key)
  | _ =>
    -- Now and then a step the schema does not admit, which aborts the call.
    if (← g.below 4) == 0 then return .insert 0 (row.set 1 .null) else return .bump (← g.key)

def Gen.call (g : Gen) : IO (List Step) := do
  let n := (← g.below 4) + 1
  (List.range n).mapM fun _ => g.step

/-! ## A run, as JSON -/

def valueJson : Value → Json
  | .null => .null
  | .int i => Json.mkObj [("i", toString i.toInt)]
  | .bytes b => Json.mkObj [("b", Lanes.Bytes.hex b)]
  | .text s => Json.mkObj [("t", s)]
  | .bool b => .bool b

def readValue (j : Json) : Option Value :=
  match j with
  | .null => some .null
  | .bool b => some (.bool b)
  | _ =>
    match str? j "i", str? j "b", str? j "t" with
    | some i, _, _ => (Lanes.Postgres.Sql.decodeInt i).map .int
    | none, some b, _ => (Lanes.Bytes.unhex? b).map .bytes
    | none, none, some t => some (.text t)
    | _, _, _ => none

def rowJson (r : Row) : Json := .arr (r.map valueJson).toArray

def readRow (j : Json) : Option Row := do (← j.getArr?.toOption).toList.mapM readValue

def boundJson : Option Bound → Json
  | none => .null
  | some b => Json.mkObj [("v", valueJson b.value), ("inclusive", b.inclusive)]

def readBound (j : Json) : Option (Option Bound) :=
  match j with
  | .null => some none
  | _ => do
    let v ← readValue (← (j.getObjVal? "v").toOption)
    return some { value := v, inclusive := ← (j.getObjVal? "inclusive" >>= Json.getBool?).toOption }

def stepJson : Step → Json
  | .get t k => Json.mkObj [("op", "get"), ("table", t), ("key", rowJson k)]
  | .scan t i eq lo hi desc limit => Json.mkObj [("op", "scan"), ("table", t),
      ("index", (i.map fun n => Json.num n).getD .null), ("eq", rowJson eq), ("lower", boundJson lo),
      ("upper", boundJson hi), ("desc", desc), ("limit", limit)]
  | .insert t r => Json.mkObj [("op", "insert"), ("table", t), ("row", rowJson r)]
  | .update t r => Json.mkObj [("op", "update"), ("table", t), ("row", rowJson r)]
  | .upsert t r => Json.mkObj [("op", "upsert"), ("table", t), ("row", rowJson r)]
  | .delete t k => Json.mkObj [("op", "delete"), ("table", t), ("key", rowJson k)]
  | .bump id => Json.mkObj [("op", "bump"), ("id", toString id.toInt)]
  | .claim id => Json.mkObj [("op", "claim"), ("id", toString id.toInt)]

def readStep (j : Json) : Option Step := do
  let row (name : String) : Option Row := (j.getObjVal? name).toOption >>= readRow
  let t := (nat? j "table").getD 0
  match ← str? j "op" with
  | "get" => return .get t (← row "key")
  | "scan" =>
    let index ← match j.getObjVal? "index" with
      | .ok .null => some none
      | .ok n => (n.getNat?.toOption).map some
      | .error _ => none
    return .scan t index (← row "eq") (← (j.getObjVal? "lower").toOption >>= readBound)
      (← (j.getObjVal? "upper").toOption >>= readBound) (← (j.getObjVal? "desc" >>= Json.getBool?).toOption)
      (← nat? j "limit")
  | "insert" => return .insert t (← row "row")
  | "update" => return .update t (← row "row")
  | "upsert" => return .upsert t (← row "row")
  | "delete" => return .delete t (← row "key")
  | "bump" => return .bump (← Lanes.Postgres.Sql.decodeInt (← str? j "id"))
  | "claim" => return .claim (← Lanes.Postgres.Sql.decodeInt (← str? j "id"))
  | _ => none

def outJson : Out → Json
  | .row r => Json.mkObj [("row", (r.map rowJson).getD .null)]
  | .rows rs => Json.mkObj [("rows", .arr (rs.map rowJson).toArray)]
  | .flag b => Json.mkObj [("flag", b)]

def readOut (j : Json) : Option Out :=
  match j.getObjVal? "row", j.getObjVal? "rows", j.getObjVal? "flag" with
  | .ok .null, _, _ => some (.row none)
  | .ok r, _, _ => (readRow r).map (.row ∘ some)
  | _, .ok rs, _ => do return .rows (← (← rs.getArr?.toOption).toList.mapM readRow)
  | _, _, .ok (.bool b) => some (.flag b)
  | _, _, _ => none

abbrev Event := Call (List Step) ⊕ Reply (List Out)

def resultJson : Result (List Out) → Json
  | .committed outs => Json.mkObj [("committed", .arr (outs.map outJson).toArray)]
  | .failed why => Json.mkObj [("failed", toString (repr why))]
  | .unknown => Json.mkObj [("unknown", true)]

def readResult (j : Json) : Option (Result (List Out)) :=
  match j.getObjVal? "committed", j.getObjVal? "failed", j.getObjVal? "unknown" with
  | .ok outs, _, _ => do return .committed (← (← outs.getArr?.toOption).toList.mapM readOut)
  | _, .ok _, _ => some (.failed .unavailable)
  | _, _, .ok _ => some .unknown
  | _, _, _ => none

def eventJson : Event → Json
  | .inl c => Json.mkObj [("call", c.id), ("steps", .arr (c.request.map stepJson).toArray)]
  | .inr r => Json.mkObj [("reply", r.id), ("result", resultJson r.result)]

def readEvent (j : Json) : Option Event :=
  match nat? j "call", nat? j "reply" with
  | some id, _ => do return .inl { id, request := ← (← (j.getObjVal? "steps" >>= Json.getArr?).toOption).toList.mapM readStep }
  | none, some id => do return .inr { id, result := ← readResult (← (j.getObjVal? "result").toOption) }
  | none, none => none

def runJson (name : String) (events : List Event) : Json :=
  Json.mkObj [("run", name), ("events", .arr (events.map eventJson).toArray)]

def model : Config := { calls_max := 4 }

/-- Whether the model allows the run, from the empty tables. -/
def allows (events : List Event) : Bool :=
  (({ worlds := [{ db := Db.empty schema }] } : State (List Step) (List Out)).run model handler (fun _ => [{}]) events).isSome

/-! ## Against PostgreSQL -/

def reset (cfg : Lanes.Postgres.Client.Config) : IO (List String) := do
  let .ok s ← (Lanes.Postgres.connect cfg).block | throw (IO.userError "no connection")
  for t in schema do
    discard <| (s.exec (.statement { sql := s!"DROP TABLE IF EXISTS {Lanes.Postgres.Sql.quote t.name}" })).block
  let errors ← (Lanes.Postgres.Typed.create s schema).block
  (s.close).block
  return errors

def everything : List Step := [.scan 0 none [] none none false 100, .scan 1 none [] none none false 100]

/-- One call at a time, each answer compared with the meaning; the run, and the calls whose
answers differ. -/
def sequential (st : Lanes.Postgres.Typed.Driver (List Step) (List Out)) (seed calls : Nat) :
    IO (List Event × List String) := do
  let g : Gen := { gen := ← IO.mkRef (mkStdGen seed) }
  let mut db := Db.empty schema
  let mut events : List Event := []
  let mut wrong : List String := []
  for id in [0:calls + 1] do
    let steps ← if id == calls then pure everything else g.call
    let result ← (st.call steps).block
    events := events ++ [.inl { id, request := steps }, .inr { id, result }]
    match (handler.txn steps).run db, result with
    | .ok (outs, db'), .committed outs' =>
      if outs == outs' then db := db' else wrong := wrong ++ [s!"{repr steps}: {repr outs'}, not {repr outs}"]
    | .error _, .failed (.aborted _) => pure ()
    | expected, _ => wrong := wrong ++ [s!"{repr steps}: {repr result}, not {repr (expected.map (·.1))}"]
  return (events, wrong)

/-- Rounds of three calls at once on the same few keys. -/
def concurrent (st : Lanes.Postgres.Typed.Driver (List Step) (List Out)) (seed rounds : Nat) : IO (List Event) := do
  let g : Gen := { gen := ← IO.mkRef (mkStdGen seed) }
  let events ← IO.mkRef ([] : List Event)
  for round in [0:rounds] do
    let tasks ← (List.range 3).mapM fun k => do
      let id := round * 3 + k
      let steps ← g.call
      events.modify (· ++ [.inl { id, request := steps }])
      IO.asTask do
        let result ← (st.call steps).block
        events.modify (· ++ [.inr { id, result }])
    for t in tasks do discard <| IO.wait t
  events.get

/-- One attempt of each of two calls, in transactions open at once: the statements of the
first, those of the second, then each `COMMIT`. A call makes one operation a step. -/
def overlapping (cfg : Lanes.Postgres.Client.Config) (first second : List Step) :
    IO (Result (List Out) × Result (List Out)) := do
  let begun := fun (steps : List Step) => do
    let .ok s ← (Lanes.Postgres.connect cfg).block | throw (IO.userError "no connection")
    let mut next := Lanes.Postgres.Stage.begin .serializable (handler.txn steps)
    for _ in [0:steps.length + 1] do
      match next with
      | .send _ (.commit _) | .done _ => break
      | .send request stage => next := stage.next (← (s.exec request).block)
    return (s, next)
  let ended := fun ((s, next) : Lanes.Postgres.Session × Lanes.Postgres.Stage.Next (List Out)) => do
    let attempt ← match next with
      | .send request stage =>
        match stage.next (← (s.exec request).block) with
        | .done attempt => pure attempt
        | .send .. => pure .dropped
      | .done attempt => pure attempt
    (s.close).block
    return Retry.loop 1 0 [attempt]
  let a ← begun first
  let b ← begun second
  return (← ended a, ← ended b)

def claimBesideDeleteName : String := "an insert that finds its key, beside a delete of its row"

def unclaim (id : Int64) : List Step := [.get 1 ((taken id).take 2), .delete 0 [.int id]]

/-- The item 1 made, then a call that claims it and one that reads whether it was claimed and
deletes it, both asked before either is answered. -/
def claimRun (made claimed deleted : Result (List Out)) : List Event :=
  [.inl { id := 0, request := [.claim 1] }, .inr { id := 0, result := made },
   .inl { id := 1, request := [.claim 1] }, .inl { id := 2, request := unclaim 1 },
   .inr { id := 1, result := claimed }, .inr { id := 2, result := deleted }]

/-- How many of the two calls of `claimRun` that were open at once committed. -/
def claimRunCommitted (events : List Event) : Nat :=
  events.countP fun
    | .inr { id, result := .committed _ } => id == 1 || id == 2
    | _ => false

/-- What a PostgreSQL commits that takes no predicate lock on the row an insert finds. -/
def claimSkew : List Event :=
  claimRun (.committed [.flag true]) (.committed [.flag false]) (.committed [.row none, .flag true])

def claimBesideDelete (cfg : Lanes.Postgres.Client.Config)
    (st : Lanes.Postgres.Typed.Driver (List Step) (List Out)) : IO (List Event) := do
  let made ← (st.call [.claim 1]).block
  let (claimed, deleted) ← overlapping cfg [.claim 1] (unclaim 1)
  let after ← (st.call everything).block
  return claimRun made claimed deleted ++ [.inl { id := 3, request := everything }, .inr { id := 3, result := after }]

def migrations : List System.FilePath :=
  ["LanesTests/Fixtures/migrations/0001_items.sql", "LanesTests/Fixtures/migrations/0002_pairs.sql"]

/-- The migrations applied in a schema of their own, and the catalog compared with `schema`;
then the same with a column left out of the schema, which must be found. -/
def migrated (cfg : Lanes.Postgres.Client.Config) : IO (List (String × Bool)) := do
  let .ok s ← (Lanes.Postgres.connect cfg).block | return [("typed store migrations: connects", false)]
  let files ← migrations.mapM IO.FS.readFile
  let setup := ["DROP SCHEMA IF EXISTS lanes_migrations CASCADE", "CREATE SCHEMA lanes_migrations",
    "SET search_path TO lanes_migrations"]
  for sql in setup do discard <| (s.exec (.statement { sql })).block
  let errors ← (Lanes.Postgres.Typed.migrate s files).block
  let diff ← (Lanes.Postgres.Typed.checkSchema s schema).block
  let short : Schema := [{ items with columns := items.columns.take 5 }, pairs]
  let found ← (Lanes.Postgres.Typed.checkSchema s short).block
  discard <| (s.exec (.statement { sql := "DROP SCHEMA lanes_migrations CASCADE" })).block
  (s.close).block
  for e in errors ++ diff do IO.println s!"  {e}"
  return [("typed store migrations: the SQL migrations run", errors.isEmpty),
    ("typed store migrations: the database has exactly the schema's tables, columns and keys", diff.isEmpty),
    ("typed store migrations: a column the schema leaves out is found", found == ["column not declared: lanes_items, note, text, YES, C, UTF8"])]

/-! ## Ids from a sequence -/

def idsSequence : Lanes.Postgres.Sql.Sequence := { name := "lanes_test_ids", block := 8 }

def marks : Table := { name := "lanes_marks", key := 1, columns := [{ name := "id", ty := .int }] }

/-- Insert a row under each of the call's two ids: the ids, and whether both were free. -/
def mark : Handler Unit (List Int64 × Bool) where
  ids := 2
  txnAt c _ := do
    let first ← Txn.insert marks [.int (c.id 0)]
    let second ← Txn.insert marks [.int (c.id 1)]
    return ([c.id 0, c.id 1], first && second)

/-- The sequence checked against the catalog, then two stores on it, as two processes are, each
with 24 calls at once, 4 to a block: every call's ids were free. -/
def ids (cfg : Lanes.Postgres.Client.Config) : IO (List (String × Bool)) := do
  let .ok s ← (Lanes.Postgres.connect cfg).block | return [("typed store ids: connects", false)]
  for sql in [s!"DROP TABLE IF EXISTS {Lanes.Postgres.Sql.quote marks.name}",
      s!"DROP SEQUENCE IF EXISTS {Lanes.Postgres.Sql.quote idsSequence.name}"] do
    discard <| (s.exec (.statement { sql })).block
  let missing ← (Lanes.Postgres.Typed.checkSequences s [idsSequence]).block
  let errors ← (Lanes.Postgres.Typed.create s [marks] [idsSequence]).block
  let declared ← (Lanes.Postgres.Typed.checkSequences s [idsSequence]).block
  let other ← (Lanes.Postgres.Typed.checkSequences s [{ idsSequence with block := 4 }]).block
  (s.close).block
  let pool ← Lanes.Postgres.Pool.new cfg
  let stores ← (List.range 2).mapM fun _ => do
    let db : Lanes.Postgres.Database :=
      { pool, attempts_max := 20, source := some (← Lanes.Postgres.Typed.Source.new idsSequence) }
    match ← (Lanes.Db.Store.start db ({ schema := [marks], handler := mark } : Lanes.Db.Program _ _)).block with
    | .ok calls => return calls.call
    | .error e => throw (IO.userError s!"typed store ids: the program starts: {e}")
  let tasks ← (stores.flatMap fun st => List.replicate 24 st).mapM fun st =>
    IO.asTask (st ()).block
  let results ← tasks.mapM fun t => IO.ofExcept t.get
  pool.close.block
  let given := results.flatMap fun | .committed (given, true) => given | _ => []
  for e in errors ++ declared do IO.println s!"  {e}"
  return [("typed store ids: a sequence that is not there is found", missing.length == 1),
    ("typed store ids: the sequence created is the one declared", errors.isEmpty && declared.isEmpty),
    ("typed store ids: a sequence of another increment is found", other.length == 1),
    (s!"typed store ids: 48 calls of two stores commit, each under two ids that were free ({given.length} ids)",
      given.length == 96),
    ("typed store ids: no id was given twice", given.eraseDups.length == given.length),
    ("typed store ids: every id is positive", given.all (0 < ·))]

/-- Compare v0.1 `DbM` / `SqlOp` execution on real PostgreSQL (1-RTT `DbM.both`, `RETURNING`,
`= ANY`, tuple keyset scan, `FOR UPDATE SKIP LOCKED`, aggregates, `patch`, `updateWhere`,
`deleteWhere`, `QueryM.rawSql`) against Lean's pure `DbM.runViaSql` reference model. -/
def dbmParity (cfg : Lanes.Postgres.Client.Config) : IO (List (String × Bool)) := do
  let pool ← Lanes.Postgres.Pool.new cfg
  let initRaw : Lanes.Db.Db := Lanes.Db.Db.empty [items, pairs]
  let okReset ← (reset cfg).toBaseIO
  unless okReset matches .ok [] do
    pool.close.block
    return [("typed store dbm oracle: schema reset", false)]
  let r1 : Row := [.int 1, .text "t1", .int 10, .bytes ⟨#[0, 1, 255]⟩, .bool true, .text "hi"]
  let r2 : Row := [.int 2, .text "t2", .int 10, .null, .bool false, .null]
  let r3 : Row := [.int 3, .text "t3", .int 20, .bytes .empty, .bool true, .text "bye"]
  let wOp {β : Type} (sql : SqlOp) (decode : SqlResult → Except String β) (eval : Unit → β × Unit) :
      Lanes.Db.TxnM Unit β :=
    Lanes.Db.DbM.write rfl { sql, decode, eval } .pure
  let rOp {eff : Lanes.Db.Effect} {β : Type} (sql : SqlOp) (decode : SqlResult → Except String β) (eval : Unit → β) :
      Lanes.Db.DbM eff Unit String β :=
    Lanes.Db.DbM.read { sql, decode, eval } .pure
  let writeProg : Lanes.Db.TxnM Unit
      (Bool × Bool × Bool × Option Row × Option Row × List Row × List Row × Option Row × Nat) := do
    let i1 ← wOp (.insert items r1) (fun | .bool b => .ok b | _ => .error "bool") (fun _ => (true, ()))
    let i2 ← wOp (.insert items r2) (fun | .bool b => .ok b | _ => .error "bool") (fun _ => (true, ()))
    let i3 ← wOp (.insert items r3) (fun | .bool b => .ok b | _ => .error "bool") (fun _ => (true, ()))
    let rep ← wOp (.update items (r1.set 2 (.int 15)) true)
      (fun | .row r => .ok r | _ => .error "row") (fun _ => (none, ()))
    let pat ← wOp (.patch items [.int 2] [(2, .int 12), (5, .text "patched")] true)
      (fun | .row r => .ok r | _ => .error "row") (fun _ => (none, ()))
    let upd ← wOp (.updateWhere items [] [(4, .bool true)] true (.atom 2 (.eq (.int 12))))
      (fun | .rows rs => .ok rs | _ => .error "rows") (fun _ => ([], ()))
    let locked ← rOp
      (.scan { table := items, where_ := .atom 2 (.ge (.int 12)), orderBy := [{ column := 0 }], limit := 3, forUpdate := true, skipLocked := true })
      (fun | .rows rs => .ok rs | _ => .error "rows") (fun _ => [])
    let del ← wOp (.delete items [.int 3] true)
      (fun | .row r => .ok r | _ => .error "row") (fun _ => (none, ()))
    let delCnt ← wOp (.deleteWhere items [] false (.atom 0 (.eq (.int 999))))
      (fun | .count n => .ok n | _ => .error "count") (fun _ => (0, ()))
    return (i1, i2, i3, rep, pat, upd, locked, del, delCnt)
  let readProg : Lanes.Db.QueryM Unit (List Row × Nat × Bool × Lanes.Db.AggResult × List Row) := do
    let (many, cnt) ← Lanes.Db.DbM.both
      (rOp (.scan { table := items, where_ := .atom 0 (.anyOf [.int 1, .int 2]), orderBy := [{ column := 0 }], limit := 10 })
        (fun | .rows rs => .ok rs | _ => .error "rows") (fun _ => []))
      (rOp (.count { table := items, where_ := .atom 2 (.ge (.int 12)) })
        (fun | .count n => .ok n | _ => .error "count") (fun _ => 0))
    let (ex, sumAgg) ← Lanes.Db.DbM.both
      (rOp (.exists_ { table := items, where_ := .atom 1 (.eq (.text "t2")) })
        (fun | .bool b => .ok b | _ => .error "bool") (fun _ => false))
      (rOp (.aggregate { table := items } .sum 2)
        (fun | .agg a => .ok a | _ => .error "agg") (fun _ => .sum 0))
    let ks ← rOp
      (.scan { table := items, orderBy := [{ column := 0 }], keyset := some { columns := [0], values := [.int 1] }, limit := 5 })
      (fun | .rows rs => .ok rs | _ => .error "rows") (fun _ => [])
    return (many, cnt, ex, sumAgg, ks)
  let m : Lanes.Moment := { now_ms := 0, seed := 0 }
  let wRef := writeProg.runViaSql m (fun i => Int64.ofNat i) 0 initRaw
  let wPg ← (Lanes.Postgres.Typed.runDbM pool none none "oracle-dbm-write" {} 10000 writeProg).block
  let (writeMatch, afterRaw) := match wRef, wPg with
    | .ok (aRef, raw1, _), .ok aPg => (aRef == aPg, raw1)
    | _, _ => (false, initRaw)
  let rRef := readProg.runQueryViaSql m afterRaw
  let rPg ← (Lanes.Postgres.Typed.runDbM pool none none "oracle-dbm-read" {} 10000 readProg).block
  let readMatch := match rRef, rPg with
    | .ok aRef, .ok aPg => aRef == aPg
    | _, _ => false
  let rawQ : Lanes.Db.RawQuery Unit String String :=
    { tables := [items.name]
      sql := "SELECT SUM(owner)::text FROM lanes_items WHERE owner >= $1"
      params := [.int 1]
      decode := fun | [[.text s]] => .ok s | _ => .error "expected 1 cell"
      spec := fun _ => .ok "27" }
  let rawPg ← (Lanes.Postgres.Typed.runRawQuery pool none "oracle-dbm-raw" {} 10000 rawQ).block
  pool.close.block
  return [
    ("typed store dbm oracle: write ops (insert, RETURNING update/patch/updateWhere/delete, skipLocked) match DbM.runViaSql",
      writeMatch),
    ("typed store dbm oracle: 1-RTT both read ops (= ANY, count, exists, sum, tuple keyset) match DbM.runViaSql",
      readMatch),
    ("typed store dbm oracle: standalone RawQuery runs parameterized read-only SQL",
      rawPg == .ok "27") ]

def run (host : String) (tcpPort : UInt16) : IO (List (String × Bool) × List Json) := do
  let cfg := LanesTests.PostgresLive.config host tcpPort "lanes_trust" none
  let checks := (← migrated cfg) ++ (← ids cfg) ++ (← dbmParity cfg)
  let errors ← reset cfg
  unless errors.isEmpty do
    return ([(s!"typed store on postgres: the schema is created: {errors}", false)], [])
  let st : Lanes.Postgres.Typed.Driver (List Step) (List Out) := { pool := ← Lanes.Postgres.Pool.new cfg, handler, attempts_max := 20 }
  let mut checks := checks
  let mut lines := []
  for seed in [0:20] do
    discard <| reset cfg
    let (events, wrong) ← sequential st seed 25
    for w in wrong do IO.println s!"  differs: {w}"
    checks := checks ++ [(s!"typed store on postgres, one call at a time, seed {seed}: every answer is the meaning's", wrong.isEmpty),
      (s!"typed store on postgres, one call at a time, seed {seed}: the model allows the run", allows events)]
    lines := lines ++ [runJson s!"one at a time, seed {seed}" events]
  for seed in [0:10] do
    discard <| reset cfg
    let events ← concurrent st seed 8
    let ok := allows events
    unless ok do IO.println s!"  not allowed: {(runJson "" events).compress}"
    let committed := events.countP fun | .inr { result := .committed _, .. } => true | _ => false
    checks := checks ++ [(s!"typed store on postgres, three at once, seed {seed}: {committed} committed, and the model allows the run", ok)]
    lines := lines ++ [runJson s!"three at once, seed {seed}" events]
  discard <| reset cfg
  let events ← claimBesideDelete cfg st
  checks := checks ++ [(s!"typed store on postgres, {claimBesideDeleteName}: one of the two commits, and the model allows the run",
    claimRunCommitted events == 1 && allows events)]
  lines := lines ++ [runJson claimBesideDeleteName events]
  st.pool.close.block
  return (checks, lines)

def readRun (j : Json) : Option (String × List Event) := do
  let lines ← (j.getObjVal? "events" >>= Json.getArr?).toOption
  return (← str? j "run", ← lines.toList.mapM readEvent)

def replay (lines : List Json) : List (String × Bool) :=
  let read := lines.filterMap readRun
  [ (s!"typed store on postgres, recorded: {read.length} runs read", read.length == lines.length && !lines.isEmpty),
    ("typed store on postgres, recorded: every run is one the model allows", read.all fun (_, events) => allows events),
    (s!"typed store on postgres, recorded: {claimBesideDeleteName}, and one of the two committed",
      read.any fun (name, events) => name == claimBesideDeleteName && claimRunCommitted events == 1),
    ("typed store on postgres: the model refuses both committing", !allows claimSkew) ]

def oracle : Oracle where
  name := "db"
  reference := "postgres"
  envVar := "LANES_POSTGRES"
  live := run
  replay := replay

end LanesTests.Oracle.Service.Typed
