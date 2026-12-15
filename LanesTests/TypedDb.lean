/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Lanes.Services.Sqlite.IO.Database
import LanesTests.Standalone

/-! Tests for typed DB ergonomics on v0.1 (`lanes_data schema`, `TableRef`, `WhereClause`,
`OrderBy`, `Scalar` subtypes/enums/`ofFin`, `Postgres.Sql.ddl`/`indexesDiff`, `Sqlite.Sql.ddl`,
`Jobs.Payload.json`, and decoupled `Worker.start`). -/

namespace LanesTests.TypedDb

open Lanes Lanes.Db Std.Async

def NonEmpty (s : String) : Bool := !s.isEmpty
abbrev Tag := { s : String // NonEmpty s }

lanes_data inductive State where
  | open_
  | closed
  deriving DecidableEq, Repr, Hashable, Enum, ToJson, FromJson, Scalar

lanes_data structure Item where
  itemID : Int64
  ownerID : Int64
  tag : Tag
  state : State
  note : Option String := none
  deriving DecidableEq, Repr
  table items key itemID
    index byOwner on ownerID
    unique index byOwnerTag on ownerID, tag

lanes_data schema ItemDb where
  items

abbrev PosId := { i : Int64 // 0 < i }

lanes_data structure PosItem where
  id : PosId
  label : String
  deriving DecidableEq, Repr
  table posItems key id

lanes_data schema PosItemDb where
  posItems

def schema : Sql.Schema := ItemDb.schema

def mkItem (id owner : Int64) (tag : String) (h : NonEmpty tag := by decide)
    (state : State := .open_) (note : Option String := none) : Item :=
  { itemID := id, ownerID := owner, tag := ⟨tag, h⟩, state, note }

def seedDb : ItemDb := Id.run do
  let txn : TxnM ItemDb String Unit := do
    discard <| ItemDb.itemsRef.insert (mkItem 1 10 "alpha" (state := .open_))
    discard <| ItemDb.itemsRef.insert (mkItem 2 10 "beta" (state := .closed))
    discard <| ItemDb.itemsRef.insert (mkItem 3 20 "gamma" (state := .open_))
    discard <| ItemDb.itemsRef.insert (mkItem 4 30 "delta" (state := .open_))
  match txn.run {} (fun _ => 0) 0 ItemDb.empty with
  | .ok (_, db, _) => db
  | .error _ => ItemDb.empty

def pureTests : List (String × Bool) :=
  [ ("typed-db: TableRef get, getMany, delete, and update work on DbM",
      let db := seedDb
      let r1 := (ItemDb.itemsRef.get (E := String) 2).runQuery {} db
      let r2 := (ItemDb.itemsRef.getMany (E := String) [1, 3, 99]).runQuery {} db
      let r3 := (ItemDb.itemsRef.getMany (E := String) []).runQuery {} db
      let r4 := (ItemDb.itemsRef.delete (E := String) 2).run {} (fun _ => 0) 0 db
      (match r1 with | .ok (some i) => i.itemID == 2 && i.state == .closed | _ => false)
        && (match r2 with | .ok xs => xs.map (·.itemID) == [1, 3] | _ => false)
        && (match r3 with | .ok xs => xs.isEmpty | _ => false)
        && (match r4 with
            | .ok (true, db', _) =>
              match (ItemDb.itemsRef.get (E := String) 2).runQuery {} db' with
              | .ok none => true
              | _ => false
            | _ => false)),

    ("typed-db: countWhere, scanWhere, and existsWhere work in DbM",
      let db := seedDb
      let isOwner10 := items.col.ownerID.eq (10 : Int64)
      let isOwner99 := items.col.ownerID.eq (99 : Int64)
      let c10 := (ItemDb.itemsRef.countWhere (E := String) isOwner10).runQuery {} db
      let c99 := (ItemDb.itemsRef.countWhere (E := String) isOwner99).runQuery {} db
      let ex10 := (ItemDb.itemsRef.existsWhere (E := String) isOwner10).runQuery {} db
      let xs := (ItemDb.itemsRef.scanWhere (E := String) isOwner10 (order := items.col.itemID.desc)).runQuery {} db
      (c10.toOption == some 2) && (c99.toOption == some 0) && (ex10.toOption == some true)
        && (match xs with | .ok rs => rs.map (·.itemID) == [2, 1] | _ => false)),

    ("typed-db: Scalar.ofFin round-trips valid values and rejects out-of-range values",
      let s := Scalar.ofFin 4
      s.ofValue (s.toValue ⟨3, by decide⟩) == some ⟨3, by decide⟩
        && s.ofValue (.int (-1)) == none
        && s.ofValue (.int 4) == none
        && s.ofValue .null == none),

    ("typed-db: Column.lt/le/gt/ge work on refined Int64 subtype columns",
      let txn : TxnM PosItemDb String (List PosItem) := do
        PosItemDb.posItemsRef.upsert_ { id := ⟨1, by decide⟩, label := "a" }
        PosItemDb.posItemsRef.upsert_ { id := ⟨2, by decide⟩, label := "b" }
        PosItemDb.posItemsRef.upsert_ { id := ⟨3, by decide⟩, label := "c" }
        discard <| PosItemDb.posItemsRef.deleteWhereCount (posItems.col.id.le 1)
        PosItemDb.posItemsRef.scanWhere (posItems.col.id.gt 1) posItems.col.id.asc
      match txn.run {} (fun _ => 0) 0 PosItemDb.empty with
      | .ok (rs, db', _) =>
        rs.map (·.id.val) == [2, 3]
          && db'.posItems.size == 2
          && (posItems.col.id.lt 2).eval { id := ⟨2, by decide⟩, label := "b" } == false
          && (posItems.col.id.ge 2).eval { id := ⟨2, by decide⟩, label := "b" } == true
          && (posItems.col.id.le 0).eval { id := ⟨1, by decide⟩, label := "a" } == false
      | .error _ => false),

    ("typed-db: LiveWire.cond round-trips Sql.Cond.anyOf empty and non-empty",
      let c0 := Sql.Cond.anyOf []
      let c2 := Sql.Cond.anyOf [.int 7, .text "a,b|c"]
      Http.Live.cond? (Http.Live.cond c0) == some c0
        && Http.Live.cond? (Http.Live.cond c2) == some c2),

    ("typed-db: Postgres.Sql.ddl and Sqlite.Sql.ddl generate CREATE TABLE and CREATE INDEX",
      let pg := Postgres.Sql.ddl schema [{}]
      let sq := Sqlite.Sql.ddl schema true
      pg.contains "CREATE TABLE \"items\""
        && pg.contains "CREATE INDEX \"items_by_owner\""
        && pg.contains "CREATE UNIQUE INDEX \"items_by_owner_tag\""
        && pg.contains "CREATE SEQUENCE \"lanes_ids\""
        && sq.contains "CREATE TABLE IF NOT EXISTS \"items\""
        && sq.contains "CREATE UNIQUE INDEX IF NOT EXISTS \"items_by_owner_tag\""),

    ("typed-db: Postgres.Sql.indexesDiff catches missing indexes and non-unique unique indexes",
      let goodRows := [
        [some "items", some "custom_owner_idx", some "false", some "owner_id"],
        [some "items", some "custom_uniq_idx", some "true", some "owner_id,tag"] ]
      let missingUniq := [
        [some "items", some "custom_owner_idx", some "false", some "owner_id"],
        [some "items", some "custom_nonuniq_idx", some "false", some "owner_id,tag"] ]
      Postgres.Sql.indexesDiff schema goodRows == []
        && (Postgres.Sql.indexesDiff schema missingUniq).length == 1
        && (Postgres.Sql.indexesDiff schema []).length == 2),

    ("typed-db: Postgres SQL generation for Sql.Op.get, count, scan",
      let pgGet := Postgres.Sql.sqlOpStatement (.get items.table [.int 1])
      let pgCount := Postgres.Sql.sqlOpStatement
        (.count { table := items.table, where_ := .atom 1 (.eq (.int 10)) })
      let pgScan := Postgres.Sql.sqlOpStatement
        (.scan { table := items.table, where_ := .atom 1 (.eq (.int 10)), limit := 5 })
      pgGet.sql.startsWith "SELECT"
        && pgCount.sql.startsWith "SELECT COUNT(*)"
        && pgScan.sql.contains "LIMIT"),

    ("typed-db: Jobs.Payload.json and primitive payload combinators round-trip",
      let pj : Jobs.Payload (List Int64) := Jobs.Payload.json
      let po : Jobs.Payload (Option State) := Jobs.Payload.option Jobs.Payload.json
      let ps : Jobs.Payload (Bool ⊕ Nat) := Jobs.Payload.sum .bool .nat
      pj.decode (pj.encode [1, -2, 3]) == some [1, -2, 3]
        && po.decode (po.encode none) == some none
        && po.decode (po.encode (some .closed)) == some (some .closed)
        && ps.decode (ps.encode (.inl true)) == some (.inl true)
        && ps.decode (ps.encode (.inr 42)) == some (.inr 42)),

    ("typed-db: Jobs.Payload.json writes Json.compress and reads rows written before it",
      let pl : Jobs.Payload (List Int64) := Jobs.Payload.json
      let pn : Jobs.Payload (List (List (List Nat))) := Jobs.Payload.json
      let pt : Jobs.Payload String := Jobs.Payload.json
      let big : Int64 := Int64.minValue
      pl.encode [1, -2, 3] == "[1,-2,3]"
        && pl.decode (pl.encode [big, Int64.maxValue]) == some [big, Int64.maxValue]
        && pn.decode (pn.encode [[[1], []], []]) == some [[[1], []], []]
        && pt.encode "a\"\\\n\x01é" == "\"a\\\"\\\\\\n\\u0001é\""
        && pt.encode "\x08\x0c" == "\"\\b\\f\""
        && pt.decode "\"\\u0008\\u000c\"" == some "\x08\x0c"
        && pt.decode (pt.encode "\x08\x0c") == some "\x08\x0c"
        && pl.decode "[1," == none
        && pl.decode "[1.5]" == none) ]

def live : IO (List (String × Bool)) := do
  let sqliteOk ← (show Async Bool from do
    let db ← Sqlite.Database.open ":memory:" [("0001_items.sql", Sqlite.Sql.ddl schema)]
    let prepErrs ← db.prepareSchema schema
    unless prepErrs.isEmpty do return false
    let seedTxn : TxnM ItemDb String Unit := do
      discard <| ItemDb.itemsRef.insert (mkItem 1 10 "alpha")
      discard <| ItemDb.itemsRef.insert (mkItem 2 10 "beta")
      discard <| ItemDb.itemsRef.insert (mkItem 3 20 "gamma")
    let .ok () ← (db.store _ _).txn "txn" (← Moment.read) seedTxn| return false
    let .ok many ← (db.store _ _).query "query" (← Moment.read) (ItemDb.itemsRef.getMany (E := String) [1, 3, 99])| return false
    let isOwner10 := items.col.ownerID.eq (10 : Int64)
    let isOwner99 := items.col.ownerID.eq (99 : Int64)
    let .ok c10 ← (db.store _ _).query "query" (← Moment.read) (ItemDb.itemsRef.countWhere (E := String) isOwner10)| return false
    let .ok c99 ← (db.store _ _).query "query" (← Moment.read) (ItemDb.itemsRef.countWhere (E := String) isOwner99)| return false
    let lockAndClose : TxnM ItemDb String Bool := do
      match ← ItemDb.itemsRef.get 2 with
      | none => return false
      | some i => ItemDb.itemsRef.replace { i with state := .closed }
    let .ok true ← (db.store _ _).txn "txn" (← Moment.read) lockAndClose| return false
    let .ok after ← (db.store _ _).query "query" (← Moment.read) (ItemDb.itemsRef.scanWhere (E := String) isOwner10)| return false
    let closedOk := after.any fun i => i.itemID == 2 && i.state == .closed
    return many.map (·.itemID) == [1, 3] && c10 == 2 && c99 == 0 && closedOk).block

  let workerOk ← (show Async Bool from do
    let store ← Memory.Database.new
    let queue : Jobs.Queue (LanesTests.Standalone.JobsDb "jobs") Int64 :=
      { ref := LanesTests.Standalone.jobsRef "jobs", payload := .int64 }
    let .ok () ← store.declareSchema [queue.table] | return false
    let ranRef ← IO.mkRef ([] : List Int64)
    let wcfg : Lease.Config Bool := { classify := fun ok => if ok then .ok else .retry "no" }
    let call (call : Lease.Call Int64) (_ : Nat) : Async (Rpc.Reply Bool) := do
      ranRef.modify (· ++ [call.work])
      return .answer true
    let worker ← Worker.start wcfg.jobs (Lease.workflow queue wcfg (fun _ => pure ()) ·)
      (store.store _ String) call (poll_ms := 20)
    let .ok (.added _) ← (store.store _ String).txn "enq" (← Moment.read) (queue.enqueue "k-77" 77 0 (onErr := reprStr))
      | worker.stop; return false
    let mut done := false
    for _ in [0:40] do
      if (← ranRef.get).contains 77 then done := true; break
      Std.Async.sleep (.ofNat 25)
    worker.stop
    return done).block

  return
    [ ("typed-db live: SQLite runs TableRef getMany, countWhere, replace, and scanWhere", sqliteOk),
      ("typed-db live: Worker.start runs decoupled from HTTP router", workerOk) ]

end LanesTests.TypedDb
