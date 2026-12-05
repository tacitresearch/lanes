/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Web.JobsJson
import Lanes.Services.Postgres
import Lanes.Services.Sqlite.IO.Database

/-! Tests for Phase 4b typed DB ergonomics: `KeyOf`/`IndexOf`, `COUNT`, `IN`, `scanCols`,
`getForUpdate`, `Scalar` subtypes/enums/`ofFin`, `Postgres.Sql.ddl`/`indexesDiff`,
`Sqlite.Sql.ddl`, `LiveWire` `Cond.mem`, `Jobs.Payload.json`, and decoupled
`Worker.startOnStore` / `Sequencer.startOnStore`. -/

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

lanes_data structure OtherItem where
  id : Int64
  label : String
  deriving DecidableEq, Repr
  table otherItems key id

/-- error: Application type mismatch: The argument
  "bad"
has type
  String
but is expected to have type
  Int64
in the application
  List.cons "bad" -/
#guard_msgs in
example : Query (List Item) := items.byOwnerKey.queryScanIn ["bad"] 10

/-- error: Application type mismatch: The argument
  "bad"
has type
  String
but is expected to have type
  Int64
in the application
  List.cons "bad" -/
#guard_msgs in
example : Query (List Item) := items.byOwnerTagKey.queryScanIn ["bad"] 10

/-- error: Application type mismatch: The argument
  otherItems.col.label
has type
  ColOf otherItems String
but is expected to have type
  ColOf items String
in the application
  items.scanCol otherItems.col.label -/
#guard_msgs in
example : Txn (List String) := items.scanCol otherItems.col.label { table := items.table, limit := 10 }

def schema : Schema := [items.table]

def mkItem (id owner : Int64) (tag : String) (h : NonEmpty tag := by decide)
    (state : State := .open_) (note : Option String := none) : Item :=
  { itemID := id, ownerID := owner, tag := ⟨tag, h⟩, state, note }

def seedDb : Db := Id.run do
  let txn : Txn Unit := do
    discard <| items.insert (mkItem 1 10 "alpha" (state := .open_))
    discard <| items.insert (mkItem 2 10 "beta" (state := .closed))
    discard <| items.insert (mkItem 3 20 "gamma" (state := .open_))
    discard <| items.insert (mkItem 4 30 "delta" (state := .open_))
  match txn.run (Db.empty schema) with
  | .ok (_, db) => db
  | .error _ => Db.empty schema

def pureTests : List (String × Bool) :=
  [ ("typed-db: KeyOf get, getForUpdate, delete, and getMany work on Db.Memory",
      let db := seedDb
      let r1 := (items.key.get 2).run db
      let r2 := (items.key.getForUpdate 3).run db
      let r3 := (items.key.getMany [1, 3, 99]).run db
      let r4 := (items.key.getMany []).run db
      let r5 := (items.key.delete 2).run db
      (match r1 with | .ok (some i, _) => i.itemID == 2 && i.state == .closed | _ => false)
        && (match r2 with | .ok (some i, _) => i.itemID == 3 | _ => false)
        && (match r3 with | .ok (xs, _) => xs.map (·.itemID) == [1, 3] | _ => false)
        && (match r4 with | .ok (xs, _) => xs.isEmpty | _ => false)
        && (match r5 with | .ok (true, db') => ((items.key.get 2).run db').toOption == some (none, db') | _ => false)),

    ("typed-db: IndexOf lookup, count, and scanIn (IN filter) work in Txn and Query",
      let db := seedDb
      let c10 := (items.byOwnerKey.queryCount 10).run db
      let c99 := (items.byOwnerKey.queryCount 99).run db
      let in1020 := (items.byOwnerKey.queryScanIn [10, 20] 10 .desc).run db
      let inComp := (items.byOwnerTagKey.queryScanIn [10, 20] 10 .asc).run db
      let inEmpty := (items.byOwnerKey.queryScanIn [] 10).run db
      let uniq := (items.byOwnerTagKey.queryLookup (10, ⟨"beta", by decide⟩) 5).run db
      c10.toOption == some 2
        && c99.toOption == some 0
        && (match in1020 with | .ok xs => xs.map (·.itemID) == [3, 2, 1] | _ => false)
        && (match inComp with | .ok xs => xs.map (·.itemID) == [1, 2, 3] | _ => false)
        && inEmpty.toOption == some []
        && (match uniq with | .ok [i] => i.itemID == 2 | _ => false)),

    ("typed-db: scanCols and scanCol project only requested columns",
      let db := seedDb
      let ids := (items.query.scanCol items.col.itemID { table := items.table, limit := 10 }).run db
      let states := (items.query.scanCol items.col.state { table := items.table, limit := 10 }).run db
      let tags := (items.query.scanCol items.col.tag
        { table := items.table, index := some items.byOwner, eq := [.int 10], limit := 10 }).run db
      ids.toOption == some [1, 2, 3, 4]
        && states.toOption == some [.open_, .closed, .open_, .open_]
        && (match tags with | .ok ts => ts.map (·.val) == ["alpha", "beta"] | _ => false)),

    ("typed-db: Scan.in_max accepts bound and rejects bound + 1",
      let okScan : Scan := {
        table := items.table,
        mem := some (0, (List.range Scan.in_max).map fun n => .int (Int64.ofNat n)),
        limit := 10 }
      let badScan : Scan := {
        table := items.table,
        mem := some (0, (List.range (Scan.in_max + 1)).map fun n => .int (Int64.ofNat n)),
        limit := 10 }
      let unindexedScan : Scan := {
        table := items.table,
        mem := some (4, [.text "x"]),
        limit := 10 }
      okScan.valid && !badScan.valid && !unindexedScan.valid),

    ("typed-db: Scalar.ofFin round-trips valid values and rejects out-of-range values",
      let s := Scalar.ofFin 4
      s.ofValue (s.toValue ⟨3, by decide⟩) == some ⟨3, by decide⟩
        && s.ofValue (.int (-1)) == none
        && s.ofValue (.int 4) == none
        && s.ofValue .null == none),

    ("typed-db: LiveWire.cond round-trips Cond.mem empty and non-empty",
      let c0 := Cond.mem []
      let c2 := Cond.mem [.int 7, .text "a,b|c"]
      Http.Live.cond? (Http.Live.cond c0) == some c0
        && Http.Live.cond? (Http.Live.cond c2) == some c2),

    ("typed-db: Footprint tracks count, scanCols, and IN spans cleanly",
      let q := items.byOwnerKey.queryScanIn ([10, 20] : List Int64) 10
      let spans := q.reads seedDb
      let c30 := Change.ofRow items.table (items.toRow (mkItem 5 30 "eps"))
      let c10 := Change.ofRow items.table (items.toRow (mkItem 6 10 "zeta"))
      !Change.touches [c30] spans && Change.touches [c10] spans),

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

    ("typed-db: Postgres and Sqlite SQL generation for count, scanCols, getForUpdate, IN",
      let sIn : Scan := { table := items.table, mem := some (1, [.int 10, .int 20]), limit := 5 }
      let sEmpty : Scan := { table := items.table, mem := some (1, []), limit := 5 }
      let pgForUpd := Postgres.Sql.statement (.getForUpdate items.table [.int 1])
      let pgCount := Postgres.Sql.statement (.count sIn)
      let pgEmpty := Postgres.Sql.statement (.scan sEmpty)
      let pgProj := Postgres.Sql.statement (.scanCols { table := items.table, limit := 5 } [0, 3])
      pgForUpd.sql.endsWith "FOR UPDATE" && pgForUpd.prepare
        && pgCount.sql.startsWith "SELECT COUNT(*)::text" && !pgCount.prepare
        && pgEmpty.sql.contains "WHERE FALSE"
        && pgProj.sql.startsWith "SELECT \"item_id\", \"state\" FROM \"items\""),

    ("typed-db: Jobs.Payload.json and primitive payload combinators round-trip",
      let pj : Jobs.Payload (List Int64) := Jobs.Payload.json
      let po : Jobs.Payload (Option State) :=
        Jobs.Payload.option (Jobs.Payload.jsonOf
          (fun s => by
            cases s with
            | open_ =>
              have h : toJson State.open_ = .str "open_" := by
                simp [toJson, State.jsonCodec, Json.Codec.ofAlts, Lanes.Alts.map,
                  Lanes.Alts.sum, Json.Alts.ctor, Lanes.Fields.unit, Json.Fields.object,
                  Json.mkObj, Json.sortFields, Json.dedupFields, Json.tag]
              rw [h]
              have hn : (Json.str "open_").normalize = .str "open_" := by simp [Json.normalize]
              rw [hn, ← h, LawfulJson.fromJson?_toJson]
            | closed =>
              have h : toJson State.closed = .str "closed" := by
                simp [toJson, State.jsonCodec, Json.Codec.ofAlts, Lanes.Alts.map,
                  Lanes.Alts.sum, Json.Alts.ctor, Lanes.Fields.unit, Json.Fields.object,
                  Json.mkObj, Json.sortFields, Json.dedupFields, Json.tag]
              rw [h]
              have hn : (Json.str "closed").normalize = .str "closed" := by simp [Json.normalize]
              rw [hn, ← h, LawfulJson.fromJson?_toJson])
          (fun s => by
            cases s with
            | open_ =>
              have h : toJson State.open_ = .str "open_" := by
                simp [toJson, State.jsonCodec, Json.Codec.ofAlts, Lanes.Alts.map,
                  Lanes.Alts.sum, Json.Alts.ctor, Lanes.Fields.unit, Json.Fields.object,
                  Json.mkObj, Json.sortFields, Json.dedupFields, Json.tag]
              rw [h]; simp [Json.NoExponent]
            | closed =>
              have h : toJson State.closed = .str "closed" := by
                simp [toJson, State.jsonCodec, Json.Codec.ofAlts, Lanes.Alts.map,
                  Lanes.Alts.sum, Json.Alts.ctor, Lanes.Fields.unit, Json.Fields.object,
                  Json.mkObj, Json.sortFields, Json.dedupFields, Json.tag]
              rw [h]; simp [Json.NoExponent]))
      let ps : Jobs.Payload (Bool ⊕ Nat) := Jobs.Payload.sum .bool .nat
      pj.decode (pj.encode [1, -2, 3]) == some [1, -2, 3]
        && po.decode (po.encode none) == some none
        && po.decode (po.encode (some .closed)) == some (some .closed)
        && ps.decode (ps.encode (.inl true)) == some (.inl true)
        && ps.decode (ps.encode (.inr 42)) == some (.inr 42)) ]

inductive Req where
  | seed
  | queryAll
  | countOwner (owner : Int64)
  | scanOwners (owners : List Int64)
  | scanIds
  | lockAndClose (id : Int64)
  deriving DecidableEq, Repr

inductive Ans where
  | seeded
  | rows (xs : List Item)
  | count (n : Nat)
  | ids (xs : List Int64)
  | closed (ok : Bool)
  deriving DecidableEq, Repr

def appProg : Program Req Ans where
  schema := schema
  handler := {
    txn
      | .seed => do
        discard <| items.insert (mkItem 1 10 "alpha")
        discard <| items.insert (mkItem 2 10 "beta")
        discard <| items.insert (mkItem 3 20 "gamma")
        return .seeded
      | .queryAll => .rows <$> items.key.getMany [1, 3, 99]
      | .countOwner o => .count <$> items.byOwnerKey.count o
      | .scanOwners os => .rows <$> items.byOwnerKey.scanIn os 10 .desc
      | .scanIds => .ids <$> items.scanCol items.col.itemID { table := items.table, limit := 10 }
      | .lockAndClose id => do
        match ← items.key.getForUpdate id with
        | none => return .closed false
        | some i =>
          let ok ← items.update { i with state := .closed }
          return .closed ok
  }

def live : IO (List (String × Bool)) := do
  let sqliteOk ← (show Async Bool from do
    let db ← Sqlite.Database.open ":memory:" [("0001_items.sql", Sqlite.Sql.ddl schema)]
    let .ok calls ← Store.start db appProg | return false
    let .committed .seeded ← calls.call .seed | return false
    let .committed (.rows many) ← calls.call .queryAll | return false
    let .committed (.count c10) ← calls.call (.countOwner 10) | return false
    let .committed (.count c99) ← calls.call (.countOwner 99) | return false
    let .committed (.rows inRows) ← calls.call (.scanOwners [10, 20]) | return false
    let .committed (.rows inEmpty) ← calls.call (.scanOwners []) | return false
    let .committed (.ids ids) ← calls.call .scanIds | return false
    let .committed (.closed true) ← calls.call (.lockAndClose 2) | return false
    let .committed (.rows after) ← calls.call (.scanOwners [10]) | return false
    let closedOk := after.any fun i => i.itemID == 2 && i.state == .closed
    return many.map (·.itemID) == [1, 3]
      && c10 == 2 && c99 == 0
      && inRows.map (·.itemID) == [3, 2, 1]
      && inEmpty.isEmpty
      && ids == [1, 2, 3]
      && closedOk).block

  let workerOk ← (show Async Bool from do
    let store ← Memory.Database.new
    let queue : Jobs.Queue Int64 := { name := "jobs", payload := .int64 }
    let enqProg : Program Int64 Bool := {
      schema := [queue.table]
      handler := {
        ids := 1
        txnAt := fun c n => do
          let _ ← queue.enqueue (c.id 0) s!"k-{n}" n 0
          return true
      }
    }
    let .ok appCalls ← Store.start store enqProg | return false
    let ranRef ← IO.mkRef ([] : List Int64)
    let wcfg : Worker.Config Bool := { classify := fun ok => if ok then .ok else .retry "no" }
    let .ok worker ← Worker.startOnStore store wcfg queue
      (fun _run _deadline work => do
        ranRef.modify (· ++ [work])
        return some true)
      (poll_ms := 20) | return false
    let .committed true ← appCalls.call 77 | worker.stop; return false
    let mut done := false
    for _ in [0:40] do
      if (← ranRef.get).contains 77 then done := true; break
      Std.Async.sleep (.ofNat 25)
    worker.stop
    return done).block

  let seqOk ← (show Async Bool from do
    let store ← Memory.Database.new
    let seq : Sequenced Item := { base := items }
    let writeProg : Program Item Unit := {
      schema := seq.tables
      ordered := fun _ => true
      handler := { txnAt := fun c item => seq.insert c item }
    }
    let readProg : Program Unit (Page Item) := {
      schema := seq.tables
      handler := { txn := fun _ => (seq.after 0 10).txn }
    }
    let .ok writers ← Store.start store writeProg | return false
    let .ok readers ← Store.start store readProg | return false
    let .ok stopSeq ← Sequencer.startOnStore store seq { wake_ms := 20 } | return false
    let .committed () ← writers.call (mkItem 1 10 "one") | stopSeq; return false
    let .committed () ← writers.call (mkItem 2 10 "two") | stopSeq; return false
    let mut numbered := false
    for _ in [0:40] do
      if let .committed (.rows rs) ← readers.call () then
        if rs.length == 2 then numbered := true; break
      Std.Async.sleep (.ofNat 25)
    stopSeq
    return numbered).block

  return
    [ ("typed-db live: SQLite runs KeyOf/IndexOf, COUNT, IN, scanCols, and getForUpdate", sqliteOk),
      ("typed-db live: Worker.startOnStore runs decoupled from HTTP Program Q A", workerOk),
      ("typed-db live: Sequencer.startOnStore runs decoupled from HTTP Program Q A", seqOk) ]

end LanesTests.TypedDb
