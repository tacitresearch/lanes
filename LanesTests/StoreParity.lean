/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Lanes.Services.Redis
import Lanes.Services.S3
import Lanes.Services.S3.Model
import Lanes.Services.Sqlite.IO.Database
import LanesTests.PostgresLive
import LanesTests.Sqlite.Store

/-!
Shared store parity suite (`Memory` ≡ `SQLite`, and `Memory` ≡ `PostgreSQL` when `LANES_POSTGRES`
is set) plus service hardening regression checks for PostgreSQL, Redis, SQLite, and S3.
-/

namespace LanesTests.StoreParity

open Lanes Lanes.Db

/-! ## Compile-time guards -/

example : Lanes.Redis.Expiry := Lanes.Redis.Expiry.seconds 1
example : Lanes.Redis.Expiry := Lanes.Redis.Expiry.ms 1

/-- error: could not synthesize default value for parameter 'positive' using tactics
---
error: omega could not prove the goal:
No usable constraints found. You may need to unfold definitions so `omega` can see linear arithmetic facts about `Nat` and `Int`, which may also involve multiplication, division, and modular remainder by constants. -/
#guard_msgs in
example : Lanes.Redis.Expiry := Lanes.Redis.Expiry.seconds 0

/-- error: could not synthesize default value for parameter 'positive' using tactics
---
error: omega could not prove the goal:
No usable constraints found. You may need to unfold definitions so `omega` can see linear arithmetic facts about `Nat` and `Int`, which may also involve multiplication, division, and modular remainder by constants. -/
#guard_msgs in
example : Lanes.Redis.Expiry := Lanes.Redis.Expiry.ms 0

/-! ## Shared parity schema and workload -/

lanes_data structure ParityItem where
  id : Int64
  owner : String
  score : Int64
  tag : String
  note : Option String := none
  deriving DecidableEq, Repr
  table parity_items key id
    index byOwner on owner, score
    unique index byTag on tag

lanes_data schema ParityItemsDb where
  items : Rows parity_items

inductive ParityReq where
  | insert (item : ParityItem)
  | update (item : ParityItem)
  | upsert (item : ParityItem)
  | get (id : Int64)
  | getForUpdate (id : Int64)
  | getMany (ids : List Int64)
  | delete (id : Int64)
  | scanAsc (owner : String) (lo hi : Option Int64) (limit : Nat)
  | scanDesc (owner : String) (limit : Nat)
  | lookupTag (tag : String)
  | countOwner (owner : String)
  | scanInOwners (owners : List String)
  | scanNotes (owner : String)
  deriving DecidableEq, Repr

inductive ParityAns where
  | bool (b : Bool)
  | opt (r : Option ParityItem)
  | rows (rs : List ParityItem)
  | nat (n : Nat)
  | notes (ns : List (Option String))
  deriving DecidableEq, Repr

def parityTxn : ParityReq → TxnM ParityItemsDb String ParityAns
  | .insert item => .bool <$> ParityItemsDb.itemsRef.insert item
  | .update item => .bool <$> ParityItemsDb.itemsRef.replace item
  | .upsert item => .bool <$> ParityItemsDb.itemsRef.upsert item
  | .get id => .opt <$> ParityItemsDb.itemsRef.get id
  | .getForUpdate id =>
    .opt <$> (·.head?) <$> ParityItemsDb.itemsRef.scanWhere (parity_items.col.id.eq id) parity_items.col.id.asc 1
  | .getMany ids => .rows <$> ParityItemsDb.itemsRef.getMany ids
  | .delete id => .bool <$> ParityItemsDb.itemsRef.delete id
  | .scanAsc owner lo hi limit =>
    let w := parity_items.col.owner.eq owner
    let w := match lo with | some v => w.and (parity_items.col.score.ge v) | none => w
    let w := match hi with | some v => w.and (parity_items.col.score.le v) | none => w
    .rows <$> ParityItemsDb.itemsRef.scanWhere w (parity_items.col.score.asc ++ parity_items.col.id.asc) limit
  | .scanDesc owner limit =>
    .rows <$> ParityItemsDb.itemsRef.scanWhere (parity_items.col.owner.eq owner)
      (parity_items.col.score.desc ++ parity_items.col.id.desc) limit
  | .lookupTag tag =>
    .rows <$> ParityItemsDb.itemsRef.scanWhere (parity_items.col.tag.eq tag) parity_items.col.id.asc 10
  | .countOwner owner =>
    .nat <$> ParityItemsDb.itemsRef.countWhere (parity_items.col.owner.eq owner)
  | .scanInOwners owners =>
    .rows <$> ParityItemsDb.itemsRef.scanWhere (parity_items.col.owner.anyOf owners)
      (parity_items.col.owner.asc ++ parity_items.col.score.asc ++ parity_items.col.id.asc) 10
  | .scanNotes owner => do
    let rs ← ParityItemsDb.itemsRef.scanWhere (parity_items.col.owner.eq owner)
      (parity_items.col.score.asc ++ parity_items.col.id.asc) 10
    return .notes (rs.map (·.note))

def parityScript : List ParityReq :=
  let a1 : ParityItem := { id := 1, owner := "alice", score := 10, tag := "t1", note := some "first" }
  let a2 : ParityItem := { id := 2, owner := "alice", score := 20, tag := "t2", note := none }
  let b1 : ParityItem := { id := 3, owner := "bob", score := 15, tag := "t3", note := some "bob1" }
  [ .insert a1,
    .insert a1,
    .insert { id := 9, owner := "eve", score := 1, tag := "t1", note := none },
    .insert a2,
    .insert b1,
    .get 1,
    .get 99,
    .getForUpdate 2,
    .getMany [],
    .getMany [3, 1, 99],
    .lookupTag "t2",
    .lookupTag "missing",
    .countOwner "alice",
    .scanAsc "alice" none none 10,
    .scanAsc "alice" (some 15) (some 25) 10,
    .scanDesc "alice" 10,
    .scanInOwners ["bob", "alice"],
    .scanInOwners [],
    .scanNotes "alice",
    .update { a1 with score := 30, note := some "updated" },
    .update { a1 with tag := "t2" },
    .update { id := 99, owner := "ghost", score := 0, tag := "g", note := none },
    .upsert { a2 with score := 25, note := some "upserted" },
    .upsert { id := 4, owner := "alice", score := 5, tag := "t3", note := none },
    .upsert { id := 4, owner := "alice", score := 5, tag := "t4", note := none },
    .scanAsc "alice" none none 10,
    .delete 2,
    .delete 2,
    .countOwner "alice",
    .getMany [1, 2, 3, 4] ]

def runScript (call : ParityReq → IO (Outcome String ParityAns)) : IO (List (Outcome String ParityAns)) :=
  parityScript.mapM call

/-! ## Pure service hardening checks -/

def postgresHardeningTests : List (String × Bool) :=
  let commitStage : Lanes.Postgres.Typed.DbMLiveStage .write Unit String Unit := .commit () [] none
  let rbStage : Lanes.Postgres.Typed.DbMLiveStage .write Unit String Unit := .rollback (.aborted "x")
  let annStage : Lanes.Postgres.Typed.DbMLiveStage .write Unit String Unit := .announce () [] none
  let opStage : Lanes.Postgres.Typed.DbMLiveStage .write Unit String Unit :=
    .single (.get parity_items.table [.int 1]) (.get parity_items.table [.int 1]) (fun _ => .ok (pure ())) 0 [] none [] none
  let compTable : Table :=
    { name := "pairs", key := 2,
      columns := [{ name := "a", ty := .int }, { name := "b", ty := .text }, { name := "v", ty := .bool }] }
  let compCols := Lanes.Postgres.Sql.expectedColumns [compTable]
  let compKeysGood := Lanes.Postgres.Sql.expectedKeys [compTable]
  let compKeysReversed := [[some "pairs", some "b"], [some "pairs", some "a"]]
  let announcedCols := compCols ++ [
    [some "lanes_announced", some "xid", some "xid8", some "NO", none, none],
    [some "lanes_announced", some "changes", some "text", some "NO", none, some "UTF8"] ]
  let announcedKeys := compKeysGood ++ [[some "lanes_announced", some "xid"]]
  let pgIdxSql := Lanes.Postgres.Sql.indexesQuery.sql
  [ ("postgres: DbMLiveStage.stageError classifies IO failure during COMMIT as unknown",
      commitStage.stageError == .unknown),
    ("postgres: DbMLiveStage.stageError preserves prior outcome during ROLLBACK and returns dropped otherwise",
      rbStage.stageError == .aborted "x"
        && annStage.stageError == .dropped
        && opStage.stageError == .dropped),
    ("postgres: catalogDiff rejects reversed composite primary-key column order",
      Lanes.Postgres.Sql.catalogDiff [compTable] compCols compKeysGood == []
        && Lanes.Postgres.Sql.catalogDiff [compTable] compCols compKeysReversed
          == ["key of pairs: (b, a), declared (a, b)"]),
    ("postgres: catalogDiff excludes internal lanes_announced table",
      Lanes.Postgres.Sql.catalogDiff [compTable] announcedCols announcedKeys == []),
    ("postgres: indexesQuery filters partial indexes, expression indexes, and INCLUDE non-key columns",
      pgIdxSql.contains "ix.indpred IS NULL"
        && pgIdxSql.contains "ix.indexprs IS NULL"
        && pgIdxSql.contains "ix.indnkeyatts"
        && pgIdxSql.contains "0 = ANY(ix.indkey::int2[])") ]

def sqliteHardeningTests : List (String × Bool) :=
  let t := parity_items.table
  let good : List Lanes.Sqlite.Store.HeldIndex := [
    { table := t.name, name := "by_owner", unique := false, columns := ["owner", "score"] },
    { table := t.name, name := "by_tag", unique := true, columns := ["tag"] } ]
  let nonUniqueTag : List Lanes.Sqlite.Store.HeldIndex := [
    { table := t.name, name := "by_owner", unique := false, columns := ["owner", "score"] },
    { table := t.name, name := "by_tag", unique := false, columns := ["tag"] } ]
  let partialUniqueTag : List Lanes.Sqlite.Store.HeldIndex := [
    { table := t.name, name := "by_owner", unique := false, columns := ["owner", "score"] },
    { table := t.name, name := "by_tag", unique := true, columns := ["tag"], isPartial := true } ]
  let boolTextTable : Table :=
    { name := "flags", key := 1,
      columns := [{ name := "id", ty := .int }, { name := "note", ty := .text }, { name := "active", ty := .bool }] }
  let goodSql := (Lanes.Sqlite.Sql.create boolTextTable).headD ""
  let goodDef : Lanes.Sqlite.Store.HeldTable :=
    { table := "flags", withoutRowid := true, strict := true, sql := goodSql }
  let noStrictDef : Lanes.Sqlite.Store.HeldTable :=
    { table := "flags", withoutRowid := true, strict := false, sql := goodSql }
  let noWrDef : Lanes.Sqlite.Store.HeldTable :=
    { table := "flags", withoutRowid := false, strict := true, sql := goodSql }
  let noCheckDef : Lanes.Sqlite.Store.HeldTable :=
    { table := "flags", withoutRowid := true, strict := true,
      sql := "CREATE TABLE \"flags\" (\"id\" INTEGER NOT NULL, \"note\" TEXT COLLATE BINARY NOT NULL, \"active\" INT NOT NULL, PRIMARY KEY (\"id\")) STRICT, WITHOUT ROWID" }
  let nocaseTextDef : Lanes.Sqlite.Store.HeldTable :=
    { table := "flags", withoutRowid := true, strict := true,
      sql := goodSql.replace "COLLATE BINARY" "COLLATE NOCASE" }
  let inOp : SqlOp := .scan {
    table := t, where_ := .atom 1 (.anyOf [.text "a", .text "b"]), limit := 10 }
  let getOp : SqlOp := .get t [.int 1]
  [ ("sqlite: indexesDiff passes when all secondary and unique indexes match",
      (Lanes.Sqlite.Store.indexesDiff [t] good).isEmpty),
    ("sqlite: indexesDiff catches missing indexes and non-unique index where unique is required",
      (Lanes.Sqlite.Store.indexesDiff [t] []).length == 2
        && (Lanes.Sqlite.Store.indexesDiff [t] nonUniqueTag).length == 1),
    ("sqlite: indexesDiff rejects partial unique indexes and indexesQuery filters l.partial = 0",
      (Lanes.Sqlite.Store.indexesDiff [t] partialUniqueTag).length == 1
        && Lanes.Sqlite.Store.indexesQuery.contains "l.partial = 0"),
    ("sqlite: tableDefsDiff checks STRICT, WITHOUT ROWID, boolean CHECK, and non-indexed TEXT collations",
      Lanes.Sqlite.Store.tableDefsDiff [boolTextTable] [goodDef] == []
        && Lanes.Sqlite.Store.tableDefsDiff [boolTextTable] [noStrictDef] == ["table flags is not STRICT"]
        && Lanes.Sqlite.Store.tableDefsDiff [boolTextTable] [noWrDef] == ["table flags is not WITHOUT ROWID"]
        && Lanes.Sqlite.Store.tableDefsDiff [boolTextTable] [noCheckDef]
          == ["boolean column flags.active lacks CHECK (active IN (0, 1))"]
        && Lanes.Sqlite.Store.tableDefsDiff [boolTextTable] [nocaseTextDef]
          == ["column flags.note is compared by the collation NOCASE, not BINARY"]),
    ("sqlite: variable-arity IN statements disable prepared statement caching",
      !(Lanes.Sqlite.Sql.sqlOpStatement inOp).prepare && (Lanes.Sqlite.Sql.sqlOpStatement getOp).prepare) ]

def s3HardeningTests : List (String × Bool) :=
  let k : Lanes.S3.Key := (Lanes.S3.Key.of? "bucket-key").getD ⟨"k", by decide⟩
  let resp : Lanes.Http.Response := {
    status := 200
    headers := [("ETag", "\"abc\""), ("Content-Type", "text/plain"), ("Last-Modified", "Mon"),
      ("X-Amz-Checksum-Sha256", "chk=")] }
  let inf := Lanes.S3.info resp 42
  let putAns := Lanes.S3.interpret (.put k .empty) { status := 200, headers := [("ETag", "\"e1\"")] }
  let body := "hello multipart checksum test".toUTF8
  let digest := Lanes.Base64.encode .std (Lanes.Sha256.hash body)
  let bucket : Lanes.S3.Bucket := {
    name := "b", region := "us-east-1"
    endpoint := { host := "s3.local", port := 9000, scheme := .http, addressing := .path } }
  let creds : Lanes.SigV4.Credentials := { accessKeyId := "ak", secretAccessKey := ⟨"sk"⟩ }
  let t : Lanes.Civil.DateTime := Lanes.Civil.DateTime.ofUnix 1369353600
  let partNum : Lanes.S3.PartNumber := ⟨1, by omega, by omega⟩
  let cWith := Lanes.S3.call bucket creds t (.uploadPart k "u1" partNum body (some digest))
  let cWithout := Lanes.S3.call bucket creds t (.uploadPart k "u1" partNum body none)
  let partSize : Lanes.S3.Multipart.PartSize := ⟨Lanes.S3.Multipart.minPart_bytes, by decide, by decide⟩
  let plan : Lanes.S3.Multipart.Plan := {
    size := 100 * Lanes.S3.Multipart.minPart_bytes, partSize
    fits := by decide }
  let rec runFlow (fuel : Nat) (f : Lanes.S3.Multipart.Flow) : Lanes.S3.Multipart.Flow :=
    match fuel with
    | 0 => f
    | fuel + 1 =>
      match f.next with
      | none => f
      | some .create => runFlow fuel (f.answer (some (.started "up1")))
      | some (.part _ n _ _) => runFlow fuel (f.answer (some (.stored (some s!"\"etag-{n.val}\""))))
      | some (.complete _ m) =>
        if m.val.length == 100 && (m.val.map (·.1.val)) == (List.range 100).map (· + 1) then
          runFlow fuel (f.answer (some (.completed (some "\"final\""))))
        else
          runFlow fuel (f.answer (some (.refused 400 "InvalidPartOrder")))
      | some (.abort _) | some .check => f
  let doneFlow := runFlow 110 { key := k, plan }
  [ ("s3: Op.modelled excludes conditional ifAbsent put",
      (Lanes.S3.Op.put k .empty (ifAbsent := true)).modelled.isNone
        && (Lanes.S3.Op.put k .empty (ifAbsent := false)).modelled.isSome),
    ("s3: info and interpret match response headers case-insensitively",
      inf.etag == some "\"abc\"" && inf.contentType == some "text/plain"
        && inf.lastModified == some "Mon" && inf.checksum == some "chk="
        && putAns == .stored (some "\"e1\"")),
    ("s3: Xml.parse rejects '<' inside quoted attributes and control chars in attrs/comments/PIs",
      (Lanes.S3.Xml.parse "<a x=\"<\"/>").isNone
        && (Lanes.S3.Xml.parse "<a x='\x01'/>").isNone
        && (Lanes.S3.Xml.parse "<!-- \x01 --><a/>").isNone
        && (Lanes.S3.Xml.parse "<?pi \x01 ?><a/>").isNone
        && (Lanes.S3.Xml.parse "<a x=\"ok\"><!-- fine --><?pi ok?>hi</a>").isSome),
    ("s3: uploadPart call reuses precomputed SHA-256 digest identically",
      cWith.request.header? "x-amz-content-sha256" == cWithout.request.header? "x-amz-content-sha256"
        && cWith.request.header? "x-amz-content-sha256" == some (Lanes.SigV4.payloadHash body)
        && cWith.request.header? "x-amz-checksum-sha256" == some digest),
    ("s3: 100-part Multipart.Flow completes with manifest parts 1..100 in order",
      doneFlow.phase == .done (some "\"final\"")) ]

def tests : List (String × Bool) :=
  postgresHardeningTests ++ sqliteHardeningTests ++ s3HardeningTests

/-! ## Live parity and IO hardening checks -/

def sqliteMigration (t : Table) : String :=
  String.intercalate ";\n" (Lanes.Sqlite.Sql.create t) ++ ";\n"

def postgresMigration (t : Table) : String :=
  String.intercalate ";\n" ((Lanes.Postgres.Sql.create t).map (·.sql)) ++ ";\n"

lanes_data structure ParityAccount where
  id : Int64
  name : String
  balance : Int64
  tag : Option String := none
  active : Bool
  deriving DecidableEq, Repr
  table dbm_accounts key id
    index byBalance on balance

lanes_data schema ParityDb where
  accounts : Rows dbm_accounts

inductive ParityDomainErr where
  | refused (code : Nat)
  deriving DecidableEq, Repr

/-- Full typed `DbM` parity suite across `Memory` and `SQLite` (`:memory:` + file-backed with
`Migration.ofOps`), verifying CRUD, `WhereClause`, `SetClause`, `OrderBy` (including `NULL`
ordering parity), `KeysetCursor`, `RETURNING`, `AggFn`, `DbM.both`, `DbM.freshId`, typed abort
`E`, `Moment`/`nowMs`, `RawQuery`, `MigrationOp`, and live announcements + `watchQuery`. -/
def dbmParityLive : IO (List (String × Bool)) := do
  let baseTbl : Table := {
    name := "dbm_accounts", key := 1,
    columns := [{ name := "id", ty := .int }, { name := "name", ty := .text },
                { name := "balance", ty := .int }, { name := "tag", ty := .text, nullable := true }] }
  let migs : List Migration := [
    Migration.ofOps "0001_create" [.createTable baseTbl],
    Migration.ofOps "0002_evolve"
      [ .addColumn "dbm_accounts" { name := "active", ty := .bool } (.bool true),
        .addIndex "dbm_accounts" { name := "by_balance", columns := [2] } ]
      (before := [baseTbl]) ]
  let ref := ParityDb.accountsRef
  let cId := dbm_accounts.col.id
  let cName := dbm_accounts.col.name
  let cBal := dbm_accounts.col.balance
  let cTag := dbm_accounts.col.tag
  let cAct := dbm_accounts.col.active
  let runWorkload
      (runQ : ∀ {E α}, QueryM ParityDb E α → IO (Outcome E α))
      (runT : ∀ {E α}, TxnM ParityDb E α → IO (Outcome E α))
      (runRaw : ∀ {E α}, RawQuery ParityDb E α → IO (Outcome E α))
      (watchQ : ∀ {E α}, QueryM ParityDb E α → IO (Outcome E (α × Version × List Span)))
      (ann : Announcements) : IO (List String × Bool) := do
    let heard ← IO.mkRef (#[] : Array Heard)
    let stop ← ann.listen fun h => heard.modify (·.push h)
    let mut trace : List String := []
    let recPush {α : Type} [Repr α] (label : String) (r : Outcome String α) (acc : List String) : List String :=
      acc ++ [s!"{label}:{reprStr r}"]
    let recPushE {E α : Type} [Repr E] [Repr α] (label : String) (r : Outcome E α) (acc : List String) : List String :=
      acc ++ [s!"{label}:{reprStr r}"]
    -- 1. Empty aggregates
    trace := recPush "emptySum" (← runQ (ref.sumWhere .true_ cBal)) trace
    trace := recPush "emptyMin" (← runQ (ref.minWhere .true_ cBal)) trace
    trace := recPush "emptyMax" (← runQ (ref.maxWhere .true_ cBal)) trace
    trace := recPush "emptyAvg" (← runQ (ref.avgWhere .true_ cBal)) trace
    trace := recPush "emptyExists" (← runQ (ref.existsWhere .true_)) trace
    -- 2. Inserts, duplicate insert, upsert, get, contains, getMany
    let a1 : ParityAccount := { id := 101, name := "Alice", balance := 100, tag := some "vip", active := true }
    let a2 : ParityAccount := { id := 102, name := "Bob", balance := 250, tag := none, active := true }
    let a3 : ParityAccount := { id := 103, name := "alicia", balance := 50, tag := some "vip", active := false }
    let a4 : ParityAccount := { id := 104, name := "Cara\\", balance := 250, tag := some "std", active := true }
    trace := recPush "ins1" (← runT (ref.insert a1)) trace
    trace := recPush "ins1dup" (← runT (ref.insert { a1 with balance := 999 })) trace
    trace := recPush "ins2" (← runT (ref.insert a2)) trace
    trace := recPush "ins3" (← runT (ref.insert a3)) trace
    trace := recPush "ins4" (← runT (ref.insert a4)) trace
    trace := recPush "upsert4" (← runT (ref.upsert { a4 with balance := 300 })) trace
    trace := recPush "get2" (← runQ (ref.get 102)) trace
    trace := recPush "contains3" (← runQ (ref.contains 103)) trace
    trace := recPush "contains99" (← runQ (ref.contains 999)) trace
    trace := recPush "getMany" (← runQ (ref.getMany [104, 102, 999, 101])) trace
    -- 3. WhereClause: eq, ne, lt/le/gt/ge, isNull, isNotNull, like (incl. trailing \), ilike, anyOf, and/or/not (incl. NOT on NULL)
    trace := recPush "isNull" (← runQ (ref.scanWhere (ColOf.isNull cTag))) trace
    trace := recPush "isNotNull" (← runQ (ref.countWhere (ColOf.isNotNull cTag))) trace
    trace := recPush "like" (← runQ (ref.scanWhere (ColOf.like cName "Ali%"))) trace
    trace := recPush "likeSlash" (← runQ (ref.scanWhere (ColOf.like cName "Cara\\"))) trace
    trace := recPush "ilike" (← runQ (ref.scanWhere (ColOf.ilike cName "ali%"))) trace
    trace := recPush "ilikeSlash" (← runQ (ref.scanWhere (ColOf.ilike cName "cara\\"))) trace
    trace := recPush "ne" (← runQ (ref.scanWhere (ColOf.ne cName "Bob"))) trace
    trace := recPush "anyOf" (← runQ (ref.scanWhere (ColOf.anyOf cId [101, 103]))) trace
    trace := recPush "anyEmpty" (← runQ (ref.scanWhere (ColOf.anyOf cId []))) trace
    trace := recPush "range" (← runQ (ref.scanWhere ((ColOf.ge cBal 100).and (ColOf.lt cBal 300)))) trace
    trace := recPush "notEq" (← runQ (ref.scanWhere (WhereClause.not (ColOf.eq cName "Alice")))) trace
    trace := recPush "notOnNull" (← runQ (ref.scanWhere (WhereClause.not (ColOf.isNotNull cTag)))) trace
    -- 4. OrderBy (including nullable ASC NULLS FIRST / DESC NULLS LAST) + KeysetCursor
    let ordBalDesc := (ColOf.desc cBal) ++ (ColOf.asc cName)
    trace := recPush "orderDesc" (← runQ (ref.scanWhere .true_ ordBalDesc 3)) trace
    trace := recPush "orderTagAsc" (← runQ (ref.scanWhere .true_ (ColOf.asc cTag) 10)) trace
    trace := recPush "orderTagDesc" (← runQ (ref.scanWhere .true_ (ColOf.desc cTag) 10)) trace
    trace := recPush "keysetAsc" (← runQ (ref.scanKeyset .true_ (ColOf.asc cBal) (some (KeysetCursor.of1 cBal 100 .asc false)) 10)) trace
    trace := recPush "keysetAscInc" (← runQ (ref.scanKeyset .true_ (ColOf.asc cBal) (some (KeysetCursor.of1 cBal 100 .asc true)) 10)) trace
    trace := recPush "keyset2" (← runQ (ref.scanKeyset .true_ ((ColOf.asc cBal) ++ (ColOf.asc cId))
      (some (KeysetCursor.of2 cBal 100 cId 101 .asc false)) 2)) trace
    -- 5. Aggregates on populated table
    trace := recPush "sum" (← runQ (ref.sumWhere .true_ cBal)) trace
    trace := recPush "min" (← runQ (ref.minWhere .true_ cBal)) trace
    trace := recPush "max" (← runQ (ref.maxWhere .true_ cBal)) trace
    trace := recPush "avg" (← runQ (ref.avgWhere .true_ cBal)) trace
    trace := recPush "existsAct" (← runQ (ref.existsWhere (ColOf.eq cAct false))) trace
    -- 6. DbM.both + Moment / nowMs + standalone RawQuery
    let bothRes ← runQ (DbM.both (E := String) (ref.countWhere (ColOf.eq cAct true)) (DbM.both DbM.nowMs (ref.get 101)))
    let bothOk := match bothRes with
      | .ok (3, (tNow, some a)) => a == a1 && tNow.toInt > 0
      | _ => false
    trace := trace ++ [s!"bothOk:{bothOk}"]
    let rawCountQ : RawQuery ParityDb String Nat :=
      { tables := [dbm_accounts.table.name]
        sql := "SELECT count(*) FROM dbm_accounts WHERE balance >= $1"
        params := [.int 100]
        decode := fun
          | [[.int n]] => .ok n.toInt.toNat
          | [[.text s]] => match s.toNat? with | some n => .ok n | none => .error "bad"
          | _ => .error "bad"
        spec := fun db => .ok (db.accounts.countWhere (fun a => a.balance ≥ 100)) }
    trace := recPush "rawCount" (← runRaw rawCountQ) trace
    -- 7. RETURNING writes + duplicate-column SetClause (last write wins)
    trace := recPush "repRet" (← runT (ref.replaceReturning { a1 with balance := 120 })) trace
    trace := recPush "patchRet" (← runT (ref.patchReturning 102
      ((ColOf.setCol cBal 1) ++ (ColOf.setCol cBal 275) ++ (ColOf.setCol cTag (some "gold"))))) trace
    trace := recPush "patchMiss" (← runT (ref.patch 999 (ColOf.setCol cBal 1))) trace
    trace := recPush "updWhere" (← runT (ref.updateWhere (ColOf.eq cAct false)
      ((ColOf.setCol cBal 999) ++ (ColOf.setCol cBal 75)))) trace
    trace := recPush "updWhereCnt" (← runT (ref.updateWhereCount (ColOf.ge cBal 275) (ColOf.setCol cAct false))) trace
    -- 8. Typed abort rolls back earlier write in same txn
    let abortTxn : TxnM ParityDb ParityDomainErr Unit := do
      discard <| ref.patch 101 (ColOf.setCol cBal 99999)
      DbM.abort (.refused 409)
    trace := recPushE "aborted" (← runT abortTxn) trace
    trace := recPush "afterAbort" (← runQ (ref.get 101)) trace
    -- 9. freshId allocates distinct positive IDs and persists rows
    let freshTxn : TxnM ParityDb String (Int64 × Int64) := do
      let a ← DbM.freshId
      let b ← DbM.freshId
      discard <| ref.insert { id := a, name := "freshA", balance := 11, tag := none, active := true }
      discard <| ref.insert { id := b, name := "freshB", balance := 22, tag := none, active := true }
      return (a, b)
    let freshRes ← runT freshTxn
    let freshOk ← match freshRes with
      | .ok (a, b) =>
        let ga ← runQ (ref.get (E := String) a)
        let gb ← runQ (ref.get (E := String) b)
        pure (a > 0 && b > 0 && a != b
          && ga == .ok (some { id := a, name := "freshA", balance := 11, tag := none, active := true })
          && gb == .ok (some { id := b, name := "freshB", balance := 22, tag := none, active := true }))
      | _ => pure false
    trace := trace ++ [s!"freshOk:{freshOk}"]
    -- 10. Live watchQuery + deleteReturning + deleteWhere + deleteWhereCount + listener verification
    let watched ← watchQ (ref.get (E := String) 101)
    trace := recPush "delRet" (← runT (ref.deleteReturning 103)) trace
    trace := recPush "delWhere" (← runT (ref.deleteWhere (ColOf.eq cAct false))) trace
    trace := recPush "delWhereCnt" (← runT (ref.deleteWhereCount (ColOf.eq cName "freshA"))) trace
    trace := recPush "delOne" (← runT (ref.delete 101)) trace
    -- 11. SUM and AVG at each Int64 bound and one past it
    let recAgg {α : Type} [Repr α] (label : String) (r : Outcome String α) (acc : List String) : List String :=
      acc ++ [s!"{label}:{match r with | .ok v => reprStr v | _ => "failed"}"]
    let edge := ColOf.like cName "edge%"
    let e (i b : Int64) : ParityAccount := { id := i, name := s!"edge{i}", balance := b, active := true }
    for (label, rows) in [("atMax", [e 301 (Int64.maxValue - 1), e 302 1]),
        ("pastMax", [e 303 1]), ("backInside", [e 304 (-1)]),
        ("atMin", [e 301 Int64.minValue, e 302 0, e 303 0, e 304 0]), ("pastMin", [e 302 (-1)])] do
      for r in rows do discard <| runT (ref.upsert (E := String) r)
      trace := recAgg s!"{label}Sum" (← runQ (ref.sumWhere edge cBal)) trace
      trace := recAgg s!"{label}Avg" (← runQ (ref.avgWhere edge cBal)) trace
    let gotEvents ← LanesTests.LiveStore.within 2000 do
      let hs := (← heard.get).toList
      return hs.any fun
        | .commit _ cs => cs.any fun ch => ch.meets (.key dbm_accounts.table.name [.int 101])
        | .lost _ => false
    stop
    let watchOk := match watched with
      | .ok (some a, v, spans) =>
        a == { a1 with balance := 120 } && v.xmax > 1 && spans == [Db.Span.key dbm_accounts.table.name [.int 101]]
      | _ => false
    let eventsOk := gotEvents && ((← heard.get).toList.head? matches some (.lost _))
    return (trace, watchOk && eventsOk)

  let liveTables := [dbm_accounts.table.name]
  -- A. Memory store initialized via Migration.ofOps
  let memStore ← Memory.Database.new (migrations := migs)
  let memAnn := memStore.announcements
  let (memTrace, memLiveOk) ← runWorkload
    (fun q => do ((memStore.store _ _).query "query" (← Moment.read) q).block)
    (fun t => do ((memStore.store _ _ liveTables).txn "txn" (← Moment.read) t).block)
    (fun r => memStore.runRawQuery r)
    (fun q => do ((memStore.store _ _ liveTables).watch "watch" (← Moment.read) q).block)
    memAnn

  -- B. SQLite :memory: store
  let sqMemStore ← Sqlite.Database.open ":memory:"
  let sqMemProbs ← (sqMemStore.prepareSchema ParityDb.schema).block
  let sqMemAnn := sqMemStore.announcements
  let (sqMemTrace, sqMemLiveOk) ← runWorkload
    (fun q => do ((sqMemStore.store _ _).query "query" (← Moment.read) q).block)
    (fun t => do ((sqMemStore.store _ _ liveTables).txn "txn" (← Moment.read) t).block)
    (fun r => (sqMemStore.runRawQuery r).block)
    (fun q => do ((sqMemStore.store _ _ liveTables).watch "watch" (← Moment.read) q).block)
    sqMemAnn

  -- C. File-backed SQLite store initialized via openMigrations (Migration.ofOps!)
  let sqFilePath ← LanesTests.Sqlite.Store.tempFile "dbm_parity.db"
  let sqFileStore ← Sqlite.Database.openMigrations sqFilePath migs
  let sqFileProbs ← (sqFileStore.prepareSchema ParityDb.schema).block
  let sqFileAnn := sqFileStore.announcements
  let (sqFileTrace, sqFileLiveOk) ← runWorkload
    (fun q => do ((sqFileStore.store _ _).query "query" (← Moment.read) q).block)
    (fun t => do ((sqFileStore.store _ _ liveTables).txn "txn" (← Moment.read) t).block)
    (fun r => (sqFileStore.runRawQuery r).block)
    (fun q => do ((sqFileStore.store _ _ liveTables).watch "watch" (← Moment.read) q).block)
    sqFileAnn

  return [
    ("dbm parity: SQLite :memory: matches Memory identically across CRUD, WhereClause, SetClause, OrderBy (NULLS), KeysetCursor, RETURNING, AggFn, both, freshId, typed abort, RawQuery, Moment",
      sqMemProbs.isEmpty && sqMemTrace == memTrace && memTrace.length > 35
        && memTrace.contains s!"atMaxSum:{reprStr Int64.maxValue}" && memTrace.contains "pastMaxSum:failed"
        && memTrace.contains s!"backInsideSum:{reprStr Int64.maxValue}" && memTrace.contains "pastMinAvg:failed"),
    ("dbm parity: SQLite file (via Migration.ofOps) matches Memory identically across all DbM operations",
      sqFileProbs.isEmpty && sqFileTrace == memTrace),
    ("dbm parity: live announcements and watchQuery succeed on Memory, SQLite :memory:, and SQLite file",
      memLiveOk && sqMemLiveOk && sqFileLiveOk) ]

def live : IO (List (String × Bool)) := do
  -- 1. Memory baseline
  let memDb ← Memory.Database.new
  let .ok () ← memDb.declareSchema ParityItemsDb.schema
    | return [("store parity: memory starts", false)]
  let memTrace ← runScript (fun q => do ((memDb.store _ _).txn "txn" (← Moment.read) (parityTxn q)).block)

  -- 2. SQLite in-memory + file-backed parity
  let sqMem ← Sqlite.Database.open ":memory:"
  unless (← (sqMem.prepareSchema ParityItemsDb.schema).block).isEmpty do
    return [("store parity: sqlite :memory: starts", false)]
  let sqMemTrace ← runScript (fun q => do ((sqMem.store _ _).txn "txn" (← Moment.read) (parityTxn q)).block)

  let sqPath ← LanesTests.Sqlite.Store.tempFile "parity.db"
  let sqFile ← Sqlite.Database.open sqPath [("0001_parity.sql", sqliteMigration parity_items.table)]
  unless (← (sqFile.prepareSchema ParityItemsDb.schema).block).isEmpty do
    return [("store parity: sqlite file starts", false)]
  let sqFileTrace ← runScript (fun q => do ((sqFile.store _ _).txn "txn" (← Moment.read) (parityTxn q)).block)

  -- 3. SQLite IO hardening checks: missing secondary index refused, unterminated /* rejected
  let noIdxPath ← LanesTests.Sqlite.Store.tempFile "parity_noidx.db"
  let tableOnlySql := (Lanes.Sqlite.Sql.create parity_items.table).head! ++ ";\n"
  let noIdxDb ← Sqlite.Database.open noIdxPath [("0001_table_only.sql", tableOnlySql)]
  let missingIdxRefused := (← (noIdxDb.prepareSchema ParityItemsDb.schema).block).length == 2

  let rawSess ← Sqlite.Session.open ":memory:" 0
  let commentRejected ← match ← rawSess.exec (.statement { sql := "SELECT 1; /* unterminated" }) with
    | .error msg _ => pure (msg.contains "unterminated")
    | .rows _ => pure false

  -- 4. S3 Credentials token file refresh
  let tokPath ← LanesTests.Sqlite.Store.tempFile "eks_token"
  IO.FS.writeFile tokPath "token-v1\n"
  let ep : Lanes.Http.Client.Call := { host := "127.0.0.1", port := 80, request := { method := .get, path := ["v1"] } }
  let src0 : Lanes.S3.Imds.Source := .container ep none
  let r1 ← Lanes.S3.Credentials.refreshSource src0 (some tokPath)
  IO.FS.writeFile tokPath "token-v2\n"
  let r2 ← Lanes.S3.Credentials.refreshSource src0 (some tokPath)
  IO.FS.removeFile tokPath
  let r3 ← Lanes.S3.Credentials.refreshSource src0 (some tokPath)
  let tokenRefreshOk :=
    (match r1 with | .ok (.container _ (some t)) => t.reveal == "token-v1" | _ => false)
    && (match r2 with | .ok (.container _ (some t)) => t.reveal == "token-v2" | _ => false)
    && (match r3 with | .error _ => true | .ok _ => false)

  -- 5. Cross-store DbM / SqlOp / MigrationOp / live announcements parity (Memory ≡ SQLite :memory: ≡ SQLite file)
  let dbmResults ← dbmParityLive

  let base : List (String × Bool) := [
    ("store parity: SQLite :memory: matches Memory across all store operations",
      sqMemTrace == memTrace && memTrace.length == parityScript.length),
    ("store parity: SQLite file matches Memory across all store operations",
      sqFileTrace == memTrace),
    ("sqlite hardening: file missing secondary/unique indexes is refused at start",
      missingIdxRefused),
    ("sqlite hardening: unterminated /* comment is rejected by sqlite_prepare",
      commentRejected),
    ("s3 hardening: Credentials.refreshSource re-reads rotated token file and errors when missing",
      tokenRefreshOk) ] ++ dbmResults

  -- 6. PostgreSQL parity (when LANES_POSTGRES is configured)
  match ← LanesTests.PostgresLive.server with
  | none =>
    return base ++ (← Lanes.Testing.skip "store parity postgres" .postgres)
  | some (host, port) =>
    let cfg := LanesTests.PostgresLive.config host port "lanes_trust" none
    let seq : Lanes.Postgres.Sql.Sequence := { name := "parity_items_ids", block := 64 }
    let mig : String × String :=
      ("0001_parity_items.sql",
        postgresMigration parity_items.table ++ seq.create.sql ++ ";\n")
    let errs ← (Lanes.Postgres.Database.once cfg
      (Lanes.Postgres.Typed.reset [parity_items.table] [mig.1] [seq])).block
    unless errs.isEmpty do
      return base ++ [("store parity: PostgreSQL reset", false)]
    let pgDb ← Lanes.Postgres.Database.open {
      pool := ← Lanes.Postgres.Pool.new cfg { max := 2 }
      migrations := [mig]
      source := some (⟨seq⟩ : Lanes.Postgres.Typed.Source) }
    unless (← (pgDb.prepareSchema ParityItemsDb.schema).block).isEmpty do
      pgDb.close.block
      return base ++ [("store parity: PostgreSQL starts", false)]
    let pgTrace ← runScript (fun q => do ((pgDb.store _ _).txn "txn" (← Moment.read) (parityTxn q)).block)
    pgDb.close.block
    return base ++ [
      ("store parity: PostgreSQL matches Memory across all store operations",
        pgTrace == memTrace) ]

end LanesTests.StoreParity
