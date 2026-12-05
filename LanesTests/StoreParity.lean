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

def parityHandler : Handler ParityReq ParityAns where
  txn
    | .insert item => .bool <$> parity_items.insert item
    | .update item => .bool <$> parity_items.update item
    | .upsert item => .bool <$> parity_items.upsert item
    | .get id => .opt <$> parity_items.key.get id
    | .getForUpdate id => .opt <$> parity_items.key.getForUpdate id
    | .getMany ids => .rows <$> parity_items.key.getMany ids
    | .delete id => .bool <$> parity_items.key.delete id
    | .scanAsc owner lo hi limit =>
      .rows <$> parity_items.scan {
        table := parity_items.table, index := some parity_items.byOwner
        eq := [.text owner]
        lower := lo.map fun v => { value := .int v, inclusive := true }
        upper := hi.map fun v => { value := .int v, inclusive := true }
        limit }
    | .scanDesc owner limit =>
      .rows <$> parity_items.scan {
        table := parity_items.table, index := some parity_items.byOwner
        eq := [.text owner], order := .desc, limit }
    | .lookupTag tag => .rows <$> parity_items.byTagKey.lookup tag 10
    | .countOwner owner =>
      .nat <$> Txn.count {
        table := parity_items.table, index := some parity_items.byOwner
        eq := [.text owner], limit := 1 }
    | .scanInOwners owners => .rows <$> parity_items.byOwnerKey.scanIn owners 10
    | .scanNotes owner =>
      .notes <$> parity_items.scanCol parity_items.col.note {
        table := parity_items.table, index := some parity_items.byOwner
        eq := [.text owner], limit := 10 }

def parityProgram : Program ParityReq ParityAns :=
  { schema := [parity_items.table], handler := parityHandler }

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

def runScript (call : ParityReq → IO (Result ParityAns)) : IO (List (Result ParityAns)) :=
  parityScript.mapM call

/-! ## `ordered = true` with `ids = 0` parity program -/

inductive OrderReq where
  | ordered
  | plain
  deriving DecidableEq, Repr

def orderHandler : Handler OrderReq Nat where
  ids := 0
  txnAt ctx
    | .ordered => pure ctx.order
    | .plain => pure ctx.order

def orderProgram : Program OrderReq Nat :=
  { schema := [], handler := orderHandler
    ordered := fun | .ordered => true | .plain => false }

def strictlyIncreasing : List Nat → Bool
  | [] | [_] => true
  | a :: b :: rest => a < b && strictlyIncreasing (b :: rest)

def checkOrderedZeroIds (call : OrderReq → IO (Result Nat)) : IO Bool := do
  let mut orders : List Nat := []
  for i in [0:10] do
    let req := if i % 2 == 0 then OrderReq.ordered else OrderReq.plain
    match ← call req with
    | .committed v =>
      if req == .ordered then orders := orders ++ [v]
    | .failed _ | .unknown => return false
  return orders.length == 5 && orders.all (· > 0) && strictlyIncreasing orders

/-! ## Pure service hardening checks -/

def postgresHardeningTests : List (String × Bool) :=
  let commitStage : Lanes.Postgres.Stage Unit := .commit ()
  let rbStage : Lanes.Postgres.Stage Unit := .rollback (.aborted "x")
  let annStage : Lanes.Postgres.Stage Unit := .announce ()
  let opStage : Lanes.Postgres.Stage Unit :=
    .op (.get parity_items.table [.int 1]) (fun _ => pure ()) (fun _ => none) [] none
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
  [ ("postgres: attemptError classifies IO failure during COMMIT as unknown",
      Lanes.Postgres.Typed.attemptError commitStage == .unknown),
    ("postgres: attemptError preserves prior outcome during ROLLBACK and returns dropped otherwise",
      Lanes.Postgres.Typed.attemptError rbStage == .aborted "x"
        && Lanes.Postgres.Typed.attemptError annStage == .dropped
        && Lanes.Postgres.Typed.attemptError opStage == .dropped),
    ("postgres: Hub.payload_max_bytes fits within PostgreSQL 8000-byte NOTIFY limit",
      Lanes.Postgres.Hub.payload_max_bytes == 7999),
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
  let inOp : Op := .scan {
    table := t, index := some parity_items.byOwner
    mem := some (0, [.text "a", .text "b"]), limit := 10 }
  let getOp : Op := .get t [.int 1]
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
      !(Lanes.Sqlite.Sql.statement inOp).prepare && (Lanes.Sqlite.Sql.statement getOp).prepare) ]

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

def live : IO (List (String × Bool)) := do
  -- 1. Memory baseline
  let memDb ← Memory.Database.new
  let .ok memCalls ← (Store.start memDb parityProgram).block
    | return [("store parity: memory starts", false)]
  let memTrace ← runScript (fun q => (memCalls.call q).block)
  let .ok memOrder ← (Store.start memDb orderProgram).block
    | return [("store parity: memory order starts", false)]
  let memOrderedOk ← checkOrderedZeroIds (fun q => (memOrder.call q).block)

  -- 2. SQLite in-memory + file-backed parity
  let sqMem ← Sqlite.Database.open ":memory:"
  let .ok sqMemCalls ← (Store.start sqMem parityProgram).block
    | return [("store parity: sqlite :memory: starts", false)]
  let sqMemTrace ← runScript (fun q => (sqMemCalls.call q).block)
  let .ok sqMemOrder ← (Store.start sqMem orderProgram).block
    | return [("store parity: sqlite order starts", false)]
  let sqOrderedOk ← checkOrderedZeroIds (fun q => (sqMemOrder.call q).block)

  let sqPath ← LanesTests.Sqlite.Store.tempFile "parity.db"
  let sqFile ← Sqlite.Database.open sqPath [("0001_parity.sql", sqliteMigration parity_items.table)]
  let .ok sqFileCalls ← (Store.start sqFile parityProgram).block
    | return [("store parity: sqlite file starts", false)]
  let sqFileTrace ← runScript (fun q => (sqFileCalls.call q).block)

  -- 3. SQLite IO hardening checks: missing secondary index refused, liveTables refused, unterminated /* rejected
  let noIdxPath ← LanesTests.Sqlite.Store.tempFile "parity_noidx.db"
  let tableOnlySql := (Lanes.Sqlite.Sql.create parity_items.table).head! ++ ";\n"
  let noIdxDb ← Sqlite.Database.open noIdxPath [("0001_table_only.sql", tableOnlySql)]
  let missingIdxRefused ← match ← (Store.start noIdxDb parityProgram).block with
    | .error probs => pure (probs.length == 2)
    | .ok _ => pure false

  let liveProg : Program ParityReq ParityAns :=
    { parityProgram with liveTables := [parity_items.table.name] }
  let liveStartRefused ← match ← (Store.start sqMem liveProg).block with
    | .error probs => pure (!probs.isEmpty)
    | .ok _ => pure false
  let liveLoopsRefused := match Http.WebStore.loops sqMem liveProg with
    | .error probs => !probs.isEmpty
    | .ok _ => false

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

  let base : List (String × Bool) := [
    ("store parity: SQLite :memory: matches Memory across all store operations",
      sqMemTrace == memTrace && memTrace.length == parityScript.length),
    ("store parity: SQLite file matches Memory across all store operations",
      sqFileTrace == memTrace),
    ("store parity: ordered=true with ids=0 draws strictly increasing order keys on Memory and SQLite",
      memOrderedOk && sqOrderedOk),
    ("sqlite hardening: file missing secondary/unique indexes is refused at start",
      missingIdxRefused),
    ("sqlite hardening: program declaring liveTables is refused by start and loops",
      liveStartRefused && liveLoopsRefused),
    ("sqlite hardening: unterminated /* comment is rejected by sqlite_prepare",
      commentRejected),
    ("s3 hardening: Credentials.refreshSource re-reads rotated token file and errors when missing",
      tokenRefreshOk) ]

  -- 5. PostgreSQL parity (when LANES_POSTGRES is configured)
  match ← LanesTests.PostgresLive.server with
  | none =>
    return base ++ (← Lanes.Testing.skip "store parity postgres" .postgres)
  | some (host, port) =>
    let cfg := LanesTests.PostgresLive.config host port "lanes_trust" none
    let seq : Lanes.Postgres.Sql.Sequence := { name := "parity_items_ids", block := 64 }
    let mig : String × String :=
      ("0001_parity_items.sql",
        postgresMigration parity_items.table ++ seq.create.sql ++ ";\n")
    let errs ← (Lanes.Postgres.Typed.reset cfg [parity_items.table] [mig.1] [seq]).block
    unless errs.isEmpty do
      return base ++ [("store parity: PostgreSQL reset", false)]
    let pgDb : Lanes.Postgres.Database := {
      pool := ← Lanes.Postgres.Pool.new cfg { max := 2 }
      migrations := [mig]
      source := some (← Lanes.Postgres.Typed.Source.new seq) }
    let .ok pgCalls ← (Store.start pgDb parityProgram).block
      | return base ++ [("store parity: PostgreSQL starts", false)]
    let pgTrace ← runScript (fun q => (pgCalls.call q).block)
    let .ok pgOrder ← (Store.start pgDb orderProgram).block
      | return base ++ [("store parity: PostgreSQL order starts", false)]
    let pgOrderedOk ← checkOrderedZeroIds (fun q => (pgOrder.call q).block)
    return base ++ [
      ("store parity: PostgreSQL matches Memory across all store operations",
        pgTrace == memTrace),
      ("store parity: ordered=true with ids=0 draws strictly increasing order keys on PostgreSQL",
        pgOrderedOk) ]

end LanesTests.StoreParity
