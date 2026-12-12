/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import LanesTests.PostgresLive
import LanesTests.LiveServe
import Lanes.Testing.Unstored

/-! The store's side of live routes on a real PostgreSQL: a live query's snapshot, a commit's one row of changes, which a reader hears at a snapshot that a later read is at least and an earlier one is not, nothing for a table not named live, the row past its bound naming tables only, and the reader's decisions. -/

namespace LanesTests.PostgresLiveStore

open scoped Lanes.Testing.VacuousDb

open Lanes Lanes.Db Lanes.Db.Sql Lanes.Postgres Lanes.Http Std.Async LanesTests.PostgresLive

local instance {S E : Type} [Db.DbState S] : Lanes.CmdKind (Db.TxnM S E) where
  cmdKind _ := "txn"

lanes_data structure PgNoteRow where
  id : Int64
  body : String
  deriving DecidableEq, Repr
  table lanes_notes key id
    index lanes_notes_by_body on body

lanes_data structure PgSecretRow where
  id : Int64
  body : String
  deriving DecidableEq, Repr
  table lanes_secrets key id

lanes_data schema PgLiveDb where
  notes : lanes_notes
  secrets : lanes_secrets

def notes : TableCodec Int64 (Int64 × String) where
  table := lanes_notes.table
  toRow p := [.int p.1, .text p.2]
  ofRow | [.int i, .text b] => some (i, b) | _ => none
  ofRow_toRow _ := rfl
  toRow_of_ofRow {r v} h := by split at h <;> cases h; rfl
  encodeKey i := [.int i]
  decodeKey | [.int i] => some i | _ => none
  keyOf p := p.1
  decodeKey_encodeKey _ := rfl
  encodeKey_decodeKey {r k} h := by cases r with | nil => cases h | cons v rs => cases v <;> cases rs <;> simp_all
  encodeKey_keyOf _ := rfl

def secrets : TableCodec Int64 (Int64 × String) where
  table := lanes_secrets.table
  toRow p := [.int p.1, .text p.2]
  ofRow | [.int i, .text b] => some (i, b) | _ => none
  ofRow_toRow _ := rfl
  toRow_of_ofRow {r v} h := by split at h <;> cases h; rfl
  encodeKey i := [.int i]
  decodeKey | [.int i] => some i | _ => none
  keyOf p := p.1
  decodeKey_encodeKey _ := rfl
  encodeKey_decodeKey {r k} h := by cases r with | nil => cases h | cons v rs => cases v <;> cases rs <;> simp_all
  encodeKey_keyOf _ := rfl

def readQ (id : Int64) : QueryM PgLiveDb String (Option PgNoteRow) :=
  PgLiveDb.notesRef.get id

def writeTxn (id : Int64) (body : String) : TxnM PgLiveDb String Unit :=
  discard <| PgLiveDb.notesRef.upsert { id, body }

def manyTxn (n : Nat) : TxnM PgLiveDb String Unit := do
  for k in List.range n do
    discard <| PgLiveDb.notesRef.upsert
      { id := Int64.ofNat (1000 + k), body := String.ofList (List.replicate 200 'x') ++ toString k }

def hideTxn (id : Int64) : TxnM PgLiveDb String Unit :=
  discard <| PgLiveDb.secretsRef.upsert { id, body := "x" }

def migration : String × String :=
  ("0001_lanes_notes.sql",
    "CREATE TABLE lanes_notes (id bigint NOT NULL PRIMARY KEY, body text COLLATE \"C\" NOT NULL);\n"
    ++ "CREATE INDEX lanes_notes_lanes_notes_by_body ON lanes_notes (body);\n"
    ++ "CREATE TABLE lanes_secrets (id bigint NOT NULL PRIMARY KEY, body text COLLATE \"C\" NOT NULL);\n")

def router : Router PgLiveDb String (TxnM PgLiveDb String) :=
  (Router.empty (S := PgLiveDb) (E := String) (Cmd := TxnM PgLiveDb String)).mount
    ({ endpoints := [
        Endpoint.writeGet "write" (Route.get ("write" /> .slug)) .anon
          (some { csrf := false, securityHeaders := false })
          (fun n () _ () => do
            match ← RouteM.runCmd (writeTxn (Int64.ofNat n.text.toNat!) "loop") with
            | .ok () => return .text "ok"
            | .aborted e | .unknown e => return .text e 500
            | .failed e => return .text e.describe 500)] } :
      SubRouter PgLiveDb String (TxnM PgLiveDb String) Unit)

def within (ms : Nat) (p : IO Bool) : IO Bool := do
  for _ in [0:ms / 10] do
    if ← p then return true
    IO.sleep 10
  p

def live : IO (List (String × Bool)) := do
  let some (host, port) ← server | return ← Lanes.Testing.skip "postgres live store" .postgres
  let cfg := config host port "lanes_trust" none
  let errors ← (Database.once cfg (Postgres.reset PgLiveDb.schema [migration.1])).block
  unless errors.isEmpty do return [(s!"postgres live store: reset: {errors}", false)]
  let liveTables := [notes.table.name]
  let db ← Database.open { pool := ← Pool.new cfg, migrations := [migration] }
  let prepErrs ← (db.prepareSchema PgLiveDb.schema liveTables).block
  unless prepErrs.isEmpty do return [(s!"postgres live store: prepareSchema: {prepErrs}", false)]
  let ann := db.announcements
  let heard ← IO.mkRef (#[] : Array Heard)
  let stop ← ann.listen fun h => heard.modify (·.push h)
  let listening ← within 5000 do return (← heard.get).size ≥ 1
  let before ← ((db.store _ _ liveTables).watch "watch" (← Moment.read) (readQ 1)).block
  discard <| ((db.store _ _ liveTables).txn "write" (← Moment.read) (writeTxn 1 "a")).block
  let one ← within 5000 do return (← heard.get).size ≥ 2
  let after ← ((db.store _ _ liveTables).watch "watch" (← Moment.read) (readQ 1)).block
  discard <| ((db.store _ _ liveTables).txn "hide" (← Moment.read) (hideTxn 1)).block
  discard <| ((db.store _ _ liveTables).txn "many" (← Moment.read) (manyTxn 60)).block
  let many ← within 5000 do return (← heard.get).size ≥ 3
  IO.sleep 300
  let srv ← Http.serve
    (Site.serve router (db.store PgLiveDb String liveTables) id
      (opts := { live := { keys := [⟨0, Hmac.Key.of LanesTests.LiveServe.key⟩] }
                 announcements := some ann }))
    { port := 0, cores := 1 }
  let at_ := srv.port
  let r ← Http.Client.fetch at_ { method := .get, path := ["write", "7"] }
  let onLoop ← within 5000 do return (← heard.get).size ≥ 4
  srv.stop.block
  stop
  -- Verify the per-core loop driver periodically prunes `lanes_announced` to `announced_max`.
  let dbPrune ← Database.open { pool := ← Pool.new cfg, migrations := [migration], live := { announced_max := 5 } }
  let prunePrep ← (dbPrune.prepareSchema PgLiveDb.schema liveTables).block
  unless prunePrep.isEmpty do return [(s!"postgres live store: prune prepareSchema: {prunePrep}", false)]
  let pruneSrv ← Http.serve
    (Site.serve router (dbPrune.store PgLiveDb String liveTables) id
      (opts := { live := { keys := [⟨0, Hmac.Key.of LanesTests.LiveServe.key⟩] }
                 announcements := some dbPrune.announcements }))
    { port := 0, cores := 1 }
  let prunePort := pruneSrv.port
  for k in [0:2 * Live.pruneEvery 5 + 5] do
    discard <| Http.Client.fetch prunePort { method := .get, path := ["write", toString (100 + k)] }
  -- A write that finds a prune in flight begins none, so write on until one has pruned.
  let written ← IO.mkRef (0 : Nat)
  let pruned ← within 5000 do
    let k ← written.modifyGet fun k => (k, k + 1)
    discard <| Http.Client.fetch prunePort { method := .get, path := ["write", toString (200 + k)] }
    match ← (dbPrune.exec { sql := s!"SELECT count(*)::text FROM {Live.table}" }).block with
    | some [[some txt]] => return txt.toNat?.any (· ≤ 5)
    | _ => return false
  pruneSrv.stop.block
  db.close.block
  dbPrune.close.block
  let looped : Option Heard := (← heard.get)[3]?
  let hs := (← heard.get).extract 0 3
  let h0 : Option Heard := hs[0]?
  let h1 : Option Heard := hs[1]?
  let h2 : Option Heard := hs[2]?
  let versionOf : Outcome String (Option PgNoteRow × Version × List Span) → Option Version
    | .ok (_, v, _) => some v
    | .aborted _ | .failed _ | .unknown _ => none
  let seen := match h1 with | some (.commit v _) => some v | _ => none
  return [
    ("postgres live store: a listener hears lost with a snapshot first", listening && h0 matches some (.lost _)),
    ("postgres live store: a write to a live table is heard once, with its changes",
      one && match h1 with
        | some (.commit _ cs) => cs == [Change.ofRow notes.table [.int 1, .text "a"], Change.ofKey notes.table [.int 1]]
        | _ => false),
    ("postgres live store: a live query's snapshot from after the commit is at least the one it was "
      ++ "heard at, and one from before is not",
      match seen, versionOf before, versionOf after with
      | some k, some v0, some v1 => !v0.atLeast k && v1.atLeast k && v1.atLeast v0 && !v0.atLeast v1
      | _, _, _ => false),
    ("postgres live store: a write to a table no live query reads is not announced, and one whose changes "
      ++ s!"pass {Live.changes_max} bytes names its table only",
      many && match h2 with
        | some (.commit _ cs) => cs == [{ table := "lanes_notes", cells := [] }]
        | _ => false),
    ("postgres live store: a write served by the driver on a core's loop is announced too",
      r.status == 200 && onLoop && match looped with
        | some (.commit _ cs) => cs == [Change.ofRow notes.table [.int 7, .text "loop"], Change.ofKey notes.table [.int 7]]
        | _ => false),
    ("postgres live store: the per-core loop driver periodically prunes lanes_announced to announced_max",
      pruned)]

/-- The reader on a real PostgreSQL, with bounds small enough to reach: a read past `rows_max`
rows hears `lost`, one within it each commit's changes, and rows a snapshot `keep_ms` old saw go. -/
def reader_live : IO (List (String × Bool)) := do
  let some (host, port) ← server | return ← Lanes.Testing.skip "postgres live reader" .postgres
  let cfg := config host port "lanes_trust" none
  let errors ← (Database.once cfg (Postgres.reset PgLiveDb.schema [migration.1])).block
  unless errors.isEmpty do return [(s!"postgres live reader: reset: {errors}", false)]
  let liveTables := [notes.table.name]
  let db ← Database.open { pool := ← Pool.new cfg, migrations := [migration]
                           live := { poll_ms := 300, keep_ms := 1200, rows_max := 2 } }
  let prepErrs ← (db.prepareSchema PgLiveDb.schema liveTables).block
  unless prepErrs.isEmpty do return [(s!"postgres live reader: prepareSchema: {prepErrs}", false)]
  discard <| db.exec { sql := s!"DELETE FROM {Live.table}" } |>.block
  let ann := db.announcements
  let heard ← IO.mkRef (#[] : Array Heard)
  let stop ← ann.listen fun h => heard.modify (·.push h)
  let started ← within 3000 do return (← heard.get).size ≥ 1
  IO.sleep 350
  for k in [0:3] do discard <| ((db.store _ _ liveTables).txn "write" (← Moment.read) (writeTxn (Int64.ofNat (20 + k)) "r")).block
  let over ← within 3000 do return (← heard.get).size ≥ 2
  IO.sleep 350
  discard <| ((db.store _ _ liveTables).txn "write" (← Moment.read) (writeTxn 30 "s")).block
  let one ← within 3000 do return (← heard.get).size ≥ 3
  IO.sleep 2800
  let left ← db.exec { sql := s!"SELECT count(*)::text FROM {Live.table}" } |>.block
  stop
  db.close.block
  let hs : List Heard := (← heard.get).toList
  let h1 : Option Heard := hs[1]?
  let h2 : Option Heard := hs[2]?
  return [
    ("postgres live reader: a read past rows_max rows hears lost",
      started && over && h1 matches some (.lost _)),
    ("postgres live reader: a read within rows_max hears the changes of the commits it newly sees",
      one && match h2 with
        | some (.commit _ cs) => cs == [Change.ofRow notes.table [.int 30, .text "s"], Change.ofKey notes.table [.int 30]]
        | _ => false),
    ("postgres live reader: rows a snapshot keep_ms old saw are let go",
      left == some [[some "0"]])]

/-- `Live.pruneExcess` on a real PostgreSQL does to the table what `Live.pruneExcessModel` says:
`old` rows below the snapshot's `xmin` and `ahead` rows far above it, pruned to `keep`. -/
def prune_live : IO (List (String × Bool)) := do
  let some (host, port) ← server | return ← Lanes.Testing.skip "postgres live prune" .postgres
  let cfg := config host port "lanes_trust" none
  let errors ← (Database.once cfg (Postgres.reset PgLiveDb.schema [migration.1])).block
  unless errors.isEmpty do return [(s!"postgres live prune: reset: {errors}", false)]
  let db ← Database.open { pool := ← Pool.new cfg, migrations := [migration] }
  let prepErrs ← (db.prepareSchema PgLiveDb.schema [notes.table.name]).block
  unless prepErrs.isEmpty do return [(s!"postgres live prune: prepareSchema: {prepErrs}", false)]
  let byXid (rows : List Live.AnnouncedRow) := rows.mergeSort fun a b => a.xid ≤ b.xid
  let table : IO (Option (List Live.AnnouncedRow)) := do
    let rows ← db.exec { sql := s!"SELECT xid::text, changes FROM {Live.table}" } |>.block
    return rows.bind fun rows => rows.mapM fun
      | [some xid, some changes] => xid.toNat?.map fun xid => { xid, changes }
      | _ => none
  let xmin ← db.exec { sql := "SELECT pg_snapshot_xmin(pg_current_snapshot())::text" } |>.block
  let some xmin := (match xmin with | some [[some x]] => x.toNat? | _ => none)
    | return [("postgres live prune: the snapshot's xmin is read", false)]
  let mut results := []
  for (keep, old, ahead) in [(4, 3, 1), (2, 4, 0), (2, 3, 2), (1, 1, 3), (2, 0, 4), (0, 2, 0), (3, 3, 0)] do
    let xids := (List.range old).map (3 + ·) ++ (List.range ahead).map (xmin + 2 ^ 40 + ·)
    discard <| db.exec { sql := s!"DELETE FROM {Live.table}" } |>.block
    discard <| db.exec { sql := s!"INSERT INTO {Live.table} (xid, changes) VALUES "
      ++ ", ".intercalate (xids.map fun x => s!"('{x}'::xid8, 'v1:t')") } |>.block
    let before ← table
    discard <| db.exec (Live.pruneExcess keep) |>.block
    let after ← table
    let ok := match before, after with
      | some before, some after =>
        let cur := ((after.find? (!before.contains ·)).map (·.xid)).getD 0
        before.length == xids.length
          && byXid after == byXid (Live.pruneExcessModel keep xmin cur before)
      | _, _ => false
    results := results ++
      [(s!"postgres live prune: {old} rows below xmin and {ahead} above, kept to {keep}, are left as the model says", ok)]
  -- A row another transaction holds (here a prepared one, which outlives its connection) is
  -- skipped, not waited for: the prune ends while the lock is held and leaves what the model
  -- says with that row held.
  let hold := "lanes_prune_hold"
  discard <| db.exec { sql := s!"ROLLBACK PREPARED '{hold}'" } |>.block
  discard <| db.exec { sql := s!"DELETE FROM {Live.table}" } |>.block
  discard <| db.exec { sql := s!"INSERT INTO {Live.table} (xid, changes) VALUES \
    ('3'::xid8, 'v1:t'), ('4'::xid8, 'v1:t'), ('5'::xid8, 'v1:t'), ('6'::xid8, 'v1:t')" } |>.block
  let held := db.script do
    let began ← Script.exec (.begin .readCommitted)
    let locked ← Script.statement { sql := s!"SELECT xid FROM {Live.table} WHERE xid = '3'::xid8 FOR UPDATE" }
    let prepared ← Script.statement { sql := s!"PREPARE TRANSACTION '{hold}'" }
    return (Sql.rowsOf began).isSome && (Sql.rowsOf locked).isSome && (Sql.rowsOf prepared).isSome
  let held := match ← held.block with | Outcome.ok b => b | _ => false
  let before ← table
  let task ← (db.exec (Live.pruneExcess 2)).asTask
  let mut ended := false
  for _ in [0:500] do
    if ← IO.hasFinished task then ended := true; break
    IO.sleep 10
  let after ← table
  discard <| db.exec { sql := s!"ROLLBACK PREPARED '{hold}'" } |>.block
  discard <| IO.wait task
  let skipped := match before, after with
    | some before, some after =>
      let cur := ((after.find? (!before.contains ·)).map (·.xid)).getD 0
      byXid after == byXid (Live.pruneExcessModel 2 xmin cur before (·.xid == 3))
        && after.any (·.xid == 3) && !after.any (·.xid == 4)
    | _, _ => false
  results := results ++
    [("postgres live prune: a row another transaction holds is skipped, not waited for", held && ended && skipped)]
  db.close.block
  return results

def tricky : List Change :=
  [{ table := "t", cells := [some (.int (-5)), some (.text "a|b;c 汉 '"), none, some .null,
      some (.bool true), some (.bool false), some (.bytes ⟨#[0, 255, 124]⟩)] },
   { table := "u", cells := [] }]

/-- What a `LiveStage` attempt announces before its `COMMIT`, given `replies` in turn. -/
def announced (iso : Isolation) (liveTables : List String) :
    LiveStage.Step .write PgLiveDb String Unit → List Reply → Option String
  | .send (.statement st) (.announce ..), _ => some ((st.params[0]?.join).getD st.sql)
  | .send _ stage, r :: rest => announced iso liveTables (stage.next iso {} liveTables true false r) rest
  | _, _ => none

def attempt (t : TxnM PgLiveDb String Unit) (replies : List Reply) (isolation : Isolation := .serializable) :
    Option String :=
  announced isolation [notes.table.name] (LiveStage.begin isolation {} [notes.table.name] t) replies

def found (cells : List String) : Reply := .rows { rows := [cells.map some] }

def empty : Reply := .rows { rows := [] }

def noteRow (id : Int64) (body : String) : PgNoteRow := { id, body }

def readThenWrite (write : TxnM PgLiveDb String Unit) : TxnM PgLiveDb String Unit := do
  discard <| PgLiveDb.notesRef.get 1
  write

def cfg : Live.Reader.Config := { keep_ms := 1000, rows_max := 2, told_max := 8 }

def at0 : Version := { xmin := 10, xmax := 12, xip := [10] }
def at1 : Version := { xmin := 12, xmax := 14 }

def note (k : Nat) : Change := { table := "t", cells := [some (.int (Int64.ofNat k))] }

/-- The reader after its first read, at 0 ms. -/
def first : Live.Reader := (Live.Reader.step cfg {} 0 (some (at0, []))).1

def same (a b : Live.Reader × List Heard × Option Statement) : Bool :=
  a.1.last == b.1.last && a.1.mark == b.1.mark && a.2.1 == b.2.1 && a.2.2 == b.2.2

def reader : List (String × Bool) :=
  [("postgres live: a reader's first read hears lost at its snapshot, and marks it to let rows go",
      same (Live.Reader.step cfg {} 0 (some (at0, []))) ({ last := some (at0, 0), mark := some (at0, 0) }, [.lost at0], none)),
    ("postgres live: a read within half of keep_ms hears its rows' changes at its snapshot, and one with none hears nothing",
      (Live.Reader.step cfg first 500 (some (at1, [Live.changes [note 1], Live.changes [note 2]]))).2.1
          == [.commit at1 [note 1, note 2]]
        && (Live.Reader.step cfg first 500 (some (at1, []))).2.1 == []),
    ("postgres live: a read past half of keep_ms, past rows_max rows, or with a row that does not read hears lost",
      (Live.Reader.step cfg first 501 (some (at1, []))).2.1 == [.lost at1]
        && (Live.Reader.step cfg first 100 (some (at1, ["t|1", "t|2", "t|3"]))).2.1 == [.lost at1]
        && (Live.Reader.step cfg first 100 (some (at1, ["t|q"]))).2.1 == [.lost at1]),
    ("postgres live: changes past told_max bytes are told as their tables",
      (Live.Reader.step cfg first 100 (some (at1, [Live.changes [note 1, note 2, note 3]]))).2.1
        == [.commit at1 [{ table := "t", cells := [] }]]),
    ("postgres live: a read that failed changes nothing",
      same (Live.Reader.step cfg first 100 none) (first, [], none)),
    ("postgres live: rows below a snapshot keep_ms old are let go, and the mark moves to the read's",
      (Live.Reader.step cfg first 999 (some (at1, []))).2.2 == none
        && same (Live.Reader.step cfg first 1000 (some (at1, [])))
          ({ last := some (at1, 1000), mark := some (at1, 1000) }, [.lost at1], some (Live.Reader.prune at0))
        && (Live.Reader.prune at0).params == [some "12", some "10:12:10"]),
    ("postgres live: a stalled read uses finished_ms for freshness and mark, and began_ms for pruning",
      let slowFirst := (Live.Reader.step cfg {} 0 (some (at0, [])) (finished_ms := 200)).1
      (Live.Reader.step cfg first 400 (some (at1, [])) (finished_ms := 501)).2.1 == [.lost at1]
        && (Live.Reader.step cfg slowFirst 1199 (some (at1, [])) (finished_ms := 1250)).2.2 == none
        && (Live.Reader.step cfg slowFirst 1200 (some (at1, [])) (finished_ms := 1250)).2.2
          == some (Live.Reader.prune at0)),
    ("postgres live: a read after the first takes the rows its last snapshot did not see, past xmin, at most rows_max + 1",
      (Live.Reader.read cfg first).params == [some "10", some "10:12:10"]
        && ((Live.Reader.read cfg first).sql.splitOn "LIMIT 3").length == 2),
    ("postgres live: a read's rows are its snapshot and each row's changes",
      Live.Reader.rows? [[some "12:14:", none], [none, some "t|1"], [none, some "t|2"]] == some (at1, ["t|1", "t|2"])
        && Live.Reader.rows? [[some "12:14:", none]] == some (at1, [])
        && Live.Reader.rows? [[some "12:14:", none], [some "12:14:", some "t|1"]] == some (at1, [Live.unread])
        && Live.Reader.rows? [[some "x", none]] == none && Live.Reader.rows? [] == none)]

def tests : List (String × Bool) :=
  [("postgres live: an update names the row before when the attempt read it, by its key or a scan, "
      ++ "or wrote it, and its key alone when it did neither; a delete names the row it returned",
      let t := notes.table
      let one := found ["1"]
      let read := found ["1", "a"]
      let delRet := found ["1", "a"]
      let r1a : Row := [.int 1, .text "a"]
      let r1b : Row := [.int 1, .text "b"]
      let r2c : Row := [.int 2, .text "c"]
      attempt (readThenWrite (discard <| PgLiveDb.notesRef.replace (noteRow 1 "b"))) [read, one]
          == some (Live.changes [.ofRow t r1b, .ofRow t r1a])
        && attempt (do discard <| PgLiveDb.notesRef.scanWhere (lanes_notes.col.body.eq "a") (limit := 10)
                       discard <| PgLiveDb.notesRef.delete 1)
            [read, delRet] == some (Live.changes [.ofRow t r1a])
        && attempt (readThenWrite do discard <| PgLiveDb.notesRef.upsert (noteRow 2 "c")
                                     discard <| PgLiveDb.notesRef.delete 1)
            [read, one, delRet]
            == some (Live.changes [.ofRow t r2c, .ofKey t [.int 2], .ofRow t r1a])
        && attempt (do discard <| PgLiveDb.notesRef.insert (noteRow 1 "bad")
                       discard <| PgLiveDb.notesRef.delete 1)
            [empty, delRet] == some (Live.changes [.ofRow t r1a])
        && attempt (do discard <| PgLiveDb.secretsRef.get 1; discard <| PgLiveDb.notesRef.delete 1)
            [read, delRet] == some (Live.changes [.ofRow t r1a])
        && attempt (discard <| PgLiveDb.notesRef.replace (noteRow 1 "b")) [one]
            == some (Live.changes [.ofRow t r1b, .ofKey t [.int 1]])),
    ("postgres live: a row reads back as its changes, whatever their text, and requires the v1: version prefix",
      (Live.changes tricky).startsWith Live.changesVersion
        && Live.changes? (Live.changes tricky) == some tricky
        && Live.changes? Live.changesVersion == some []
        && Live.changes? "" == none && Live.changes? "t|i1" == none
        && Live.changes? "v2:t|i1" == none && Live.changes? "v1:t|q" == none),
    ("postgres live: changes past the payload's bound are written as their tables, each once",
      let big := (List.range 100).map fun k => ({ table := "t", cells := [some (.text (String.ofList (List.replicate 100 'x') ++ toString k))] } : Change)
      Live.changes big == Live.changesVersion ++ "t" && (Live.changes big).utf8ByteSize ≤ Live.changes_max),
    ("postgres live: changes whose tables alone pass the bound are written so that they read as a loss",
      let wide := (List.range 100).map fun k => ({ table := String.ofList (List.replicate 100 'x') ++ toString k, cells := [] } : Change)
      Live.changes wide == Live.unread && Live.changes? (Live.changes wide) == none),
    ("postgres live: a snapshot reads as PostgreSQL writes it, and one out of order does not",
      Http.Live.version? "10:15:11,13" == some { xmin := 10, xmax := 15, xip := [11, 13] }
        && Http.Live.version? "10:10:" == some { xmin := 10, xmax := 10 }
        && Http.Live.version? "10:15:16" == none && Http.Live.version? "15:10:" == none && Http.Live.version? "10:15" == none),
    ("postgres live: a snapshot sees what committed below xmin and between, not what was in progress, "
      ++ "and is at least another exactly when it sees all the other saw",
      let v : Version := { xmin := 10, xmax := 15, xip := [11, 13] }
      v.sees 9 && v.sees 12 && !v.sees 11 && !v.sees 15
        && v.atLeast { xmin := 10, xmax := 12, xip := [11] } && !v.atLeast { xmin := 12, xmax := 12 }
        && ({ xmin := 14, xmax := 16, xip := [15] } : Version).atLeast v
        && !v.atLeast { xmin := 10, xmax := 17, xip := [11, 13, 15] }),
    ("postgres live: an announcement is made only of changes to live tables",
      Live.announcement ["u"] [{ table := "t", cells := [] }] == none
        && (Live.announcement ["t"] [{ table := "t", cells := [] }]).isSome),
    ("postgres live: excess-row pruning bounds lanes_announced periodically when no listener runs",
      let rCfg : Live.Reader.Config := { announced_max := 500 }
      let st := Live.pruneExcess rCfg.announced_max
      st.prepare && st.params == [some "500"]
        && (st.sql.splitOn "OFFSET $1::bigint LIMIT 1").length == 2
        && (st.sql.splitOn "pg_snapshot_xmin(pg_current_snapshot())").length > 1
        && (st.sql.splitOn "pg_current_xact_id()").length > 1
        && (st.sql.splitOn Live.unread).length > 1
        && (st.sql.splitOn "FOR UPDATE SKIP LOCKED").length == 2
        && ((Live.Reader.prune at0).sql.splitOn "FOR UPDATE SKIP LOCKED").length == 2
        && ({} : Live.Reader.Config).announced_max == Live.announced_max
        && Live.pruneEvery Live.announced_max == 4096 && Live.pruneEvery 0 == 1),
    ("postgres live: an instance's cores begin one excess prune at a time, every pruneEvery writes",
      let every := 3
      let step (acc : List Bool × Live.Pruner) (_ : Nat) :=
        let (b, p) := acc.2.wrote every
        (acc.1 ++ [b], p)
      -- Idle: the third write begins a prune; while it is in flight no write begins another.
      let (began, inFlight) := (List.range 7).foldl step ([], .idle 0)
      -- Finished after more than `every` writes: the next write begins one at once.
      let (next, _) := (inFlight.finished).wrote every
      began == [false, false, true, false, false, false, false]
        && inFlight == .pruning every && next),
    ("postgres live: pruneExcessModel preserves in-progress xids and emits unread tombstone on drop",
      let rows : List Live.AnnouncedRow :=
        [{ xid := 10, changes := "v1:t|i1" }, { xid := 11, changes := "v1:t|i2" },
         { xid := 20, changes := "v1:t|i3" }, { xid := 25, changes := "v1:t|i4" }]
      let kept := Live.pruneExcessModel 4 15 30 rows
      let pruned := Live.pruneExcessModel 2 15 30 rows
      let vSlow : Version := { xmin := 15, xmax := 22, xip := [15] }
      let scanned := (pruned.filter fun r => !vSlow.sees r.xid).map (·.changes)
      kept == rows
        && pruned.any (·.xid == 20) && pruned.any (·.xid == 25)
        && !pruned.any (·.xid == 10)
        && pruned.any (fun r => r.xid == 30 && r.changes == Live.unread)
        && Live.Reader.heard cfg first 100 at1 scanned == [.lost at1])] ++ reader

def serveMigration : String × String :=
  ("0001_lanes_live_notes.sql",
    "CREATE TABLE lanes_live_notes (id bigint NOT NULL PRIMARY KEY, body text COLLATE \"C\" NOT NULL);\n")

/-- End-to-end PostgreSQL 16 verification of Track F2:
1. `DbM` `watchQuery` + write `runTxn` announcing to `lanes_announced`.
2. Real on-loop `Site.serve` + `Postgres.Database.store` with `offload_max := 0`
   (zero offload threads for DB `.query`, `.watch`, and `.txn` routes), verifying `.ok`,
   `.aborted` (422), live SSE invalidation on `DbM` write, and Gate `504` `CancelRequest`. -/
def onLoopRouterAndDbMLive : IO (List (String × Bool)) := do
  let some (host, port) ← server | return ← Lanes.Testing.skip "postgres dbm live & on-loop serve" .postgres
  let cfg := config host port "lanes_trust" none
  let errors ← (Database.once cfg (Postgres.reset PgLiveDb.schema [migration.1])).block
  unless errors.isEmpty do return [(s!"postgres dbm on-loop: reset: {errors}", false)]
  let db ← Database.open {
    pool := ← Pool.new cfg (policy := { max := 2, waiting_max := 16 })
    migrations := [migration]
    live := { poll_ms := 30 } }
  let prepErrs ← (db.prepareSchema PgLiveDb.schema [notes.table.name]).block
  unless prepErrs.isEmpty do return [(s!"postgres dbm on-loop: prepareSchema: {prepErrs}", false)]
  let getNote (k : Int64) : QueryM Schema String (Option (Int64 × String)) :=
    DbM.read (.vacuous {
      sql := .get notes.table [.int k]
      decode := fun
        | .row (some r) => .ok (notes.ofRow r)
        | .row none => .ok none
        | _ => .error "expected row"
      eval := fun _ => none }) .pure
  let putNote (k : Int64) (body : String) : TxnM Schema String Bool :=
    DbM.write rfl (.vacuous {
      sql := .upsert notes.table (notes.toRow (k, body))
      decode := fun | .bool b => .ok b | _ => .error "expected bool"
      eval := fun s => (true, s) }) .pure
  -- 1. Direct DbM watchQuery + runTxn -> lanes_announced -> listen
  let heard ← IO.mkRef (#[] : Array Heard)
  let stopListen ← db.listen fun h => heard.modify (·.push h)
  let listReady ← within 5000 do return (← heard.get).size ≥ 1
  let wBefore ← ((db.store _ _ [notes.table.name]).watch "watch" (← Moment.read) (getNote 1)).block
  let wRes ← ((db.store _ _ [notes.table.name]).txn "write" (← Moment.read) (putNote 1 "dbm-live")).block
  let heardWrite ← within 5000 do return (← heard.get).size ≥ 2
  let wAfter ← ((db.store _ _ [notes.table.name]).watch "watch" (← Moment.read) (getNote 1)).block
  stopListen
  let h1 : Option Heard := (← heard.get)[1]?
  let dbmLiveOk :=
    listReady && heardWrite && (wRes matches .ok true)
      && match h1, wBefore, wAfter with
        | some (.commit commitVer cs), .ok (none, v0, sp0), .ok (some (1, "dbm-live"), v1, _) =>
          !v0.atLeast commitVer && v1.atLeast commitVer
            && sp0 == [.key notes.table.name [.int 1]]
            && cs == [Change.ofRow notes.table [.int 1, .text "dbm-live"], Change.ofKey notes.table [.int 1]]
        | _, _, _ => false
  -- 2. Real on-loop Site.serve + Postgres.Database.store with offload_max := 0
  let slowTable : Table := { name := "lanes_slow", key := 1, columns := [{ name := "id", ty := .int }] }
  let locker ← Oracle.Service.Wire.connect host port
  discard <| locker.sql s!"CREATE TABLE IF NOT EXISTS {slowTable.name} (id bigint PRIMARY KEY)"
  let sub : SubRouter Schema String (TxnM Schema String) Unit := {
    endpoints := [
      Endpoint.write "put" (.post ("put" /> .int64)) .anon (some { csrf := false, securityHeaders := false })
        fun k () ctx () => do
          let body := ctx.request.text?.getD ""
          let res ← RouteM.runCmd (putNote k body)
          return res.toResponse (fun _ => Response.text "ok" 201) (fun e => Response.text e 400),
      Endpoint.read "get" (.get ("get" /> .int64)) .anon (some { csrf := false, securityHeaders := false })
        fun k () _ () => do
          let res ← RouteM.runQuery (getNote k)
          return res.toResponse (fun v => Response.text (v.map (·.2) |>.getD "none")) (fun e => Response.text e 400),
      Endpoint.writeGet "abort" (.get (.seg "abort")) .anon (some { csrf := false, securityHeaders := false })
        fun () () _ () => do
          let res ← RouteM.runCmd (show TxnM Schema String Unit from DbM.abort "domain-boom")
          return res.toResponse (fun () => Response.text "never")
            (fun e => Response.text s!"aborted:{e}" 422),
      Endpoint.read "live" (.get ("live" /> .int64)) .anon (some { csrf := false, securityHeaders := false })
        fun k () _ () => do
          let (res, tok?) ← RouteM.runLiveQuery (getNote k) s!"/live/{k.toInt}"
          return res.toResponse (fun v =>
            let resp := Response.text (v.map (·.2) |>.getD "none")
            match tok?.bind (·.token) with
            | some t => resp.withHeader Live.tokenHeader t
            | none => resp) (fun e => Response.text e 400),
      Endpoint.read "slow" (.get (.seg "slow")) .anon (some { csrf := false, securityHeaders := false })
        fun () () _ () => do
          let lockedQ : QueryM Schema String Unit :=
            DbM.read (.vacuous {
              sql := .get slowTable [.int 1]
              decode := fun | .row _ => .ok () | _ => .error "expected row"
              eval := fun _ => () }) .pure
          let res ← RouteM.runQuery lockedQ
          return res.toResponse (fun _ => Response.text "slept") (fun e => Response.text e 400)
    ]
  }
  let effRouter : Router Schema String (TxnM Schema String) := { endpoints := sub.mount }
  let liveOpts : Live.Options := { keys := [⟨0, Hmac.Key.of LanesTests.LiveServe.key⟩], recheck_ms := 600000 }
  let srv ← Http.serve
    (Site.serve effRouter (db.store Schema String [notes.table.name]) id
      (opts := { live := liveOpts, announcements := some db.announcements }))
    { port := 0, cores := 1, offload_max := 0, gate := { requestTimeout_ms := 300 }, poll_ms := 20 }
  let p := srv.port
  try
    IO.sleep 300
    let rPut ← Http.Client.fetch p { method := .post, path := ["put", "42"], body := "on-loop-pg".toUTF8 }
    let rGet ← Http.Client.fetch p { method := .get, path := ["get", "42"] }
    let rAbort ← Http.Client.fetch p { method := .get, path := ["abort"] }
    -- Live SSE via Router.runLiveQuery + Postgres DbM watchQuery + lanes_announced
    let rLive ← Http.Client.fetch p { method := .get, path := ["live", "42"] }
    let liveTok := (rLive.header? Live.tokenHeader).getD ""
    let wroteLive ← IO.mkRef false
    let sseEvents ← if liveTok.isEmpty then pure [] else
      LanesTests.LiveServe.subWatch p [liveTok]
        (fun es => !(LanesTests.LiveServe.named "changed" es).isEmpty)
        (timeout_ms := 5000) fun e => do
          if e.event == some "watching" && !(← wroteLive.get) then
            wroteLive.set true
            discard <| Http.Client.fetch p { method := .post, path := ["put", "42"], body := "updated-pg".toUTF8 }
    -- Gate 504 timeout fires CancelRequest on a read waiting for a table lock another connection holds
    discard <| locker.sql "BEGIN"
    let locked ← locker.sql s!"LOCK TABLE {slowTable.name} IN ACCESS EXCLUSIVE MODE"
    let t0 ← IO.monoMsNow
    let rSlow ← Http.Client.fetch p { method := .get, path := ["slow"] }
    let slowElapsed := (← IO.monoMsNow) - t0
    let rAfterCancel ← Http.Client.fetch p { method := .get, path := ["get", "42"] }
    discard <| locker.sql "COMMIT"
    discard <| locker.sql s!"DROP TABLE {slowTable.name}"
    locker.close
    srv.stop.block
    (db.close).block
    return [
      ("postgres dbm live: watchQuery captures snapshot/spans and runTxn announces RETURNING changes to lanes_announced",
        dbmLiveOk),
      ("postgres Site.serve: on-loop Site.serve runs DbM .query/.txn/.watch with offload_max=0, preserves .aborted (422), and delivers live SSE invalidations",
        rPut.status == 201
          && rGet.status == 200 && String.fromUTF8? rGet.body == some "on-loop-pg"
          && rAbort.status == 422 && String.fromUTF8? rAbort.body == some "aborted:domain-boom"
          && !liveTok.isEmpty
          && sseEvents.any (·.event == some "changed")),
      (s!"postgres Site.serve: Gate 504 timeout cancels a read waiting for a lock via CancelRequest (elapsed={slowElapsed}ms)",
        (locked matches .rows _) && rSlow.status == 504 && slowElapsed < 3000
          && rAfterCancel.status == 200 && String.fromUTF8? rAfterCancel.body == some "updated-pg") ]
  catch e =>
    srv.stop.block
    (db.close).block
    locker.close
    throw e

/-- `LanesTests.LiveServe`'s tests over HTTP, on PostgreSQL. -/
def serve : IO (List (String × Bool)) := do
  let some (host, port) ← server | return ← Lanes.Testing.skip "postgres live serve" .postgres
  let cfg := config host port "lanes_trust" none
  let errors ← (Database.once cfg (Postgres.reset LanesTests.LiveServe.LiveNotesDb.schema [serveMigration.1])).block
  unless errors.isEmpty do return [(s!"postgres live serve: reset: {errors}", false)]
  let db ← Database.open { pool := ← Pool.new cfg, migrations := [serveMigration] }
  let liveTables := [LanesTests.LiveServe.notes.table.name]
  let prep ← (db.prepareSchema LanesTests.LiveServe.LiveNotesDb.schema liveTables).block
  unless prep.isEmpty do return [(s!"postgres live serve: prepareSchema: {prep}", false)]
  let base ← LanesTests.LiveServe.serving "postgres live serve" (db.store LanesTests.LiveServe.LiveNotesDb String liveTables) db.announcements 1500
  db.close.block
  let f2 ← onLoopRouterAndDbMLive
  return base ++ f2

end LanesTests.PostgresLiveStore
