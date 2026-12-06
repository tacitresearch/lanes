/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import LanesTests.PostgresLive
import LanesTests.LiveServe

/-! The store's side of live routes on a real PostgreSQL: a live query's snapshot, a commit's one row of changes, which a reader hears at a snapshot that a later read is at least and an earlier one is not, nothing for a table not named live, the row past its bound naming tables only, and the reader's decisions. -/

namespace LanesTests.PostgresLiveStore

open Lanes Lanes.Db Lanes.Postgres Lanes.Http Std.Async LanesTests.PostgresLive

def byBody : Index := { name := "lanes_notes_by_body", columns := [1] }

def notes : TableOf (Int64 × String) where
  table := { name := "lanes_notes", key := 1, indexes := [byBody]
             columns := [{ name := "id", ty := .int }, { name := "body", ty := .text }] }
  toRow p := [.int p.1, .text p.2]
  ofRow | [.int i, .text b] => some (i, b) | _ => none
  ofRow_toRow _ := rfl

def secrets : TableOf (Int64 × String) where
  table := { name := "lanes_secrets", key := 1, columns := [{ name := "id", ty := .int }, { name := "body", ty := .text }] }
  toRow p := [.int p.1, .text p.2]
  ofRow | [.int i, .text b] => some (i, b) | _ => none
  ofRow_toRow _ := rfl

inductive Req where
  | write (id : Int64) (body : String)
  | many (n : Nat)
  | hide (id : Int64)
  | read (id : Int64)
  | look (id : Int64)
  deriving DecidableEq

def readQ (id : Int64) : Query (Option (Int64 × String)) := notes.query.get [.int id]

def handler : Handler Req (Option (Int64 × String)) where
  txn
    | .write id body => do discard <| notes.upsert (id, body); return none
    | .many n => do
      for k in List.range n do discard <| notes.upsert (Int64.ofNat (1000 + k), String.ofList (List.replicate 200 'x') ++ toString k)
      return none
    | .hide id => do discard <| secrets.upsert (id, "x"); return none
    | .read id => (readQ id).txn
    | .look id => (readQ id).txn

def program : Program Req (Option (Int64 × String)) :=
  { schema := [notes.table, secrets.table], handler
    queries := fun | .read id | .look id => some ⟨readQ id, fun _ => rfl⟩ | .write .. | .many _ | .hide _ => none
    live := fun | .read _ => true | .write .. | .many _ | .hide _ | .look _ => false
    liveTables := ["lanes_notes"] }

def migration : String × String :=
  ("0001_lanes_notes.sql",
    "CREATE TABLE lanes_notes (id bigint NOT NULL PRIMARY KEY, body text COLLATE \"C\" NOT NULL);\n"
    ++ "CREATE INDEX lanes_notes_by_body ON lanes_notes (body);\n"
    ++ "CREATE TABLE lanes_secrets (id bigint NOT NULL PRIMARY KEY, body text COLLATE \"C\" NOT NULL);\n")

def router : Router Unit Req (Option (Int64 × String)) :=
  { endpoints := [
      Endpoint.txn (.get ("write" /> .slug)) (fun n _ =>
        .ok (.write (Int64.ofNat n.text.toNat!) "loop", fun _ => .text "ok"))
        (policy := { csrf := false, securityHeaders := false })] }

def within (ms : Nat) (p : IO Bool) : IO Bool := do
  for _ in [0:ms / 10] do
    if ← p then return true
    IO.sleep 10
  p

def live : IO (List (String × Bool)) := do
  let some (host, port) ← server | return ← Lanes.Testing.skip "postgres live store" .postgres
  let cfg := config host port "lanes_trust" none
  let errors ← (Typed.reset cfg program.schema [migration.1] []).block
  unless errors.isEmpty do return [(s!"postgres live store: reset: {errors}", false)]
  let db : Database := { pool := ← Pool.new cfg, migrations := [migration] }
  let .ok calls ← (Store.start db program).block | return [("postgres live store: the program starts", false)]
  let some watch := calls.watch | return [("postgres live store: the store watches", false)]
  let some ann := Store.announcements db | return [("postgres live store: the store announces", false)]
  let heard ← IO.mkRef (#[] : Array Heard)
  let stop ← ann.listen fun h => heard.modify (·.push h)
  let listening ← within 5000 do return (← heard.get).size ≥ 1
  let before ← (watch (.read 1)).block
  discard <| (calls.call (.write 1 "a")).block
  let one ← within 5000 do return (← heard.get).size ≥ 2
  let after ← (watch (.read 1)).block
  discard <| (calls.call (.hide 1)).block
  discard <| (calls.call (.many 60)).block
  let many ← within 5000 do return (← heard.get).size ≥ 3
  IO.sleep 300
  let .ok started ← (Http.start db program).block | return [("postgres live store: started on loops", false)]
  let server ← Http.serve (.router started router (opts := { live := { keys := [⟨0, Hmac.Key.of LanesTests.LiveServe.key⟩] } })) { port := 0, cores := 1 }
  let at_ := server.port
  let r ← Http.Client.fetch at_ { method := .get, path := ["write", "7"] }
  let onLoop ← within 5000 do return (← heard.get).size ≥ 4
  server.stop.block
  stop
  -- Verify the per-core loop driver periodically prunes `lanes_announced` to `announced_max`.
  let dbPrune : Database := { pool := ← Pool.new cfg, migrations := [migration], live := { announced_max := 5 } }
  let .ok startedPrune ← (Http.start dbPrune program).block
    | return [("postgres live store: prune program starts", false)]
  let pruneSrv ← Http.serve (.router startedPrune router
      (opts := { live := { keys := [⟨0, Hmac.Key.of LanesTests.LiveServe.key⟩] } })) { port := 0, cores := 1 }
  let prunePort := pruneSrv.port
  for k in [0:Live.pruneInterval] do
    discard <| Http.Client.fetch prunePort { method := .get, path := ["write", toString (100 + k)] }
  let pruned ← within 5000 do
    match ← (dbPrune.exec { sql := s!"SELECT count(*)::text FROM {Live.table}" }).block with
    | some [[some txt]] => return txt.toNat?.any (· ≤ 5)
    | _ => return false
  pruneSrv.stop.block
  let looped : Option Heard := (← heard.get)[3]?
  let hs := (← heard.get).extract 0 3
  let h0 : Option Heard := hs[0]?
  let h1 : Option Heard := hs[1]?
  let h2 : Option Heard := hs[2]?
  let versionOf : Result (Option (Int64 × String) × Version × List Span) → Option Version
    | .committed (_, v, _) => some v
    | .failed _ | .unknown => none
  let unwatched ← (watch (.look 1)).block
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
    ("postgres live store: a query its program does not name live is not watched",
      match unwatched with | .failed (.aborted _) => true | _ => false),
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
  let errors ← (Typed.reset cfg program.schema [migration.1] []).block
  unless errors.isEmpty do return [(s!"postgres live reader: reset: {errors}", false)]
  let db : Database := { pool := ← Pool.new cfg, migrations := [migration]
                         live := { poll_ms := 300, keep_ms := 1200, rows_max := 2 } }
  let .ok calls ← (Store.start db program).block | return [("postgres live reader: the program starts", false)]
  discard <| db.exec { sql := s!"DELETE FROM {Live.table}" } |>.block
  let some ann := Store.announcements db | return [("postgres live reader: the store announces", false)]
  let heard ← IO.mkRef (#[] : Array Heard)
  let stop ← ann.listen fun h => heard.modify (·.push h)
  let started ← within 3000 do return (← heard.get).size ≥ 1
  IO.sleep 350
  for k in [0:3] do discard <| (calls.call (.write (Int64.ofNat (20 + k)) "r")).block
  let over ← within 3000 do return (← heard.get).size ≥ 2
  IO.sleep 350
  discard <| (calls.call (.write 30 "s")).block
  let one ← within 3000 do return (← heard.get).size ≥ 3
  IO.sleep 2800
  let left ← db.exec { sql := s!"SELECT count(*)::text FROM {Live.table}" } |>.block
  stop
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

def tricky : List Change :=
  [{ table := "t", cells := [some (.int (-5)), some (.text "a|b;c 汉 '"), none, some .null,
      some (.bool true), some (.bool false), some (.bytes ⟨#[0, 255, 124]⟩)] },
   { table := "u", cells := [] }]

/-- What an attempt announces before its `COMMIT`, given `replies` in turn. -/
def announced : Stage.Next Unit → List Reply → Option String
  | .send (.statement st) (.announce _), _ => some st.sql
  | .send _ stage, r :: rest => announced (stage.next r) rest
  | _, _ => none

def attempt (t : Txn Unit) (replies : List Reply) (isolation : Isolation := .serializable) : Option String :=
  announced (Stage.begin isolation t fun cs => some { sql := Live.changes cs }) replies

def found (cells : List String) : Reply := .rows { rows := [cells.map some] }

def empty : Reply := .rows { rows := [] }

def noteRow (id : Int64) (body : String) : Row := [.int id, .text body]

def readThenWrite (write : Txn Unit) : Txn Unit := do
  discard <| Txn.get notes.table [.int 1]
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
  [("postgres live: an update or a delete names the row before when the attempt read it, by its key "
      ++ "or a scan, or wrote it, and its key alone when it did neither or under READ COMMITTED",
      let t := notes.table
      let u := secrets.table
      let one := found ["1"]
      let read := found ["1", "a"]
      attempt (readThenWrite (discard <| Txn.update t (noteRow 1 "b"))) [read, one]
          == some (Live.changes [.ofRow t (noteRow 1 "b"), .ofRow t (noteRow 1 "a")])
        && attempt (readThenWrite (discard <| Txn.update t (noteRow 1 "b"))) [read, one] .readCommitted
            == some (Live.changes [.ofRow t (noteRow 1 "b"), .ofKey t [.int 1]])
        && attempt (do discard <| Txn.lookup t byBody [.text "a"] 10; discard <| Txn.delete t [.int 1])
            [read, one] == some (Live.changes [.ofRow t (noteRow 1 "a")])
        && attempt (readThenWrite do discard <| Txn.upsert t (noteRow 2 "c"); discard <| Txn.delete t [.int 1])
            [read, one, one]
            == some (Live.changes [.ofRow t (noteRow 2 "c"), .ofKey t [.int 2], .ofRow t (noteRow 1 "a")])
        && attempt (readThenWrite do discard <| Txn.upsert t (noteRow 1 "b"); discard <| Txn.delete t [.int 1])
            [read, one, one]
            == some (Live.changes [.ofRow t (noteRow 1 "b"), .ofRow t (noteRow 1 "a"), .ofRow t (noteRow 1 "b")])
        && attempt (do
              discard <| Txn.insert t (noteRow 1 "a")
              discard <| Txn.update t (noteRow 1 "b")
              discard <| Txn.delete t [.int 1]) [one, one, one]
            == some (Live.changes [.ofRow t (noteRow 1 "a"), .ofRow t (noteRow 1 "b"),
              .ofRow t (noteRow 1 "a"), .ofRow t (noteRow 1 "b")])
        && attempt (do discard <| Txn.insert t (noteRow 1 "bad"); discard <| Txn.delete t [.int 1])
            [empty, one] == some (Live.changes [.ofKey t [.int 1]])
        && attempt (do discard <| Txn.get u [.int 1]; discard <| Txn.delete t [.int 1])
            [read, one] == some (Live.changes [.ofKey t [.int 1]])
        && attempt (discard <| Txn.update t (noteRow 1 "b")) [one]
            == some (Live.changes [.ofRow t (noteRow 1 "b"), .ofKey t [.int 1]])),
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
      let driverBoundCheck : Typed.Driver Unit Unit → Bool := fun d => d.announced_max == Live.announced_max
      let _ := driverBoundCheck
      st.prepare && st.params == [some "500"]
        && (st.sql.splitOn "OFFSET $1::bigint LIMIT 1").length == 2
        && (st.sql.splitOn "pg_snapshot_xmin(pg_current_snapshot())").length > 1
        && (st.sql.splitOn "pg_current_xact_id()").length > 1
        && (st.sql.splitOn Live.unread).length > 1
        && ({} : Live.Reader.Config).announced_max == Live.announced_max
        && !Live.shouldPrune 0 && !Live.shouldPrune 1
        && Live.shouldPrune Live.pruneInterval && Live.shouldPrune (2 * Live.pruneInterval)),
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
2. Real on-loop `App.serveEffect` + `Postgres.Database.effectBackendTxnM` with `offload_max := 0`
   (zero offload threads for DB `.query`, `.liveQuery`, and `.txn` routes), verifying `.ok`,
   `.aborted` (422), live SSE invalidation on `DbM` write, and Gate `504` `CancelRequest`. -/
def onLoopEffectAndDbMLive : IO (List (String × Bool)) := do
  let some (host, port) ← server | return ← Lanes.Testing.skip "postgres dbm live & on-loop serveEffect" .postgres
  let cfg := config host port "lanes_trust" none
  let errors ← (Typed.reset cfg program.schema [migration.1] []).block
  unless errors.isEmpty do return [(s!"postgres dbm on-loop: reset: {errors}", false)]
  let db : Database := {
    pool := ← Pool.new cfg (policy := { max := 2, waiting_max := 16 })
    migrations := [migration]
    live := { poll_ms := 30 } }
  let prepErrs ← (db.prepareSchema program.schema [notes.table.name]).block
  unless prepErrs.isEmpty do return [(s!"postgres dbm on-loop: prepareSchema: {prepErrs}", false)]
  let getNote (k : Int64) : QueryM Schema (Option (Int64 × String)) :=
    DbM.read {
      sql := .get notes.table [.int k]
      decode := fun
        | .row (some r) => .ok (notes.ofRow r)
        | .row none => .ok none
        | _ => .error "expected row"
      eval := fun _ => none } .pure
  let putNote (k : Int64) (body : String) : TxnM Schema Bool :=
    DbM.write rfl {
      sql := .upsert notes.table (notes.toRow (k, body))
      decode := fun | .bool b => .ok b | _ => .error "expected bool"
      eval := fun s => (true, s) } .pure
  -- 1. Direct DbM watchQuery + runTxn -> lanes_announced -> listen
  let heard ← IO.mkRef (#[] : Array Heard)
  let stopListen ← db.listen fun h => heard.modify (·.push h)
  let listReady ← within 5000 do return (← heard.get).size ≥ 1
  let wBefore ← (db.watchQuery (getNote 1) [notes.table.name]).block
  let wRes ← (db.runTxn (putNote 1 "dbm-live") "write" [notes.table.name]).block
  let heardWrite ← within 5000 do return (← heard.get).size ≥ 2
  let wAfter ← (db.watchQuery (getNote 1) [notes.table.name]).block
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
  -- 2. Real on-loop App.serveEffect + Postgres.Database.effectBackendTxnM with offload_max := 0
  let sub : Effect.SubRouter (QueryM Schema) (TxnM Schema) Unit := {
    endpoints := [
      Effect.Endpoint.eff "put" (.post ("put" /> .int64)) { csrf := false, securityHeaders := false }
        fun k () ctx => do
          let body := ctx.request.text?.getD ""
          let res ← Effect.RouteEff.runTxn (putNote k body)
          return res.toResponse (fun _ => Response.text "ok" 201) (fun e => Response.text e 400),
      Effect.Endpoint.eff "get" (.get ("get" /> .int64)) { csrf := false, securityHeaders := false }
        fun k () _ => do
          let res ← Effect.RouteEff.runQuery (getNote k)
          return res.toResponse (fun v => Response.text (v.map (·.2) |>.getD "none")) (fun e => Response.text e 400),
      Effect.Endpoint.eff "abort" (.get (.seg "abort")) { csrf := false, securityHeaders := false }
        fun () () _ => do
          let res ← Effect.RouteEff.runTxn (show TxnM Schema Unit from DbM.abort "domain-boom")
          return res.toResponse (fun () => Response.text "never")
            (fun e => Response.text s!"aborted:{e}" 422),
      Effect.Endpoint.eff "live" (.get ("live" /> .int64)) { csrf := false, securityHeaders := false }
        fun k () _ => do
          let (res, tok?) ← Effect.RouteEff.runLiveQuery (getNote k) s!"/live/{k.toInt}"
          return res.toResponse (fun v =>
            let resp := Response.text (v.map (·.2) |>.getD "none")
            match tok?.bind (·.token) with
            | some t => resp.withHeader Live.tokenHeader t
            | none => resp) (fun e => Response.text e 400),
      Effect.Endpoint.eff "slow" (.get (.seg "slow")) { csrf := false, securityHeaders := false }
        fun () () _ => do
          let sleepQ : QueryM Schema (List Row) :=
            DbM.read {
              sql := .rawRead [] "SELECT pg_sleep(5)::text" []
              decode := fun | .rows rs => .ok rs | _ => .error "expected rows"
              eval := fun _ => [] } .pure
          let res ← Effect.RouteEff.runQuery sleepQ
          return res.toResponse (fun _ => Response.text "slept") (fun e => Response.text e 400)
    ]
  }
  let effRouter : Effect.EffectRouter (QueryM Schema) (TxnM Schema) := { endpoints := sub.mount }
  let liveOpts : Live.Options := { keys := [⟨0, Hmac.Key.of LanesTests.LiveServe.key⟩], recheck_ms := 600000 }
  let srv ← Http.serve
    (App.serveEffect effRouter (db.effectBackendTxnM Schema [notes.table.name])
      { live := liveOpts, announcements := Store.announcements db })
    { port := 0, cores := 1, offload_max := 0, gate := { requestTimeout_ms := 300 }, poll_ms := 20 }
  let p := srv.port
  try
    IO.sleep 300
    let rPut ← Http.Client.fetch p { method := .post, path := ["put", "42"], body := "on-loop-pg".toUTF8 }
    let rGet ← Http.Client.fetch p { method := .get, path := ["get", "42"] }
    let rAbort ← Http.Client.fetch p { method := .get, path := ["abort"] }
    -- Live SSE via EffectRouter.runLiveQuery + Postgres DbM watchQuery + lanes_announced
    let rLive ← Http.Client.fetch p { method := .get, path := ["live", "42"] }
    let liveTok := (rLive.header? Live.tokenHeader).getD ""
    let wroteLive ← IO.mkRef false
    let sseEvents ← if liveTok.isEmpty then pure [] else
      LanesTests.LiveServe.stream p [liveTok]
        (fun es => !(LanesTests.LiveServe.named "changed" es).isEmpty)
        (timeout_ms := 5000) fun e => do
          if e.event == some "watching" && !(← wroteLive.get) then
            wroteLive.set true
            discard <| Http.Client.fetch p { method := .post, path := ["put", "42"], body := "updated-pg".toUTF8 }
    -- Gate 504 timeout fires CancelRequest on slow pg_sleep(5) query
    let t0 ← IO.monoMsNow
    let rSlow ← Http.Client.fetch p { method := .get, path := ["slow"] }
    let slowElapsed := (← IO.monoMsNow) - t0
    let rAfterCancel ← Http.Client.fetch p { method := .get, path := ["get", "42"] }
    srv.stop.block
    (db.close).block
    return [
      ("postgres dbm live: watchQuery captures snapshot/spans and runTxn announces RETURNING changes to lanes_announced",
        dbmLiveOk),
      ("postgres effectRouter: on-loop App.serveEffect runs DbM .query/.txn/.liveQuery with offload_max=0, preserves .aborted (422), and delivers live SSE invalidations",
        rPut.status == 201
          && rGet.status == 200 && String.fromUTF8? rGet.body == some "on-loop-pg"
          && rAbort.status == 422 && String.fromUTF8? rAbort.body == some "aborted:domain-boom"
          && !liveTok.isEmpty
          && sseEvents.any (·.event == some "changed")),
      (s!"postgres effectRouter: Gate 504 timeout cancels slow pg_sleep(5) query via CancelRequest (elapsed={slowElapsed}ms)",
        rSlow.status == 504 && slowElapsed < 3000
          && rAfterCancel.status == 200 && String.fromUTF8? rAfterCancel.body == some "updated-pg") ]
  catch e =>
    srv.stop.block
    (db.close).block
    throw e

/-- `LanesTests.LiveServe`'s tests over HTTP, on PostgreSQL. -/
def serve : IO (List (String × Bool)) := do
  let some (host, port) ← server | return ← Lanes.Testing.skip "postgres live serve" .postgres
  let cfg := config host port "lanes_trust" none
  let errors ← (Typed.reset cfg LanesTests.LiveServe.program.schema [serveMigration.1] []).block
  unless errors.isEmpty do return [(s!"postgres live serve: reset: {errors}", false)]
  let base ← LanesTests.LiveServe.serving "postgres live serve" ({ pool := ← Pool.new cfg, migrations := [serveMigration] } : Database) 1500
  let f2 ← onLoopEffectAndDbMLive
  return base ++ f2

end LanesTests.PostgresLiveStore
