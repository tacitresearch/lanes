/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Tests.PostgresLive
import Tests.LiveServe

/-! The store's side of live routes on a real PostgreSQL: a live query's snapshot, a commit's one notification with its transaction id and changes, which a later snapshot sees and an earlier one does not, no notification for a table not named live, and the payload past its bound naming tables only. -/

namespace Tests.PostgresLiveStore

open Lanes Lanes.Db Lanes.Postgres Lanes.Http Std.Async Tests.PostgresLive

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

def bridge : Http.Bridge (Relay.sig Req (Option (Int64 × String))) where
  decode id request :=
    match request.path with
    | ["write", n] => .ok (.request id (.write (Int64.ofNat n.toNat!) "loop"))
    | _ => .error (.text "not found\n" 404)
  encode
    | .answered id _ => some (id, .text "ok")
    | .failed id => some (id, .text "failed" 503)
    | .unknown id => some (id, .text "unknown" 504)
    | .call _ => none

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
  let server ← Http.serve (.store started bridge { live := { keys := [⟨0, Hmac.Key.of Tests.LiveServe.key⟩] } }) { port := 0, cores := 1 }
  let some at_ := server.port | return [("postgres live store: served on loops", false)]
  let r ← Http.Client.fetch at_ { method := .get, path := ["write", "7"] }
  let onLoop ← within 5000 do return (← heard.get).size ≥ 4
  server.stop.block
  stop
  let looped : Option Heard := (← heard.get)[3]?
  let hs := (← heard.get).extract 0 3
  let h0 : Option Heard := hs[0]?
  let h1 : Option Heard := hs[1]?
  let h2 : Option Heard := hs[2]?
  let versionOf : Result (Option (Int64 × String) × Version × List Span) → Option Version
    | .committed (_, v, _) => some v
    | .failed _ | .unknown => none
  let unwatched ← (watch (.look 1)).block
  let xid := match h1 with | some (.commit k _) => some k | _ => none
  return [
    ("postgres live store: a listener hears lost with a snapshot first", listening && h0 matches some (.lost _)),
    ("postgres live store: a write to a live table is heard once, with its transaction id and its changes",
      one && match h1 with
        | some (.commit _ cs) => cs == [Change.ofRow notes.table [.int 1, .text "a"], Change.ofKey notes.table [.int 1]]
        | _ => false),
    ("postgres live store: a live query's snapshot from after the commit sees its transaction, and one "
      ++ "from before does not",
      match xid, versionOf before, versionOf after with
      | some k, some v0, some v1 => !v0.sees k && v1.sees k && v1.atLeast v0 && !v0.atLeast v1
      | _, _, _ => false),
    ("postgres live store: a write to a table no live query reads is not announced, and one whose changes "
      ++ s!"pass {Live.payload_max} bytes names its table only",
      many && match h2 with
        | some (.commit _ cs) => cs == [{ table := "lanes_notes", cells := [] }]
        | _ => false),
    ("postgres live store: a query its program does not name live is not watched",
      match unwatched with | .failed (.aborted _) => true | _ => false),
    ("postgres live store: a write served by the driver on a core's loop is announced too",
      r.status == 200 && onLoop && match looped with
        | some (.commit _ cs) => cs == [Change.ofRow notes.table [.int 7, .text "loop"], Change.ofKey notes.table [.int 7]]
        | _ => false)]

def tricky : List Change :=
  [{ table := "t", cells := [some (.int (-5)), some (.text "a|b;c 汉 '"), none, some .null,
      some (.bool true), some (.bool false), some (.bytes ⟨#[0, 255, 124]⟩)] },
   { table := "u", cells := [] }]

/-- What an attempt of `t` announces before its `COMMIT`, given `replies` in turn. -/
def announced (t : Txn Unit) : Stage.Next Unit → List Reply → Option String
  | .send (.statement st) (.announce _), _ => some st.sql
  | .send _ stage, r :: rest => announced t (stage.next r) rest
  | _, _ => none

def attempt (t : Txn Unit) (replies : List Reply) : Option String :=
  announced t (Stage.begin .serializable t fun cs => some { sql := Live.changes cs }) replies

def found (cells : List String) : Reply := .rows { rows := [cells.map some] }

def note (id : Int64) (body : String) : Row := [.int id, .text body]

def readThenWrite (write : Txn Unit) : Txn Unit := do
  discard <| Txn.get notes.table [.int 1]
  write

def tests : List (String × Bool) :=
  [("postgres live: an update or a delete names the row before when the attempt read it, by its key "
      ++ "or a scan, or wrote it, and its key alone when it did neither",
      let t := notes.table
      let one := found ["1"]
      let read := found ["1", "a"]
      attempt (readThenWrite (discard <| Txn.update t (note 1 "b"))) [read, one]
          == some (Live.changes [.ofRow t (note 1 "b"), .ofRow t (note 1 "a")])
        && attempt (do discard <| Txn.lookup t byBody [.text "a"] 10; discard <| Txn.delete t [.int 1])
            [read, one] == some (Live.changes [.ofRow t (note 1 "a")])
        && attempt (readThenWrite do discard <| Txn.upsert t (note 2 "c"); discard <| Txn.delete t [.int 1])
            [read, one, one]
            == some (Live.changes [.ofRow t (note 2 "c"), .ofKey t [.int 2], .ofRow t (note 1 "a")])
        && attempt (readThenWrite do discard <| Txn.upsert t (note 1 "b"); discard <| Txn.delete t [.int 1])
            [read, one, one]
            == some (Live.changes [.ofRow t (note 1 "b"), .ofRow t (note 1 "a"), .ofRow t (note 1 "b")])
        && attempt (discard <| Txn.update t (note 1 "b")) [one]
            == some (Live.changes [.ofRow t (note 1 "b"), .ofKey t [.int 1]])),
    ("postgres live: a payload reads back as its transaction id and its changes, whatever their text",
      Live.heard? ("42;" ++ Live.changes tricky) == some (42, tricky)
        && Live.heard? "7;" == some (7, []) && Live.heard? "x;t" == none && Live.heard? "7;t|q" == none),
    ("postgres live: changes past the payload's bound are written as their tables, each once",
      let big := (List.range 100).map fun k => ({ table := "t", cells := [some (.text (String.ofList (List.replicate 100 'x') ++ toString k))] } : Change)
      Live.changes big == "t" && (Live.changes big).utf8ByteSize ≤ Live.payload_max),
    ("postgres live: changes whose tables alone pass the bound are written so that they read as a loss",
      let wide := (List.range 100).map fun k => ({ table := String.ofList (List.replicate 100 'x') ++ toString k, cells := [] } : Change)
      Live.changes wide == Live.unread && Live.heard? ("7;" ++ Live.changes wide) == none),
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
        && (Live.announcement ["t"] [{ table := "t", cells := [] }]).isSome)]

def serveMigration : String × String :=
  ("0001_lanes_live_notes.sql",
    "CREATE TABLE lanes_live_notes (id bigint NOT NULL PRIMARY KEY, body text COLLATE \"C\" NOT NULL);\n")

/-- `Tests.LiveServe`'s tests over HTTP, on PostgreSQL. -/
def serve : IO (List (String × Bool)) := do
  let some (host, port) ← server | return ← Lanes.Testing.skip "postgres live serve" .postgres
  let cfg := config host port "lanes_trust" none
  let errors ← (Typed.reset cfg Tests.LiveServe.program.schema [serveMigration.1] []).block
  unless errors.isEmpty do return [(s!"postgres live serve: reset: {errors}", false)]
  Tests.LiveServe.serving "postgres live serve" ({ pool := ← Pool.new cfg, migrations := [serveMigration] } : Database) 1500

end Tests.PostgresLiveStore
