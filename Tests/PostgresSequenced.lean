/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Tests.PostgresLive

/-! A sequenced table on a real PostgreSQL: rows written one after another on two instances are numbered in that order, writers at once each get one number, and a reader behind the retention bound is told to start over. -/

namespace Tests.PostgresSequenced

open Lanes Lanes.Db Lanes.Postgres Lanes.Http Std.Async Tests.PostgresLive

def msgs : TableOf (Int64 × String) where
  table := { name := "lanes_msgs", key := 1, columns := [{ name := "id", ty := .int }, { name := "body", ty := .text }] }
  toRow p := [.int p.1, .text p.2]
  ofRow | [.int i, .text b] => some (i, b) | _ => none
  ofRow_toRow _ := rfl

def seqd : Sequenced (Int64 × String) := { base := msgs, retain_max := 25 }

inductive Req where
  /-- Write a row of the given key, which runs against the order calls are given. -/
  | post (id : Int64) (body : String)
  | sequence (limit : Nat)
  | after (seq : Int64)
  deriving DecidableEq

def handler : Handler Req (Nat ⊕ Page (Int64 × String)) where
  ids := 1
  txnAt c
    | .post id body => do seqd.insert c (id, body); return .inl 0
    | .sequence limit => .inl <$> seqd.sequence limit
    | .after seq => .inr <$> (seqd.after seq 100).txn

def program (ordered : Bool := true) : Program Req (Nat ⊕ Page (Int64 × String)) :=
  { schema := seqd.tables, handler
    queries := fun
      | .after seq => some ⟨.inr <$> seqd.after seq 100, fun _ => by simp [handler, Query.txn_map]⟩
      | .post .. | .sequence _ => none
    ordered := fun | .post .. => ordered | .sequence _ | .after _ => false }

def migration : String × String :=
  ("0001_lanes_msgs.sql",
    "CREATE TABLE lanes_msgs (seq bigint NOT NULL PRIMARY KEY, id bigint NOT NULL, body text COLLATE \"C\" NOT NULL);\n"
    ++ "CREATE TABLE lanes_msgs_staged (order_key bigint NOT NULL, id bigint NOT NULL, body text COLLATE \"C\" NOT NULL, "
    ++ "PRIMARY KEY (order_key, id));\n"
    ++ "CREATE SEQUENCE lanes_msgs_ids AS bigint INCREMENT BY 64 MINVALUE 1 NO CYCLE;\n")

def ids : Sql.Sequence := { name := "lanes_msgs_ids", block := 64 }

def page : Result (Nat ⊕ Page (Int64 × String)) → Option (Page (Int64 × String))
  | .committed (.inr p) => some p
  | .committed (.inl _) | .failed _ | .unknown => none

/-- The bodies numbered after two writers, `a` and `b`, write six rows one after another, a b a b a
b, each after the last committed, under keys that run down; `none` if a write was refused. -/
def written (a b : Req → IO (Result (Nat ⊕ Page (Int64 × String)))) : IO (Option (List String)) := do
  for k in [0:6] do
    match ← (if k % 2 = 0 then a else b) (.post (Int64.ofNat (100 - k)) s!"m{k}") with
    | .committed _ => pure ()
    | .failed _ | .unknown => return none
  discard <| a (.sequence 100)
  match page (← a (.after 0)) with
  | some (.rows rs) => return some (rs.map (·.row.2))
  | _ => return none

/-- `written` on two instances of the driver on tasks. -/
def interleaved (cfg : Postgres.Client.Config) (ordered : Bool) : IO (Option (List String)) := do
  let errors ← (Typed.reset cfg seqd.tables [migration.1] [ids]).block
  unless errors.isEmpty do return none
  let start : IO (Option (Db.Calls (program ordered))) := do
    -- One connection, so one lane of ids: a call takes the block an earlier one fetched.
    let db : Database := { pool := ← Pool.new cfg { max := 1 }, migrations := [migration], source := some (← Typed.Source.new ids) }
    return (← (db.start (program ordered)).block).toOption
  let some a ← start | return none
  let some b ← start | return none
  written (fun q => (a.call q).block) (fun q => (b.call q).block)

def bridge : Http.Bridge (Relay.sig Req (Nat ⊕ Page (Int64 × String))) where
  decode id request :=
    match request.path with
    | ["post", n, body] => .ok (.request id (.post (Int64.ofNat n.toNat!) body))
    | _ => .error (.text "not found\n" 404)
  encode
    | .answered id _ => some (id, .text "ok")
    | .failed id => some (id, .text "failed" 503)
    | .unknown id => some (id, .text "unknown" 504)
    | .call _ => none

/-- `written` on two instances of the driver on a core's loop, each served on one core and
written to over HTTP. -/
def overLoops (cfg : Postgres.Client.Config) : IO (Option (List String)) := do
  let errors ← (Typed.reset cfg seqd.tables [migration.1] [ids]).block
  unless errors.isEmpty do return none
  let serve : IO (Option (UInt16 × Http.Running × Db.Calls (program true))) := do
    let db : Database := { pool := ← Pool.new cfg { max := 1 }, migrations := [migration], source := some (← Typed.Source.new ids) }
    let .ok started ← (Http.start db (program true)).block | return none
    let server ← Http.serve (.store started bridge) { port := 0, cores := 1 }
    let some port := server.port | return none
    return some (port, server, started.calls)
  let some (pa, sa, calls) ← serve | return none
  let some (pb, sb, _) ← serve | return none
  let over (port : UInt16) (q : Req) : IO (Result (Nat ⊕ Page (Int64 × String))) := do
    match q with
    | .post id body =>
      let r ← Http.Client.fetch port { method := .get, path := ["post", toString id.toInt, body] }
      return if r.status == 200 then .committed (.inl 0) else .failed .unavailable
    | .sequence _ | .after _ => (calls.call q).block
  let got ← written (over pa) (over pb)
  sa.stop.block
  sb.stop.block
  return got

def live : IO (List (String × Bool)) := do
  let some (host, port) ← server | return ← Lanes.Testing.skip "postgres sequenced" .postgres
  let cfg := config host port "lanes_trust" none
  let inOrder ← interleaved cfg true
  let byIds ← interleaved cfg false
  let looped ← overLoops cfg
  let errors ← (Typed.reset cfg seqd.tables [migration.1] [ids]).block
  unless errors.isEmpty do return [(s!"postgres sequenced: reset: {errors}", false)]
  let start : IO (Option (Db.Calls (program true))) := do
    let db : Database := { pool := ← Pool.new cfg { max := 8 }, migrations := [migration], source := some (← Typed.Source.new ids) }
    return (← (db.start (program true)).block).toOption
  let some a ← start | return [("postgres sequenced: an instance starts", false)]
  let some b ← start | return [("postgres sequenced: a second instance starts", false)]
  let writers ← (List.range 20).mapM fun k =>
    IO.asTask (((if k % 2 = 0 then a else b).call (.post (Int64.ofNat k) s!"w{k}")).block)
  let done ← writers.mapM fun t => (IO.wait t : BaseIO _)
  let committed := (done.filter fun | .ok (.committed _) => true | _ => false).length
  let sequencers ← [a, b].mapM fun c => IO.asTask (Lanes.block do for _ in [0:10] do discard <| c.call (.sequence 3))
  for t in sequencers do discard <| IO.wait t
  let numbered ← match page (← (a.call (.after 0)).block) with
    | some (.rows rs) => pure rs
    | _ => pure []
  for k in [0:10] do discard <| (a.call (.post (Int64.ofNat (100 + k)) s!"x{k}")).block
  for _ in [0:4] do discard <| (b.call (.sequence 100)).block
  let behind ← (a.call (.after 0)).block
  let kept ← (a.call (.after 5)).block
  let want := (List.range 6).map (s!"m{·}")
  return [
    ("postgres sequenced: rows written one after another on two instances, under keys that run the "
      ++ "other way, are numbered in the order they were written, by the order the store gave each call, "
      ++ "by the driver on tasks and on a core's loop", inOrder == some want && looped == some want),
    ("postgres sequenced: a write of a program that does not name its request ordered is refused", byIds.isNone),
    (s!"postgres sequenced: twenty writers at once on two instances all commit, and two sequencers "
      ++ s!"started at once number each row once, 1 to 20 ({numbered.length} numbered)",
      committed == 20 && numbered.map (·.seq.toInt.toNat) == (List.range 20).map (· + 1)
        && (numbered.map (·.row.2)).mergeSort (· ≤ ·) == ((List.range 20).map (s!"w{·}")).mergeSort (· ≤ ·)),
    ("postgres sequenced: past the retention bound a reader after 0 is told to start over at the "
      ++ "last number, and one after 5 is given the rest",
      (match page behind with | some (.startOver h) => h == 30 | _ => false)
        && (match page kept with | some (.rows rs) => rs.map (·.seq.toInt.toNat) == (List.range 25).map (· + 6) | _ => false)) ]

end Tests.PostgresSequenced
