/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Tests.PostgresLive

/-! A sequenced table on a real PostgreSQL: rows written one after another on two instances are numbered in that order, writers at once each get one number, and a reader behind the retention bound is told to start over. -/

namespace Tests.PostgresSequenced

open Lanes Lanes.Db Lanes.Postgres Std.Async Tests.PostgresLive

def msgs : TableOf (Int64 × String) where
  table := { name := "lanes_msgs", key := 1, columns := [{ name := "id", ty := .int }, { name := "body", ty := .text }] }
  toRow p := [.int p.1, .text p.2]
  ofRow | [.int i, .text b] => some (i, b) | _ => none
  ofRow_toRow _ := rfl

def seqd : Sequenced (Int64 × String) := { base := msgs, retain_max := 25 }

inductive Req where
  | post (body : String)
  | sequence (limit : Nat)
  | after (seq : Int64)

def handler : Handler Req (Nat ⊕ Page (Int64 × String)) where
  ids := 1
  txnAt c
    | .post body => do seqd.insert c.order (c.id 0, body); return .inl 0
    | .sequence limit => .inl <$> seqd.sequence limit
    | .after seq => .inr <$> (seqd.after seq 100).txn

def program (ordered : Bool := true) : Program Req (Nat ⊕ Page (Int64 × String)) :=
  { schema := seqd.tables, handler
    queries := fun | .after seq => some ⟨.inr <$> seqd.after seq 100, fun _ => by simp [handler, Query.txn_map]⟩ | _ => none
    ordered := fun | .post _ => ordered | _ => false }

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

/-- Two instances, `a` and `b`, and the bodies numbered after `a` and `b` write one after
another, a b a b a b, each after the last committed. -/
def interleaved (cfg : Client.Config) (ordered : Bool) : IO (Option (List String)) := do
  let errors ← (Typed.reset cfg seqd.tables [migration.1] [ids]).block
  unless errors.isEmpty do return none
  let start : IO (Option (Db.Calls (program ordered))) := do
    -- One connection, so one lane of ids: a call takes the block an earlier one fetched.
    let db : Database := { pool := ← Pool.new cfg { max := 1 }, migrations := [migration], source := some (← Typed.Source.new ids) }
    return (← (db.start (program ordered)).block).toOption
  let some a ← start | return none
  let some b ← start | return none
  for k in [0:6] do
    discard <| ((if k % 2 = 0 then a else b).call (.post s!"m{k}")).block
  discard <| (a.call (.sequence 100)).block
  match page (← (a.call (.after 0)).block) with
  | some (.rows rs) => return some (rs.map (·.row.2))
  | _ => return none

def live : IO (List (String × Bool)) := do
  let some (host, port) ← server | return ← Lanes.Testing.skip "postgres sequenced" .postgres
  let cfg := config host port "lanes_trust" none
  let inOrder ← interleaved cfg true
  let byIds ← interleaved cfg false
  let errors ← (Typed.reset cfg seqd.tables [migration.1] [ids]).block
  unless errors.isEmpty do return [(s!"postgres sequenced: reset: {errors}", false)]
  let start : IO (Option (Db.Calls (program true))) := do
    let db : Database := { pool := ← Pool.new cfg { max := 8 }, migrations := [migration], source := some (← Typed.Source.new ids) }
    return (← (db.start (program true)).block).toOption
  let some a ← start | return [("postgres sequenced: an instance starts", false)]
  let some b ← start | return [("postgres sequenced: a second instance starts", false)]
  let writers ← (List.range 20).mapM fun k => IO.asTask (((if k % 2 = 0 then a else b).call (.post s!"w{k}")).block)
  let done ← writers.mapM fun t => (IO.wait t : BaseIO _)
  let committed := (done.filter fun | .ok (.committed _) => true | _ => false).length
  let sequencers ← [a, b].mapM fun c => IO.asTask (Lanes.block do for _ in [0:10] do discard <| c.call (.sequence 3))
  for t in sequencers do discard <| IO.wait t
  let numbered ← match page (← (a.call (.after 0)).block) with
    | some (.rows rs) => pure rs
    | _ => pure []
  for k in [0:10] do discard <| (a.call (.post s!"x{k}")).block
  for _ in [0:4] do discard <| (b.call (.sequence 100)).block
  let behind ← (a.call (.after 0)).block
  let kept ← (a.call (.after 5)).block
  let want := (List.range 6).map (s!"m{·}")
  return [
    ("postgres sequenced: rows written one after another on two instances are numbered in that "
      ++ "order, by the order the store gave each call", inOrder == some want),
    ("postgres sequenced: without an order, the same rows numbered by their ids are not", byIds.isSome && byIds != some want),
    (s!"postgres sequenced: twenty writers at once on two instances all commit, and two sequencers "
      ++ s!"at once number each row once, 1 to 20 ({numbered.length} numbered)",
      committed == 20 && numbered.map (·.seq.toInt.toNat) == (List.range 20).map (· + 1)
        && (numbered.map (·.row.2)).mergeSort (· ≤ ·) == ((List.range 20).map (s!"w{·}")).mergeSort (· ≤ ·)),
    ("postgres sequenced: past the retention bound a reader after 0 is told to start over at the "
      ++ "last number, and one after 5 is given the rest",
      (match page behind with | some (.startOver h) => h == 30 | _ => false)
        && (match page kept with | some (.rows rs) => rs.map (·.seq.toInt.toNat) == (List.range 25).map (· + 6) | _ => false)) ]

end Tests.PostgresSequenced
