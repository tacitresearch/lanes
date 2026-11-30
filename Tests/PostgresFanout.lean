/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Tests.PostgresLive
import Tests.Fanout

/-! The fan-out on a real PostgreSQL: writers at once take the numbers one after another, and the hub, woken by a listener, hands what they write to a connection. -/

namespace Tests.PostgresFanout

open Lanes Lanes.Db Lanes.Postgres Std.Async Tests.PostgresLive

def feed : Feed String := { name := "lanes_events", payload := Jobs.Payload.text }

def app : Handler String Unit := { ids := 1, txnAt := fun c body => feed.publish (c.id 0) body }

def program : Program (String ⊕ Feed.Op) (Unit ⊕ Feed.Answer String) :=
  { schema := feed.tables, handler := Jobs.beside app feed.handler
    queries := Jobs.besideQueries (fun _ => none) feed.queries }

def migration : String × String :=
  ("0001_lanes_events.sql",
    "CREATE TABLE lanes_events (seq bigint NOT NULL PRIMARY KEY, id bigint NOT NULL, body text COLLATE \"C\" NOT NULL);\n"
    ++ "CREATE TABLE lanes_events_staged (id bigint NOT NULL PRIMARY KEY, body text COLLATE \"C\" NOT NULL);\n"
    ++ "CREATE RULE lanes_events_notify AS ON INSERT TO lanes_events DO ALSO NOTIFY lanes_events;\n"
    ++ "CREATE RULE lanes_events_staged_notify AS ON INSERT TO lanes_events_staged DO ALSO NOTIFY lanes_events;\n"
    ++ "CREATE SEQUENCE lanes_events_ids AS bigint INCREMENT BY 64 MINVALUE 1 NO CYCLE;\n")

def ids : Sql.Sequence := { name := "lanes_events_ids", block := 64 }

def live : IO (List (String × Bool)) := do
  let some (host, port) ← server | return ← Lanes.Testing.skip "postgres fanout" .postgres
  let some channel := Listen.Channel.of? "lanes_events" | return [("postgres fanout: the channel", false)]
  let cfg := config host port "lanes_trust" none
  let errors ← (Typed.reset cfg feed.tables [migration.1] [ids]).block
  unless errors.isEmpty do return [(s!"postgres fanout: reset: {errors}", false)]
  let counts ← Counts.new
  let pool ← Pool.new cfg { max := 8 }
  let source ← Typed.Source.new ids
  let db : Database := { pool, migrations := [migration], counts := some counts, source := some source }
  let calls ← match ← (db.start program).block with
    | .ok calls => pure calls
    | .error problems =>
      return [(s!"postgres fanout: a program on the feed's tables and their rules starts: {problems}", false)]
  let otherPool ← Pool.new cfg
  let otherSource ← Typed.Source.new ids
  let other : Database := { pool := otherPool, migrations := [migration], source := some otherSource }
  let .ok otherCalls ← (other.start program).block
    | return [("postgres fanout: a second instance starts", false)]
  let writers ← (List.range 20).mapM fun k => IO.asTask ((calls.call (.inl s!"w{k}")).block)
  let done : List (Except IO.Error (Result (Unit ⊕ Feed.Answer String))) ←
    writers.mapM fun t => (IO.wait t : BaseIO _)
  let committed := (done.filter fun | .ok (.committed (.inl ())) => true | _ => false).length
  let tally := (← counts.read).get "all"
  let sequencers ← [calls, otherCalls].mapM fun c =>
    IO.asTask (Lanes.block do for _ in [0:10] do Fanout.sequencer feed c rfl (fun _ => rfl) 3)
  for t in sequencers do discard <| IO.wait t
  let numbered ← match ← (calls.call (.inr (.read (.after 0 100)))).block with
    | .committed (.inr (.events es)) => pure es
    | _ => pure []
  let sent ← IO.mkRef ([] : List Nat)
  let fanout ← IO.mkRef (none : Option (Fanout Nat String))
  let transport : Delivery Nat String := {
    send := fun _ i => do
      sent.modify (· ++ [i.seq])
      if let some fo ← fanout.get then discard <| fo.pull 0
    close := fun _ => pure ()
    resync := fun _ => pure () }
  let l ← Listen.start { client := cfg, channel, retry_ms := 200 }
  let fo ← Fanout.start {} 64 (Fanout.reads feed calls rfl (fun _ => rfl))
    (Fanout.sequencer feed calls rfl (fun _ => rfl) 64) transport l.wait 5000
  fanout.set (some fo)
  let head := numbered.length
  discard <| fo.connect 0 head
  IO.sleep 300
  for body in ["a", "b", "c"] do discard <| (calls.call (.inl body)).block
  let got ← Tests.Fanout.within 3000 do return (← sent.get) == [head + 1, head + 2, head + 3]
  fo.stop
  (l.stop).block
  return [
    (s!"postgres fanout: twenty writers at once all commit ({committed} committed, {tally.conflicts} "
      ++ "attempts rolled back by a conflict on the staged table's index and tried again)",
      committed == 20 && tally.conflicted == 0),
    (s!"postgres fanout: two sequencers at once number what was written one after another, each "
      ++ s!"event once, none skipped ({numbered.length} numbered)",
      numbered.map (·.seq.toInt.toNat) == (List.range 20).map (· + 1)
        && (numbered.map (·.body)).mergeSort (· ≤ ·) == ((List.range 20).map (s!"w{·}")).mergeSort (· ≤ ·)
        && (numbered.map (·.id)).eraseDups.length == 20),
    ("postgres fanout: the hub, woken by a listener, hands what is written to a connection before "
      ++ "its timer, numbered by its sequencer", got.isSome) ]

end Tests.PostgresFanout
