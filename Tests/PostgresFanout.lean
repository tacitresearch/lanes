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

def app : Handler String Int64 := { txn := feed.publish }

def program : Program (String ⊕ Feed.Ask) (Int64 ⊕ Feed.Answer String) :=
  { schema := [feed.table], handler := Jobs.beside app feed.handler
    queries := Jobs.besideQueries (fun _ => none) feed.queries }

def migration : String × String :=
  ("0001_lanes_events.sql",
    "CREATE TABLE lanes_events (seq bigint NOT NULL PRIMARY KEY, body text COLLATE \"C\" NOT NULL);\n"
    ++ "CREATE RULE lanes_events_notify AS ON INSERT TO lanes_events DO ALSO NOTIFY lanes_events;\n")

def live : IO (List (String × Bool)) := do
  let some (host, port) ← server | return ← Lanes.Testing.skip "postgres fanout" .postgres
  let some channel := Listen.Channel.of? "lanes_events" | return [("postgres fanout: the channel", false)]
  let cfg := config host port "lanes_trust" none
  let errors ← (Typed.reset cfg [feed.table] [migration.1]).block
  unless errors.isEmpty do return [(s!"postgres fanout: reset: {errors}", false)]
  let db : Database := { pool := ← Pool.new cfg, migrations := [migration] }
  let .ok calls ← (db.start program).block
    | return [("postgres fanout: a program on the feed's table and its rule starts", false)]
  let writers ← (List.range 20).mapM fun k => IO.asTask ((calls.call (.inl s!"w{k}")).block)
  let done : List (Except IO.Error (Result (Int64 ⊕ Feed.Answer String))) ←
    writers.mapM fun t => (IO.wait t : BaseIO _)
  let seqs := done.filterMap fun
    | .ok (.committed (.inl seq)) => some seq.toInt.toNat
    | _ => none
  let sent ← IO.mkRef ([] : List Nat)
  let fanout ← IO.mkRef (none : Option (Fanout Nat String))
  let transport : Delivery Nat String := {
    send := fun _ i => do
      sent.modify (· ++ [i.seq])
      if let some fo ← fanout.get then discard <| fo.pull 0
    close := fun _ => pure ()
    resync := fun _ => pure () }
  let l ← Listen.start { client := cfg, channel, retry_ms := 200 }
  let fo ← Fanout.start {} 64 (Fanout.reads feed calls rfl (fun _ => rfl)) transport l.wait 5000
  fanout.set (some fo)
  let head := seqs.length
  discard <| fo.connect 0 head
  IO.sleep 300
  for body in ["a", "b", "c"] do discard <| (calls.call (.inl body)).block
  let got ← Tests.Fanout.within 3000 do return (← sent.get) == [head + 1, head + 2, head + 3]
  fo.stop
  (l.stop).block
  return [
    (s!"postgres fanout: writers at once take the numbers one after another, none twice and none "
      ++ s!"skipped ({seqs.length} of 20 committed)",
      10 ≤ seqs.length && seqs.mergeSort (· ≤ ·) == (List.range seqs.length).map (· + 1)),
    ("postgres fanout: the hub, woken by a listener, hands what is written to a connection before "
      ++ "its timer", got.isSome) ]

end Tests.PostgresFanout
