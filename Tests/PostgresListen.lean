/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Tests.PostgresLive

/-! A listener against a real PostgreSQL: a rule that notifies on insert, a commit that wakes it, a wait that times out, and a session lost and taken again. -/

namespace Tests.PostgresListen

open Lanes Lanes.Postgres Std.Async Tests.PostgresLive

def exec (s : Session) (sql : String) : IO Reply := (s.exec (.statement { sql })).block

/-- How long a wait took, in milliseconds. -/
def timed (l : Listen.Listener) (timeout_ms : Nat) : IO Nat := do
  let t ← IO.monoMsNow
  (l.wait timeout_ms).block
  return (← IO.monoMsNow) - t

def live : IO (List (String × Bool)) := do
  let some (host, port) ← server | return ← Lanes.Testing.skip "postgres listen" .postgres
  let trust := config host port "lanes_trust" none
  let .ok s ← (connect trust).block | return [("postgres listen: connects", false)]
  discard <| exec s "DROP TABLE IF EXISTS lanes_feed_t"
  let made ← exec s "CREATE TABLE lanes_feed_t (seq bigint PRIMARY KEY, body text NOT NULL)"
  let ruled ← exec s "CREATE RULE lanes_feed_t_notify AS ON INSERT TO lanes_feed_t DO ALSO NOTIFY lanes_feed_t"
  let l ← Listen.start { client := trust, channel := "lanes_feed_t", retry_ms := 200 }
  let first ← timed l 5000
  let idle ← timed l 300
  discard <| (s.exec (.begin .serializable)).block
  discard <| exec s "INSERT INTO lanes_feed_t VALUES (1, 'a')"
  let beforeCommit ← timed l 300
  let commit ← (s.exec .commit).block
  let afterCommit ← timed l 5000
  discard <| exec s "SELECT pg_terminate_backend(pid) FROM pg_stat_activity WHERE query LIKE 'LISTEN%' AND pid <> pg_backend_pid()"
  IO.sleep 600
  discard <| timed l 0
  discard <| exec s "INSERT INTO lanes_feed_t VALUES (2, 'b')"
  let again ← timed l 5000
  (l.stop).block
  discard <| exec s "DROP TABLE lanes_feed_t"
  (s.close).block
  return [
    ("postgres listen: a rule makes an insert notify its table's channel",
      made matches .rows _ && ruled matches .rows _),
    ("postgres listen: a listener wakes its waiter once it listens, and a wait with nothing comes "
      ++ "back after its time", first < 3000 && 250 ≤ idle),
    ("postgres listen: an insert wakes the waiter when its transaction commits, not before",
      250 ≤ beforeCommit && commit == .committed && afterCommit < 3000),
    ("postgres listen: a listener whose session is lost listens again, and is woken",
      again < 3000) ]

end Tests.PostgresListen
