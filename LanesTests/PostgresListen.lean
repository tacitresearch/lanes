/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import LanesTests.PostgresLive

/-! A listener against a real PostgreSQL: a rule that notifies on insert, a commit that wakes it, a wait that times out, a session lost and taken again, a path that dies without a reset, and a notification's channel and payload as the server sends them. -/

namespace LanesTests.PostgresListen

open Lanes Lanes.Postgres Std.Async LanesTests.PostgresLive

def exec (s : Session) (sql : String) : IO Reply := (s.exec (.statement { sql })).block

def timed (l : Listen.Listener) (timeout_ms : Nat) : IO Nat := do
  let t ← IO.monoMsNow
  discard <| (l.wait timeout_ms).block
  return (← IO.monoMsNow) - t

/-- The backends, other than `s`'s, whose last statement was a `LISTEN`. -/
def listening (s : Session) : IO (List (List (Option String))) := do
  match ← exec s "SELECT pid FROM pg_stat_activity WHERE query LIKE 'LISTEN%' AND pid <> pg_backend_pid()" with
  | .rows r => return r.rows
  | _ => return []

def channelTests : List (String × Bool) :=
  [("postgres listen: a channel is 1 to 63 bytes with no quote and no NUL",
      (Listen.Channel.of? "lanes_feed_t").isSome && (Listen.Channel.of? "").isNone
        && (Listen.Channel.of? "a\"b").isNone && (Listen.Channel.of? "a\x00b").isNone
        && (Listen.Channel.of? (String.ofList (List.replicate 63 'a'))).isSome
        && (Listen.Channel.of? (String.ofList (List.replicate 64 'a'))).isNone)]

/-- A proxy on a local port to `host:port`. The connections it accepted before `cut` was raised
past their number keep open and carry nothing either way: a path that dies without a reset.
The action closes every connection it made. -/
def proxy (host : String) (port : UInt16) (cut : IO.Ref Nat) : Async (UInt16 × BaseIO Unit) := do
  let some addr := Std.Net.IPv4Addr.ofString host | throw (IO.userError s!"not an address: {host}")
  let server ← TCP.Socket.Server.mk
  server.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
  server.listen 16
  let sockets ← IO.mkRef ([] : List TCP.Socket.Client)
  let count ← IO.mkRef 0
  let carry := fun (k : Nat) (a b : TCP.Socket.Client) => background do
    try
      repeat
        let some bytes ← a.recv? 65536 | break
        if k ≥ (← cut.get) then b.send bytes
    catch _ => pure ()
    discard b.close.toBaseIO
  background do
    try
      repeat
        let client ← server.accept
        let upstream ← TCP.Socket.Client.mk
        upstream.connect (.v4 ⟨addr, port⟩)
        sockets.modify ([client, upstream] ++ ·)
        let k ← count.modifyGet fun n => (n, n + 1)
        carry k client upstream
        carry k upstream client
    catch _ => pure ()
  let close : BaseIO Unit := do
    discard server.close.toBaseIO
    for socket in ← sockets.get do discard socket.close.toBaseIO
  return ((← server.getSockName).port, close)

/-- A listener behind a proxy whose path dies without a reset: probes it, takes it as dead, and
listens again on a new path within `quiet_ms + answer_ms + retry_ms`. -/
def halfOpen (s : Session) (host : String) (port : UInt16) (channel : Listen.Channel) :
    IO (List (String × Bool)) := do
  let cut ← IO.mkRef 0
  let (through, closeProxy) ← (proxy host port cut).block
  let l ← Listen.start { client := config "127.0.0.1" through "lanes_trust" none, channel,
                         retry_ms := 100, quiet_ms := 200, answer_ms := 300 }
  let first ← timed l 5000
  let calm ← timed l 1500
  cut.set 1
  let relistened ← timed l 5000
  discard <| exec s "INSERT INTO lanes_feed_t VALUES (3, 'c')"
  let woken ← timed l 5000
  (l.stop).block
  closeProxy
  return [
    ("postgres listen: a listener whose path answers its probes keeps its session",
      first < 3000 && 1400 ≤ calm),
    (s!"postgres listen: a listener whose path dies without a reset listens again within "
      ++ s!"2000 ms, quiet_ms + answer_ms + retry_ms and a connection ({relistened} ms), and is woken by an insert",
      relistened < 2000 && woken < 3000)]

def live : IO (List (String × Bool)) := do
  let some (host, port) ← server | return channelTests ++ (← Lanes.Testing.skip "postgres listen" .postgres)
  let some channel := Listen.Channel.of? "lanes_feed_t" | return [("postgres listen: the channel", false)]
  let trust := config host port "lanes_trust" none
  let .ok s ← (connect trust).block | return [("postgres listen: connects", false)]
  discard <| exec s "DROP TABLE IF EXISTS lanes_feed_t"
  let made ← exec s "CREATE TABLE lanes_feed_t (seq bigint PRIMARY KEY, body text NOT NULL)"
  let ruled ← exec s "CREATE RULE lanes_feed_t_notify AS ON INSERT TO lanes_feed_t DO ALSO NOTIFY lanes_feed_t"
  let l ← Listen.start { client := trust, channel, retry_ms := 200 }
  let first ← timed l 5000
  let pids ← listening s
  let idle ← timed l 300
  discard <| (s.exec (.begin .serializable)).block
  discard <| exec s "INSERT INTO lanes_feed_t VALUES (1, 'a')"
  let beforeCommit ← timed l 300
  let commit ← (s.exec .commit).block
  let afterCommit ← timed l 5000
  let samePid := (← listening s) == pids && pids.length == 1
  let killed ← exec s "SELECT pg_terminate_backend(pid) FROM pg_stat_activity WHERE query LIKE 'LISTEN%' AND pid <> pg_backend_pid()"
  let back ← (Lanes.Testing.waitFor 30000 do
    let now ← listening s
    return now.length == 1 && now != pids).block
  discard <| timed l 2000
  discard <| exec s "INSERT INTO lanes_feed_t VALUES (2, 'b')"
  let again ← timed l 5000
  let waiting ← IO.asTask (timed l 5000)
  let blocked ← (Lanes.Testing.waitFor 30000 do return (← l.hinted.waiter.get).isSome).block
  (l.stop).block
  let stopped := blocked && (← IO.wait waiting).toOption.any (· < 3000)
  let .ok raw ← (connect trust).block | return [("postgres listen: connects again", false)]
  discard <| exec raw "LISTEN lanes_fields"
  discard <| exec s "NOTIFY lanes_fields, 'p1'"
  let told := fun (actions : List Conn.Action) => actions.findSome? fun
    | .notified channel payload => some (channel, payload)
    | _ => none
  let fields ← (Lanes.Async.within 3000 (raw.await told [] none)).block
  (raw.close).block
  let refused ← Listen.start { client := config host port "lanes_scram" (some "wrong"), channel, retry_ms := 100 }
  let failed ← (Lanes.Testing.waitFor 30000 do return (← refused.failure.get).isSome).block
  (refused.stop).block
  let cutPath ← halfOpen s host port channel
  discard <| exec s "DROP TABLE lanes_feed_t"
  (s.close).block
  return channelTests ++ [
    ("postgres listen: a rule makes an insert notify its table's channel",
      made matches .rows _ && ruled matches .rows _),
    ("postgres listen: a listener wakes its waiter once it listens, and a wait with nothing comes "
      ++ "back after its time, on one session", first < 3000 && 250 ≤ idle && samePid),
    ("postgres listen: an insert wakes the waiter when its transaction commits, not before",
      250 ≤ beforeCommit && commit == .committed && afterCommit < 3000),
    ("postgres listen: a listener whose session is ended listens again on another, and is woken "
      ++ "by an insert", (match killed with | .rows r => r.rows.length == 1 | _ => false) && back
        && again < 3000),
    ("postgres listen: stop wakes a waiter", stopped),
    ("postgres listen: a notification's channel and payload are told as the server sends them",
      fields == some (some ("lanes_fields", "p1"))),
    ("postgres listen: a listener that cannot have a session says why", failed) ] ++ cutPath

end LanesTests.PostgresListen
