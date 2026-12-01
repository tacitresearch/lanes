/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.IO.Client
public import Lanes.Services.Postgres.Sql
public import Lanes.Services.Postgres.Probe
public import Lanes.Lib.Net.IO.Deadline
public import Lanes.Lib.Net.IO.Hint

/-! # Listen: a session of its own, outside the pool, that wakes a waiter on each `NOTIFY` of one channel -/

@[expose] public section

namespace Lanes.Postgres.Listen

open Std.Async

/-- A channel PostgreSQL takes as a quoted identifier: 1 to 63 bytes, with no `"` and no NUL. -/
structure Channel where
  name : String
  deriving DecidableEq, Repr

def Channel.of? (name : String) : Option Channel :=
  if 0 < name.utf8ByteSize && name.utf8ByteSize ≤ 63 && !name.any (fun c => c == '"' || c == '\x00')
  then some ⟨name⟩ else none

structure Config where
  client : Client.Config
  channel : Channel
  /-- How long after its session is lost a listener connects again. -/
  retry_ms : Nat := 1000
  /-- How long the session may hear nothing before it is sent a probe. -/
  quiet_ms : Nat := 30000
  /-- How long a probe may go unanswered before the session is taken as dead and closed; at 0,
  every session is closed at its first probe. -/
  answer_ms : Nat := 10000
  /-- Told each notification's payload, in the order they came. -/
  heard : String → BaseIO Unit := fun _ => pure ()
  /-- Told each time a session listens, after its `LISTEN` took effect: notifications before may
  have been missed. -/
  listening : BaseIO Unit := pure ()

/-- One waiter at a time: a second `wait` while one is blocked takes its place. -/
structure Listener where
  hinted : Hint
  stopped : IO.Ref Bool
  session : IO.Ref (Option Session)
  /-- Why the last session did not listen, until one does. -/
  failure : IO.Ref (Option String)

namespace Listener

def hint (l : Listener) : BaseIO Unit := l.hinted.give

/-- Until a notification has come since the last wait, or `timeout_ms` has passed: whether one came. -/
def wait (l : Listener) (timeout_ms : Nat) : Async Bool := l.hinted.wait timeout_ms

/-- Whether the session goes on after what the connection answered, hinting at a notification. -/
def take (l : Listener) (cfg : Config) (actions : List Conn.Action) : BaseIO Bool := do
  for a in actions do
    if let .notified _ payload := a then cfg.heard payload
  if actions.any (· matches .notified ..) then l.hint
  return !actions.any (· matches .close _)

-- One loop reads, sends and tells, so the session's TLS and its `Conn` have one thread.
def listen (l : Listener) (cfg : Config) (s : Session) : IO Unit := do
  let mut probe := Probe.quiet (← IO.monoMsNow)
  let mut reading : Option (Task (Except IO.Error (Option ByteArray))) := none
  let mut sending : Option WriteEnd := none
  repeat
    let tls ← s.tls.get
    let room := min ((← s.conn.get).room s.cfg) 65536
    if let some t := tls then
      let .ok got ← (t.read room.toUInt32).toBaseIO | break
      unless got.isEmpty do
        let (actions, w) ← s.tell (.received got) sending
        sending := w
        if !(← l.take cfg actions) then break
        continue
    let read ← match reading with
      | some read => pure read
      | none => readAfter s.socket sending (if tls.isSome then 65536 else room.toUInt64)
    reading := some read
    let mut arrived := none
    if ← IO.hasFinished read then arrived := some (← IO.wait read)
    else
      let (next, decided) := probe.wake cfg.quiet_ms cfg.answer_ms (← IO.monoMsNow)
      probe := next
      match decided with
      | .dead => break
      | .ask =>
        let id ← s.next.modifyGet fun n => (n, n + 1)
        let (actions, w) ← s.tell (.submit id (.statement { sql := "SELECT 1" })) sending
        sending := w
        if !(← l.take cfg actions) then break
      | .sleep ms =>
        let sleep ← (Std.Async.Sleep.mk (.ofNat ms)).block
        let timer ← sleep.wait.asTask
        arrived ← IO.waitAny [read.map (sync := true) some, Task.map (sync := true) (fun _ => none) timer]
        sleep.stop
    let some got := arrived | continue
    reading := none
    let (actions, w) ← s.arrived tls sending got
    sending := w
    match got with
    | .ok (some _) => probe := probe.heard (← IO.monoMsNow)
    | .ok none | .error _ => break
    if !(← l.take cfg actions) then break

/-- One session: connect, listen, and hint at every notification until it closes. -/
def listenOnce (l : Listener) (cfg : Config) : IO Unit := do
  match ← (Lanes.Postgres.connect cfg.client).block with
  | .error why => l.failure.set (some s!"no session: {repr why}")
  | .ok s =>
    l.session.set (some s)
    -- Read after the session is kept, so a stop meanwhile closes it here or there.
    if ← l.stopped.get then
      l.session.set none
      return ← s.closeAfter none
    let listening ← match ← (s.exec (.statement { sql := s!"LISTEN {Sql.quote cfg.channel.name}" })).block with
      | .rows _ => pure true
      | .error fields => do l.failure.set (some s!"LISTEN refused: {repr fields}"); pure false
      | .committed | .rolledBack | .tooLarge | .refused _ | .stale _ | .unknown => pure false
    if listening then
      l.failure.set none
      cfg.listening
      l.hint
      l.listen cfg s
    l.session.set none
    s.closeAfter none

def stop (l : Listener) : Async Unit := do
  l.stopped.set true
  if let some s ← l.session.get then s.closeAfter none
  l.hint

end Listener

/-- A listener on `cfg.channel`, which connects again `retry_ms` after it loses its session, until
it is stopped. -/
def start (cfg : Config) : IO Listener := do
  let l : Listener := { hinted := ← Hint.new,
                        stopped := ← IO.mkRef false, session := ← IO.mkRef none,
                        failure := ← IO.mkRef none }
  let loop : IO Unit := do
    while !(← l.stopped.get) do
      if let .error e ← (l.listenOnce cfg).toBaseIO then l.failure.set (some (toString e))
      unless ← l.stopped.get do IO.sleep (min cfg.retry_ms 4294967295).toUInt32
  discard <| IO.asTask loop (prio := .dedicated)
  return l

end Lanes.Postgres.Listen
