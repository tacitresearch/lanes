/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.IO.Client
public import Lanes.Services.Postgres.Sql
public import Lanes.Lib.Net.IO.Deadline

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

/-- One waiter at a time: a second `wait` while one is blocked takes its place. -/
structure Listener where
  hinted : IO.Ref Bool
  waiter : IO.Ref (Option (IO.Promise Unit))
  stopped : IO.Ref Bool
  session : IO.Ref (Option Session)
  /-- Why the last session did not listen, until one does. -/
  failure : IO.Ref (Option String)

namespace Listener

def hint (l : Listener) : BaseIO Unit := do
  l.hinted.set true
  if let some p ← l.waiter.modifyGet fun w => (w, none) then p.resolve ()

/-- Until a notification has come since the last wait, or `timeout_ms` has passed. -/
def wait (l : Listener) (timeout_ms : Nat) : Async Unit := do
  if ← l.hinted.modifyGet fun h => (h, false) then return
  let p ← IO.Promise.new
  l.waiter.set (some p)
  -- Told after the waiter is set, so a hint between the two is not lost.
  if ← l.hinted.get then p.resolve ()
  discard <| Lanes.Async.within timeout_ms (resolved p)
  l.waiter.set none
  -- A hint that comes after the time is dropped: whoever waited reads the rows next.
  l.hinted.set false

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
    let notified := fun (actions : List Conn.Action) =>
      if actions.any (· matches .notified ..) then some () else none
    let mut open_ := listening
    if open_ then
      l.failure.set none
      l.hint
    while open_ do
      open_ := (← (s.await notified [] none).block).isSome
      if open_ then l.hint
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
  let l : Listener := { hinted := ← IO.mkRef false, waiter := ← IO.mkRef none,
                        stopped := ← IO.mkRef false, session := ← IO.mkRef none,
                        failure := ← IO.mkRef none }
  let loop : IO Unit := do
    while !(← l.stopped.get) do
      if let .error e ← (l.listenOnce cfg).toBaseIO then l.failure.set (some (toString e))
      unless ← l.stopped.get do IO.sleep (min cfg.retry_ms 4294967295).toUInt32
  discard <| IO.asTask loop (prio := .dedicated)
  return l

end Lanes.Postgres.Listen
