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

structure Config where
  client : Client.Config
  channel : String
  /-- How long after its session is lost a listener connects again. -/
  retry_ms : Nat := 1000

structure Listener where
  hinted : IO.Ref Bool
  waiter : IO.Ref (Option (IO.Promise Unit))
  stopped : IO.Ref Bool
  session : IO.Ref (Option Session)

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
  l.hinted.set false

/-- One session: connect, listen, and hint at every notification until it closes. -/
def listenOnce (l : Listener) (cfg : Config) : IO Unit := do
  let .ok s ← (Lanes.Postgres.connect cfg.client).block | return
  l.session.set (some s)
  let listening := match ← (s.exec (.statement { sql := s!"LISTEN {Sql.quote cfg.channel}" })).block with
    | .rows _ => true
    | .error _ | .committed | .rolledBack | .tooLarge | .refused _ | .stale _ | .unknown => false
  let notified := fun (actions : List Conn.Action) =>
    if actions.any (· matches .notified ..) then some () else none
  let mut open_ := listening
  if open_ then l.hint
  while open_ do
    open_ := (← (s.await notified [] none).block).isSome
    if open_ then l.hint
  l.session.set none
  s.closeAfter none

def stop (l : Listener) : Async Unit := do
  l.stopped.set true
  if let some s ← l.session.get then s.closeAfter none

end Listener

/-- A listener on `cfg.channel`, which connects again `retry_ms` after it loses its session, until
it is stopped. -/
def start (cfg : Config) : IO Listener := do
  let l : Listener := { hinted := ← IO.mkRef false, waiter := ← IO.mkRef none,
                        stopped := ← IO.mkRef false, session := ← IO.mkRef none }
  let loop : IO Unit := do
    while !(← l.stopped.get) do
      discard <| (l.listenOnce cfg).toBaseIO
      unless ← l.stopped.get do IO.sleep cfg.retry_ms.toUInt32
  discard <| IO.asTask loop (prio := .dedicated)
  return l

end Lanes.Postgres.Listen
