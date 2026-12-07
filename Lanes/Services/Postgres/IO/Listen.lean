/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.IO.Engine
public import Lanes.Services.Postgres.Sql

/-! # Listen: a session on the unified `BgLoop` (no dedicated thread) that wakes a waiter on each `NOTIFY` of one channel -/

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
  /-- How long a probe may go unanswered before the session is taken as dead and closed. -/
  answer_ms : Nat := 10000
  /-- Told each notification's payload, in the order they came. -/
  heard : String → BaseIO Unit := fun _ => pure ()
  /-- Told each time a session listens, after its `LISTEN` took effect. -/
  listening : BaseIO Unit := pure ()

/-- One waiter at a time: a second `wait` while one is blocked takes its place. -/
structure Listener where
  hinted : Hint
  handle : BgListenerHandle
  /-- Why the last session did not listen, until one does. -/
  failure : IO.Ref (Option String)

namespace Listener

private def hint (l : Listener) : BaseIO Unit := l.hinted.give

/-- Until a notification has come since the last wait, or `timeout_ms` has passed: whether one came. -/
def wait (l : Listener) (timeout_ms : Nat) : Async Bool := l.hinted.wait timeout_ms

/-- Stop listening, close the connection on `BgLoop`, and join `BgLoop` if this was its last client. -/
@[no_expose] def stop (l : Listener) : Async Unit := do
  l.handle.stop
  l.hint

end Listener

/-- Start listening on `cfg.channel` on the unified `BgLoop`, reconnecting `retry_ms` after any loss. -/
def start (cfg : Config) : IO Listener := do
  let hinted ← Hint.new
  let failure ← IO.mkRef (none : Option String)
  let spec : ListenSpec := {
    client := cfg.client
    listenSql := s!"LISTEN {Sql.quote cfg.channel.name}"
    retry_ms := cfg.retry_ms
    quiet_ms := cfg.quiet_ms
    answer_ms := cfg.answer_ms
    heard := cfg.heard
    listening := cfg.listening
    hinted
    failure
  }
  let handle ← startBgListener spec
  return { hinted, handle, failure }

end Lanes.Postgres.Listen
