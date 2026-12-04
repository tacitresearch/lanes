/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Redis.IO.Client
public import Lanes.Services.Redis.Subscriber

/-!
The IO of a subscriber to Redis's pub/sub: a connection of its own, outside the pool, opened
again whenever it closes until it is stopped, and the subscriber (`Redis.Subscriber.step`) and
its probe (`Subscriber.Probe.wake`) told what happened and obeyed, deciding nothing here (rule
3.9). What it hands on goes to `deliver`, in order, on the one task that reads the connection,
sends on it and tells it.
-/

public section

namespace Lanes.Redis.Subscriber

open Std Std.Async

inductive Delivery where
  | opening
  | gap
  | message (m : Message)

structure Handle where
  stopped : IO.Ref Bool
  session : IO.Ref (Option Session)

def Handle.stop (h : Handle) : Async Unit := do
  h.stopped.set true
  if let some s ← h.session.get then s.close

/-- The bytes a read gave, as the connection is told them: through TLS once it is up, bounded by
`buffer_max_bytes`. -/
def arrived (s : Session) : Except IO.Error (Option ByteArray) → Async Conn.Event
  | .ok (some bytes) => do
    if bytes.isEmpty then return .broken
    match ← s.tls.get with
    | none => return .received bytes
    | some t =>
      t.feed bytes
      s.flush t
      let used := (← s.conn.get).buffer.size
      let room := min (max 1 (s.cfg.buffer_max_bytes + 1 - used)) 65536
      return .received (← t.read room.toUInt32)
  | .ok none => return .ended
  | .error _ => return .broken

-- One loop reads, sends and tells, so the session's TLS and its `Conn` have one thread.
partial def listen (cfg : Config) (state : IO.Ref State) (deliver : Delivery → BaseIO Unit)
    (s : Session) : Async Unit := do
  try
    let tell (e : Event) : BaseIO (List Action) :=
      state.modifyGet fun st => let (st, actions) := step cfg st e; (actions, st)
    let restart ← IO.mkRef false
    let perform (actions : List Action) : Async Unit := do
      for a in actions do
        match a with
        | .subscribe names patterns => s.subscribe names patterns
        | .opening => deliver .opening
        | .gap => deliver .gap
        | .message m => deliver (.message m)
        | .restart => restart.set true
        | .reconnect _ => pure ()
    let notices : Async Unit := do
      for n in ← s.takeNotices do
        match n with
        | .pushed items => perform (← tell (.pushed items))
        | .refusedSubscription e => perform (← tell (.refused e))
        | .send _ | .opened | .reply .. | .close _ => pure ()
    perform (← tell .opened)
    let mut probe : Probe := { heard_ms := ← IO.monoMsNow }
    let mut reading : Option (Task (Except IO.Error (Option ByteArray))) := none
    repeat
      notices
      discard <| s.replies.modifyGet fun rs => ((), ([] : List (Nat × Conn.Reply)))
      if (← s.closed) || (← restart.get) then break
      -- Drain any decrypted bytes already buffered in TLS before waiting on the socket.
      if let some t ← s.tls.get then
        let used := (← s.conn.get).buffer.size
        let room := min (max 1 (s.cfg.buffer_max_bytes + 1 - used)) 65536
        let buffered ← t.read room.toUInt32
        unless buffered.isEmpty do
          probe := probe.heard (← IO.monoMsNow)
          s.tell (.received buffered)
          continue
      let read ← match reading with
        | some read => pure read
        | none => (s.socket.recv? 65536).asTask
      reading := some read
      let mut got := none
      if ← IO.hasFinished read then got := some (← (IO.wait read : BaseIO _))
      else
        let (next, wake) := probe.wake cfg (← IO.monoMsNow)
        probe := next
        match wake with
        | .dead => break
        | .ask =>
          let id ← s.next.modifyGet fun n => (n, n + 1)
          s.tell (.submit id ["PING".toUTF8])
        | .sleep ms =>
          let sleep ← (Std.Async.Sleep.mk (.ofNat ms)).block
          let timer ← sleep.wait.asTask
          got ← (IO.waitAny [read.map (sync := true) some, Task.map (sync := true) (fun _ => none) timer] :
            BaseIO _)
          sleep.stop
      let some result := got | continue
      reading := none
      if result matches .ok (some _) then probe := probe.heard (← IO.monoMsNow)
      s.tell (← arrived s result)
  finally
    s.close

/-- Start the subscriber: connect, subscribe, read, and connect again after it closes, until
the handle is stopped. Runs on a dedicated thread so `IO.waitAny` does not occupy the Async pool. -/
def start (client : Client.Config) (cfg : Config) (deliver : Delivery → BaseIO Unit) :
    Async Handle := do
  let h : Handle := { stopped := ← IO.mkRef false, session := ← IO.mkRef none }
  let state ← IO.mkRef ({} : State)
  let loop : IO Unit := do
    while !(← h.stopped.get) do
      match ← IO.wait (← (connect client).asTask) with
      | .ok (some s) =>
        h.session.set (some s)
        -- Read after the session is kept, so a stop meanwhile closes it here or there.
        if ← h.stopped.get then
          discard <| IO.wait (← s.close.asTask)
        else
          discard <| IO.wait (← (observing (listen cfg state deliver s)).asTask)
        h.session.set none
      | .ok none | .error _ => pure ()
      let actions ← state.modifyGet fun st => let (st, actions) := step cfg st .closed; (actions, st)
      for a in actions do
        if let .reconnect ms := a then
          unless ← h.stopped.get do IO.sleep ms.toUInt32
  discard <| IO.asTask loop (prio := .dedicated)
  return h

end Lanes.Redis.Subscriber
