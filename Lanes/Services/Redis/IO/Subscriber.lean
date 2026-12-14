/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Redis.IO.Client
public import Lanes.Services.Redis.Subscriber
public import Lanes.Lib.Net.IO.Hint

/-!
The IO of a subscriber to Redis's pub/sub: a connection of its own, outside the pool, opened
again whenever it closes until it is stopped, and the subscriber (`Redis.Subscriber.step`) and
its probe (`Subscriber.Probe.wake`) told what happened and obeyed, deciding nothing here. What it
hands on goes to `deliver`, in order, on the one task that reads the connection, sends on it and
tells it. `Handle.stop` interrupts any reconnect wait or active socket and joins the background
thread.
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
  private connecting : IO.Ref (Option TCP.Socket.Client)
  private wake : Hint
  private task : Task (Except IO.Error Unit)

/-- Stop the subscriber, close any active or connecting socket, cancel any backoff wait, and join
the background thread. -/
def Handle.stop (h : Handle) : Async Unit := do
  h.stopped.set true
  h.wake.give
  if let some sock ← h.connecting.modifyGet fun s => (s, none) then
    discard sock.close.toBaseIO
  if let some s ← h.session.get then s.close
  discard <| Async.ofAsyncTask (h.task.map (sync := true) .ok)

/-- The bytes a read gave, as the connection is told them: through `Net.Transport`, bounded by
`buffer_max_bytes`, requiring `close_notify` on TLS EOF. -/
def arrived (s : Session) : Except IO.Error (Option ByteArray) → Async Conn.Event
  | .ok (some bytes) => do
    if bytes.isEmpty then return .broken
    let used := (← s.conn.get).buffer.size
    let room := min (max 1 (s.cfg.buffer_max_bytes + 1 - used)) 65536
    match ← observing (s.transport.feedAndRead bytes room) with
    | .ok decoded => return .received decoded
    | .error _ => return .broken
  | .ok none => do
    match s.transport.tls with
    | none => return .ended
    | some _ =>
      match ← (s.transport.isTlsClosed).toBaseIO with
      | .ok true => return .ended
      | .ok false | .error _ => return .broken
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
      if ← s.closed then break
      if ← restart.get then break
      -- Drain any decrypted bytes already buffered in TLS before waiting on the socket.
      if s.transport.tls.isSome then
        let used := (← s.conn.get).buffer.size
        let room := min (max 1 (s.cfg.buffer_max_bytes + 1 - used)) 65536
        let buffered ← s.transport.readBuffered room
        unless buffered.isEmpty do
          probe := probe.heard (← IO.monoMsNow)
          s.tell (.received buffered)
          continue
      let read ← match reading with
        | some read => pure read
        | none => (s.transport.socket.recv? 65536).asTask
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
          let timer ← Std.Internal.UV.Timer.mk (Deadline.clampMs ms) false
          let tick := (← timer.next).result?
          got ← (IO.waitAny [read.map (sync := true) some,
            Task.map (sync := true) (fun _ => none) tick] : BaseIO _)
          discard timer.stop.toBaseIO
      let some result := got | continue
      reading := none
      if result matches .ok (some _) then probe := probe.heard (← IO.monoMsNow)
      s.tell (← arrived s result)
  finally
    s.close

/-- Start the subscriber: connect, subscribe, read, and connect again after it closes, until
the handle is stopped. Runs on a dedicated thread joined by `Handle.stop`. -/
def start (client : Client.Config) (cfg : Config) (deliver : Delivery → BaseIO Unit) :
    Async Handle := do
  let stopped ← IO.mkRef false
  let session ← IO.mkRef (none : Option Session)
  let connecting ← IO.mkRef (none : Option TCP.Socket.Client)
  let wake ← Hint.new
  let state ← IO.mkRef ({} : State)
  let loop : IO Unit := do
    while !(← stopped.get) do
      let opened ← match ← (TCP.Socket.Client.mk : Async TCP.Socket.Client).asTask.toBaseIO with
        | .error _ => pure none
        | .ok sockTask =>
          match ← IO.wait sockTask with
          | .error _ => pure none
          | .ok sock =>
            connecting.set (some sock)
            if ← stopped.get then
              connecting.set none
              discard sock.close.toBaseIO
              pure none
            else
              let res ← IO.wait (← (connectOn client sock).asTask)
              connecting.set none
              match res with
              | .ok s => pure s
              | .error _ => pure none
      match opened with
      | some s =>
        session.set (some s)
        -- Read after the session is kept, so a stop meanwhile closes it here or there.
        if ← stopped.get then
          discard <| IO.wait (← s.close.asTask)
        else
          discard <| IO.wait (← (observing (listen cfg state deliver s)).asTask)
        session.set none
      | none => pure ()
      let actions ← state.modifyGet fun st => let (st, actions) := step cfg st .closed; (actions, st)
      for a in actions do
        if let .reconnect ms := a then
          unless ← stopped.get do
            let clamped := min ms (UInt32.size - 1)
            discard <| IO.wait (← (wake.wait clamped).asTask)
  let task ← IO.asTask loop (prio := .dedicated)
  return { stopped, session, connecting, wake, task }

end Lanes.Redis.Subscriber
