/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Hub
public import Lanes.Web.Http.WebSocketHandler
public import Std.Sync.Channel

/-!
Thread-safe IO wrapper around the bounded pub/sub hub (`Lanes/Web/Http/Hub.lean`), with an
optional cross-instance `Bridge` (e.g. PostgreSQL `LISTEN/NOTIFY` or Redis pub/sub). Decides
nothing here (rule 3.9): all membership and bound checks live in `Hub.State`.
-/

public section

namespace Lanes.Http

open Lanes.WebSocket

/-- Cross-instance transport for a `Hub`: publishes local topic messages to peer instances and
delivers peer messages back to local subscribers. -/
structure Hub.Bridge where
  /-- Publish `m` on `topic` to peer instances. Must not block a core loop. -/
  publish : String → Message → BaseIO Unit
  /-- Start receiving peer messages and invoke `deliver topic m` for each. Returns a stop action. -/
  listen : (String → Message → BaseIO Unit) → IO (BaseIO Unit)

/-- A bounded in-process pub/sub hub shared across all cores of a server, optionally bridged
across instances. -/
structure Hub where
  private mk ::
  config : Hub.Config
  private state : IO.Ref (Hub.State ReqId)
  private deliver : IO.Ref (Option (ReqId → Response → BaseIO Unit))
  private stopped : IO.Ref Bool
  private bridge : Option Hub.Bridge
  private stopBridge : IO.Ref (BaseIO Unit)
  private bridgeQueue : Option (Std.CloseableChannel (String × Message))

namespace Hub

/-- Create a hub with explicit bounds `config` and an optional cross-instance `bridge`. -/
def new (config : Config := {}) (bridge : Option Bridge := none) : IO Hub := do
  let bridgeQueue ← match bridge with
    | some _ => some <$> Std.CloseableChannel.new (some (max 1 config.subs_per_topic_max))
    | none => pure none
  return {
    config
    state := ← IO.mkRef .empty
    deliver := ← IO.mkRef none
    stopped := ← IO.mkRef false
    bridge
    stopBridge := ← IO.mkRef (pure ())
    bridgeQueue
  }

/-- Deliver `m` to local subscribers of `topic`, optionally skipping `skip`. Returns `false` if
the hub is stopped or not attached to a running server. -/
def deliverLocal (h : Hub) (topic : String) (m : Message) (skip : Option ReqId := none) :
    BaseIO Bool := do
  if ← h.stopped.get then return false
  let some send ← h.deliver.get | return false
  let subs := (← h.state.get).subscribers topic
  let response := m.toResponse
  for id in subs do
    if skip != some id then send id response
  return true

/-- Attach `h` to a running server's per-core delivery function and start any configured bridge. -/
def attach (h : Hub) (send : ReqId → Response → BaseIO Unit) : IO Unit := do
  h.stopped.set false
  h.deliver.set (some send)
  if let (some b, some q) := (h.bridge, h.bridgeQueue) then
    let worker : BaseIO Unit := do
      repeat
        let some (topic, m) ← q.sync.recv | break
        if !(← h.stopped.get) then b.publish topic m
    discard <| BaseIO.asTask worker
    let stop ← b.listen fun topic m => discard <| h.deliverLocal topic m
    h.stopBridge.set (do discard <| q.close.toBaseIO; stop)

/-- Stop `h`: future publishes return `false` and any bridge listener is stopped. -/
def stop (h : Hub) : BaseIO Unit := do
  h.stopped.set true
  h.deliver.set none
  let stopB ← h.stopBridge.modifyGet fun s => (s, pure ())
  stopB

/-- Subscribe `id` to `topic` subject to `h.config` bounds. -/
def subscribe (h : Hub) (topic : String) (id : ReqId) : BaseIO Bool :=
  h.state.modifyGet fun s => s.subscribe h.config topic id

/-- Unsubscribe `id` from `topic`. -/
def unsubscribe (h : Hub) (topic : String) (id : ReqId) : BaseIO Unit :=
  h.state.modify fun s => s.unsubscribe topic id

/-- Remove `id` from every topic it is subscribed to. -/
def leave (h : Hub) (id : ReqId) : BaseIO Unit :=
  h.state.modify fun s => s.leave id

def subscriberCount (h : Hub) (topic : String) : BaseIO Nat :=
  return (← h.state.get).subscriberCount topic

def topicCount (h : Hub) : BaseIO Nat :=
  return (← h.state.get).topicCount

private def enqueueBridge (h : Hub) (topic : String) (m : Message) : BaseIO Unit := do
  if let some q := h.bridgeQueue then
    discard <| q.trySend (topic, m)

/-- Publish `m` to every subscriber of `topic` (locally and across any configured bridge). -/
def publish (h : Hub) (topic : String) (m : Message) : BaseIO Bool := do
  let ok ← h.deliverLocal topic m
  if ok then h.enqueueBridge topic m
  return ok

/-- Publish `m` to every subscriber of `topic` except `sender` (and across any configured bridge). -/
def publishOthers (h : Hub) (topic : String) (sender : ReqId) (m : Message) : BaseIO Bool := do
  let ok ← h.deliverLocal topic m (skip := some sender)
  if ok then h.enqueueBridge topic m
  return ok

/-- Push `m` directly to one socket `id`. Returns `false` once the server has stopped. -/
def send (h : Hub) (id : ReqId) (m : Message) : BaseIO Bool := do
  if ← h.stopped.get then return false
  let some push ← h.deliver.get | return false
  push id m.toResponse
  return true

/-- Ask the server to close socket `id` with `code` and `reason`. -/
def close (h : Hub) (id : ReqId) (code : Nat := 1000) (reason : String := "") : BaseIO Bool := do
  if ← h.stopped.get then return false
  let some push ← h.deliver.get | return false
  push id (WebSocket.close code reason)
  return true

end Hub

end Lanes.Http
