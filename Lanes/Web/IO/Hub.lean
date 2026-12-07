/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Hub
public import Lanes.Web.Http.HubFrame
public import Lanes.Web.Http.Upgrade
public import Lanes.Web.Http.WebSocketSession
public import Lanes.Web.IO.Cores.Types
public import Std.Sync.Channel

/-!
Per-core sharded IO pub/sub hub (`Lanes/Web/Http/Hub.lean`): thin IO shell holding sharded
`IO.Ref (Hub.State ReqId)` tables, delivery callback, and optional FIFO cross-instance bridge worker.
-/

public section

namespace Lanes.Http

open Lanes.WebSocket

/-- Per-core sharded pub/sub hub shared across all cores of a server, optionally bridged across
instances with explicit drop/gap/size-limit surfacing. -/
structure Hub where
  private mk ::
  config : Hub.Config
  private shards : IO.Ref (Array (IO.Ref (Hub.State ReqId)))
  private deliver : IO.Ref (Option (ReqId → Upgrade.Push → BaseIO Hub.EnqueueResult))
  private stopped : IO.Ref Bool
  private bridge : Option Hub.Bridge
  private onEvent : Hub.Event → BaseIO Unit
  private stopBridge : IO.Ref (BaseIO Unit)
  private bridgeQueue : Option (Std.CloseableChannel (String × Message))
  private bridgeWorker : IO.Ref (Option (Task Unit))

namespace Hub

/-- Create a sharded hub with explicit bounds `config`, optional cross-instance `bridge`, and
explicit event callback `onEvent` surfacing drops, gaps, and size limits. -/
def new (config : Config := {}) (bridge : Option Bridge := none)
    (onEvent : Event → BaseIO Unit := fun _ => pure ()) : IO Hub := do
  let bridgeQueue ← match bridge with
    | some _ => some <$> Std.CloseableChannel.new (some (max 1 config.bridge_queue_max))
    | none => pure none
  let initialShard ← IO.mkRef (Hub.State.empty : Hub.State ReqId)
  return {
    config
    shards := ← IO.mkRef #[initialShard]
    deliver := ← IO.mkRef none
    stopped := ← IO.mkRef false
    bridge
    onEvent
    stopBridge := ← IO.mkRef (pure ())
    bridgeQueue
    bridgeWorker := ← IO.mkRef none
  }

private def shardFor (h : Hub) (id : ReqId) : BaseIO (IO.Ref (Hub.State ReqId)) := do
  let arr ← h.shards.get
  match arr[shardIndex (Cores.coreOf id) arr.size]? with
  | some ref => return ref
  | none =>
    match arr[0]? with
    | some ref => return ref
    | none => IO.mkRef .empty

/-- Resize sharded tables to `cores` shards when attaching, migrating any pre-attached subscriptions. -/
private def ensureShards (h : Hub) (cores : Nat) : BaseIO Unit := do
  let n := max 1 cores
  let cur ← h.shards.get
  if cur.size == n then return
  let states ← cur.mapM (·.get)
  let fresh ← (reshard h.config Cores.coreOf n states).mapM IO.mkRef
  h.shards.set fresh

/-- Deliver `m` to local subscribers of `topic` across all core shards, optionally skipping `skip`.
Surfaces slow-consumer mailbox drops via `h.onEvent` and returns `(delivered, dropped)`. -/
private def deliverLocalDetailed (h : Hub) (topic : String) (m : Message) (skip : Option ReqId := none) :
    BaseIO (Option (Nat × Nat)) := do
  if ← h.stopped.get then return none
  let some send ← h.deliver.get | return none
  let push := m.push
  let mut delivered := 0
  let mut dropped := 0
  for shard in ← h.shards.get do
    let subs := (← shard.get).subscribers topic
    for id in subs do
      if skip != some id then
        match ← send id push with
        | .enqueued => delivered := delivered + 1
        | .full =>
          dropped := dropped + 1
          h.onEvent (.mailboxFull id h.config.mailbox_max)
  return some (delivered, dropped)

/-- Deliver `m` to local subscribers of `topic`, optionally skipping `skip`. Returns `false` if
the hub is stopped or not attached to a running server. -/
def deliverLocal (h : Hub) (topic : String) (m : Message) (skip : Option ReqId := none) :
    BaseIO Bool :=
  Option.isSome <$> h.deliverLocalDetailed topic m skip

/-- Attach `h` to a running server's `cores`-sharded bounded-mailbox delivery function and start
any configured bridge with an ordered FIFO publish worker. -/
def attach (h : Hub) (cores : Nat) (send : ReqId → Upgrade.Push → BaseIO EnqueueResult) : IO Unit := do
  h.ensureShards cores
  h.stopped.set false
  h.deliver.set (some send)
  if let (some b, some q) := (h.bridge, h.bridgeQueue) then
    let worker : BaseIO Unit := do
      repeat
        let some (topic, m) ← q.sync.recv | break
        if !(← h.stopped.get) then
          let ok ← b.publish topic m
          unless ok do h.onEvent (.bridgeDropped topic)
    let task ← BaseIO.asTask (prio := .dedicated) worker
    h.bridgeWorker.set (some task)
    let stop ← b.listen
      (fun topic m => discard <| h.deliverLocal topic m)
      (fun topic? => h.onEvent (.bridgeGap topic?))
    h.stopBridge.set (do
      discard <| q.close.toBaseIO
      stop
      if let some t ← h.bridgeWorker.modifyGet fun w => (w, none) then
        IO.wait t)

/-- Stop `h`: future publishes return `.stopped`, bridge queue is closed, and bridge worker is joined. -/
def stop (h : Hub) : BaseIO Unit := do
  h.stopped.set true
  h.deliver.set none
  let stopB ← h.stopBridge.modifyGet fun s => (s, pure ())
  stopB

def subscriberCount (h : Hub) (topic : String) : BaseIO Nat := do
  (← h.shards.get).foldlM (fun total s => return total + (← s.get).subscriberCount topic) 0

def topicCount (h : Hub) : BaseIO Nat := do
  return distinctTopicCount (← (← h.shards.get).mapM (·.get))

/-- Subscribe `id` to `topic` in `id`'s core shard subject to `h.config` bounds. -/
def subscribe (h : Hub) (topic : String) (id : ReqId) : BaseIO Bool := do
  let hadBefore : Bool ← match h.bridge with
    | some _ => pure (decide ((← h.subscriberCount topic) > 0))
    | none => pure true
  let shard ← h.shardFor id
  let ok ← shard.modifyGet fun s => s.subscribe h.config topic id
  if ok && !hadBefore then
    if let some b := h.bridge then b.onSubscribe topic
  return ok

/-- Unsubscribe `id` from `topic` in `id`'s core shard. -/
def unsubscribe (h : Hub) (topic : String) (id : ReqId) : BaseIO Unit := do
  let shard ← h.shardFor id
  shard.modify fun s => s.unsubscribe topic id
  if let some b := h.bridge then
    if (← h.subscriberCount topic) == 0 then b.onUnsubscribe topic

/-- Remove `id` from every topic it is subscribed to in `id`'s core shard. -/
def leave (h : Hub) (id : ReqId) : BaseIO Unit := do
  let shard ← h.shardFor id
  let topics ← match h.bridge with
    | some _ => pure ((← shard.get).memberTopics id)
    | none => pure []
  shard.modify fun s => s.leave id
  if let some b := h.bridge then
    for t in topics do
      if (← h.subscriberCount t) == 0 then b.onUnsubscribe t

private def enqueueBridge (h : Hub) (topic : String) (m : Message) : BaseIO Bool := do
  match h.bridge, h.bridgeQueue with
  | some b, some q =>
    let bytes := messageByteSize m
    if let some lim := b.payload_max then
      if bytes > lim then
        h.onEvent (.messageTooLarge topic bytes lim)
        return false
    let ok ← q.trySend (topic, m)
    unless ok do h.onEvent (.bridgeDropped topic)
    return ok
  | some _, none | none, some _ | none, none => return true

private def publishCore (h : Hub) (topic : String) (m : Message) (skip : Option ReqId) :
    BaseIO PublishOutcome := do
  if ← h.stopped.get then return .stopped
  let bytes := messageByteSize m
  if bytes > h.config.message_bytes_max then
    h.onEvent (.messageTooLarge topic bytes h.config.message_bytes_max)
    return .messageTooLarge bytes h.config.message_bytes_max
  match ← h.deliverLocalDetailed topic m skip with
  | none => return .unattached
  | some (delivered, dropped) =>
    return publishOutcome delivered dropped (← h.enqueueBridge topic m)

/-- Publish `m` to every subscriber of `topic` with explicit drop/size-limit outcome. -/
def publishDetailed (h : Hub) (topic : String) (m : Message) : BaseIO PublishOutcome :=
  h.publishCore topic m none

/-- Publish `m` to every subscriber of `topic` except `sender` with explicit outcome. -/
private def publishOthersDetailed (h : Hub) (topic : String) (sender : ReqId) (m : Message) :
    BaseIO PublishOutcome :=
  h.publishCore topic m (some sender)

/-- Publish `m` to every subscriber of `topic` (locally and across any configured bridge). -/
def publish (h : Hub) (topic : String) (m : Message) : BaseIO Bool :=
  PublishOutcome.succeeded <$> h.publishDetailed topic m

/-- Publish `m` to every subscriber of `topic` except `sender` (and across any configured bridge). -/
def publishOthers (h : Hub) (topic : String) (sender : ReqId) (m : Message) : BaseIO Bool :=
  PublishOutcome.succeeded <$> h.publishOthersDetailed topic sender m

/-- Push `m` directly to one socket `id` with explicit size-limit and mailbox-drop outcome. -/
private def sendDetailed (h : Hub) (id : ReqId) (m : Message) : BaseIO PublishOutcome := do
  if ← h.stopped.get then return .stopped
  let bytes := messageByteSize m
  if bytes > h.config.message_bytes_max then
    h.onEvent (.messageTooLarge "" bytes h.config.message_bytes_max)
    return .messageTooLarge bytes h.config.message_bytes_max
  let some push ← h.deliver.get | return .unattached
  match ← push id m.push with
  | .enqueued => return .ok 1
  | .full =>
    h.onEvent (.mailboxFull id h.config.mailbox_max)
    return .partialDrop 0 1 false

/-- Push `m` directly to one socket `id`. Returns `false` once stopped or over size limit. -/
def send (h : Hub) (id : ReqId) (m : Message) : BaseIO Bool :=
  PublishOutcome.succeeded <$> h.sendDetailed id m

/-- Ask the server to close socket `id` with `code` and `reason`. -/
def close (h : Hub) (id : ReqId) (code : Nat := 1000) (reason : String := "") : BaseIO Bool := do
  if ← h.stopped.get then return false
  let some push ← h.deliver.get | return false
  discard <| push id (.close code reason)
  return true

end Hub

end Lanes.Http
