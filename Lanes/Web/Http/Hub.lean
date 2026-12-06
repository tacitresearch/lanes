/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import Lanes.Web.Http.Upgrade
public import Lanes.Web.Http.WebSocket

/-!
Bounded pub/sub hub state for WebSocket topics: subscriptions per topic, reverse membership for
O(topics) disconnect cleanup, explicit bounds on topics, per-topic subscribers, and total
subscriptions, plus `Hub.Bridge`, resharding, and publish outcome helpers.
-/

@[expose] public section

namespace Lanes.Http.Hub

/-- Every limit of a hub is explicit. -/
structure Config where
  /-- Maximum distinct topics with at least one subscriber. -/
  topics_max : Nat := 4096
  /-- Maximum total `(topic, subscriber)` pairs across all topics. -/
  subs_max : Nat := 65536
  /-- Maximum subscribers in any one topic. -/
  subs_per_topic_max : Nat := 4096
  /-- Maximum topics any single subscriber may join at once. -/
  topics_per_sub_max : Nat := 64
  /-- Maximum UTF-8 byte length of a topic name. -/
  topic_bytes_max : Nat := 256
  /-- Maximum queued messages in any single socket's bounded mailbox before slow-consumer drop. -/
  mailbox_max : Nat := 256
  /-- Maximum byte size of a single published or sent message payload. -/
  message_bytes_max : Nat := 1048576
  /-- Maximum queued outbound messages waiting for the ordered cross-instance bridge publisher. -/
  bridge_queue_max : Nat := 4096
  deriving DecidableEq, Repr

/-- Explicit outcome of a hub publish or send (never silent drops). -/
inductive PublishOutcome where
  | ok (delivered : Nat)
  | stopped
  | unattached
  | messageTooLarge (bytes : Nat) (limit : Nat)
  | partialDrop (delivered : Nat) (dropped : Nat) (bridgeDropped : Bool := false)
  deriving DecidableEq, Repr

def PublishOutcome.succeeded : PublishOutcome → Bool
  | .ok _ | .partialDrop _ _ _ => true
  | .stopped | .unattached | .messageTooLarge .. => false

/-- Explicit lifecycle/drop/gap/limit events surfaced by a `Hub` or `Hub.Bridge`. -/
inductive Event where
  /-- A slow socket's bounded mailbox overflowed (`mailbox_max`); only that socket was dropped. -/
  | mailboxFull (socket : Nat) (limit : Nat)
  /-- A message exceeded `message_bytes_max` or a bridge payload limit. -/
  | messageTooLarge (topic : String) (bytes : Nat) (limit : Nat)
  /-- The ordered bridge publish queue overflowed and dropped a message for `topic`. -/
  | bridgeDropped (topic : String)
  /-- The cross-instance bridge reported a gap or reconnect where messages may have been missed. -/
  | bridgeGap (topic : Option String)
  deriving DecidableEq, Repr

/-- Result of attempting to enqueue one message into a socket's bounded mailbox. -/
inductive EnqueueResult where
  | enqueued
  | full
  deriving DecidableEq, Repr

/-- Per-socket bounded FIFO mailboxes: each socket has its own queue bounded by `limit`,
so a slow consumer overflowing its mailbox never drops or delays any other socket's messages. -/
structure Mailboxes (Id α : Type) [BEq Id] [Hashable Id] where
  queues : Std.HashMap Id (Array α) := {}
  overflowed : Std.HashSet Id := ∅

namespace Mailboxes

variable {Id α : Type} [BEq Id] [Hashable Id]

def empty : Mailboxes Id α := {}

/-- Enqueue `msg` into `id`'s mailbox if its size is below `limit`; otherwise mark only `id`
overflowed and leave every other socket's mailbox untouched. -/
def push (limit : Nat) (id : Id) (msg : α) (m : Mailboxes Id α) : EnqueueResult × Mailboxes Id α :=
  let q := m.queues[id]?.getD #[]
  if q.size < limit then
    (.enqueued, { m with queues := m.queues.insert id (q.push msg) })
  else
    (.full, { m with overflowed := m.overflowed.insert id })

/-- Remove `id`'s mailbox and overflow mark (e.g. on socket close). -/
def remove (id : Id) (m : Mailboxes Id α) : Mailboxes Id α :=
  { queues := m.queues.erase id, overflowed := m.overflowed.erase id }

/-- Drain all queued per-socket batches and overflowed socket ids, resetting to empty. -/
def drain (m : Mailboxes Id α) : List (Id × Array α) × List Id × Mailboxes Id α :=
  (m.queues.toList, m.overflowed.toList, {})

end Mailboxes

/-- Pure pub/sub membership tables for subscribers of type `Id`. -/
structure State (Id : Type) [BEq Id] [Hashable Id] where
  topics : Std.HashMap String (Std.HashSet Id) := {}
  members : Std.HashMap Id (Std.HashSet String) := {}
  total : Nat := 0

namespace State

variable {Id : Type} [BEq Id] [Hashable Id]

def empty : State Id := {}

/-- Whether `id` is currently subscribed to `topic`. -/
def subscribed (s : State Id) (topic : String) (id : Id) : Bool :=
  match s.topics[topic]? with
  | some set => set.contains id
  | none => false

/-- All subscribers currently in `topic`. -/
def subscribers (s : State Id) (topic : String) : List Id :=
  match s.topics[topic]? with
  | some set => set.toList
  | none => []

/-- Number of active topics with at least one subscriber. -/
def topicCount (s : State Id) : Nat := s.topics.size

/-- Number of subscribers currently in `topic`. -/
def subscriberCount (s : State Id) (topic : String) : Nat :=
  match s.topics[topic]? with
  | some set => set.size
  | none => 0

/-- Subscribe `id` to `topic`, subject to `cfg`'s bounds. Idempotent when already subscribed;
returns `false` without changing state if any bound would be exceeded. -/
def subscribe (cfg : Config) (topic : String) (id : Id) (s : State Id) : Bool × State Id :=
  let subTopics := (s.members[id]?.map (·.size)).getD 0
  match s.topics[topic]? with
  | some set =>
    if set.contains id then (true, s)
    else if cfg.topic_bytes_max < topic.utf8ByteSize || cfg.topics_per_sub_max ≤ subTopics
        || cfg.subs_per_topic_max ≤ set.size || cfg.subs_max ≤ s.total then (false, s)
    else
      let set' := set.insert id
      let mems := (s.members[id]?.getD {}).insert topic
      (true, { topics := s.topics.insert topic set'
               members := s.members.insert id mems
               total := s.total + 1 })
  | none =>
    if cfg.topic_bytes_max < topic.utf8ByteSize || cfg.topics_per_sub_max ≤ subTopics
        || cfg.topics_max ≤ s.topics.size || cfg.subs_per_topic_max == 0
        || cfg.subs_max ≤ s.total then
      (false, s)
    else
      let set' := ({} : Std.HashSet Id).insert id
      let mems := (s.members[id]?.getD {}).insert topic
      (true, { topics := s.topics.insert topic set'
               members := s.members.insert id mems
               total := s.total + 1 })

/-- Remove `id` from `topic`, pruning empty topic and member entries. -/
def unsubscribe (topic : String) (id : Id) (s : State Id) : State Id :=
  match s.topics[topic]? with
  | none => s
  | some set =>
    if !set.contains id then s
    else
      let set' := set.erase id
      let topics := if set'.isEmpty then s.topics.erase topic else s.topics.insert topic set'
      let members := match s.members[id]? with
        | none => s.members
        | some ts =>
          let ts' := ts.erase topic
          if ts'.isEmpty then s.members.erase id else s.members.insert id ts'
      { topics, members, total := s.total - 1 }

/-- Remove `id` from every topic it is subscribed to. -/
def leave (id : Id) (s : State Id) : State Id :=
  match s.members[id]? with
  | none => s
  | some ts => ts.toList.foldl (fun acc topic => acc.unsubscribe topic id) s

/-- Topics `id` is currently subscribed to. -/
def memberTopics (id : Id) (s : State Id) : List String :=
  match s.members[id]? with
  | some ts => ts.toList
  | none => []

end State

/-- Cross-instance transport for a `Hub`: publishes local topic messages in FIFO order to peer
instances and delivers peer messages + gap notices back to local subscribers. -/
structure Bridge where
  /-- Publish `m` on `topic` to peer instances (runs sequentially on the hub's bridge worker).
  Returns `false` if dropped (e.g. transport error or payload limit exceeded). -/
  publish : String → Lanes.WebSocket.Message → BaseIO Bool
  /-- Start receiving peer messages (`deliver topic m`) and gap notices (`onGap topic?`).
  Returns a stop action. -/
  listen : (String → Lanes.WebSocket.Message → BaseIO Unit) → (Option String → BaseIO Unit) → IO (BaseIO Unit)
  /-- Optional hook invoked when the first local subscriber joins `topic` (for per-topic channels). -/
  onSubscribe : String → BaseIO Unit := fun _ => pure ()
  /-- Optional hook invoked when the last local subscriber leaves `topic`. -/
  onUnsubscribe : String → BaseIO Unit := fun _ => pure ()
  /-- Optional transport payload byte limit (e.g. 7999 bytes for PostgreSQL `NOTIFY`). -/
  payload_max : Option Nat := none

def messageByteSize : Lanes.WebSocket.Message → Nat
  | .text s => s.utf8ByteSize
  | .binary b => b.size

def messageToPush : Lanes.WebSocket.Message → Upgrade.Push
  | .text s => .text s
  | .binary b => .binary b

def shardIndex (coreIdx shardCount : Nat) : Nat :=
  coreIdx % max 1 shardCount

/-- Re-partition an array of shard states into `max 1 cores` shards keyed by `coreOf`. -/
def reshard {SubId : Type} [BEq SubId] [Hashable SubId] (cfg : Config) (coreOf : SubId → Nat)
    (cores : Nat) (states : Array (State SubId)) : Array (State SubId) := Id.run do
  let n := max 1 cores
  let mut fresh : Array (State SubId) := Array.replicate n .empty
  for st in states do
    for (topic, subs) in st.topics.toList do
      for id in subs.toList do
        let idx := shardIndex (coreOf id) n
        if h : idx < fresh.size then
          fresh := fresh.set idx (fresh[idx].subscribe cfg topic id).2
  return fresh

/-- Count distinct topics across all shard states. -/
def distinctTopicCount {SubId : Type} [BEq SubId] [Hashable SubId]
    (states : Array (State SubId)) : Nat := Id.run do
  let mut seen : Std.HashSet String := ∅
  for st in states do
    for (t, _) in st.topics.toList do
      seen := seen.insert t
  return seen.size

/-- Classify local + bridge delivery counts into a `PublishOutcome`. -/
def publishOutcome (delivered dropped : Nat) (bridgeOk : Bool) : PublishOutcome :=
  if dropped == 0 && bridgeOk then .ok delivered
  else .partialDrop delivered dropped (!bridgeOk)

end Lanes.Http.Hub
