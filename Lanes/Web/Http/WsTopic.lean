/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Lanes.Db.Store
public import Lanes.Runtime.LoopPlace
public import Lanes.Web.Http.WebSocket

/-!
# Bounded WebSocket topic fan-out machines (`WsTopic`)

Pure, bounded per-core pub/sub state machines for coalescing shared WebSocket watch queries per
`(endpoint, topic)` on each core (`O(topics)` DB queries instead of `O(sockets)`):

1. **Cursor-stamped ring (`Topic`, `Hub`)** for `WsWatch.topic`: each `WsTopicBatch` carries a
   strictly monotonic `cursor : Int64` and its `frames`. Subscribers joining at `initCursor` replay
   only retained batches with `b.cursor > initCursor`. A ring buffer bounded by `ring_max`
   (batches), `ringBytes_max` (payload bytes), and `ringFrames_max` (frames) advances `floorCursor`
   on eviction; any subscriber whose cursor falls behind `floorCursor` is emitted as `.lagged`
   (runtime closes `1012 "lagged"`). Active topics are bounded by `topics_max`; new topics past the
   cap emit `.full` (runtime closes `1013 "topics full"`).
   **Important:** cursor polling (`WHERE id > cursor`) is only safe on tables with a true
   serialized per-topic monotonic cursor. `DbM.freshId` is unique, **not** monotonic (it stripes
   allocations across `pool.max` 1,024-ID lanes), and PostgreSQL MVCC commits concurrent
   transactions out of sequence order. For concurrent `live table` streams keyed by `DbM.freshId`,
   use `WsWatch.changes` + `TableRef.keysFromChanges` instead.

2. **Announcement-driven queue (`ChangeQueue`, `ChangeHub`)** for `WsWatch.changes`: buffers
   snapshot-safe `Db.Heard` commit announcements (`Db.Change` lists) per active `(endpoint, topic)`
   bounded by `changes_max` and `topics_max`, failing closed to `.lost` on `Db.Heard.lost` or
   overflow so no committed change is silently dropped.

Soundness theorems are proved in `Lanes/Web/Http/WsTopicSound.lean`.
-/

@[expose] public section

namespace Lanes.Http

open Lanes.Runtime (ReqId)

/-- One cursor-stamped batch of WebSocket frames returned by a shared topic watch query.
Each `WsTopicBatch` represents one indivisible cursor position: all of its `frames` are retained,
delivered, or evicted together as a single unit at `cursor`. -/
structure WsTopicBatch where
  cursor : Int64
  frames : List WebSocket.Message
  deriving DecidableEq, Repr

namespace WsTopic

/-- Payload byte length of one WebSocket message. -/
def messageBytes : WebSocket.Message → Nat
  | .text s => s.utf8ByteSize
  | .binary b => b.size

/-- Total payload byte length of one `WsTopicBatch`. -/
def batchBytes (b : WsTopicBatch) : Nat :=
  (b.frames.map messageBytes).sum

/-- Total payload byte length of a ring of batches. -/
def ringBytes (ring : List WsTopicBatch) : Nat :=
  (ring.map batchBytes).sum

/-- Total frame count across all batches in a ring (bounds empty-frame fan-out/storage). -/
def ringFrames (ring : List WsTopicBatch) : Nat :=
  (ring.map fun b => b.frames.length).sum

@[simp] theorem ringBytes_nil : ringBytes [] = 0 := rfl
@[simp] theorem ringBytes_cons (b : WsTopicBatch) (bs : List WsTopicBatch) :
    ringBytes (b :: bs) = batchBytes b + ringBytes bs := rfl
@[simp] theorem ringBytes_append (a b : List WsTopicBatch) :
    ringBytes (a ++ b) = ringBytes a + ringBytes b := by
  simp [ringBytes, List.map_append, List.sum_append]

@[simp] theorem ringFrames_nil : ringFrames [] = 0 := rfl
@[simp] theorem ringFrames_cons (b : WsTopicBatch) (bs : List WsTopicBatch) :
    ringFrames (b :: bs) = b.frames.length + ringFrames bs := rfl
@[simp] theorem ringFrames_append (a b : List WsTopicBatch) :
    ringFrames (a ++ b) = ringFrames a + ringFrames b := by
  simp [ringFrames, List.map_append, List.sum_append]

/-- Explicit Tiger Style bounds for per-core WebSocket topic coalescing (`RouterOptions.wsTopics`). -/
structure Config where
  /-- Maximum active `(endpoint, topic)` keys per core (`1013 "topics full"` past this bound). -/
  topics_max : Nat := 1024
  /-- Maximum retained cursor-stamped batches per topic ring. -/
  ring_max : Nat := 256
  /-- Maximum batches accepted from a single `poll` result. -/
  batch_max : Nat := 1024
  /-- Maximum total payload bytes retained in one topic ring. -/
  ringBytes_max : Nat := 4 * 1024 * 1024
  /-- Maximum total WebSocket frames (including empty frames) retained in one topic ring. -/
  ringFrames_max : Nat := 4096
  /-- Maximum queued `Db.Change` entries per active `WsWatch.changes` topic before failing closed
  to `.lost`. -/
  changes_max : Nat := 2048
  deriving DecidableEq, Repr

/-- Namespaced topic key `(endpointName, topicName)` per core. -/
abbrev TopicKey := String × String

/-- Runtime effect emitted by `WsTopic.Topic` / `WsTopic.Hub` transitions. -/
inductive Action where
  /-- Deliver `frames` for `cursor` to subscriber `id` (runtime advances cursor state & pushes). -/
  | push (id : ReqId) (cursor : Int64) (frames : List WebSocket.Message)
  /-- Subscriber fell behind `floorCursor` (runtime closes `1012 "lagged"` and unsubscribes). -/
  | lagged (id : ReqId)
  /-- `topics_max` reached for a new topic (runtime closes `1013 "topics full"`). -/
  | full (id : ReqId)
  deriving DecidableEq, Repr

/-- Per-topic bounded ring and subscriber cursor table (expected amortized `O(1)` hash-map lookup,
upsert, and erase). -/
structure Topic where
  headCursor : Int64
  floorCursor : Int64
  ring : List WsTopicBatch := []
  subs : Std.HashMap ReqId Int64 := {}

namespace Topic

/-- Fresh topic seeded by its first subscriber `id` at `initCursor`. -/
def init (id : ReqId) (initCursor : Int64) : Topic where
  headCursor := initCursor
  floorCursor := initCursor
  ring := []
  subs := ({} : Std.HashMap ReqId Int64).insert id initCursor

/-- Look up subscriber `id`'s cursor (expected amortized `O(1)`). -/
def subCursor? (t : Topic) (id : ReqId) : Option Int64 :=
  t.subs[id]?

/-- Number of active subscribers on this topic (`O(1)`). -/
def subCount (t : Topic) : Nat :=
  t.subs.size

/-- Whether this topic has no active subscribers (`O(1)`). -/
def isEmpty (t : Topic) : Bool :=
  t.subs.isEmpty

/-- Join an existing topic at `initCursor`.
If `initCursor < t.floorCursor`, the subscriber's snapshot is behind the ring floor and cannot
safely catch up, so `.lagged id` is emitted without subscribing. Otherwise any retained batches
with `b.cursor > initCursor` are replayed immediately (linear in retained ring length) and `id`'s
cursor is recorded in `subs` (expected amortized `O(1)`). -/
def join (t : Topic) (id : ReqId) (initCursor : Int64) : Topic × List Action :=
  if initCursor < t.floorCursor then
    ({ t with subs := t.subs.erase id }, [.lagged id])
  else
    let toSend := t.ring.filter (fun b => initCursor < b.cursor)
    let newCursor := (toSend.getLast?.map (·.cursor)).getD initCursor
    let acts := toSend.map fun b => Action.push id b.cursor b.frames
    ({ t with subs := t.subs.insert id newCursor }, acts)

/-- Remove subscriber `id` from the topic (expected amortized `O(1)`). -/
def leave (t : Topic) (id : ReqId) : Topic :=
  { t with subs := t.subs.erase id }

/-- Advance subscriber `id`'s cursor to `max oldCursor cursor` (expected amortized `O(1)`; never
moving backwards; no-op if `id` is not subscribed). -/
def advanceSub (t : Topic) (id : ReqId) (cursor : Int64) : Topic :=
  match t.subs[id]? with
  | none => t
  | some c =>
    if c < cursor then { t with subs := t.subs.insert id cursor }
    else t

/-- Filter incoming batches to those with strictly ascending cursors above `head`. -/
def acceptBatches (head : Int64) : List WsTopicBatch → Int64 × List WsTopicBatch
  | [] => (head, [])
  | b :: rest =>
    if head < b.cursor then
      let (head', rest') := acceptBatches b.cursor rest
      (head', b :: rest')
    else
      acceptBatches head rest

/-- Evict oldest batches from the front of `ring` until `ring.length ≤ cfg.ring_max`,
`ringBytes ring ≤ cfg.ringBytes_max`, and `ringFrames ring ≤ cfg.ringFrames_max`, advancing
`floor` to each evicted batch's cursor. -/
def evict (cfg : Config) (floor : Int64) : List WsTopicBatch → Int64 × List WsTopicBatch
  | [] => (floor, [])
  | b :: rest =>
    if (b :: rest).length ≤ cfg.ring_max &&
        ringBytes (b :: rest) ≤ cfg.ringBytes_max &&
        ringFrames (b :: rest) ≤ cfg.ringFrames_max then
      (floor, b :: rest)
    else
      evict cfg b.cursor rest

/-- Single subscriber step for `fanOut`: evict lagged subscribers (`subCur < floor`) with
`.lagged`, otherwise emit `.push` actions for every batch in `ring` strictly above `subCur`
(preserving ascending batch order) and record the advanced cursor. -/
def fanOutStep (floor : Int64) (ring : List WsTopicBatch)
    (acc : Std.HashMap ReqId Int64 × List Action) (id : ReqId) (subCur : Int64) :
    Std.HashMap ReqId Int64 × List Action :=
  if subCur < floor then
    (acc.1, Action.lagged id :: acc.2)
  else
    let toSend := ring.filter (fun b => subCur < b.cursor)
    let newCur := (toSend.getLast?.map (·.cursor)).getD subCur
    let acts' := toSend.foldr (fun b rest => Action.push id b.cursor b.frames :: rest) acc.2
    (acc.1.insert id newCur, acts')

/-- Fan out `ring` to `subs` against `floor`: subscribers with `subCur < floor` are evicted with
`.lagged`; remaining subscribers receive every batch in `ring` with `subCur < b.cursor` and have
their cursor advanced to the last delivered batch's cursor. -/
def fanOut (floor : Int64) (ring : List WsTopicBatch)
    (subs : Std.HashMap ReqId Int64) : Std.HashMap ReqId Int64 × List Action :=
  subs.fold (fanOutStep floor ring) (Std.HashMap.emptyWithCapacity subs.size, [])

/-- Apply one shared poll result `rawBatches` to topic `t` under bounds `cfg`. -/
def applyPoll (cfg : Config) (t : Topic) (rawBatches : List WsTopicBatch) :
    Topic × List Action :=
  let (head', accepted) := acceptBatches t.headCursor (rawBatches.take cfg.batch_max)
  let (floor', ring') := evict cfg t.floorCursor (t.ring ++ accepted)
  let (subs', acts) := fanOut floor' ring' t.subs
  ({ headCursor := head', floorCursor := floor', ring := ring', subs := subs' }, acts)

end Topic

/-- Per-core table of active topics bounded by `Config.topics_max`. -/
structure Hub where
  topics : List (TopicKey × Topic) := []

namespace Hub

def empty : Hub := {}

def topic? (h : Hub) (key : TopicKey) : Option Topic :=
  (h.topics.find? (fun p => p.1 == key)).map (·.2)

def upsertTopic (key : TopicKey) (t : Topic) : List (TopicKey × Topic) → List (TopicKey × Topic)
  | [] => [(key, t)]
  | (k, old) :: rest =>
    if k == key then (k, t) :: rest
    else (k, old) :: upsertTopic key t rest

def eraseTopic (key : TopicKey) : List (TopicKey × Topic) → List (TopicKey × Topic)
  | [] => []
  | (k, old) :: rest =>
    if k == key then eraseTopic key rest
    else (k, old) :: eraseTopic key rest

/-- Join subscriber `id` to `key` at `initCursor`, respecting `cfg.topics_max`. -/
def join (cfg : Config) (h : Hub) (key : TopicKey) (id : ReqId) (initCursor : Int64) :
    Hub × List Action :=
  match h.topic? key with
  | some t =>
    let (t', acts) := t.join id initCursor
    let topics' := if t'.subs.isEmpty then eraseTopic key h.topics else upsertTopic key t' h.topics
    ({ topics := topics' }, acts)
  | none =>
    if h.topics.length ≥ cfg.topics_max then
      (h, [.full id])
    else
      ({ topics := (key, Topic.init id initCursor) :: h.topics }, [])

/-- Remove subscriber `id` from `key`. Returns `(hub', erased)` where `erased = true` iff the
topic had no remaining subscribers and was removed from the hub. -/
def leave (h : Hub) (key : TopicKey) (id : ReqId) : Hub × Bool :=
  match h.topic? key with
  | none => (h, false)
  | some t =>
    let t' := t.leave id
    if t'.subs.isEmpty then
      ({ topics := eraseTopic key h.topics }, true)
    else
      ({ topics := upsertTopic key t' h.topics }, false)

/-- Advance subscriber `id`'s cursor on `key`. -/
def advanceSub (h : Hub) (key : TopicKey) (id : ReqId) (cursor : Int64) : Hub :=
  match h.topic? key with
  | none => h
  | some t => { topics := upsertTopic key (t.advanceSub id cursor) h.topics }

/-- Apply one shared poll result `rawBatches` to `key`, erasing the topic if all subscribers
were evicted as lagged. -/
def applyPoll (cfg : Config) (h : Hub) (key : TopicKey) (rawBatches : List WsTopicBatch) :
    Hub × List Action :=
  match h.topic? key with
  | none => (h, [])
  | some t =>
    let (t', acts) := t.applyPoll cfg rawBatches
    let topics' := if t'.subs.isEmpty then eraseTopic key h.topics else upsertTopic key t' h.topics
    ({ topics := topics' }, acts)

end Hub

/-! ### Bounded announcement-driven change queue (`ChangeQueue`, `ChangeHub`) -/

/-- Bounded fail-closed queue of committed `Db.Change` entries for one active `WsWatch.changes`
topic on a core. Any `Db.Heard.lost` event or overflow past `Config.changes_max` transitions
stickily to `.lost`, instructing the runtime to deliver `onLost` or close `1012 "lagged"` rather
than silently dropping committed changes. -/
inductive ChangeQueue where
  | ready (changes : List Db.Change)
  | lost
  deriving DecidableEq, Repr

namespace ChangeQueue

def empty : ChangeQueue := .ready []

def Bounded (cap : Nat) : ChangeQueue → Prop
  | .ready cs => cs.length ≤ cap
  | .lost => True

/-- Push one `Db.Heard` announcement into `q` under bound `cap`. Fails closed to `.lost` on
previous loss, `Heard.lost`, or overflow (`cur.length + cs.length > cap`). -/
def push (cap : Nat) (q : ChangeQueue) (h : Db.Heard) : ChangeQueue :=
  match q, h with
  | .lost, _ => .lost
  | _, .lost _ => .lost
  | .ready cur, .commit _ cs =>
    if cur.length + cs.length ≤ cap then
      .ready (cur ++ cs)
    else
      .lost

/-- Atomically take the queued state and reset to `.ready []`. -/
def drain (q : ChangeQueue) : ChangeQueue × ChangeQueue :=
  (q, .ready [])

def isEmpty : ChangeQueue → Bool
  | .ready [] => true
  | .ready (_ :: _) => false
  | .lost => false

end ChangeQueue

/-- Per-topic bounded `ChangeQueue` and subscriber set for one active `WsWatch.changes` topic. -/
structure ChangeTopic where
  queue : ChangeQueue := .empty
  subs : Std.HashMap ReqId Unit := {}

/-- Per-core table of active `WsWatch.changes` topics bounded by `Config.topics_max`. -/
structure ChangeHub where
  topics : List (TopicKey × ChangeTopic) := []

namespace ChangeHub

def empty : ChangeHub := {}

def topic? (h : ChangeHub) (key : TopicKey) : Option ChangeTopic :=
  (h.topics.find? (fun p => p.1 == key)).map (·.2)

def upsertTopic (key : TopicKey) (t : ChangeTopic) :
    List (TopicKey × ChangeTopic) → List (TopicKey × ChangeTopic)
  | [] => [(key, t)]
  | (k, old) :: rest =>
    if k == key then (k, t) :: rest
    else (k, old) :: upsertTopic key t rest

def eraseTopic (key : TopicKey) :
    List (TopicKey × ChangeTopic) → List (TopicKey × ChangeTopic)
  | [] => []
  | (k, old) :: rest =>
    if k == key then eraseTopic key rest
    else (k, old) :: eraseTopic key rest

/-- Join subscriber `id` to `key`, respecting `cfg.topics_max`. Returns `(hub', accepted)`.
A newly created topic starts with `ChangeQueue.empty` so prior startup `Heard.lost` events never
spuriously fail a later subscriber. -/
def join (cfg : Config) (h : ChangeHub) (key : TopicKey) (id : ReqId) : ChangeHub × Bool :=
  match h.topic? key with
  | some t =>
    ({ topics := upsertTopic key { t with subs := t.subs.insert id () } h.topics }, true)
  | none =>
    if h.topics.length ≥ cfg.topics_max then
      (h, false)
    else
      let t : ChangeTopic := { queue := .empty, subs := ({} : Std.HashMap ReqId Unit).insert id () }
      ({ topics := (key, t) :: h.topics }, true)

/-- Remove subscriber `id` from `key`. Returns `(hub', erased)` where `erased = true` iff the
topic had no remaining subscribers and was removed from the hub. -/
def leave (h : ChangeHub) (key : TopicKey) (id : ReqId) : ChangeHub × Bool :=
  match h.topic? key with
  | none => (h, false)
  | some t =>
    let subs' := t.subs.erase id
    if subs'.isEmpty then
      ({ topics := eraseTopic key h.topics }, true)
    else
      ({ topics := upsertTopic key { t with subs := subs' } h.topics }, false)

/-- Push one `Db.Heard` announcement into every active topic's `ChangeQueue`. -/
def pushAll (cfg : Config) (h : ChangeHub) (heard : Db.Heard) : ChangeHub :=
  { topics := h.topics.map fun (k, t) =>
      (k, { t with queue := t.queue.push cfg.changes_max heard }) }

/-- Drain `key`'s `ChangeQueue`, resetting it to `.ready []`. -/
def drain (h : ChangeHub) (key : TopicKey) : ChangeHub × ChangeQueue :=
  match h.topic? key with
  | none => (h, .empty)
  | some t =>
    let (drained, reset) := t.queue.drain
    ({ topics := upsertTopic key { t with queue := reset } h.topics }, drained)

/-- Active subscriber IDs on `key`. -/
def subIds (h : ChangeHub) (key : TopicKey) : List ReqId :=
  match h.topic? key with
  | none => []
  | some t => t.subs.toList.map (·.1)

/-- Evict all subscribers on `key` and remove the topic from `h`. -/
def evictAll (h : ChangeHub) (key : TopicKey) : ChangeHub × List ReqId :=
  match h.topic? key with
  | none => (h, [])
  | some t => ({ topics := eraseTopic key h.topics }, t.subs.toList.map (·.1))

end ChangeHub

end WsTopic

end Lanes.Http
