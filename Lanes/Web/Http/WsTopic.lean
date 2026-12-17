/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Lanes.Runtime.LoopPlace
public import Lanes.Web.Http.WebSocket

/-!
# Bounded WebSocket topic fan-out machine (`WsTopic`)

Pure, bounded, cursor-stamped pub/sub state machine for coalescing shared WebSocket watch queries
per `(endpoint, topic)` on each core (`O(topics)` DB queries instead of `O(sockets)`).

Each `WsTopicBatch` carries a strictly monotonic `cursor : Int64` and its `frames`. Subscribers
joining at `initCursor` replay only batches with `b.cursor > initCursor`, solving MVCC snapshot
skew cleanly without duplicates or missed rows. A ring buffer bounded by both `ring_max` (batches)
and `ringBytes_max` (payload bytes) advances `floorCursor` on eviction; any subscriber whose cursor
falls behind `floorCursor` is emitted as `.lagged` (runtime closes `1012 "lagged"`). Active topics
are bounded by `topics_max`; new topics past the cap emit `.full` (runtime closes `1013 "topics
full"`).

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

end WsTopic

end Lanes.Http
