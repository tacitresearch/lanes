/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Redis.IO.Pool
import Lanes.Services.Redis.IO.Subscriber
import Lanes.Outside.Cache
import LanesTests.Redis.Model
import LanesTests.Oracle.Service.Basic

/-!
The Redis client against `redis-server` (`oracles/redis/run.sh`), its runs checked against the
models and recorded in `oracles/redis/`. Two oracles:

- `redis`: the commands through `Pool.exec`, with faults made from a connection of its own: a
  key's time to live passing, a command held behind `DEBUG SLEEP` past its deadline, `CLIENT
  KILL`, eviction under `maxmemory` with `allkeys-lru`, and `DEBUG RELOAD NOSAVE`, which puts
  back the last snapshot as a restart or a failover that lost writes does. The run is checked
  against `Redis.Model` with every fault on, and refused with the fault it shows off; its gets,
  sets and deletes of the keys only they touch are checked against `Cache`, which refuses them
  without `stale`.
- `redis-pubsub`: a subscriber on one channel and a publisher, the subscriber's connection killed
  between publishes. The run is checked against `PubSub`, and refused when a message it lost is
  told after the gap, or one is told twice.
-/

namespace LanesTests.Redis.Oracle

open Lanes Lanes.Redis Std.Async LanesTests.Oracle.Service LanesTests.Redis.Model

def hexJ (b : ByteArray) : Json := .str (Bytes.hex b)

def cellJ : Option ByteArray → Json
  | some b => hexJ b
  | none => .null

def expiryJ : Option Expiry → Json
  | some (.seconds n _) => Json.mkObj [("ex", n)]
  | some (.ms n _) => Json.mkObj [("px", n)]
  | none => .null

def conditionText : Condition → String
  | .always => "always" | .absent => "nx" | .present => "xx"

def requestJ : Request → Json
  | .get k => Json.mkObj [("op", "get"), ("key", hexJ k)]
  | .set k v e c => Json.mkObj [("op", "set"), ("key", hexJ k), ("value", hexJ v), ("expiry", expiryJ e),
      ("condition", conditionText c)]
  | .del k more => Json.mkObj [("op", "del"), ("keys", .arr ((k :: more).map hexJ).toArray)]
  | .incrBy k n => Json.mkObj [("op", "incrby"), ("key", hexJ k), ("by", .str (toString n))]
  | .expire k e => Json.mkObj [("op", "expire"), ("key", hexJ k), ("expiry", expiryJ (some e))]
  | .mget k more => Json.mkObj [("op", "mget"), ("keys", .arr ((k :: more).map hexJ).toArray)]
  | .publish c m => Json.mkObj [("op", "publish"), ("channel", hexJ c), ("message", hexJ m)]
  | .countWindow k w _ => Json.mkObj [("op", "window"), ("key", hexJ k), ("window_ms", w)]
  | .ping => Json.mkObj [("op", "ping")]

def answerJ : Rpc.Reply Answer → Json
  | .unknown => Json.mkObj [("answer", "unknown")]
  | .answer (.value v) => Json.mkObj [("answer", "value"), ("value", cellJ v)]
  | .answer (.values vs) => Json.mkObj [("answer", "values"), ("values", .arr (vs.map cellJ).toArray)]
  | .answer (.stored b) => Json.mkObj [("answer", "stored"), ("done", b)]
  | .answer (.count n) => Json.mkObj [("answer", "count"), ("n", .str (toString n))]
  | .answer (.applied b) => Json.mkObj [("answer", "applied"), ("done", b)]
  | .answer .pong => Json.mkObj [("answer", "pong")]
  | .answer (.error e) => Json.mkObj [("answer", "error"), ("message", e)]
  | .answer .unexpected => Json.mkObj [("answer", "unexpected")]

def cell? (j : Json) : Option (Option ByteArray) :=
  match j with
  | .null => some none
  | .str s => (Bytes.unhex? s).map some
  | _ => none

def field? (j : Json) (name : String) : Option Json := (j.getObjVal? name).toOption

def keys? (j : Json) : Option (List ByteArray) :=
  ((field? j "keys").bind (·.getArr?.toOption)).bind fun a => a.toList.mapM fun k => k.getStr?.toOption.bind Bytes.unhex?

def expiry? (j : Json) : Option (Option Expiry) :=
  match field? j "expiry" with
  | some .null | none => some none
  | some e => match nat? e "ex", nat? e "px" with
    | some n, _ => if h : 0 < n then some (some (.seconds n h)) else none
    | _, some n => if h : 0 < n then some (some (.ms n h)) else none
    | _, _ => none

def request? (j : Json) : Option Request := do
  match ← str? j "op" with
  | "get" => return .get (← bytes? j "key")
  | "set" =>
    let c ← match ← str? j "condition" with
      | "always" => some Condition.always | "nx" => some .absent | "xx" => some .present | _ => none
    return .set (← bytes? j "key") (← bytes? j "value") (← expiry? j) c
  | "del" => match ← keys? j with | k :: more => return .del k more | [] => none
  | "incrby" => return .incrBy (← bytes? j "key") (← (← str? j "by").toInt?)
  | "expire" => return .expire (← bytes? j "key") (← (← expiry? j))
  | "mget" => match ← keys? j with | k :: more => return .mget k more | [] => none
  | "publish" => return .publish (← bytes? j "channel") (← bytes? j "message")
  | "window" =>
    let w ← nat? j "window_ms"
    if h : 0 < w then return .countWindow (← bytes? j "key") w h else none
  | "ping" => return .ping
  | _ => none

def answer? (j : Json) : Option (Rpc.Reply Answer) := do
  match ← str? j "answer" with
  | "unknown" => return .unknown
  | "value" => return .answer (.value (← cell? (← field? j "value")))
  | "values" => return .answer (.values (← (← (← field? j "values").getArr?.toOption).toList.mapM cell?))
  | "stored" => return .answer (.stored (← (← field? j "done").getBool?.toOption))
  | "count" => return .answer (.count (← (← str? j "n").toInt?))
  | "applied" => return .answer (.applied (← (← field? j "done").getBool?.toOption))
  | "pong" => return .answer .pong
  | "error" => return .answer (.error (← str? j "message"))
  | "unexpected" => return .answer .unexpected
  | _ => none

def eventJ : Lanes.Event sig → Option Json
  | .output (Out.call c) => some (Json.mkObj [("call", c.id), ("deadline_ms", c.deadline_ms),
      ("request", requestJ c.request)])
  | .input (In.reply id r) => some (Json.mkObj [("reply", id), ("answer", answerJ r)])
  | .output (Out.publish c) => some (Json.mkObj [("publish", c.id), ("deadline_ms", c.deadline_ms),
      ("channel", hexJ c.request.channel), ("message", hexJ c.request.payload)])
  | .input (In.published id r) => some (Json.mkObj [("published", id),
      ("answer", match r with | .answer n => .str (toString n) | .unknown => "unknown")])
  | .input (In.delivered m) => some (Json.mkObj [("delivered", hexJ m.payload), ("channel", hexJ m.channel)])
  | .input In.gap => some (Json.mkObj [("gap", true)])
  | .input In.opening => some (Json.mkObj [("opening", true)])
  | _ => none

def event? (j : Json) : Option (Lanes.Event sig) :=
  if let some id := nat? j "call" then do
    return .output (Out.call ⟨id, ← nat? j "deadline_ms", ← request? (← field? j "request")⟩)
  else if let some id := nat? j "reply" then do
    return .input (In.reply id (← answer? (← field? j "answer")))
  else if let some id := nat? j "publish" then do
    return .output (Out.publish ⟨id, ← nat? j "deadline_ms", ⟨← bytes? j "channel", ← bytes? j "message"⟩⟩)
  else if let some id := nat? j "published" then do
    let r ← match ← str? j "answer" with
      | "unknown" => some (Rpc.Reply.unknown : Rpc.Reply Nat)
      | n => n.toNat?.map .answer
    return .input (In.published id r)
  else if let some m := bytes? j "delivered" then do
    return .input (In.delivered ⟨← bytes? j "channel", m⟩)
  else if (field? j "gap").isSome then some (.input In.gap)
  else if (field? j "opening").isSome then some (.input In.opening)
  else none

/-! ## The runs -/

structure Log where
  events : IO.Ref (Array (Lanes.Event sig))
  next : IO.Ref Nat

def Log.new : BaseIO Log := return ⟨← IO.mkRef #[], ← IO.mkRef 0⟩

def Log.add (l : Log) (e : Lanes.Event sig) : BaseIO Unit := l.events.modify (·.push e)

/-- One call through the pool, recorded. -/
def Log.exec (l : Log) (pool : Pool) (r : Request) (deadline_ms : Nat := 1000) :
    Async (Rpc.Reply Answer) := do
  let id ← l.next.modifyGet fun n => (n, n + 1)
  l.add (.output (Out.call ⟨id, deadline_ms, r⟩))
  let reply := Pool.callReply r (← pool.exec deadline_ms r)
  l.add (.input (In.reply id reply))
  return reply

def admin (cfg : Client.Config) (command : List String) (timeout_ms : Nat := 3000) : Async Conn.Reply := do
  let some s ← connect cfg | return .unknown
  let r ← s.exec timeout_ms (command.map String.toUTF8)
  s.close
  return r

def b (s : String) : ByteArray := s.toUTF8

/-- The run of the commands, with each fault in turn; the reload, which loses writes, is last. -/
def commands (cfg : Client.Config) : Async (List (Lanes.Event sig) × Nat) := do
  let l ← Log.new
  let pool ← Pool.new cfg { max := 4 }
  let x (r : Request) (deadline_ms : Nat := 1000) := discard <| l.exec pool r deadline_ms
  discard <| admin cfg ["FLUSHALL"]
  -- Commands, each answered.
  x (.set (b "c:a") (b "1") none .always); x (.get (b "c:a")); x (.get (b "c:none"))
  x (.set (b "d:a") (b "2") none .absent); x (.set (b "d:a") (b "3") none .absent)
  x (.set (b "d:a") (b "4") none .present); x (.set (b "d:b") (b "x") none .present)
  x (.mget (b "c:a") [b "d:a", b "d:b"])
  x (.incrBy (b "n") 5); x (.incrBy (b "n") (-2)); x (.incrBy (b "d:a") 1)
  x (.set (b "s") (b "text") none .always); x (.incrBy (b "s") 1)
  x (.countWindow (b "w") 60000 (by decide)); x (.countWindow (b "w") 60000 (by decide))
  x (.expire (b "n") (.seconds 600)); x (.expire (b "nothing") (.ms 10))
  x (.del (b "d:a") [b "d:b", b "d:none"]); x (.del (b "c:a") []); x (.get (b "c:a")); x .ping
  x (.publish (b "nobody") (b "hi"))
  -- A time to live passes.
  x (.set (b "c:t") (b "soon") (some (.ms 50)) .always)
  IO.sleep 150
  x (.get (b "c:t"))
  -- A command held behind DEBUG SLEEP past its deadline lands after it.
  let sleeping ← (admin cfg ["DEBUG", "SLEEP", "0.4"]).asTask
  -- Wait until the server runs the sleep, so the set queues behind it.
  for _ in [0:100] do
    match ← admin cfg ["CLIENT", "LIST"] 50 with
    | .value (.bulk list) => if (String.fromUTF8? list).any (·.contains "cmd=debug") then break
    | _ => break
    IO.sleep 5
  x (.set (b "c:slow") (b "late") none .always) 100
  discard <| await sleeping
  IO.sleep 100
  x (.get (b "c:slow"))
  -- CLIENT KILL ends every connection of the pool.
  x (.set (b "c:k") (b "1") none .always)
  discard <| admin cfg ["CLIENT", "KILL", "TYPE", "normal", "SKIPME", "yes"]
  for _ in [0:3] do x (.get (b "c:k"))
  -- Eviction under maxmemory.
  discard <| admin cfg ["CONFIG", "SET", "maxmemory-policy", "allkeys-lru"]
  discard <| admin cfg ["CONFIG", "SET", "maxmemory", "4mb"]
  for i in [0:50] do x (.set (b s!"c:e:{i}") (b "first") none .always)
  let big := ByteArray.mk (Array.replicate 20000 120)
  for i in [1:400] do discard <| pool.exec 1000 (Request.set (b s!"e:{i}") big none .always)
  for i in [0:50] do x (.get (b s!"c:e:{i}"))
  discard <| admin cfg ["CONFIG", "SET", "maxmemory", "0"]
  let beforeReload := (← l.events.get).size
  -- A restart from the last snapshot loses an answered write.
  x (.set (b "c:f") (b "old") none .always)
  discard <| admin cfg ["SAVE"]
  x (.set (b "c:f") (b "new") none .always)
  discard <| admin cfg ["DEBUG", "RELOAD", "NOSAVE"]
  x (.get (b "c:f"))
  return ((← l.events.get).toList, beforeReload)

/-! ## The Cache model's view -/

abbrev CacheRequest := Lanes.Cache.Request ByteArray ByteArray

/-- A call the Cache model has: a get, a set with no condition or a delete of one key, of a key
that only these touch (`c:`). -/
def toCache : Request → Option CacheRequest
  | .get k => if (String.fromUTF8? k).any (·.startsWith "c:") then some (.get k) else none
  | .set k v _ .always => if (String.fromUTF8? k).any (·.startsWith "c:") then some (.set k v) else none
  | .del k [] => if (String.fromUTF8? k).any (·.startsWith "c:") then some (.delete k) else none
  | .set _ _ _ .absent | .set _ _ _ .present | .del _ (_ :: _) | .incrBy .. | .expire .. | .mget ..
  | .publish .. | .countWindow .. | .ping => none

def toCacheAnswer : Rpc.Reply Answer → Rpc.Reply (Lanes.Cache.Answer ByteArray)
  | .answer (.value (some v)) => .answer (.hit v)
  | .answer (.value none) => .answer (.miss none)
  | .answer (.stored true) => .answer .stored
  | .answer (.count _) => .answer .deleted
  | .answer (.stored false) | .answer (.values _) | .answer (.applied _) | .answer .pong
  | .answer (.error _) | .answer .unexpected | .unknown => .unknown

/-- The calls the Cache model has, and their replies. -/
def cacheView (events : List (Lanes.Event sig)) : List (Lanes.Event sig) :=
  let ids := events.filterMap fun
    | .output (Out.call c) => (toCache c.request).map fun _ => c.id
    | _ => none
  events.filter fun
    | .output (Out.call c) => ids.contains c.id
    | .input (In.reply id _) => ids.contains id
    | _ => false

def cachePort : Rpc.Port sig CacheRequest (Lanes.Cache.Answer ByteArray) Unit where
  called | Out.call c => (toCache c.request).map fun r => ⟨c.id, c.deadline_ms, r⟩ | _ => none
  replied | In.reply id r => some (id, toCacheAnswer r) | _ => none

def cacheModel (stale : Bool) := Rpc.outside cachePort (Lanes.Cache.server { stale })

/-! ## Pub/sub -/

def channel := b "live"

/-- A subscriber and a publisher; the subscriber's connection is killed between publishes. -/
def pubsubRun (cfg : Client.Config) : Async (List (Lanes.Event sig)) := do
  let l ← Log.new
  let pool ← Pool.new cfg
  let gaps ← IO.mkRef 0
  let h ← Subscriber.start cfg { channels := [channel], retry_ms := 400 } fun
    | .opening => l.add (.input In.opening)
    | .gap => do l.add (.input In.gap); gaps.modify (· + 1)
    | .message m => l.add (.input (In.delivered ⟨m.channel, m.payload⟩))
  let waitGaps (n : Nat) : Async Unit := do
    for _ in [0:300] do
      if (← gaps.get) ≥ n then break
      IO.sleep 10
  let publish (text : String) : Async Unit := do
    let id ← l.next.modifyGet fun n => (n, n + 1)
    let m : PubSub.Message ByteArray ByteArray := ⟨channel, b text⟩
    l.add (.output (Out.publish ⟨id, 1000, m⟩))
    let reply : Rpc.Reply Nat := match ← pool.exec 1000 (Request.publish channel m.payload) with
      | .value (.int n) => .answer n.toNat
      | _ => .unknown
    l.add (.input (In.published id reply))
  waitGaps 1
  for t in ["1", "2", "3"] do publish t
  IO.sleep 100
  discard <| admin cfg ["CLIENT", "KILL", "TYPE", "pubsub"]
  -- Published while the subscriber waits retry_ms to connect again, so it is lost.
  IO.sleep 50
  publish "4"
  waitGaps 2
  for t in ["5", "6"] do publish t
  IO.sleep 200
  h.stop
  return (← l.events.get).toList

/-! ## The checks -/

def lines (events : List (Lanes.Event sig)) : List Json := events.filterMap eventJ

def read (ls : List Json) : Option (List (Lanes.Event sig)) := ls.mapM event?

def isReloadStart : Lanes.Event sig → Bool
  | .output (Out.call c) => c.request == .set (b "c:f") (b "old") none .always
  | _ => false

/-- A get of a key with no time to live, set for the eviction, found it gone. -/
def evicted (events : List (Lanes.Event sig)) : Bool :=
  let ids := events.filterMap fun
    | .output (Out.call c) => match c.request with
      | .get k => if (String.fromUTF8? k).any (·.startsWith "c:e:") then some c.id else none
      | _ => none
    | _ => none
  events.any fun
    | .input (In.reply id (.answer (.value none))) => ids.contains id
    | _ => false

/-- The run without the gets of the keys set for the eviction, and their replies. -/
def withoutEvictionReads (events : List (Lanes.Event sig)) : List (Lanes.Event sig) :=
  let ids := events.filterMap fun
    | .output (Out.call c) => match c.request with
      | .get k => if (String.fromUTF8? k).any (·.startsWith "c:e:") then some c.id else none
      | _ => none
    | _ => none
  events.filter fun
    | .output (Out.call c) => !ids.contains c.id
    | .input (In.reply id _) => !ids.contains id
    | _ => true

/-- The reply to the first call of `r`. -/
def replyTo (events : List (Lanes.Event sig)) (r : Request) : Option (Rpc.Reply Answer) :=
  let id := events.findSome? fun | .output (Out.call c) => if c.request == r then some c.id else none | _ => none
  id.bind fun id => events.findSome? fun | .input (In.reply i a) => if i == id then some a else none | _ => none

/-- `events` with `e` put in after the `n`th gap. -/
def afterGap (events : List (Lanes.Event sig)) (n : Nat) (e : Lanes.Event sig) : List (Lanes.Event sig) :=
  let rec go : Nat → List (Lanes.Event sig) → List (Lanes.Event sig)
    | k, x :: rest =>
      if x matches .input In.gap then
        if k + 1 = n then x :: e :: rest else x :: go (k + 1) rest
      else x :: go k rest
    | _, [] => []
  go 0 events

def commandChecks (events : List (Lanes.Event sig)) : List (String × Bool) :=
  let before := events.takeWhile (!isReloadStart ·)
  [("redis oracle: the run is one the model allows, with eviction and failover",
      (model {}).allows events),
    ("redis oracle: without failover the model refuses the run, which read a write the reload lost",
      !(model { failover := false }).allows events && (model { failover := false }).allows before),
    ("redis oracle: without eviction the model refuses the run before the reload, and only for the keys it lost",
      evicted before && !(model { evicts := false, failover := false }).allows before
        && (model { evicts := false, failover := false }).allows (withoutEvictionReads before)),
    ("redis oracle: the set held behind DEBUG SLEEP was unknown and landed, and CLIENT KILL gave an unknown",
      replyTo events (.set (b "c:slow") (b "late") none .always) matches some .unknown
        && replyTo events (.get (b "c:slow")) matches some (.answer (.value (some _)))
        && (let ids := events.filterMap fun
              | .output (Out.call c) => if c.request == .get (b "c:k") then some c.id else none
              | _ => none
            events.any fun | .input (In.reply i .unknown) => ids.contains i | _ => false)),
    ("redis oracle: the Cache model allows its gets, sets and deletes only with stale",
      (cacheModel true).allows (cacheView events) && !(cacheModel false).allows (cacheView events))]

def pubsubChecks (events : List (Lanes.Event sig)) : List (String × Bool) :=
  let delivered := events.filterMap fun | .input (In.delivered m) => some m.payload | _ => none
  let gaps := events.countP fun | .input In.gap => true | _ => false
  [("redis pubsub oracle: the run is one the pub/sub model allows", pubsub.allows events),
    ("redis pubsub oracle: the subscriber opened and said gap twice, and a message was lost across it",
      gaps == 2 && delivered == [b "1", b "2", b "3", b "5", b "6"]),
    ("redis pubsub oracle: the model refuses the lost message told after the opening, and a message told twice",
      !pubsub.allows (afterGap events 2 (.input (In.delivered ⟨channel, b "4"⟩)))
        && !pubsub.allows (events ++ [.input (In.delivered ⟨channel, b "6"⟩)]))]

def replayWith (checks : List (Lanes.Event sig) → List (String × Bool)) (name : String) (ls : List Json) :
    List (String × Bool) :=
  match read ls with
  | some events => checks events
  | none => [(s!"{name}: the record reads", false)]

def cfgOf (host : String) (port : UInt16) : Client.Config :=
  { server := { host, port }, timeout_ms := 2000 }

def oracle : Oracle where
  name := "redis"
  reference := "redis"
  envVar := "LANES_REDIS"
  live host port := do
    let (events, _) ← (commands (cfgOf host port)).block
    return (commandChecks events, lines events)
  replay := replayWith commandChecks "redis"

def pubsubOracle : Oracle where
  name := "redis-pubsub"
  reference := "redis"
  envVar := "LANES_REDIS"
  live host port := do
    let events ← (pubsubRun (cfgOf host port)).block
    return (pubsubChecks events, lines events)
  replay := replayWith pubsubChecks "redis-pubsub"

end LanesTests.Redis.Oracle
