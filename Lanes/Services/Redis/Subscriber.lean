/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Redis.Resp

/-!
# A subscriber to Redis's pub/sub, as a pure function

A subscriber holds a connection of its own (`Lanes.Services.Redis.IO.Subscriber`), which it opens
again whenever it closes, after a delay that doubles from `retry_ms` to `retry_max_ms`. Each time
it opens, the subscriber says `gap`, then subscribes to its channels and patterns: Redis keeps no
message, so whatever was published while no connection was subscribed is lost, and a reader
that takes messages as hints of change reads again after a gap. The gap comes first, so a
message published and answered before it was taken before the subscription, and is not told. A message is handed on with its
channel, and the pattern it matched if it came through one; a subscription's confirmation is
taken. A push of another kind closes the connection, which then opens again (rule 3.1).
-/

@[expose] public section

namespace Lanes.Redis.Subscriber

structure Config where
  channels : List ByteArray := []
  patterns : List ByteArray := []
  retry_ms : Nat := 100
  retry_max_ms : Nat := 10000

structure Message where
  channel : ByteArray
  payload : ByteArray
  pattern : Option ByteArray := none

inductive Event where
  | opened
  | pushed (items : List Value)
  | closed

inductive Action where
  | subscribe (command : Command)
  /-- Messages published while no connection was subscribed may be lost. -/
  | gap
  | message (m : Message)
  /-- Close the connection: it sent a push a subscriber does not take. -/
  | restart
  /-- Open the connection again after `delay_ms`. -/
  | reconnect (delay_ms : Nat)

structure State where
  /-- Connections closed since one last opened. -/
  failures : Nat := 0

variable (cfg : Config)

def delay (failures : Nat) : Nat := min cfg.retry_max_ms (cfg.retry_ms * 2 ^ min failures 30)

def subscriptions : List Action :=
  (if cfg.channels.isEmpty then [] else [.subscribe ("SUBSCRIBE".toUTF8 :: cfg.channels)])
    ++ (if cfg.patterns.isEmpty then [] else [.subscribe ("PSUBSCRIBE".toUTF8 :: cfg.patterns)])

/-- What a push is to a subscriber. -/
def classify : List Value → Option (Option Message)
  | [.bulk kind, .bulk channel, .bulk payload] =>
    if kind == "message".toUTF8 then some (some { channel, payload }) else none
  | [.bulk kind, .bulk pattern, .bulk channel, .bulk payload] =>
    if kind == "pmessage".toUTF8 then some (some { channel, payload, pattern := some pattern })
    else none
  | [.bulk kind, .bulk _, .int _] =>
    if kind == "subscribe".toUTF8 || kind == "psubscribe".toUTF8 then some none else none
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ => none

def step (s : State) : Event → State × List Action
  | .opened => ({ failures := 0 }, .gap :: subscriptions cfg)
  | .pushed items =>
    match classify items with
    | some (some m) => (s, [.message m])
    | some none => (s, [])
    | none => (s, [.restart])
  | .closed => ({ failures := s.failures + 1 }, [.reconnect (delay cfg s.failures)])

end Lanes.Redis.Subscriber
