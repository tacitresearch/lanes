/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Redis.Resp

/-!
# A subscriber to Redis's pub/sub, as a pure function

A subscriber holds a connection of its own (`Lanes.Services.Redis.IO.Subscriber`), which it opens
again whenever it closes, after a delay that doubles from `retry_ms` to `retry_max_ms` and goes
back to `retry_ms` only once a connection's subscriptions are confirmed. Each time a connection
opens, the subscriber says `opening`, since nothing published and answered before it will be
told, then subscribes to its channels and patterns; once Redis has confirmed each, it says `gap`.
Redis keeps no message, so whatever was published while no connection was subscribed is lost: a
reader that takes messages as hints of change reads again at a gap, and any change after that
is hinted. A message is handed on with its channel, and the pattern it matched if it came
through one. A refused subscription, or a push of another kind, closes the connection, which
then opens again (rule 3.1).

A connection that says nothing for `quiet_ms` is asked (`PING`), and one that has not answered
`answer_ms` after it was asked is dead and closed (`Probe.wake`): Redis sends nothing to an idle
subscriber, so a connection a NAT or a failover dropped without a word is found only so.
-/

@[expose] public section

namespace Lanes.Redis.Subscriber

structure Config where
  channels : List ByteArray := []
  patterns : List ByteArray := []
  retry_ms : Nat := 100
  retry_max_ms : Nat := 10000
  quiet_ms : Nat := 15000
  answer_ms : Nat := 5000

structure Message where
  channel : ByteArray
  payload : ByteArray
  pattern : Option ByteArray := none

inductive Event where
  | opened
  | pushed (items : List Value)
  | refused (error : String)
  | closed

inductive Action where
  /-- Subscribe to channels, or to patterns. -/
  | subscribe (names : List ByteArray) (patterns : Bool)
  /-- A new connection: nothing published and answered before now will be told. -/
  | opening
  /-- Subscribed again: messages published while no connection was subscribed may be lost. -/
  | gap
  | message (m : Message)
  /-- Close the connection: a subscription was refused, or it sent a push a subscriber does not
  take. -/
  | restart
  /-- Open the connection again after `delay_ms`. -/
  | reconnect (delay_ms : Nat)

structure State where
  /-- Connections closed since one was last confirmed. -/
  failures : Nat := 0
  /-- Confirmations still to come on this connection. -/
  awaiting : Nat := 0

variable (cfg : Config)

def delay (failures : Nat) : Nat := min cfg.retry_max_ms (cfg.retry_ms * 2 ^ min failures 30)

def subscriptions : List Action :=
  (if cfg.channels.isEmpty then [] else [.subscribe cfg.channels false])
    ++ (if cfg.patterns.isEmpty then [] else [.subscribe cfg.patterns true])

inductive Push where
  | message (m : Message)
  | confirmed
  | other

/-- What a push is to a subscriber. -/
def classify : List Value → Push
  | [.bulk kind, .bulk channel, .bulk payload] =>
    if kind == "message".toUTF8 then .message { channel, payload } else .other
  | [.bulk kind, .bulk pattern, .bulk channel, .bulk payload] =>
    if kind == "pmessage".toUTF8 then .message { channel, payload, pattern := some pattern }
    else .other
  | [.bulk kind, .bulk _, .int _] =>
    if kind == "subscribe".toUTF8 || kind == "psubscribe".toUTF8 then .confirmed else .other
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ => .other

def step (s : State) : Event → State × List Action
  | .opened =>
    let awaiting := cfg.channels.length + cfg.patterns.length
    ({ s with awaiting }, .opening :: subscriptions cfg ++ if awaiting = 0 then [.gap] else [])
  | .pushed items =>
    match classify items with
    | .message m => (s, [.message m])
    | .confirmed =>
      match s.awaiting with
      | 1 => ({ failures := 0, awaiting := 0 }, [.gap])
      | 0 => (s, [.restart])
      | n + 2 => ({ s with awaiting := n + 1 }, [])
    | .other => (s, [.restart])
  | .refused _ => (s, [.restart])
  | .closed => ({ failures := s.failures + 1, awaiting := 0 }, [.reconnect (delay cfg s.failures)])

/-! ## Whether the connection is alive -/

structure Probe where
  /-- When the connection last said something. -/
  heard_ms : Nat
  /-- When it was asked, if it has not answered since. -/
  asked_ms : Option Nat := none

inductive Wake where
  | sleep (ms : Nat)
  | ask
  | dead

def Probe.heard (_ : Probe) (now : Nat) : Probe := { heard_ms := now }

/-- What to do at `now`: ask once `quiet_ms` has passed in silence, and give up `answer_ms` after
asking; otherwise sleep until one of those. -/
def Probe.wake (p : Probe) (now : Nat) : Probe × Wake :=
  match p.asked_ms with
  | some asked =>
    if asked + cfg.answer_ms ≤ now then (p, .dead) else (p, .sleep (asked + cfg.answer_ms - now))
  | none =>
    if p.heard_ms + cfg.quiet_ms ≤ now then ({ p with asked_ms := some now }, .ask)
    else (p, .sleep (p.heard_ms + cfg.quiet_ms - now))

end Lanes.Redis.Subscriber
