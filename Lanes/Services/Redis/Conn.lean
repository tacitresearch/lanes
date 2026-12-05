/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Secret
public import Lanes.Services.Redis.Resp

/-!
# A connection to Redis, as a pure function

The IO that runs a connection (`Lanes.Services.Redis.IO.Client`) tells it what happened
(`Redis.Conn.Event`: bytes received, the end of them, a broken socket, a command to send, a
command to send whose replies come as pushes, `stop`) and does what it answers
(`Redis.Conn.Action`: send bytes, report the connection open, answer a command, hand on a push,
close). TLS, when the configuration asks for it, is the IO's, before the connection starts:
Redis has no upgrade in the protocol.

The connection starts with `HELLO 3`, with `AUTH` when the configuration names a password, so
that every reply is RESP3, and with `SELECT` when it names a database other than 0. Commands are
sent only once it is open, at most `inflight_max` waiting for their replies, and replies are
matched to commands in the order they were sent. A push (`>`) answers no command: it is handed
on. A subscription (`SUBSCRIBE`, `PSUBSCRIBE`) waits in the same order for a confirmation, a push,
for each of its channels, or for an error, which Redis sends as a reply and which is handed on as
the subscription's refusal (`refusedSubscription`).

A connection that ends, breaks, receives bytes that are not RESP, a reply no command waits for,
or more than `buffer_max_bytes` of a reply not yet whole, answers every command in flight
`unknown` and closes.
-/

@[expose] public section

namespace Lanes.Redis

namespace Conn

structure Auth where
  user : String := "default"
  password : Secret
  deriving DecidableEq, Repr

structure Config where
  auth : Option Auth := none
  database : Nat := 0
  limits : Limits := {}
  /-- The bytes of replies received and not yet whole. -/
  buffer_max_bytes : Nat := 67108864
  inflight_max : Nat := 64

inductive Refusal where
  /-- The connection is not open, or has closed. -/
  | notReady
  /-- `inflight_max` commands wait for their replies. -/
  | busy
  /-- A command with no name. -/
  | invalid
  deriving DecidableEq, Repr

inductive Reply where
  /-- What the server answered, an error reply included. -/
  | value (v : Value)
  /-- No reply: the command may or may not have taken effect. -/
  | unknown
  | refused (why : Refusal)

inductive Closing where
  | ended
  | broken
  | stopped
  /-- Bytes that are not RESP, or a reply no command waits for. -/
  | protocol (why : String)
  /-- `buffer_max_bytes` of a reply not yet whole. -/
  | tooLarge
  /-- The server refused `HELLO`, `AUTH` or `SELECT`, or answered them as it does not. -/
  | refused (why : String)

inductive Phase where
  | hello
  | selecting
  | ready
  | closed
  deriving DecidableEq, Repr

inductive Event where
  | received (bytes : ByteArray)
  /-- The server sends no more. -/
  | ended
  | broken
  | submit (id : Nat) (command : Command)
  /-- A subscription to `channels`, or to patterns with `patterns`. -/
  | subscribe (channels : List ByteArray) (patterns : Bool)
  /-- The client is done with the connection. -/
  | stop

inductive Action where
  | send (bytes : ByteArray)
  | opened
  | reply (id : Nat) (reply : Reply)
  | pushed (items : List Value)
  | refusedSubscription (error : String)
  | close (why : Closing)

/-- What waits for a reply: a command, or a subscription for its confirmations. -/
inductive Pending where
  | command (id : Nat)
  | subscription (left : Nat)
  deriving DecidableEq, Repr

end Conn

structure Conn where
  phase : Conn.Phase := .hello
  buffer : ByteArray := .empty
  /-- What was sent and waits for its reply, oldest first. -/
  queue : List Conn.Pending := []

namespace Conn

variable (cfg : Config)

def bytes (s : String) : ByteArray := s.toUTF8

def hello : Command :=
  [bytes "HELLO", bytes "3"] ++ match cfg.auth with
    | some auth => [bytes "AUTH", bytes auth.user, bytes auth.password.reveal]
    | none => []

def select : Command := [bytes "SELECT", bytes (toString cfg.database)]

def start : Conn × List Action := ({}, [.send (Command.encode (hello cfg))])

/-- Every command in flight is answered `unknown`, and the connection closes. -/
def fail (c : Conn) (why : Closing) : Conn × List Action :=
  ({ c with phase := .closed, queue := [] },
    c.queue.filterMap (fun | .command id => some (.reply id .unknown) | .subscription _ => none)
      ++ [.close why])

/-- A push that confirms a subscription to one channel or pattern. -/
def confirms : List Value → Bool
  | [.bulk kind, .bulk _, .int _] => kind == bytes "subscribe" || kind == bytes "psubscribe"
  | _ => false

/-- A push: handed on, and counted against the subscription that waits, if it confirms one. -/
def onPush (c : Conn) (items : List Value) : Conn × List Action :=
  match c.queue with
  | .subscription (n + 2) :: rest =>
    if confirms items then ({ c with queue := .subscription (n + 1) :: rest }, [.pushed items])
    else (c, [.pushed items])
  | .subscription _ :: rest =>
    if confirms items then ({ c with queue := rest }, [.pushed items]) else (c, [.pushed items])
  | .command _ :: _ | [] => (c, [.pushed items])

/-- What a reply means in the phase the connection is in. -/
def onValue (c : Conn) (v : Value) : Conn × List Action :=
  match c.phase, v with
  | .closed, _ => (c, [])
  | _, .push items => onPush c items
  | .hello, .error e | .selecting, .error e => fail c (.refused e)
  | .hello, .map _ =>
    if cfg.database = 0 then ({ c with phase := .ready }, [.opened])
    else ({ c with phase := .selecting }, [.send (Command.encode (select cfg))])
  | .selecting, .simple s =>
    if s = "OK" then ({ c with phase := .ready }, [.opened])
    else fail c (.refused "an answer to SELECT it does not give")
  | .hello, _ | .selecting, _ => fail c (.refused "an answer to HELLO or SELECT it does not give")
  | .ready, v =>
    match c.queue, v with
    | .command id :: rest, v => ({ c with queue := rest }, [.reply id (.value v)])
    | .subscription _ :: rest, .error e => ({ c with queue := rest }, [.refusedSubscription e])
    | .subscription _ :: _, _ => fail c (.protocol "a reply where a subscription waits")
    | [], _ => fail c (.protocol "a reply no command waits for")

/-- The values whole in `buffer` from `pos`, told one by one; `fuel` is the bytes there are,
since each value takes three bytes or more. -/
def drain : Nat → Conn → Nat → List Action → Conn × List Action
  | 0, c, pos, acc =>
    ({ c with buffer := if pos == 0 then c.buffer else c.buffer.extract pos c.buffer.size }, acc)
  | fuel + 1, c, pos, acc =>
    if c.phase = .closed then (c, acc) else
    match Value.read cfg.limits c.buffer pos with
    | .done v next =>
      let (c, actions) := onValue cfg c v
      drain fuel c next (acc ++ actions)
    | .more =>
      if cfg.buffer_max_bytes < c.buffer.size - pos then
        let (c, actions) := fail c .tooLarge
        (c, acc ++ actions)
      else
        ({ c with buffer := if pos == 0 then c.buffer else c.buffer.extract pos c.buffer.size }, acc)
    | .refuse why =>
      let (c, actions) := fail c (.protocol why)
      (c, acc ++ actions)

def submit (c : Conn) (id : Nat) (command : Command) : Conn × List Action :=
  if c.phase ≠ .ready then (c, [.reply id (.refused .notReady)])
  else if command.isEmpty then (c, [.reply id (.refused .invalid)])
  else if cfg.inflight_max ≤ c.queue.length then (c, [.reply id (.refused .busy)])
  else ({ c with queue := c.queue ++ [.command id] }, [.send (Command.encode command)])

def step (c : Conn) : Event → Conn × List Action
  | .submit id command => submit cfg c id command
  | .subscribe channels patterns =>
    if c.phase = .closed then (c, [])
    else if c.phase = .ready ∧ !channels.isEmpty then
      ({ c with queue := c.queue ++ [.subscription channels.length] },
        [.send (Command.encode (bytes (if patterns then "PSUBSCRIBE" else "SUBSCRIBE") :: channels))])
    else fail c (.protocol "a subscription before the connection was open, or to nothing")
  | .received bytes =>
    if c.phase = .closed then (c, [])
    else
      let c := { c with buffer := c.buffer ++ bytes }
      drain cfg (c.buffer.size + 1) c 0 []
  | .ended => if c.phase = .closed then (c, []) else fail c .ended
  | .broken => if c.phase = .closed then (c, []) else fail c .broken
  | .stop => if c.phase = .closed then (c, []) else fail c .stopped

/-- What a read tells the connection: the bytes, its end, or a broken socket. -/
def receivedEvent : Except IO.Error (Option ByteArray) → Event
  | .ok (some bytes) => if bytes.isEmpty then .broken else .received bytes
  | .ok none => .ended
  | .error _ => .broken

/-- What a send tells the connection: nothing, or a broken socket when it failed. -/
def failedEvent : Except IO.Error Unit → Option Event
  | .ok () => none
  | .error _ => some .broken

/-- Whether a connection handed back may be handed out again: open, with no reply owed. -/
def reusable (c : Conn) : Bool := c.phase = .ready && c.queue.isEmpty

end Conn

end Lanes.Redis
