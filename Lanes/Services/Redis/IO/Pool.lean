/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Redis.IO.Client
public import Lanes.Lib.Pool
public import Lanes.Outside.Rpc

/-!
The IO of a pool of connections to Redis, and the adapter that runs `Redis.Request`s on it.
Which connection a client gets, when one is opened or closed, and who waits or is refused, are
`Pool.step`'s (`Lanes/Lib/Pool.lean`, proved); whether a connection handed back may be handed
out again is `Conn.reusable`, pure. This file opens and closes the connections, keeps the
clients waiting on promises, numbers connections and clients from one counter, so that no
number is used twice (the premise of `Pool.never_again`), and tells the policy when a client's
deadline passed.

`handler` is the adapter: each call (`Rpc.Call`) on a task of its own, on a connection of the
pool, within the call's deadline, its reply handed back as an input. A call not answered by its
deadline is answered `unknown`, and one refused unsent an error.
-/

public section

namespace Lanes.Redis

open Std Std.Async

structure Pool where
  cfg : Client.Config
  policy : Lanes.Pool.Config
  state : IO.Ref Lanes.Pool.State
  sessions : IO.Ref (Std.HashMap Nat Session)
  clients : IO.Ref (Std.HashMap Nat (IO.Promise (Except Lanes.Pool.Refusal Nat)))
  next : IO.Ref Nat

namespace Pool

def new (cfg : Client.Config) (policy : Lanes.Pool.Config := {}) : BaseIO Pool := do
  return { cfg, policy, state := ← IO.mkRef {}, sessions := ← IO.mkRef {}, clients := ← IO.mkRef {},
           next := ← IO.mkRef 0 }

def fresh (p : Pool) : BaseIO Nat := p.next.modifyGet fun n => (n, n + 1)

def answer (p : Pool) (client : Nat) (a : Except Lanes.Pool.Refusal Nat) : BaseIO Unit := do
  if let some promise ← p.clients.modifyGet fun m => (m[client]?, m.erase client) then
    promise.resolve a

/-- Tell the policy `e` and do what it answers. -/
partial def tell (p : Pool) (e : Lanes.Pool.Event) : Async Unit := do
  let actions ← p.state.modifyGet fun st =>
    let (st, actions) := Lanes.Pool.step p.policy st e
    (actions, st)
  for a in actions do
    match a with
    | .connect =>
      background do
        match ← connect p.cfg with
        | some s =>
          let id ← p.fresh
          p.sessions.modify (·.insert id s)
          p.tell (.opened id)
        | none => p.tell .failed
    | .give client conn => p.answer client (.ok conn)
    | .refuse client why => p.answer client (.error why)
    | .close conn =>
      if let some s ← p.sessions.modifyGet fun m => (m[conn]?, m.erase conn) then
        background s.close

def resolved {α : Type} (p : IO.Promise α) : Async (Option α) := do
  if ← p.isResolved then return p.result?.get
  Async.ofAsyncTask (p.result?.map (sync := true) .ok)

/-- A connection, its number and its session, or why there is none by the deadline. -/
def checkout (p : Pool) (deadline_ms : Nat) : Async (Except Lanes.Pool.Refusal (Nat × Session)) := do
  let client ← p.fresh
  let promise ← IO.Promise.new
  p.clients.modify (·.insert client promise)
  p.tell (.checkout client)
  unless ← promise.isResolved do
    let waited := (← Async.within deadline_ms (await promise.result?)).join
    if waited.isNone then p.tell (.expire client)
  match ← resolved promise with
  | some (.ok conn) =>
    match (← p.sessions.get)[conn]? with
    | some s => return .ok (conn, s)
    | none => return .error .unavailable
  | some (.error why) => return .error why
  | none => return .error .unavailable

def checkin (p : Pool) (conn : Nat) (s : Session) : Async Unit := do
  p.tell (.checkin conn (← s.conn.get).reusable)

/-- Send `r` on a connection of the pool, within `deadline_ms` in all, and hand the connection
back. Only a `Request` goes through the pool, so no command leaves a connection in a state the
next client would inherit. A pool that has no connection with time left before the deadline
refuses it unsent. The connection is handed back whatever `exec` does. -/
def exec (p : Pool) (deadline_ms : Nat) (r : Request) : Async Conn.Reply := do
  let start ← IO.monoMsNow
  match ← p.checkout deadline_ms with
  | .error _ => return .refused .notReady
  | .ok (conn, s) =>
    let elapsed := (← IO.monoMsNow) - start
    if deadline_ms ≤ elapsed then
      p.checkin conn s
      return .refused .notReady
    try s.exec (deadline_ms - elapsed) r.command
    finally p.checkin conn s

/-- What a call is answered: the reply's meaning; an error for one refused unsent; `unknown`
when there was no reply. -/
def callReply (r : Request) : Conn.Reply → Rpc.Reply Answer
  | .value v => .answer (r.answer v)
  | .refused .notReady => .answer (.error "lanes: not sent: no connection")
  | .refused .busy => .answer (.error "lanes: not sent: inflight_max commands wait")
  | .refused .invalid => .answer (.error "lanes: not sent: a command with no name")
  | .unknown => .unknown

/-- The adapter: each call on a task of its own, its reply handed back as an input. A reply
that finds the inbox full is dropped, which the model allows as a lost one. -/
def handler {σ : Signature} (port : Rpc.Port σ Request Answer Unit) (p : Pool)
    (replied : Nat → Rpc.Reply Answer → σ.In) (input : σ.In → BaseIO Bool) (out : σ.Out) :
    Async Unit := do
  if let some call := port.called out then
    background do
      let reply ← p.exec call.deadline_ms call.request
      discard <| input (replied call.id (callReply call.request reply))

end Pool

end Lanes.Redis
