/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Pool
public import Lanes.Lib.Net.IO.Deadline
public import Lanes.Lib.Net.IO.Resolve

/-! # Generic closeable connection pool runner driven by `Lanes.Pool.step` -/

public section

namespace Lanes.Pool

open Std Std.Async

/-- A generic async connection pool backed by the proved `Lanes.Pool.step` policy. -/
structure Runner (S : Type) where
  policy : Lanes.Pool.Config
  openConn : Async (Option S)
  isReusable : S → BaseIO Bool
  closeConn : S → Async Unit
  closed : IO.Ref Bool
  state : IO.Ref Lanes.Pool.State
  sessions : IO.Ref (Std.HashMap Nat S)
  clients : IO.Ref (Std.HashMap Nat (IO.Promise (Except Lanes.Pool.Refusal Nat)))
  next : IO.Ref Nat
  private gate : Std.Mutex Unit
  private tasks : IO.Ref (Std.HashMap Nat (Task (Option Unit)))

namespace Runner

variable {S : Type}

def new (policy : Lanes.Pool.Config) (openConn : Async (Option S))
    (isReusable : S → BaseIO Bool) (closeConn : S → Async Unit) : BaseIO (Runner S) := do
  return { policy, openConn, isReusable, closeConn
           closed := ← IO.mkRef false, state := ← IO.mkRef {}
           sessions := ← IO.mkRef {}, clients := ← IO.mkRef {}, next := ← IO.mkRef 0
           gate := ← Std.Mutex.new (), tasks := ← IO.mkRef {} }

def fresh (p : Runner S) : BaseIO Nat := p.next.modifyGet fun n => (n, n + 1)

def answer (p : Runner S) (client : Nat) (a : Except Lanes.Pool.Refusal Nat) : BaseIO Bool := do
  if let some promise ← p.clients.modifyGet fun m => (m[client]?, m.erase client) then
    promise.resolve a
    return true
  return false

private def closeSafely (p : Runner S) (s : S) : Async Unit := do
  match ← observing (p.closeConn s) with
  | .ok () | .error _ => pure ()

private def spawnTracked (p : Runner S) (work : Async Unit) : Async Unit := do
  let tid ← p.fresh
  let done ← IO.Promise.new
  p.tasks.modify (·.insert tid done.result?)
  background do
    try
      match ← observing work with
      | .ok () | .error _ => pure ()
    finally
      p.tasks.modify (·.erase tid)
      done.resolve ()

/-- Tell the policy `e` and perform the returned actions. -/
partial def tell (p : Runner S) (e : Lanes.Pool.Event) : Async Unit := do
  let actions ← p.gate.atomically do
    if ← p.closed.get then
      match e with
      | .opened conn =>
        p.state.modify fun st => { st with opening := st.opening - 1 }
        return [Lanes.Pool.Action.close conn]
      | .checkin conn _ =>
        p.state.modify fun st =>
          { st with busy := st.busy.filter (· ≠ conn), idle := st.idle.filter (· ≠ conn) }
        return [Lanes.Pool.Action.close conn]
      | .checkout client =>
        return [Lanes.Pool.Action.refuse client .unavailable]
      | .failed =>
        p.state.modify fun st => { st with opening := st.opening - 1 }
        return []
      | .expire client =>
        p.state.modify fun st => { st with waiting := st.waiting.filter (· ≠ client) }
        return [Lanes.Pool.Action.refuse client .unavailable]
    else
      p.state.modifyGet fun st =>
        let (st, actions) := Lanes.Pool.step p.policy st e
        (actions, st)
  for a in actions do
    match a with
    | .connect =>
      if ← p.closed.get then
        p.tell .failed
      else
        p.spawnTracked do
          let opened ← match ← observing p.openConn with
            | .ok s => pure s
            | .error _ => pure none
          match opened with
          | some s =>
            if ← p.closed.get then
              p.closeSafely s
              p.tell .failed
            else
              let id ← p.fresh
              p.sessions.modify (·.insert id s)
              p.tell (.opened id)
          | none => p.tell .failed
    | .give client conn =>
      if !(← p.answer client (.ok conn)) then
        p.tell (.checkin conn false)
    | .refuse client why => discard <| p.answer client (.error why)
    | .close conn =>
      if let some s ← p.sessions.modifyGet fun m => (m[conn]?, m.erase conn) then
        p.spawnTracked (p.closeSafely s)

/-- Check out a connection or receive the policy refusal by `deadline_ms`. -/
def checkout (p : Runner S) (deadline_ms : Nat) : Async (Except Lanes.Pool.Refusal (Nat × S)) := do
  if ← p.closed.get then return .error .unavailable
  let client ← p.fresh
  let promise ← IO.Promise.new
  p.clients.modify (·.insert client promise)
  p.tell (.checkout client)
  unless ← promise.isResolved do
    let waited := (← Async.within deadline_ms (Net.resolved promise)).join
    if waited.isNone then p.tell (.expire client)
  match ← Net.resolved promise with
  | some (.ok conn) =>
    match (← p.sessions.get)[conn]? with
    | some s => return .ok (conn, s)
    | none => return .error .unavailable
  | some (.error why) => return .error why
  | none => return .error .unavailable

/-- Return a connection to the pool; closes it immediately when the pool is closed or `isReusable` is false. -/
def checkin (p : Runner S) (conn : Nat) (s : S) : Async Unit := do
  let ok ← if ← p.closed.get then pure false else p.isReusable s
  p.tell (.checkin conn ok)

/-- Run `work` on a pooled session and always return it, even when `work` throws. -/
def withSession {α : Type} (p : Runner S) (deadline_ms : Nat) (work : S → Async α) :
    Async (Except Lanes.Pool.Refusal α) := do
  match ← p.checkout deadline_ms with
  | .error why => return .error why
  | .ok (conn, s) =>
    try return .ok (← work s)
    finally p.checkin conn s

/-- Close the pool: refuse waiting and future checkouts, close idle sessions immediately, close
any checked-out sessions as they check back in, and join all tracked connect/close tasks. -/
partial def close (p : Runner S) : Async Unit := do
  let idle ← p.gate.atomically do
    p.closed.set true
    p.state.modifyGet fun st =>
      (st.idle, { st with idle := [], waiting := [] })
  let waiters ← p.clients.modifyGet fun m => (m.toList, {})
  for (_, promise) in waiters do
    promise.resolve (.error .unavailable)
  for conn in idle do
    if let some s ← p.sessions.modifyGet fun m => (m[conn]?, m.erase conn) then
      p.closeSafely s
  let rec joinAll : Async Unit := do
    let pending ← p.tasks.modifyGet fun m => (m.toList, {})
    if pending.isEmpty then return
    for (_, done) in pending do
      discard <| Async.ofAsyncTask (done.map (sync := true) .ok)
    joinAll
  joinAll

end Runner

end Lanes.Pool
