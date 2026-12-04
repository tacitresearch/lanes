/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.IO.Client
public import Lanes.Lib.Net.IO.Pool

/-! # PostgreSQL connection pool backed by `Lanes.Pool.Runner` -/

public section

namespace Lanes.Postgres

open Std Std.Async

/-- Shared DNS resolution state reused across all cores connecting to one hostname. -/
structure SharedResolver where
  id : Nat
  address : IO.Ref (Option ByteArray)
  refs : IO.Ref Nat
  done : IO.Ref Bool

structure Pool where
  cfg : Client.Config
  runner : Lanes.Pool.Runner Session
  resolvers : IO.Ref (Nat × Std.HashMap String SharedResolver)

namespace Pool

def policy (p : Pool) : Lanes.Pool.Config := p.runner.policy

def state (p : Pool) : IO.Ref Lanes.Pool.State := p.runner.state

def new (cfg : Client.Config) (policy : Lanes.Pool.Config := {}) : BaseIO Pool := do
  let runner ← Lanes.Pool.Runner.new policy
    (do
      match ← connect cfg with
      | .ok s => return some s
      | .error _ => return none)
    (fun s => return (← s.conn.get).reusable)
    (fun s => s.close)
  return { cfg, runner, resolvers := ← IO.mkRef (0, {}) }

/-- A connection, its number and its session, or why there is none by the deadline. -/
def checkout (p : Pool) (deadline_ms : Nat) : Async (Except Lanes.Pool.Refusal (Nat × Session)) :=
  p.runner.checkout deadline_ms

/-- Hand a connection back; the policy closes it unless `Conn.reusable` says it may be used
again, or the pool has been closed. -/
def checkin (p : Pool) (conn : Nat) (s : Session) : Async Unit :=
  p.runner.checkin conn s

/-- Run `work` on a connection of the pool, and hand it back, also when `work` throws. -/
def withSession {α : Type} (p : Pool) (deadline_ms : Nat) (work : Session → Async α) :
    Async (Except Lanes.Pool.Refusal α) :=
  p.runner.withSession deadline_ms work

/-- Close the pool, refusing waiting and future checkouts and closing idle sessions. -/
def close (p : Pool) : Async Unit :=
  p.runner.close

end Pool

end Lanes.Postgres
