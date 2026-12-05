/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Redis.IO.Client
public import Lanes.Lib.Net.IO.Pool
public import Lanes.Outside.Rpc

/-! # Redis connection pool (backed by `Lanes.Pool.Runner`) and RPC adapter -/

public section

namespace Lanes.Redis

open Std Std.Async

structure Pool where
  cfg : Client.Config
  runner : Lanes.Pool.Runner Session

namespace Pool

def policy (p : Pool) : Lanes.Pool.Config := p.runner.policy

def state (p : Pool) : IO.Ref Lanes.Pool.State := p.runner.state

def new (cfg : Client.Config) (policy : Lanes.Pool.Config := {}) : BaseIO Pool := do
  let runner ← Lanes.Pool.Runner.new policy (connect cfg)
    (fun s => return (← s.conn.get).reusable) (fun s => s.close)
  return { cfg, runner }

def checkout (p : Pool) (deadline_ms : Nat) : Async (Except Lanes.Pool.Refusal (Nat × Session)) :=
  p.runner.checkout deadline_ms

def checkin (p : Pool) (conn : Nat) (s : Session) : Async Unit :=
  p.runner.checkin conn s

def close (p : Pool) : Async Unit :=
  p.runner.close

/-- Send `r` on a connection of the pool, within `deadline_ms` in all, and hand the connection
back. -/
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

end Pool

end Lanes.Redis
