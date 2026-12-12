/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Net.IO.Channel
public import Lanes.Web.CoresTypes
public import Lanes.Web.Http.Accept
public import Lanes.Web.IO.Ops
public import Lanes.Web.IO.Cores.Offload
public import Std.Data.HashSet

/-!
Mutable runtime state shared across cores and the acceptor (`Feed`, `Shared`, `count`). Pure
interface types (`Running`, `ConnHandle`, `Place`, `Served`) live
in `Lanes/Web/CoresTypes.lean` and are re-exported here.
-/

public section

namespace Lanes.Http.Cores

open Lanes.Runtime (ReqId)

/-- How the acceptor gives one core its connections, and what the two count. -/
structure Feed where
  /-- The writing end of the core's pipe. -/
  pipe : UInt32
  /-- The connections given to the core, which the acceptor alone writes (or the core in reusePort mode). -/
  dealt : IO.Ref Nat
  /-- The connections the core has closed, which the core alone writes. -/
  left : IO.Ref Nat

/-- The connections the core holds, as `Acceptor.held` counts them. -/
def Feed.held (feed : Feed) : BaseIO Nat := do
  -- Read before `dealt`: a core's closes only grow, and the acceptor counts before it gives.
  let left ← feed.left.get
  return Acceptor.held (← feed.dealt.get) left

/-- What the cores of one server share. -/
structure Shared where
  /-- `.serving` while running, `.stopping` once the server stops. -/
  phase : IO.Ref Phase
  feeds : Array Feed
  /-- What a new connection's session presents; none in the clear. -/
  identity : Option (IO.Ref Tls.Identity) := none
  /-- Per-core active work count: waiting gate requests and open streams. -/
  inflight : Array (IO.Ref Nat)
  /-- The calls whose work waits for a thread or runs, across the cores: written by the cores
  and the offload threads. -/
  offloaded : IO.Ref Nat
  /-- The calls' work, which the offload threads take in turn. -/
  jobs : JobQueue
  /-- Per-core bounded, deduplicated set of SSE stream `headId`s ready for immediate push delivery (#647). -/
  streamWakes : Array (IO.Ref (Std.HashSet ReqId)) := #[]
  /-- Per-core bound on `streamWakes`; excess wakes fall back to the core's periodic tick. -/
  streamWakesLimit : Nat := 1024
  /-- Per-core wake functions (write to core wake pipe). -/
  wakes : Array (BaseIO Unit) := #[]
  /-- Global active connection counter used in `SO_REUSEPORT` mode to enforce `connections_max`. -/
  reuseConns : IO.Ref Conn.Count

private def Shared.sum (refs : Array (IO.Ref Nat)) : BaseIO Nat :=
  refs.foldlM (fun n r => return n + (← r.get)) 0

def Shared.held (shared : Shared) : BaseIO (Array Nat) :=
  shared.feeds.mapM (·.held)

/-- Total in-flight work across all cores: waiting requests, open WS/SSE streams, AND offloaded jobs. -/
def Shared.inFlight (shared : Shared) : BaseIO Nat :=
  return (← Shared.sum shared.inflight) + (← shared.offloaded.get)

def Shared.probe (shared : Shared) : BaseIO Ops.Probe := do
  let offloaded ← shared.offloaded.get
  return { stopping := (← shared.phase.get) == .stopping
           connections := (← shared.held).sum
           inflight := (← Shared.sum shared.inflight) + offloaded
           offloaded }

/-- The cores of a server on loops: `ServerConfig.cores`, or when that is `0` as many as the
process has CPUs. -/
def count (config : ServerConfig) : BaseIO Nat := do
  if config.cores != 0 then return config.cores
  return (← Loop.cpus).toNat

/-- Wake the core owning stream `headId` immediately for push-on-notify SSE delivery (#647). -/
def Shared.wakeStream (shared : Shared) (headId : ReqId) : BaseIO Unit := do
  let c := coreOf headId
  if let (some q, some wake) := (shared.streamWakes[c]?, shared.wakes[c]?) then
    let shouldWake ← q.modifyGet fun s =>
      if s.contains headId || s.size ≥ shared.streamWakesLimit then (false, s)
      else (s.isEmpty, s.insert headId)
    if shouldWake then wake

end Lanes.Http.Cores
