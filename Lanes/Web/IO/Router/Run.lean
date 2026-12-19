/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Declare
public import Lanes.Lib.Crypto.Random
public import Lanes.Lib.Environment
public import Lanes.Web.Http.Router
public import Lanes.Web.IO.Live
public import Lanes.Db.IO.Counts
public import Lanes.Db.IO.Backend
public import Lanes.Db.IO.Memory

/-! Running route effects on a core: offload IO (`liveToken`, `randomBytes`, `compute`), outside `.call` execution, and stream work off the core. -/

public section

namespace Lanes.Http

open Lanes.Db Std.Async

/-- One literal, public GET representation whose body and headers do not depend on
request data, of an anonymous endpoint whose policy declares a public freshness
(`RoutePolicy.cache`). Extra response headers are opt-in (for example a snapshot cursor). -/
structure PublicSnapshot where
  endpoint : String
  path : List String
  metadata : List String := []
  /-- Server reuse window from query start, clamped to 1–5000 ms. -/
  windowMs : Nat := 1000

/-- Runtime options for serving a `Router S E Cmd C A L` on per-core event loops.
DB `.query`, `.watch`, and `.txn` run directly on each core's `Cores.Driver` (zero offload hop);
`.call` and `.compute` offload off the core thread; `.mem` steps the process memory on the core. -/
structure RouterOptions (C : Type := Empty) (A : Type := Empty)
    (L : Type → Type := Mem.None) where
  /-- Single-attempt adapter for modelled outside `.call request deadline_ms` steps; any durable
  idempotency key belongs inside `C`. -/
  call : C → (deadline_ms : Nat) → IO (Lanes.Rpc.Reply A) := by intro c _; exact Empty.elim c
  /-- Optional live subscription options (requires `announcements` to enable `/_lanes/live`). -/
  live : Live.Options := {}
  /-- Store commit announcements feeding `/_lanes/live` when `live.keys` is non-empty. -/
  announcements : Option Db.Announcements := none
  /-- Additional metrics families reported on `/metrics`. -/
  metrics : BaseIO (List Metrics.Family) := pure []
  /-- Per-core WebSocket topic coalescing bounds (`WsWatch.topic`). -/
  wsTopics : WsTopic.Config := {}
  /-- Opt in only fixed, request-independent anonymous GET endpoints consisting of a
  single query followed by a public response. One entry per (endpoint, literal path)
  per site, reusable for one second by default. An expired entry can remain
  until replacement or site shutdown. Never use for personalized data. -/
  publicSnapshots : List PublicSnapshot := []

/-- The process memory of a server: one state of `mem`, which `step` changes one operation at a
time, each inside one atomic update of the reference, whichever core asks. -/
structure MemCell (L : Type → Type) where
  step : {β : Type} → L β → BaseIO β

/-- The memory cell that keeps the state of `memory` in `ref`, which the process makes when it
starts, at `Mem.init`. -/
def MemCell.ofRef {L : Type → Type} (memory : Mem.Held L) (ref : IO.Ref memory.M) :
    MemCell L :=
  { step := fun op => ref.modifyGet fun m => memory.mem.step m op }

def execOffloadIO {L : Type → Type} {β : Type}
    (mint : String → Db.Version → List Db.Span → IO LiveToken) (cell : MemCell L) :
    OffloadOp L β → IO β
  | .liveToken route v spans => mint route v spans
  | .randomBytes n => Random.randomBytesExact n
  | .compute f => do
    let () ← pure ()
    return f ()
  | .mem op => cell.step op

partial def evalPullStepIO {C A S : Type}
    (runCall : C → Nat → IO (Lanes.Rpc.Reply A)) : PullStep C A S → IO (Option (ByteArray × S))
  | .done => return none
  | .yield chunk next => return some (chunk, next)
  | .call req deadline_ms k => do
    let reply ← runCall req deadline_ms
    evalPullStepIO runCall (k reply)
  | .compute f k => do
    let () ← pure ()
    evalPullStepIO runCall (k (f ()))

def mintLiveToken (liveRunner : Option Live.Shell) (req : Request) (route : String)
    (v : Db.Version) (spans : List Db.Span) : IO LiveToken := do
  match liveRunner with
  | none => return RouteM.defaultMint route v spans
  | some runner =>
    let now_ms ← if req.arrived_ms != 0 then pure req.arrived_ms else Clock.wallMs
    return Live.Shell.mint runner.opts runner.keys (now_ms / 1000) req route v spans

end Lanes.Http
