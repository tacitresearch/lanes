/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Declare
public import Lanes.Lib.Environment
public import Lanes.Web.Http.Router
public import Lanes.Web.IO.Live
public import Lanes.Db.IO.Counts
public import Lanes.Db.IO.Backend
public import Lanes.Db.IO.Memory

/-! Running route effects on a core: offload IO, a stream's work off the core, and live-token minting. -/

public section

namespace Lanes.Http

open Lanes.Db Std.Async

universe u v

/-- Runtime options for serving an `Router Q Cmd Ext E` on per-core event loops.
DB `.query`, `.watch`, and `.txn` run directly on each core's `Cores.Driver` (zero
offload hop); only `.ext` and `.ext`-bearing `StreamSource` pulls offload off the core thread. -/
structure ServeOptions (Ext : Type → Type := NoExt) where
  runExt : ∀ {β : Type}, Ext β → IO β := fun _ => throw (IO.userError "unhandled external effect")
  /-- Optional live subscription options (requires `announcements` to enable `/_lanes/live`). -/
  live : Live.Options := {}
  /-- Store commit announcements feeding `/_lanes/live` when `live.keys` is non-empty. -/
  announcements : Option Db.Announcements := none
  /-- Additional metrics families reported on `/metrics`. -/
  metrics : BaseIO (List Metrics.Family) := pure []

def execOffloadIO {Ext : Type → Type} {β : Type} (opts : ServeOptions Ext)
    (mint : String → Db.Version → List Db.Span → BaseIO LiveToken) :
    OffloadOp Ext β → IO β
  | .liveToken topic v spans => mint topic v spans
  | .ext op => opts.runExt op

partial def evalPullStepIO {Ext : Type → Type} {S : Type}
    (runExt : ∀ {β : Type}, Ext β → IO β) : PullStep Ext S → IO (Option (ByteArray × S))
  | .done => return none
  | .yield chunk next => return some (chunk, next)
  | .ext op k => do
    let r ← runExt op
    evalPullStepIO runExt (k r)

def mintLiveToken (liveRunner : Option Live.Runner) (req : Request) (topic : String)
    (v : Db.Version) (spans : List Db.Span) : BaseIO LiveToken := do
  match liveRunner with
  | none =>
    return { topic, version := v.xmax, versionHeader := some (Db.Live.version v) }
  | some runner =>
    let now_s ← match ← Clock.wallMs.toBaseIO with
      | .ok ms => pure (ms / 1000)
      | .error _ => pure 0
    return Live.Runner.mint runner.opts runner.keys now_s req topic v spans

end Lanes.Http
