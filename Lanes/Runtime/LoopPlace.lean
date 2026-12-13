/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Runtime.Offload

/-! Per-core event-loop interface (`ReqId`, `LoopPlace`, `idSpan`, `coreOf`) with zero HTTP dependency. -/

@[expose] public section

namespace Lanes.Runtime

/-- Identifier of a single in-flight request or operation on a core. -/
abbrev ReqId := Nat

/-- The id the requests of core `index` start from: a request's core is its id's quotient by
it (`coreOf`). -/
def idSpan : Nat := 2 ^ 48

def coreOf (id : ReqId) : Nat := id / idSpan

/-- The event-loop hooks a per-core backend (such as PostgreSQL `DbMCore` or offloaded SQLite)
needs from a core's loop, with zero HTTP dependency. -/
structure LoopPlace where
  index : Nat
  cores : Nat
  watch : UInt32 → BaseIO Bool
  close : UInt32 → BaseIO Unit
  now_ms : BaseIO Nat
  wall_ms : BaseIO Nat
  /-- Run work off the core's thread, told on it what became of it; the action returned cancels it. -/
  offloadCancellable : IO Unit → (Offload.Outcome Unit → BaseIO Unit) → BaseIO (BaseIO Unit)

/-- Send `work` off through `offload` (a place's `offloadCancellable`), its cancel given to
`keep` until `drop` forgets it as the work is told. Work refused is told before `offload`
returns: its cancel is then not kept, as nothing would ever drop it. -/
def offloadKept (offload : IO Unit → (Offload.Outcome Unit → BaseIO Unit) → BaseIO (BaseIO Unit))
    (keep : BaseIO Unit → BaseIO Unit) (drop : BaseIO Unit) (work : IO Unit)
    (told : Offload.Outcome Unit → BaseIO Unit) : BaseIO Unit := do
  let ended ← IO.mkRef false
  let cancel ← offload work fun t => do
    ended.set true
    drop
    told t
  unless ← ended.get do keep cancel

end Lanes.Runtime
