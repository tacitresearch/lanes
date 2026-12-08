/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Backend

/-! A store whose calls are work in IO, run off a loop's thread (`Store.Calls`). -/

public section

namespace Lanes.Db.Store

open Std.Async Lanes.Runtime

/-- Run `call` off the core's thread and tell `onDone` what `Offloaded.classify` makes of it;
`cancels` holds the cancellation callback for `id`. -/
private def offload {E β : Type} (place : LoopPlace)
    (cancels : IO.Ref (Std.HashMap ReqId (BaseIO Unit))) (id : ReqId)
    (call : Async (Outcome E β)) (onDone : Outcome E β → BaseIO Unit) : BaseIO Unit := do
  let ran ← IO.mkRef (none : Option (Outcome E β))
  let cancel ← place.offloadCancellable (do
    match ← IO.wait (← call.asTask) with
    | .ok outcome => ran.set (some outcome)
    | .error _ => ran.set (some (.failed .unavailable))) fun told => do
    cancels.modify (·.erase id)
    onDone (Offloaded.classify (← ran.get) told)
  cancels.modify (·.insert id cancel)

/-- A store's calls as work in IO, each at the moment and counted under the kind it is given. -/
structure Calls (S E : Type) [Tables S] where
  query : {β : Type} → String → Moment → QueryM S E β → Async (Outcome E β)
  txn : {β : Type} → String → Moment → TxnM S E β → Async (Outcome E β)
  watch : {β : Type} → String → Moment → QueryM S E β → Async (Outcome E (β × Version × List Span))

/-- Where a driver runs calls off the thread, and how to cancel each. -/
abbrev Offloading := LoopPlace × IO.Ref (Std.HashMap ReqId (BaseIO Unit))

def Offloading.on (place : LoopPlace) : BaseIO Offloading := return (place, ← IO.mkRef {})

/-- The driver on `place` running each of `calls` off its thread. -/
def Calls.offloaded {S E : Type} [Tables S] (calls : Calls S E) :
    Offloading → EffectDriver (Kinded (QueryM S E)) (fun R => String × TxnM S E R) E
  | (place, cancels) => {
    query := fun id moment (kind, q) onDone => offload place cancels id (calls.query kind moment q) onDone
    watchQuery := some fun id moment (kind, q) onDone =>
      offload place cancels id (calls.watch kind moment q) onDone
    txn := fun id moment (kind, t) onDone => offload place cancels id (calls.txn kind moment t) onDone
    cancel := fun id => do
      if let some fn ← cancels.modifyGet fun m => (m[id]?, m.erase id) then fn
    stop := do
      let all ← cancels.modifyGet fun m => (m.toList, {})
      for (_, fn) in all do fn }

/-- The per-core backend running each of `calls` off the core's thread, its queries counted under
`query`. -/
def Calls.backend {S E : Type} [Tables S] (calls : Calls S E) :
    EffectBackend (QueryM S E) (fun R => String × TxnM S E R) E where
  State := Offloading
  openCore := fun place => Offloading.on place
  driver := fun o => (calls.offloaded o).map (fun q => ("query", q)) id

end Lanes.Db.Store
