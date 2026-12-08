/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Backend

/-! Generic offload `EffectBackend` fallback for any `Db.Store` without a custom `onCores` driver. -/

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

/-- Default per-core backend that runs a store's `Async` methods on the core's offload pool. -/
def offloadBackend {S E : Type} [Tables S] (store : Store S E) :
    EffectBackend (QueryM S E) (fun R => String × TxnM S E R) E where
  State := LoopPlace × IO.Ref (Std.HashMap ReqId (BaseIO Unit))
  openCore := fun place => return (place, ← IO.mkRef {})
  driver := fun (place, cancels) => {
    query := fun id _ q onDone => offload place cancels id (store.query "query" q) onDone
    watchQuery := some fun id _ q onDone => offload place cancels id (store.watch "watch" q) onDone
    txn := fun id _ (kind, t) onDone => offload place cancels id (store.txn kind t) onDone
    cancel := fun id => do
      if let some fn ← cancels.modifyGet fun m => (m[id]?, m.erase id) then fn
    stop := do
      let all ← cancels.modifyGet fun m => (m.toList, {})
      for (_, fn) in all do fn }

/-- The per-core `EffectBackend` for `store`: its `onCores` fast path if provided, otherwise
`offloadBackend`. -/
def backend {S E : Type} [Tables S] (store : Store S E) :
    EffectBackend (QueryM S E) (fun R => String × TxnM S E R) E :=
  store.onCores.getD store.offloadBackend

end Lanes.Db.Store
