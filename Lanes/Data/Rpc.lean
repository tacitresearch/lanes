/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-! Outcome of an outbound RPC call (`Rpc.Reply`): an answer, or `unknown` when no answer arrived. -/

@[expose] public section

namespace Lanes.Model.Rpc

/-- An outbound RPC call with caller-chosen id, deadline, and request payload. -/
structure Call (Q : Type) where
  id : Nat
  deadline_ms : Nat
  request : Q
  deriving DecidableEq, Repr, Hashable

/-- An RPC reply: either an answer or `unknown` (e.g. timeout: effect may or may not have occurred). -/
inductive Reply (A : Type) where
  | answer (a : A)
  | unknown
  deriving DecidableEq, Repr, Hashable

end Lanes.Model.Rpc

namespace Lanes.Rpc

export Lanes.Model.Rpc (Call Reply)

end Lanes.Rpc
