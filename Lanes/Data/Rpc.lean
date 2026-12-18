/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Mem

/-! Outcome of an outbound RPC call (`Rpc.Reply`): an answer, or `unknown` when no answer arrived.

A test plays an outside service as a fake (`Rpc.Fake`): a memory (`Mem`) whose one operation is
a call, so that it answers each call from what it holds and the calls before it changed. A fake
made from a model of the service (`Model.Rpc.Server.fake`) gives no answer the model forbids. -/

@[expose] public section

namespace Lanes.Rpc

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

/-- What a fake outside service is asked: one call, which it answers. -/
inductive Calls (Q A : Type) : Type → Type where
  | call (call : Call Q) : Calls Q A (Reply A)

/-- An outside service as a test plays it: a memory of state `D` that answers each call
(`Calls.call`) and changes as calls reach it. -/
abbrev Fake (Q A D : Type) := Mem (Calls Q A) D

namespace Fake

variable {Q A C A' D : Type}

/-- The fake's answer to `call` in state `d`, and its state after. -/
def reply (f : Fake Q A D) (d : D) (call : Call Q) : Reply A × D := f.step d (.call call)

/-- A fake that holds nothing: each call's answer is `answer` of the call alone. -/
def stateless (answer : Call Q → Reply A) : Fake Q A Unit where
  init := ()
  step
    | (), .call c => (answer c, ())

/-- A service that never answers: every call is `unknown`. -/
def unanswered : Fake Q A Unit := stateless fun _ => .unknown

/-- The fake of a service whose calls are `Q` and answers `A'`, asked calls `C` and answering
`A`: each call is `liftCall` of the request, and each reply `project` of the fake's. -/
def lift (liftCall : C → Q) (project : Reply A' → Reply A) (f : Fake Q A' D) : Fake C A D where
  init := f.init
  step
    | d, .call c =>
      let (r, d') := f.reply d { c with request := liftCall c.request }
      (project r, d')

@[simp] theorem reply_stateless (answer : Call Q → Reply A) (d : Unit) (c : Call Q) :
    (stateless answer).reply d c = (answer c, ()) := rfl

@[simp] theorem reply_lift (liftCall : C → Q) (project : Reply A' → Reply A) (f : Fake Q A' D)
    (d : D) (c : Call C) :
    (f.lift liftCall project).reply d c =
      (project (f.reply d { c with request := liftCall c.request }).1,
        (f.reply d { c with request := liftCall c.request }).2) := rfl

@[simp] theorem lift_init (liftCall : C → Q) (project : Reply A' → Reply A) (f : Fake Q A' D) :
    (f.lift liftCall project).init = f.init := rfl

end Fake

end Lanes.Rpc

namespace Lanes.Model.Rpc

export Lanes.Rpc (Call Reply)

end Lanes.Model.Rpc
