/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Loopback

/-! A route program in `Loopback`, one step at a time: `simp` with these lemmas turns a handler's response into what its queries read of the database. -/

@[expose] public section

namespace Lanes.Http

universe v w

namespace Loopback

variable {S : Type} [Db.Tables S] {Cmd : Type → Type v} {E C A β : Type} {α : Type w}
  (lb : Loopback S Cmd E C A)

@[simp] theorem runProgram_done (a : α) : lb.runProgram (.done a) = (lb, a) := rfl

@[simp] theorem runProgram_pure (a : α) :
    lb.runProgram (pure a : RouteProgram.Of S Cmd E C A α) = (lb, a) := rfl

@[simp] theorem runProgram_query (q : Db.QueryM S E β) (k : Db.Outcome E β → RouteProgram.Of S Cmd E C A α) :
    lb.runProgram (.query q k) = lb.runProgram (k (lb.runQuery lb.moment lb.db q)) := rfl

@[simp] theorem runProgram_watch (q : Db.QueryM S E β)
    (k : Db.Outcome E (β × Db.Version × List Db.Span) → RouteProgram.Of S Cmd E C A α) :
    lb.runProgram (.watch q k) = (lb.answer (.watch q)).1.runProgram (k (lb.answer (.watch q)).2) :=
  rfl

@[simp] theorem runProgram_txn (c : Cmd β) (k : Db.Outcome E β → RouteProgram.Of S Cmd E C A α) :
    lb.runProgram (.txn c k) = (lb.answer (.txn c)).1.runProgram (k (lb.answer (.txn c)).2) := rfl

@[simp] theorem runProgram_call (req : C) (deadline_ms : Nat)
    (k : Lanes.Rpc.Reply A → RouteProgram.Of S Cmd E C A α) :
    lb.runProgram (.call req deadline_ms k) =
      (lb.answer (.call req deadline_ms)).1.runProgram (k (lb.answer (.call req deadline_ms)).2) := rfl

@[simp] theorem runProgram_offload (op : OffloadOp β) (k : β → RouteProgram.Of S Cmd E C A α) :
    lb.runProgram (.offload op k) = (lb.evalOffload op).1.runProgram (k (lb.evalOffload op).2) := rfl

@[simp] theorem runProgram_map {α' : Type w} (f : α → α') (p : RouteProgram.Of S Cmd E C A α) :
    lb.runProgram (p.map f) = ((lb.runProgram p).1, f (lb.runProgram p).2) := by
  induction p generalizing lb with
  | done => rfl
  | query _ _ ih | txn _ _ ih | watch _ _ ih | call _ _ _ ih | offload _ _ ih => exact ih _ _

end Loopback

@[simp] theorem LiveToken.applyHeaders_body (tok : LiveToken) (r : Response) :
    (tok.applyHeaders r).body = r.body := by
  unfold LiveToken.applyHeaders
  cases tok.token <;> cases tok.versionHeader <;> simp [Response.withHeader, apply_ite]

@[simp] theorem LiveToken.applyHeaders_status (tok : LiveToken) (r : Response) :
    (tok.applyHeaders r).status = r.status := by
  unfold LiveToken.applyHeaders
  cases tok.token <;> cases tok.versionHeader <;> simp [Response.withHeader, apply_ite]

end Lanes.Http
