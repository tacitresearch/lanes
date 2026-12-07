/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Rpc
public import Lanes.Db.DbM

/-! A task's program: a short sequence of queries, transactions and outside calls, which a crash may stop between any two. -/

@[expose] public section

namespace Lanes.Db

/-- The program of a task over database `S`: its outside calls ask `Q` and are answered `A`, and
it ends with `R`. What a task holds between steps is process memory, lost in a crash. -/
inductive Program (S E Q A R : Type) : Type 1 where
  | done (result : R)
  | query {β : Type} (q : QueryME S E β) (k : Outcome E β → Program S E Q A R)
  | txn {β : Type} (t : TxnME S E β) (k : Outcome E β → Program S E Q A R)
  | call (request : Q) (deadline_ms : Nat) (k : Rpc.Reply A → Program S E Q A R)

end Lanes.Db
