/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Rpc
public import Lanes.Db.DbM
public import Lanes.Db.Version

/-! A task's program: a short sequence of queries, live queries, transactions and outside calls, which a crash may stop between any two. -/

@[expose] public section

namespace Lanes.Db

/-- The program of a task over database `S`: its outside calls ask `Q` and are answered `A`, and
it ends with `R`. What a task holds between steps is process memory, lost in a crash. -/
inductive Program (S : Type) [Tables S] (E Q A R : Type) : Type 1 where
  | done (result : R)
  | query {β : Type} (q : QueryME S E β) (k : Outcome E β → Program S E Q A R)
  | txn {β : Type} (t : TxnME S E β) (k : Outcome E β → Program S E Q A R)
  | watch {β : Type} (q : QueryME S E β) (k : Outcome E (β × Version × List Span) → Program S E Q A R)
  | call (request : Q) (deadline_ms : Nat) (k : Rpc.Reply A → Program S E Q A R)

def Program.map {S E Q A R R' : Type} [Tables S] (f : R → R') : Program S E Q A R → Program S E Q A R'
  | .done result => .done (f result)
  | .query q k => .query q fun o => (k o).map f
  | .txn t k => .txn t fun o => (k o).map f
  | .watch q k => .watch q fun o => (k o).map f
  | .call request deadline_ms k => .call request deadline_ms fun reply => (k reply).map f

end Lanes.Db
