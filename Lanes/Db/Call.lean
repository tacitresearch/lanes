/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Retry
public import Lanes.Db.Ids

/-! Pure call/reply/lifetime data types and in-memory `Handler.call` for the typed store. -/

@[expose] public section

namespace Lanes.Db

structure Call (Q : Type) where
  /-- The call's number, which its reply carries. -/
  id : Nat
  request : Q
  deriving DecidableEq, Repr, Hashable

structure Reply (A : Type) where
  id : Nat
  result : Result A
  deriving DecidableEq, Repr, Hashable

/-- A call on a database in memory, at the context `c`: committed with what its transaction
answers, or failed if it aborts, which changes nothing. -/
def Handler.call {Q A : Type} (h : Handler Q A) (c : Handler.Ctx h.ids) (q : Q) (db : Db) :
    Result A × Db :=
  match (h.txnAt c q).run db with
  | .ok (a, db') => (.committed a, db')
  | .error why => (.failed (.aborted why), db)

/-- How long a store keeps what was committed. -/
inductive Lifetime where
  /-- Beyond every process: PostgreSQL, a file of SQLite. -/
  | durable
  /-- Until the process ends: the store in memory, SQLite's `:memory:`. -/
  | process
  deriving DecidableEq, Repr

/-- What a server says on standard error when it starts on a store of this lifetime. -/
def Lifetime.notice : Lifetime → Option String
  | .durable => none
  | .process => some "lanes: the store keeps what it commits only until this process ends"

/-- A context whose ids no call of another number is given. -/
def ownCtx {Q A : Type} (h : Handler Q A) (c : Call Q) (moment : Moment := {}) :
    Handler.Ctx h.ids :=
  Ids.context moment (c.id * h.ids) h.ids

end Lanes.Db
