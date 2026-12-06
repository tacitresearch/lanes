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

/-- Outcome of executing a `DbM` query or transaction with typed abort error `E`. -/
inductive Outcome (E α : Type) where
  /-- The query or transaction committed with `value`. -/
  | ok (value : α)
  /-- The query or transaction cleanly rolled back with typed domain error `err`. -/
  | aborted (err : E)
  /-- The database call failed before commit (retryable, HTTP 503). -/
  | failed (why : String)
  /-- Outcome is unknown (timeout or disconnect after commit may have happened, HTTP 504). -/
  | unknown (why : String)
  deriving DecidableEq, Repr

def Failure.describe : Failure → String
  | .conflict => "serialization conflict"
  | .unavailable => "database unavailable"
  | .aborted why => why
  | .error code => s!"database error ({code})"

def Outcome.ofResult {E α : Type} : Result (Except E α) → Outcome E α
  | .committed (.ok a) => .ok a
  | .committed (.error e) => .aborted e
  | .failed why => .failed why.describe
  | .unknown => .unknown "request outcome unknown"

def Outcome.ofStringResult {α : Type} : Result α → Outcome String α
  | .committed a => .ok a
  | .failed (.aborted why) => .aborted why
  | .failed why => .failed why.describe
  | .unknown => .unknown "request outcome unknown"

end Lanes.Db
