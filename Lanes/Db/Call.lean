/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Retry

/-! Pure call/reply/outcome data types for the typed store. -/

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
  deriving DecidableEq, Repr, Hashable

def Failure.describe : Failure → String
  | .conflict => "serialization conflict"
  | .unavailable => "database unavailable"
  | .aborted why => why
  | .error code => if code.isEmpty then "database error" else s!"database error ({code})"

namespace Outcome

def failureMessage : Failure → String := Failure.describe

def map {E α β : Type} (f : α → β) : Outcome E α → Outcome E β
  | .ok a => .ok (f a)
  | .aborted e => .aborted e
  | .failed why => .failed why
  | .unknown why => .unknown why

def mapError {E E' α : Type} (f : E → E') : Outcome E α → Outcome E' α
  | .ok a => .ok a
  | .aborted e => .aborted (f e)
  | .failed why => .failed why
  | .unknown why => .unknown why

def toTallyResult {E α : Type} : Outcome E α → Result α
  | .ok a => .committed a
  | .aborted _ => .failed (.aborted "aborted")
  | .failed why =>
    if why == Outcome.failureMessage .conflict then .failed .conflict
    else if why == Outcome.failureMessage .unavailable then .failed .unavailable
    else .failed (.error why)
  | .unknown _ => .unknown

/-- The outcome as a retry decision reads it: a call that failed before commit did not take effect
and may be made again. -/
def toResult {α : Type} : Outcome String α → Result α
  | .ok a => .committed a
  | .aborted why => .failed (.aborted why)
  | .failed _ => .failed .unavailable
  | .unknown _ => .unknown

end Outcome

end Lanes.Db
