/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Contract
public import Lanes.Db.Program
public import Lanes.Lib.Metrics
public import Lanes.Web.IO.Cores

/-! The interface of a store. Its contract is `Db.Lifetime.Keeps`. -/

@[expose] public section

namespace Lanes.Db

/-- How a store runs a program's calls on the loops of a server. -/
structure Loops (Q A : Type) where
  /-- The most cores it serves, if it has a most. -/
  cores_max : Option Nat := none
  backend : Http.Cores.Backend Q A

/-- A program running on a store. A call on a task and a call on a loop are calls of one store:
together they are one record of its contract. -/
structure Calls (Q A : Type) where
  call : Q → Std.Async.Async (Result A)
  /-- Or why the store's calls run only on tasks. -/
  loops : Except String (Loops Q A)

/-- What an application and the servers need of a store. `main` chooses one, and the rest of an
application is written for any `S` with an instance. -/
class Store (S : Type) where
  /-- How long what a call committed is kept. -/
  lifetime : Lifetime
  /-- Make the program's tables and its sequence ready, and run its calls; or the problems that
  stop it, when they are not as the program declares. Programs started on one store share its
  rows. -/
  start : {Q A : Type} → S → Program Q A → Std.Async.Async (Except (List String) (Calls Q A))
  /-- The counts of the calls of every program started, by kind of request. -/
  metrics : S → BaseIO (List Metrics.Family)

end Lanes.Db
