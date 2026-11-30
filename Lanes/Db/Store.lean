/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Contract
public import Lanes.Db.Program
public import Std.Async

/-! The interface of a store. Its contract is `Db.Keeps`. -/

@[expose] public section

namespace Lanes.Db

/-- A program running on a store. -/
structure Calls {Q A : Type} (p : Program Q A) where
  call : Q → Std.Async.Async (Result A)

/-- What an application needs of a store. `main` chooses one, and the rest of an application is
written for any `S` with an instance. A store has one source of ids, which every program started
on it draws from. -/
class Store (S : Type) where
  /-- How long what a call committed is kept. -/
  lifetime : S → Lifetime
  /-- Make the program's tables ready and run its calls; or the problems that stop it: tables
  that are not as the program declares, or more ids a call than the store's source gives. -/
  start : {Q A : Type} → S → (p : Program Q A) → Std.Async.Async (Except (List String) (Calls p))

end Lanes.Db
