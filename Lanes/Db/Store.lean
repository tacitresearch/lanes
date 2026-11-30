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

/-- The store `main` is asked for. -/
inductive Choice where
  | memory
  | database
  deriving DecidableEq, Repr

/-- The store the arguments and the environment ask for, and the arguments left: the store in
memory with the flag `--memory`, else the database, when one is named. Neither, or both, is
refused with why, naming both choices (`database` says how a database is named), so that a
misspelt variable never gives a store that loses what it holds. -/
def Choice.of (args : List String) (databaseNamed : Bool) (database : String) :
    Except String (Choice × List String) :=
  let rest := args.filter (· != "--memory")
  match args.contains "--memory", databaseNamed with
  | true, false => .ok (.memory, rest)
  | false, true => .ok (.database, rest)
  | true, true => .error s!"both --memory and {database} are given: give one"
  | false, false => .error s!"no store is given: run with --memory for the store in memory, which \
      loses what it holds when the process ends, or name {database}"

end Lanes.Db
