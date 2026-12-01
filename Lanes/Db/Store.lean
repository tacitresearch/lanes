/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Contract
public import Lanes.Db.Program
public import Lanes.Db.Version
public import Std.Async

/-! The interface of a store. Its contract is `Db.Keeps`. -/

@[expose] public section

namespace Lanes.Db

/-- A program running on a store. -/
structure Calls {Q A : Type} (p : Program Q A) where
  call : Q → Std.Async.Async (Result A)
  /-- A request `p.live` names, answered with the version it read at and the spans it read;
  `none` on a store that serves no live route. -/
  watch : Option (Q → Std.Async.Async (Result (A × Version × List Span))) := none

/-- What a listener hears of a store's commits. -/
inductive Heard where
  /-- Commits that changed `changes` of a live table, which every version at least `seen` sees. -/
  | commit (seen : Version) (changes : List Change)
  /-- Commits may have gone unheard; `v` was read after. -/
  | lost (v : Version)
  deriving DecidableEq, Repr

/-- Where a store announces its commits to live tables. -/
structure Announcements where
  /-- Start telling `hear` what is heard, first `.lost` with the version now, each commit after
  what was told before it; what stops it. -/
  listen : (Heard → BaseIO Unit) → IO (BaseIO Unit)

/-- What an application needs of a store. `main` chooses one, and the rest of an application is
written for any `S` with an instance. A store has one source of ids, which every program started
on it draws from. -/
class Store (S : Type) where
  /-- How long what a call committed is kept. -/
  lifetime : S → Lifetime
  /-- Make the program's tables ready and run its calls; or the problems that stop it: tables
  that are not as the program declares, or more ids a call than the store's source gives. -/
  start : {Q A : Type} → S → (p : Program Q A) → Std.Async.Async (Except (List String) (Calls p))
  /-- Where its commits are announced; `none` on a store that serves no live route. -/
  announcements : S → Option Announcements := fun _ => none

/-- The store `main` is asked for. -/
inductive Choice where
  | memory
  | database
  /-- SQLite, at the path a `sqlite:` URL names: a file, or `:memory:`. -/
  | sqlite (path : String)
  deriving DecidableEq, Repr

/-- The path a `sqlite:` URL names. -/
def Choice.sqlite? (url : String) : Option String :=
  (url.dropPrefix? "sqlite:").map (·.toString)

/-- The store the arguments and the environment ask for, and the arguments left: the store in
memory with the flag `--memory`, SQLite when `url` is `sqlite:PATH`, else the database, when one
is named; `databaseNamed` is whether one is named other than by a `sqlite:` URL. None, or two, is refused with why, naming the choices (`database` says how a database
is named), so that a misspelt variable never gives a store that loses what it holds. -/
def Choice.of (args : List String) (url : String) (databaseNamed : Bool) (database : String) :
    Except String (Choice × List String) :=
  let rest := args.filter (· != "--memory")
  let both := s!"both --memory and {database} are given: give one"
  match args.contains "--memory", sqlite? url, databaseNamed with
  | true, none, false => .ok (.memory, rest)
  | false, none, true => .ok (.database, rest)
  | false, some path, false =>
    if path.isEmpty then .error "sqlite: names no path: give sqlite:PATH, or sqlite::memory:"
    else .ok (.sqlite path, rest)
  | false, some _, true => .error s!"both a sqlite: URL and {database} are given: give one"
  | true, none, true | true, some _, true | true, some _, false => .error both
  | false, none, false => .error s!"no store is given: run with --memory for the store in memory, \
      which loses what it holds when the process ends, or name {database}"

end Lanes.Db
