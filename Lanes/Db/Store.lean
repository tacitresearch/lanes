/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Retry
public import Lanes.Db.Version

/-! Live commit announcements and store selection (`Choice`). -/

@[expose] public section

namespace Lanes.Db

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

/-- The store `main` is asked for. -/
inductive Choice where
  /-- No database: chosen only when the application declares zero tables, migrations, and linked
  stores (`Store.withUnit`). -/
  | none
  | memory
  | postgres
  /-- SQLite, at the path a `sqlite:` URL names: a file, or `:memory:`. -/
  | sqlite (path : String)
  deriving DecidableEq, Repr

/-- A store a binary links for `Choice.of` to choose: every one but the store in memory, which
every binary has. -/
inductive Linked where
  | postgres
  | sqlite
  deriving DecidableEq, Repr

def Linked.name : Linked → String
  | .postgres => "PostgreSQL"
  | .sqlite => "SQLite"

/-- The path a `sqlite:` URL names. -/
def Choice.sqlite? (url : String) : Option String :=
  (url.dropPrefix? "sqlite:").map (·.toString)

/-- The arguments left once the store's flag is taken: what `Choice.of` gives with the store
(`Choice.of_rest`). -/
def Choice.rest (args : List String) : List String := args.filter (· != "--memory")

/-- The store the arguments and the environment ask for, and the arguments left: the store in
memory with the flag `--memory`, SQLite when `url` is `sqlite:PATH`, else the database, when one
is named; `databaseNamed` is whether one is named other than by a `sqlite:` URL. When `storeless`
is `true` (an application declaring zero tables, zero migrations, and zero linked stores) and no
store flag or URL is given, `.none` is chosen; otherwise none, or two, is refused with why, so
that a misspelt variable never gives a store that loses what it holds. -/
def Choice.of (args : List String) (url : String) (databaseNamed : Bool) (database : String)
    (storeless : Bool := false) :
    Except String (Choice × List String) :=
  let rest := Choice.rest args
  let both := s!"both --memory and {database} are given: give one"
  match args.contains "--memory", sqlite? url, databaseNamed with
  | true, Option.none, false => .ok (.memory, rest)
  | false, Option.none, true => .ok (.postgres, rest)
  | false, some path, false =>
    if path.isEmpty then .error "sqlite: names no path: give sqlite:PATH, or sqlite::memory:"
    else .ok (.sqlite path, rest)
  | false, some _, true => .error s!"both a sqlite: URL and {database} are given: give one"
  | true, some _, false => .error "both --memory and a sqlite: URL are given: give one"
  | true, some _, true => .error s!"--memory, a sqlite: URL and {database} are given: give one"
  | true, Option.none, true => .error both
  | false, Option.none, false =>
    if storeless then .ok (.none, rest)
    else .error s!"no store is given: run with --memory for the store in memory, \
      which loses what it holds when the process ends, or name {database}"

/-- The arguments `Choice.of` leaves are `Choice.rest`, whatever store it chose. -/
theorem Choice.of_rest {args : List String} {url database : String} {databaseNamed storeless : Bool}
    {choice : Choice} {rest : List String}
    (h : Choice.of args url databaseNamed database storeless = .ok (choice, rest)) :
    rest = Choice.rest args := by
  unfold Choice.of at h
  split at h <;> first | (split at h <;> simp_all) | simp_all

end Lanes.Db
