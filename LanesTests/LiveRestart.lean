/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check

/-! A store in one process (SQLite, or the store in memory) that restarts under a page showing a
live route, checked over every run: the version its reads are given is `Version.ofCount` of the
boot's base plus its commits since the boot, and the page takes an answer only at a version at
least the one it shows (`Version.atLeast`), as `live.js` does. The process may also start on
another file: the file deleted, a backup put back, or a store in memory, whose boots the file did
not number. The clock goes forward between two starts.

Numbered from zero at each boot, the page stays behind for good after a restart, and one version
names two databases. Numbered by the file's count of its boots alone, the same happens once the
file is replaced. Numbered as `Sqlite.Store.boot` numbers a boot, the greater of the next and the
clock's milliseconds, with the store in memory at the clock (`HeardRing.base`), neither. -/

namespace LanesTests.LiveRestart

open Lanes Lanes.Check Lanes.Db

/-- Where a boot's numbering of versions begins: at its number times `span`, more than one boot
commits, or at zero. -/
inductive Numbering where
  /-- At zero, every boot: as the stores numbered commits before. -/
  | fromZero
  /-- The file's count of its boots. -/
  | counted (span : Nat)
  /-- The greater of the file's next count and the clock (`Sqlite.Store.boot`). -/
  | clocked (span : Nat)
  deriving DecidableEq, Repr

structure Bounds where
  writes_max : Nat
  restarts_max : Nat
  /-- Starts on another file. -/
  replaced_max : Nat
  deriving Repr

structure St where
  /-- The database the store holds, named by a number no other database has. -/
  db : Nat := 0
  /-- The next such number. -/
  fresh : Nat := 1
  writes : Nat := 0
  /-- The last boot's number, kept in the file (`lanes_ids`): it survives a restart, not a
  replaced file. -/
  boots : Nat := 0
  /-- The clock, in the boots' unit, read at each start; it goes forward between two. -/
  clock : Nat := 0
  /-- This boot's number. -/
  boot : Nat := 0
  /-- Commits since this boot. -/
  count : Nat := 0
  restarts : Nat := 0
  replaced : Nat := 0
  /-- The page: the version it shows, as its count, and the database it shows. -/
  shown : Option (Nat × Nat) := none
  /-- Every version a read was given, with the database it read. -/
  seen : List (Nat × Nat) := []
  deriving DecidableEq, Hashable, Repr

inductive Step where
  | write
  | restart
  /-- The process starts again on another file. -/
  | replace
  | fetch
  deriving DecidableEq, Repr

def base (n : Numbering) (s : St) : Nat :=
  match n with
  | .fromZero => 0
  | .counted span | .clocked span => s.boot * span

/-- A start: the clock goes forward, and the boot takes its number, kept in the file. -/
def start (n : Numbering) (s : St) : St :=
  let clock := s.clock + 1
  let boot := match n with
    | .clocked _ => max (s.boots + 1) clock
    | .fromZero | .counted _ => s.boots + 1
  { s with clock, boot, boots := boot, count := 0 }

def machine (n : Numbering) (b : Bounds) : Machine St Step where
  init := [start n {}]
  next s :=
    let read := base n s + s.count
    (if s.writes < b.writes_max then
      [(.write, { s with db := s.fresh, fresh := s.fresh + 1, writes := s.writes + 1, count := s.count + 1 })]
     else [])
    ++ (if s.restarts < b.restarts_max then [(.restart, start n { s with restarts := s.restarts + 1 })] else [])
    ++ (if s.replaced < b.replaced_max then
          [(.replace, start n { s with replaced := s.replaced + 1, boots := 0, db := s.fresh, fresh := s.fresh + 1 })]
        else [])
    ++ [(.fetch,
        let takes := match s.shown with
          | none => true
          | some (v, _) => (Version.ofCount read).atLeast (Version.ofCount v)
        { s with shown := if takes then some (read, s.db) else s.shown
                 seen := if s.seen.contains (read, s.db) then s.seen else (read, s.db) :: s.seen })]

/-- No version is given to reads of two databases. -/
def honest (s : St) : Bool :=
  s.seen.all fun (v, d) => s.seen.all fun (v', d') => v != v' || d == d'

def behind (s : St) : Bool := s.shown.any (·.2 != s.db)

def properties (b : Bounds) : List (Property St) :=
  [ .always "a version names one database" honest,
    .sometimes "the page shows something, then the store starts again on its file" fun s =>
      s.restarts > 0 && s.shown.isSome ]
  ++ if b.replaced_max == 0 then [] else
    [ .sometimes "the page shows something, then the store starts on another file" fun s =>
        s.replaced > 0 && s.shown.isSome ]

/-- The page fetches again while it is behind: it is told of a write, or its stream opens again
after a start. -/
def fairness : Fairness St Step Unit where
  due s := if behind s then [()] else []
  takes l _ := l == .fetch

def catchesUp : LivenessProp St :=
  { name := "a page behind the database comes to show it", p := behind, q := (!behind ·) }

def bounds : Bounds := { writes_max := 3, restarts_max := 2, replaced_max := 1 }

/-- Restarts on one file only. -/
def kept : Bounds := { bounds with replaced_max := 0 }

/-- The span the model numbers with: more than a boot commits within `bounds`. -/
def span : Nat := bounds.writes_max + 1

def safety (n : Numbering) (b : Bounds) := Check.search (machine n b) (properties b)

def liveness (n : Numbering) (b : Bounds) := Check.live (machine n b) fairness [catchesUp]

def tests (_ : Unit) : List (String × Bool) :=
  [ ("live restart: numbered as Sqlite.Store.boot numbers a boot, a version names one database and a page comes to show the database, across restarts and a replaced file",
      (safety (.clocked span) bounds).verdict == .complete && (liveness (.clocked span) bounds).verdict == .complete),
    ("live restart: numbered by the file's count of its boots, restarts on one file are kept, and a replaced file is not",
      (safety (.counted span) kept).verdict == .complete
        && (liveness (.counted span) kept).verdict == .complete
        && (safety (.counted span) bounds).failure.isSome && (liveness (.counted span) bounds).failure.isSome),
    ("live restart: numbered from zero at each boot, a version names two databases and a page stays behind",
      (safety .fromZero kept).failure.isSome && (liveness .fromZero kept).failure.isSome) ]

end LanesTests.LiveRestart
