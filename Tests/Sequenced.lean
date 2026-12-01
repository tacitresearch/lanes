/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Std.Data.HashSet

/-! A sequenced table (`Db.Sequenced`) under calls that begin, draw their order key, and commit or fail in any interleaving, a sequencer of small batches and a retention bound, checked over every run: each row gets one number, after a row committed before another began, and a reader after any number misses nothing or is told to start over. -/

namespace Tests.Sequenced

open Lanes Lanes.Db

def msgs : TableOf (Int64 × String) where
  table := { name := "msgs", key := 1, columns := [{ name := "id", ty := .int }, { name := "body", ty := .text }] }
  toRow p := [.int p.1, .text p.2]
  ofRow | [.int i, .text b] => some (i, b) | _ => none
  ofRow_toRow _ := rfl

def seqd : Sequenced (Int64 × String) := { base := msgs, retain_max := 2 }

structure Bounds where
  calls_max : Nat
  /-- Calls begun and not ended at once. -/
  open_max : Nat
  batch : Nat
  deriving Repr

def small : Bounds := { calls_max := 3, open_max := 2, batch := 2 }

def large : Bounds := { calls_max := 4, open_max := 3, batch := 2 }

/-- A call that wrote a row: its id, when it began and when it committed, on one clock. -/
structure Call where
  id : Nat
  began : Nat
  ended : Nat
  deriving DecidableEq, Hashable, Repr

structure World where
  db : Db := Db.empty seqd.tables
  clock : Nat := 0
  calls : Nat := 0
  /-- Calls begun and not ended, each by the order key it drew as it began. -/
  running : List Nat := []
  committed : List Call := []
  /-- Each number given, with the id of its row, kept after the row is pruned. -/
  given : List (Nat × Nat) := []
  deriving DecidableEq, Hashable

structure Seen where
  startOver : Bool := false
  pruned : Bool := false
  /-- Two calls at once numbered other than in the order they committed. -/
  crossed : Bool := false
  /-- A sequence left a row waiting, its batch full. -/
  split : Bool := false
  failed : Bool := false
  deriving DecidableEq, Repr

def everySeen : Seen := ⟨true, true, true, true, true⟩

def Seen.or (a b : Seen) : Seen :=
  ⟨a.startOver || b.startOver, a.pruned || b.pruned, a.crossed || b.crossed, a.split || b.split,
    a.failed || b.failed⟩

/-- A row's own id, given against the order of its call, as blocks of ids may be. -/
def rowId (order : Nat) : Nat := 100 - order

def kept (db : Db) : List (Numbered (Int64 × String)) := (db.rows seqd.numberedTable.name).filterMap seqd.ofNumbered

def waitingIds (db : Db) : List Nat :=
  ((db.rows seqd.stagedTable.name).filterMap seqd.ofStaged).map (·.1.toNatClampNeg)

def headOf (w : World) : Nat := (w.given.map (·.1)).foldl max 0

variable (bd : Bounds)

def next (w : World) : List (World × Seen) :=
  (if w.calls < bd.calls_max && w.running.length < bd.open_max then
      [({ w with clock := w.clock + 1, calls := w.calls + 1, running := w.running ++ [w.clock + 1] }, ({} : Seen))]
    else [])
  ++ w.running.flatMap (fun id =>
    let rest := w.running.erase id
    let commit := match (seqd.insert id (Int64.ofNat (rowId id), "m")).run w.db with
      | .ok ((), db) =>
        [({ w with db, clock := w.clock + 1, running := rest
                   committed := w.committed ++ [{ id, began := id, ended := w.clock + 1 }] }, ({} : Seen))]
      | .error _ => []
    commit ++ [({ w with running := rest }, { failed := true })])
  ++ match (seqd.sequence bd.batch).run w.db with
    | .ok (n, db) =>
      if n = 0 && kept db == kept w.db then []
      else
        let fresh := (kept db).filter fun k => !(w.given.any (·.1 == k.seq.toNatClampNeg))
        let given := w.given ++ fresh.map fun k => (k.seq.toNatClampNeg, 100 - k.row.1.toNatClampNeg)
        let pruned := (kept db).length < (kept w.db).length + fresh.length
        [({ w with db, given }, { pruned, split := !(waitingIds db).isEmpty })]
    | .error _ => []

def numberOf (w : World) (id : Nat) : Option Nat := (w.given.find? (·.2 == id)).map (·.1)

/-- Each committed row is waiting or has been given a number, and no row two; none waits that did
not commit. -/
def numberedOnce (w : World) : Bool :=
  let ids := w.given.map (·.2)
  ids.eraseDups.length == ids.length
    && w.committed.all (fun c => (waitingIds w.db).contains c.id != ids.contains c.id)
    && (waitingIds w.db).all fun i => w.committed.any (·.id == i)

/-- The numbers given are 1 to the last, and those kept are the last ones, each with its row. -/
def contiguous (w : World) : Bool :=
  let seqs := (w.given.map (·.1)).mergeSort (· ≤ ·)
  let ks := (kept w.db).map (·.seq.toNatClampNeg)
  seqs == (List.range seqs.length).map (· + 1)
    && ks == (List.range ks.length).map (headOf w - ks.length + · + 1)
    && (kept w.db).all fun k => w.given.contains (k.seq.toNatClampNeg, 100 - k.row.1.toNatClampNeg)

/-- A row whose call committed before another's began has the lower number. -/
def realTime (w : World) : Bool :=
  w.committed.all fun a => w.committed.all fun b =>
    !(a.ended < b.began) || match numberOf w a.id, numberOf w b.id with
      | some na, some nb => na < nb
      | some _, none => true
      | none, some _ => false
      | none, none => true

/-- A reader after any number up to the last is given the rows after it, in order, at most the
limit, or told to start over exactly when one of them was pruned. -/
def readers (w : World) : Bool × Bool := Id.run do
  let head := headOf w
  let low := ((kept w.db).map (·.seq.toNatClampNeg)).foldl min (head + 1)
  let mut ok := true
  let mut over := false
  for n in List.range (head + 1) do
    match ((seqd.after (Int64.ofNat n) 2).run w.db).toOption with
    | some (.rows rs) =>
      let want := (List.range (min 2 (head - n))).map (n + · + 1)
      ok := ok && n + 1 ≥ low && rs.map (·.seq.toNatClampNeg) == want
    | some (.startOver h) => ok := ok && n + 1 < low && h.toNatClampNeg == head; over := true
    | none => ok := false
  return (ok, over)

def ok (w : World) : Bool := numberedOnce w && contiguous w && realTime w && (readers w).1

structure Result where
  states : Nat
  bad : Option World
  seen : Seen

def explore : Result := Id.run do
  let start : World := {}
  let mut visited : Std.HashSet World := {}
  visited := visited.insert start
  let mut frontier := [start]
  let mut seen : Seen := {}
  while !frontier.isEmpty do
    let mut next' := []
    for w in frontier do
      for (v, s) in next bd w do
        let crossed := v.committed.any fun a => v.committed.any fun b =>
          a.ended < b.ended && match numberOf v a.id, numberOf v b.id with
            | some na, some nb => nb < na
            | _, _ => false
        seen := seen.or { s with crossed, startOver := (readers v).2 }
        if !visited.contains v then
          if !ok v then return { states := visited.size, bad := some v, seen }
          visited := visited.insert v
          next' := v :: next'
    frontier := next'
  return { states := visited.size, bad := none, seen }

def report (label : String) (bd : Bounds) : List (String × Bool) :=
  let r := explore bd
  [(s!"sequenced{label}: with {bd.calls_max} calls, {bd.open_max} at once, batches of {bd.batch} and "
      ++ s!"{seqd.retain} kept, each committed row gets one number, the numbers run from 1 with the last "
      ++ "kept, a row committed before another began has the lower number, and a reader after any number "
      ++ s!"misses none or starts over exactly when one was pruned ({r.states} states)", r.bad.isNone),
    (s!"sequenced{label}: the runs reach a reader told to start over, a row pruned, two calls at once "
      ++ "numbered against their commit order, a batch that left rows waiting, and a call that failed",
      r.seen == everySeen)]

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) := report "" small

end Tests.Sequenced
