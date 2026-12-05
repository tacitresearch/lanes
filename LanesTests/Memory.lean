/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Contract

/-!
The store in memory (`Lanes/Db/Memory.lean`) as an application sees it: what a call is answered,
that a query is run as one, that ids are in no order of the calls, and that a call past the last
number is refused.
-/

namespace LanesTests.Memory

open Lanes Lanes.Db
open LanesTests.Contract (counts Ask handler)

def queries : Queries handler
  | .read => some ⟨LanesTests.Contract.current, fun _ => rfl⟩
  | .add | .fail => none

/-- The results of calls one after another, and the state after them. -/
def asked (queries : Queries handler) (asks : List Ask) : List (Result Int64) × Memory.State :=
  asks.foldl (fun (results, s) q =>
    let (r, s) := Memory.step handler (by decide) queries {} q s
    (results ++ [r], s)) ([], { db := Db.empty [counts.table], next := 0 })

def giving (ids : Nat) : Handler Unit (List Int64) where
  ids
  txnAt c _ := return c.block.toList

/-- The ids given and the results of `calls` calls, from `begin`. -/
def given (ids : Nat) (fits : ids ≤ Memory.block) (calls : Nat) (begin : Nat := 0) :
    List Int64 × List (Result (List Int64)) :=
  let step := fun (acc : List Int64 × List (Result (List Int64)) × Memory.State) (_ : Nat) =>
    match Memory.step (giving ids) fits (fun _ => none) {} () acc.2.2 with
    | (.committed l, s) => (acc.1 ++ l, acc.2.1 ++ [.committed l], s)
    | (r, s) => (acc.1, acc.2.1 ++ [r], s)
  let (l, results, _) := (List.range calls).foldl step ([], [], { db := {}, next := begin })
  (l, results)

def apart (ids calls : Nat) (l : List Int64) : Bool :=
  l.length == calls * ids && l.all (0 < ·) && l.mergeSort.eraseDups.length == l.length && l.mergeSort != l

def tests : List (String × Bool) :=
  let asks := [Ask.add, .read, .fail, .add, .read]
  let (results, s) := asked queries asks
  [ ("memory: a call commits with its answer, and one that aborts fails and leaves nothing",
      results == [.committed 1, .committed 1, .failed (.aborted "no"), .committed 2, .committed 2]),
    ("memory: every call draws a number, a query and a call that aborts too", s.next == asks.length),
    ("memory: a request named as a query is answered as its transaction is",
      results == (asked (fun _ => none) asks).1 && s.db == (asked (fun _ => none) asks).2.db),
    ("memory: ids are positive, all different, not dense and not in the order of the calls, also at the most a call may be given",
      apart 1 20 (given 1 (by decide) 20).1 && apart 3 20 (given 3 (by decide) 20).1
        && apart Memory.block 20 (given Memory.block (by decide) 20).1),
    ("memory: ids of a process that begins as late as it may are exact as JSON numbers",
      (given Memory.block (by decide) 1000 (Memory.begin_max - 1)).1.all fun id =>
        0 < id && id < 9007199254740992),
    ("memory: a handler given one id more than a block has no proof that it fits, so it cannot be stepped",
      !decide ((giving (Memory.block + 1)).ids ≤ Memory.block)),
    ("memory: the last numbers commit with ids that do not wrap, and every call after is refused with no ids",
      let (l, results) := given Memory.block (by decide) 10 (Memory.next_max - 8)
      l.length == 8 * Memory.block && l.all (0 < ·) && l.eraseDups.length == l.length
        && results.drop 8 == [.failed .unavailable, .failed .unavailable]) ]

end LanesTests.Memory
