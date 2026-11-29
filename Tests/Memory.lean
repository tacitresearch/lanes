/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Contract

/-!
The store in memory (`Lanes/Db/Memory.lean`) as an application sees it: what a call is answered,
that a query is run as one, and that ids are in no order of the calls.
-/

namespace Tests.Memory

open Lanes Lanes.Db
open Tests.Contract (counts Ask handler)

def queries : Queries handler
  | .read => some ⟨Tests.Contract.current, fun _ => rfl⟩
  | .add | .fail => none

/-- The results of calls one after another, and the state after them. -/
def asked (queries : Queries handler) (asks : List Ask) : List (Result Int64) × Memory.State :=
  asks.foldl (fun (results, s) q =>
    let (r, s) := Memory.step handler queries {} q s
    (results ++ [r], s)) ([], { db := Db.empty [counts.table], next := 0 })

def giving (ids : Nat) : Handler Unit (List Int64) where
  ids
  txnAt c _ := return c.block.toList

def given (ids calls : Nat) (begin : Nat := 0) : List Int64 :=
  let step := fun (acc : List Int64 × Memory.State) (_ : Nat) =>
    match Memory.step (giving ids) (fun _ => none) {} () acc.2 with
    | (.committed l, s) => (acc.1 ++ l, s)
    | (.failed _, s) | (.unknown, s) => (acc.1, s)
  ((List.range calls).foldl step ([], { db := {}, next := begin })).1

def tests : List (String × Bool) :=
  let asks := [Ask.add, .read, .fail, .add, .read]
  let (results, s) := asked queries asks
  [ ("memory: a call commits with its answer, and one that aborts fails and leaves nothing",
      results == [.committed 1, .committed 1, .failed (.aborted "no"), .committed 2, .committed 2]),
    ("memory: every call draws a number, a query and a call that aborts too", s.next == asks.length),
    ("memory: a request named as a query is answered as its transaction is",
      results == (asked (fun _ => none) asks).1 && s.db == (asked (fun _ => none) asks).2.db),
    ("memory: ids are positive, all different, not dense and not in the order of the calls, also at the most a call may be given",
      [1, 3, Memory.block].all fun ids =>
        let l := given ids 20
        l.length == 20 * ids && l.all (0 < ·) && l.mergeSort.eraseDups.length == l.length && l.mergeSort != l),
    ("memory: ids of a process that begins as late as it may are exact as JSON numbers",
      (given Memory.block 1000 (Memory.begin_max - 1)).all fun id => 0 < id && id < 9007199254740992),
    ("memory: one id more than a block would give an id twice, so a call is given at most a block",
      let l := given (Memory.block + 1) 8
      l.eraseDups.length < l.length) ]

end Tests.Memory
