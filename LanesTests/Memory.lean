/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
The pure helpers of `Lanes/Db/Memory.lean`: non-monotonic id slot assignment, JSON-exactness up to
`begin_max`, exhaustion at `next_max`, and `Held.declare` schema validation.
-/

namespace LanesTests.Memory

open Lanes Lanes.Db

lanes_data structure CountRow where
  name : String
  value : Int64
  deriving DecidableEq, Repr
  table counts key name

lanes_data structure FlagRow where
  name : String
  on : Bool
  deriving DecidableEq, Repr
  table flags key name

def idsFrom (ids calls : Nat) (begin : Nat := 0) : List Int64 :=
  (List.range calls).flatMap fun c =>
    (List.range ids).map fun i => Int64.ofNat (Memory.first (begin + c) + i)

def apart (ids calls : Nat) (l : List Int64) : Bool :=
  l.length == calls * ids && l.all (0 < ·) && l.mergeSort.eraseDups.length == l.length && l.mergeSort != l

def tests : List (String × Bool) :=
  let (probs0, h1) := Memory.Held.declare [counts.table] { state := { db := {}, next := 0 } }
  let wider := { counts.table with columns := counts.table.columns ++ [{ name := "extra", ty := .int }] }
  let rekeyed := { counts.table with key := 2 }
  let (probsWider, hWider) := Memory.Held.declare [wider] h1
  let (probsKey, _) := Memory.Held.declare [rekeyed] h1
  let (probsFresh, h2) := Memory.Held.declare [flags.table] h1
  [ ("memory: Held.declare accepts new tables and rejects column/key drift without mutating state",
      probs0.isEmpty && !probsWider.isEmpty && hWider.tables == h1.tables
        && !probsKey.isEmpty && probsFresh.isEmpty && h2.tables.length == 2),
    ("memory: ids are positive, all different, not dense and not in the order of the calls",
      apart 1 20 (idsFrom 1 20) && apart 3 20 (idsFrom 3 20)
        && apart Memory.block 20 (idsFrom Memory.block 20)),
    ("memory: ids of a process that begins as late as it may are exact as JSON numbers",
      (idsFrom Memory.block 100 (Memory.begin_max - 1)).all fun id =>
        0 < id && id < 9007199254740992),
    ("memory: the last slots before next_max stay positive and distinct without Int64 wrap",
      let lastIds := idsFrom Memory.block 8 (Memory.next_max - 8)
      lastIds.length == 8 * Memory.block && lastIds.all (0 < ·)
        && lastIds.eraseDups.length == lastIds.length) ]

end LanesTests.Memory
