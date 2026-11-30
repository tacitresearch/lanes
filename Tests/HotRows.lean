/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! The hot-row machine of one key model-checked, restarts included, and its batched program. -/

namespace Tests.HotRows

open Lanes Lanes.Db Lanes.Db.HotRows Lanes.Check

def bounds : Bounds := { batch_max := 2, waiting_max := 3 }

abbrev Machine := Bounds → Result (List Nat) → Busy Nat → Option (Busy Nat) × List (Act Nat Nat)

/-- One key, the calls `0 … calls - 1` arriving in order, and what was answered. -/
structure W where
  key : Option (Busy Nat) := none
  next : Nat := 0
  answered : List Nat := []
  refused : Nat := 0
  restarts : Nat := 0
  /-- A restart found more than one call held. -/
  restartedFull : Bool := false
  /-- A committed answer carried another call's value, or a run was not the calls running. -/
  wrong : Bool := false
  deriving DecidableEq, Hashable, Repr

def held : Option (Busy Nat) → List Nat
  | some k => k.held
  | none => []

def runs : Option (Busy Nat) → List Nat
  | some k => k.running.calls
  | none => []

/-- Perform the acts on the ghost: an answer is recorded, and checked against its call. -/
def perform (w : W) (next : Option (Busy Nat)) (acts : List (Act Nat Nat)) : W :=
  acts.foldl (init := { w with key := next }) fun w act =>
    match act with
    | .answer c r =>
      let wrong := match r with
        | .committed a => a != c
        | .failed _ => false
        | .unknown => false
      { w with answered := w.answered ++ [c], wrong := w.wrong || wrong }
    | .run cs => { w with wrong := w.wrong || cs != runs next }

/-- What the store may answer a transaction of `cs`: each value its call's, too few values,
each failure, and unknown. -/
def results (cs : List Nat) : List (String × Result (List Nat)) :=
  [ ("committed", .committed cs), ("committed short", .committed cs.dropLast),
    ("aborted", .failed (.aborted "no")), ("error", .failed (.error "54000")),
    ("conflict", .failed .conflict), ("unavailable", .failed .unavailable),
    ("unknown", .unknown) ]

def model (finish : Machine) (calls restarts_max : Nat) : Model W String where
  init := [{}]
  next w :=
    let arrivals := if w.next < calls then
        let (next, acts) := HotRows.arrive bounds w.next w.key
        let refused := acts.any fun | .answer _ (.failed .unavailable) => true | _ => false
        [("arrive", { perform w next acts with
          next := w.next + 1, refused := w.refused + if refused then 1 else 0 })]
      else []
    let finishes := match w.key with
      | some k => (results k.running.calls).map fun (name, r) =>
        let (next, acts) := finish bounds r k
        (name, perform w next acts)
      | none => []
    let crashes := match w.key with
      | some k =>
        if w.restarts < restarts_max then
          [("restart", { perform w none (HotRows.restart k) with
            restarts := w.restarts + 1, restartedFull := w.restartedFull || k.held.length > 1 })]
        else []
      | none => []
    arrivals ++ finishes ++ crashes

/-- From `k`, whatever each transaction ends with, the key is idle within `fuel` finishes. The
results tried are one of each kind `finish` tells apart. -/
def drains (finish : Machine) : Nat → Option (Busy Nat) → Bool
  | _, none => true
  | 0, some _ => false
  | fuel + 1, some k =>
    [Result.committed k.running.calls, .failed (.aborted "no")].all fun r =>
      drains finish fuel (finish bounds r k).1

def properties (finish : Machine) (calls : Nat) : List (Property W) :=
  [ .always "each call is answered at most once" fun w => w.answered.Nodup,
    .always "every call arrived is answered or held, and no other" fun w =>
      (w.answered ++ held w.key).mergeSort (· ≤ ·) == List.range w.next,
    .always "each committed answer is its own call's, and each run is the calls running" fun w =>
      !w.wrong,
    .always "the queue never holds more than waiting_max" fun w =>
      match w.key with
      | some k => k.waiting.length ≤ bounds.waiting_max
      | none => true,
    .always "a transaction runs at most batch_max calls" fun w =>
      (runs w.key).length ≤ bounds.batch_max,
    .always "whatever each transaction ends with, every call held is answered within 2 × held finishes"
      fun w => drains finish (2 * (held w.key).length) w.key,
    .sometimes "a call is refused at a full queue" fun w => w.refused > 0,
    .sometimes "a merged batch of batch_max runs" fun w =>
      match w.key with
      | some k => k.running.mode == .merged && k.running.calls.length == bounds.batch_max
      | none => false,
    .sometimes "an aborted batch runs its calls alone" fun w =>
      match w.key with
      | some k => k.running.mode == .alone && !k.running.rest.isEmpty
      | none => false,
    .sometimes "a restart answers calls queued" fun w => w.restartedFull,
    .sometimes "every call arrives and is answered" fun w =>
      w.key.isNone && w.next == calls && w.answered.length == calls ]

def check (finish : Machine) (calls restarts_max : Nat) : Report W String :=
  search (model finish calls restarts_max) (properties finish calls) {} (labelName := id)

/-- A machine that, after a batch aborted, answers only its first call and goes on. -/
def dropsRest : Machine := fun b r k =>
  match k.running.mode, k.running.rest with
  | .alone, _ :: _ =>
    let (next, acts) := HotRows.start b k.waiting
    (next, HotRows.answer r [k.running.first] ++ acts)
  | _, _ => HotRows.finish b r k

/-- A machine that always starts a batch of the whole queue. -/
def unbounded : Machine := fun b r k =>
  HotRows.finish { b with batch_max := 100, batch_pos := by decide } r k

/-! ## The batched program -/

lanes_data structure Total where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable
  table totals key name

def current : Txn Int64 := do
  return ((← totals.get [.text "main"]).map (·.value)).getD 0

/-- Add the request's amount to the total and answer the new total. -/
def add (q : Int64) : Txn Int64 := do
  let v := (← current) + q
  discard <| totals.upsert { name := "main", value := v }
  return v

def adds : Program Int64 Int64 :=
  { schema := [totals.table], handler := { txn := add } }

def batched : Program (List Int64) (List Int64) := HotRows.program adds {} {}

def runOn (db : Db) (qs : List Int64) : Except String (List Int64 × Db) :=
  (batched.handler.txnAt {} qs).run db

def tests : List (String × Bool) :=
  let r := check HotRows.finish 7 2
  let dropped := check dropsRest 4 0
  let wide := check unbounded 5 0
  let empty : Db := Db.empty [totals.table]
  let violated (r : Report W String) (name : String) := match r.failure with
    | some (.violated n _) => n == name
    | _ => false
  [ ("hot rows: one key, seven calls, two restarts, every result: each call answered once, the queue \
      and batches bounded, every call drained", r.ok),
    ("hot rows: the check is not vacuous: every witness is reached", r.witnesses.length == 5),
    ("hot rows: a machine that drops an aborted batch's other calls loses them",
      violated dropped "every call arrived is answered or held, and no other"),
    ("hot rows: a machine that batches past batch_max is caught",
      violated wide "a transaction runs at most batch_max calls"),
    ("hot rows: a merged batch that aborted runs its first call alone, and answers none yet",
      HotRows.finish (A := Nat) bounds (.failed (.aborted "no")) ({ running := { mode := .merged, first := 0, rest := [1] } } : Busy Nat)
        == (some { running := { mode := .alone, first := 0, rest := [1] } }, [.run [0]])),
    ("hot rows: a merged batch that failed by conflicts answers each call so",
      HotRows.finish (A := Nat) bounds (.failed .conflict) ({ running := { mode := .merged, first := 0, rest := [1] } } : Busy Nat)
        == (none, [.answer 0 (.failed .conflict), .answer 1 (.failed .conflict)])),
    ("hot rows: a batch of the default merge is its calls in turn",
      match runOn empty [1, 2, 3] with
      | .ok (as, _) => as == [1, 3, 6]
      | .error _ => false),
    ("hot rows: a batch of one is the call's transaction",
      match runOn empty [5], (add 5).run empty with
      | .ok (as, db), .ok (a, db') => as == [a] && db == db'
      | _, _ => false),
    ("hot rows: a batch past batch_max aborts",
      match runOn empty (List.replicate 65 1) with
      | .ok _ => false
      | .error _ => true) ]

end Tests.HotRows
