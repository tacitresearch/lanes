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
  /-- A restart found calls queued. -/
  restartedFull : Bool := false
  /-- Calls whose transaction ended unknown: none may run again. -/
  doubtful : List Nat := []
  /-- An answer was not what its call's end gave, or a run was not the calls running, or ran a
  doubtful call. -/
  wrong : Bool := false
  deriving DecidableEq, Hashable, Repr

def held : Option (Busy Nat) → List Nat
  | some k => k.held
  | none => []

def runs : Option (Busy Nat) → List Nat
  | some k => k.running.calls
  | none => []

/-- Perform the acts on the ghost: an answer is recorded and checked with `ok`, and a run is
checked against the calls running. -/
def perform (w : W) (next : Option (Busy Nat)) (acts : List (Act Nat Nat))
    (ok : Nat → Result Nat → Bool) : W :=
  acts.foldl (init := { w with key := next }) fun w act =>
    match act with
    | .answer c r => { w with answered := w.answered ++ [c], wrong := w.wrong || !ok c r }
    | .run cs =>
      { w with wrong := w.wrong || cs != runs next || cs.any w.doubtful.contains }

/-- What a call of a transaction that ended with `r` may be answered: its own value, unknown
where a commit gave it none, or the failure or unknown itself. -/
def expected (r : Result (List Nat)) (c : Nat) (x : Result Nat) : Bool :=
  match r with
  | .committed as => x == .committed c || (x == .unknown && !as.contains c)
  | .failed why => x == .failed why
  | .unknown => x == .unknown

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
        [("arrive", { perform w next acts (fun _ x => x == .failed .unavailable) with
          next := w.next + 1, refused := w.refused + if refused then 1 else 0 })]
      else []
    let finishes := match w.key with
      | some k => (results k.running.calls).map fun (name, r) =>
        let (next, acts) := finish bounds r k
        let w := if r == .unknown then { w with doubtful := w.doubtful ++ k.running.calls } else w
        (name, perform w next acts (expected r))
      | none => []
    let crashes := match w.key with
      | some k =>
        if w.restarts < restarts_max then
          [("restart", { perform w none (HotRows.restart k) (fun _ x => x == .unknown) with
            restarts := w.restarts + 1, restartedFull := w.restartedFull || !k.waiting.isEmpty })]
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
    .always "each answer is what its call's end gave, each run is the calls running, and no call runs again after its transaction ended unknown" fun w =>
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

/-- A machine that runs again alone a batch whose `COMMIT` was lost. -/
def rerunsUnknown : Machine := fun b r k =>
  HotRows.finish b (if r == .unknown then .failed (.aborted "lost") else r) k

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

lanes_data structure Mark where
  id : Int64
  seed : Int64
  deriving DecidableEq, Repr, Hashable
  table marks key id

/-- A call that takes one id and writes a row under it, with its seed. -/
def marking : Program Unit Int64 :=
  { schema := [marks.table]
    handler := { ids := 1, txnAt := fun c _ => do
      discard <| marks.insert { id := c.id 0, seed := c.seed.toInt64 }
      return c.id 0 } }

/-- Three calls in one batch whose context's ids are 10, 11, …: the rows they wrote. -/
def marked : Option (List Int64 × List Mark) :=
  let ctx : Handler.Ctx (64 * 1) := { seed := 7, block := Vector.ofFn fun i => Int64.ofNat (i.val + 10) }
  match ((HotRows.program marking {} {}).handler.txnAt ctx [(), (), ()]).run (Db.empty [marks.table]) with
  | .ok (as, db) => some (as, (db.rows marks.table.name).filterMap marks.ofRow)
  | .error _ => none

def readTotal : Query Int64 := do
  return ((← totals.query.get [.text "main"]).map (·.value)).getD 0

def reads : Program Unit Int64 :=
  { schema := [totals.table], handler := { txn := fun _ => readTotal.txn }
    queries := fun _ => some ⟨readTotal, fun _ => rfl⟩ }

def classified : List (Result (List Nat) × Then) :=
  [ (.committed [], .answer), (.failed (.aborted "no"), .alone), (.failed (.error "54000"), .alone),
    (.failed .conflict, .answer), (.failed .unavailable, .answer), (.unknown, .answer) ]

def tests : List (String × Bool) :=
  let r := check HotRows.finish 7 2
  let dropped := check dropsRest 4 0
  let wide := check unbounded 5 0
  let rerun := check rerunsUnknown 4 0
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
    ("hot rows: a machine that runs again a batch whose COMMIT was lost is caught",
      violated rerun "each answer is what its call's end gave, each run is the calls running, and no call runs again after its transaction ended unknown"),
    ("hot rows: only an abort and a refused statement run a batch's calls again alone",
      classified.all fun (r, t) => classify r == t),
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
      | .error _ => true),
    ("hot rows: each call of a batch has its own share of the batch's ids and its own seed",
      match marked with
      | some (as, rows) => as == [10, 11, 12] && rows.map (·.id) == [10, 11, 12]
          && (rows.map (·.seed)).eraseDups.length == 3
      | none => false),
    ("hot rows: a call run as a batch of one is answered what the batch gave it",
      HotRows.one (.committed [3]) == Result.committed 3 && HotRows.one (.committed ([] : List Nat)) == .unknown
        && HotRows.one (.committed [3, 4]) == .unknown && HotRows.one (.failed .conflict : Result (List Nat)) == .failed .conflict
        && HotRows.one (.unknown : Result (List Nat)) == .unknown),
    ("hot rows: a batch of one that is a query is a query, and a larger batch is not",
      ((HotRows.program reads {} {}).queries [()]).isSome
        && ((HotRows.program reads {} {}).queries [(), ()]).isNone) ]

end Tests.HotRows
