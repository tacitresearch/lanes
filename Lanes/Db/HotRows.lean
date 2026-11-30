/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Model
public import Lanes.Db.Program
public import Std.Data.HashMap

/-! Hot rows (issue #545): the calls of one key one at a time, those queued behind as one transaction. -/

@[expose] public section

namespace Lanes.Db.HotRows

inductive Mode where
  | merged
  | alone
  deriving DecidableEq, Repr, Hashable

/-- When alone, `first` runs and `rest` run alone after it, in order. -/
structure Running (C : Type) where
  mode : Mode
  first : C
  rest : List C
  deriving DecidableEq, Repr, Hashable

/-- A key with none running is absent from `State`. -/
structure Busy (C : Type) where
  running : Running C
  waiting : List C := []
  deriving DecidableEq, Repr, Hashable

structure Bounds where
  batch_max : Nat := 64
  batch_pos : 0 < batch_max := by decide
  waiting_max : Nat := 8192

inductive Act (C A : Type) where
  | run (cs : List C)
  | answer (c : C) (r : Result A)
  deriving DecidableEq, Repr, Hashable

/-- A merged batch that aborted, or whose statement the store refused, may have failed for one
call's sake, so its calls run again alone. One whose `COMMIT` was lost may have committed, so
none of its calls runs again. -/
inductive Then where
  | answer
  | alone
  deriving DecidableEq, Repr

variable {C A : Type}

def classify : Result (List A) → Then
  | .committed _ => .answer
  | .failed (.aborted _) => .alone
  | .failed (.error _) => .alone
  | .failed .conflict => .answer
  | .failed .unavailable => .answer
  | .unknown => .answer

/-- A call the transaction gave no answer for is answered unknown: it committed. -/
def committedEach : List C → List A → List (Act C A)
  | [], [] => []
  | [], _ :: _ => []
  | c :: cs, a :: as => .answer c (.committed a) :: committedEach cs as
  | c :: cs, [] => .answer c .unknown :: committedEach cs []

def answer (r : Result (List A)) (cs : List C) : List (Act C A) :=
  match r with
  | .committed as => committedEach cs as
  | .failed why => cs.map fun c => .answer c (.failed why)
  | .unknown => cs.map fun c => .answer c .unknown

/-- A batch of one answers one value. -/
def one : Result (List A) → Result A
  | .committed [a] => .committed a
  | .committed [] => .unknown
  | .committed (_ :: _ :: _) => .unknown
  | .failed why => .failed why
  | .unknown => .unknown

def Running.calls (r : Running C) : List C :=
  match r.mode with
  | .merged => r.first :: r.rest
  | .alone => [r.first]

def Busy.held (k : Busy C) : List C :=
  k.running.first :: k.running.rest ++ k.waiting

def start (b : Bounds) : List C → Option (Busy C) × List (Act C A)
  | [] => (none, [])
  | c :: cs =>
    let rest := cs.take (b.batch_max - 1)
    (some { running := { mode := .merged, first := c, rest }, waiting := cs.drop (b.batch_max - 1) },
      [.run (c :: rest)])

def arrive (b : Bounds) (c : C) : Option (Busy C) → Option (Busy C) × List (Act C A)
  | none => start b [c]
  | some k =>
    if k.waiting.length < b.waiting_max then (some { k with waiting := k.waiting ++ [c] }, [])
    else (some k, [.answer c (.failed .unavailable)])

def finish (b : Bounds) (r : Result (List A)) (k : Busy C) : Option (Busy C) × List (Act C A) :=
  match k.running.mode with
  | .merged =>
    match classify r, k.running.rest with
    | .alone, c :: cs =>
      (some { k with running := { mode := .alone, first := k.running.first, rest := c :: cs } },
        [.run [k.running.first]])
    | .alone, [] =>
      let (next, acts) := start b k.waiting
      (next, answer r [k.running.first] ++ acts)
    | .answer, rest =>
      let (next, acts) := start b k.waiting
      (next, answer r (k.running.first :: rest) ++ acts)
  | .alone =>
    match k.running.rest with
    | c :: cs =>
      (some { k with running := { mode := .alone, first := c, rest := cs } },
        answer r [k.running.first] ++ [.run [c]])
    | [] =>
      let (next, acts) := start b k.waiting
      (next, answer r [k.running.first] ++ acts)

/-- The process restarts: the running calls may have committed. -/
def restart (k : Busy C) : List (Act C A) :=
  k.held.map fun c => .answer c .unknown

/-! ## Every key of a process -/

/-- Each key holds at least one call, so there are no more keys than calls held
(`State.size_le_held`), which the gate bounds. -/
structure State (K C : Type) [BEq K] [Hashable K] where
  keys : Std.HashMap K (Busy C) := {}

namespace State

variable {K : Type} [BEq K] [Hashable K]

def set (s : State K C) (key : K) : Option (Busy C) → State K C
  | some k => { keys := s.keys.insert key k }
  | none => { keys := s.keys.erase key }

def arrive (b : Bounds) (key : K) (c : C) (s : State K C) : State K C × List (Act C A) :=
  let (next, acts) := HotRows.arrive b c s.keys[key]?
  (s.set key next, acts)

/-- Only a key's own running transaction ends it, and a restart is of the whole process, so a
key with none running is never finished. -/
def finish (b : Bounds) (key : K) (r : Result (List A)) (s : State K C) :
    State K C × List (Act C A) :=
  match s.keys[key]? with
  | some k =>
    let (next, acts) := HotRows.finish b r k
    (s.set key next, acts)
  | none => (s, [])

def restart (s : State K C) : State K C × List (Act C A) :=
  ({}, s.keys.toList.flatMap fun (_, k) => HotRows.restart k)

end State

/-! ## What the store runs -/

structure Merge {Q A : Type} (h : Handler Q A) where
  merge : List (Handler.Ctx h.ids × Q) → Txn (List A) := fun cqs => cqs.mapM fun (c, q) => h.txnAt c q

/-- The application's obligation, proved in its proof files and gated there: a merged batch is
its calls' transactions in turn. -/
def Merge.Sound {Q A : Type} {h : Handler Q A} (m : Merge h) : Prop :=
  ∀ cqs db, (m.merge cqs).run db = (cqs.mapM fun (c, q) => h.txnAt c q).run db

structure Config (K : Type) {Q A : Type} (p : Program Q A) where
  /-- The key of the row a request writes, if it is one to queue by. -/
  key : Q → Option K
  merge : Merge p.handler := {}
  bounds : Bounds := {}

def slice {ids n : Nat} (c : Handler.Ctx (n * ids)) (i : Fin n) : Handler.Ctx ids where
  now_ms := c.now_ms
  seed := c.seed + i.val.toUInt64 * 0x9E3779B97F4A7C15
  block := Vector.ofFn fun (j : Fin ids) => c.block[i.val * ids + j.val]'(by
    have := Nat.mul_le_mul_right ids (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at this
    omega)

def contexts {Q : Type} {ids n : Nat} (c : Handler.Ctx (n * ids)) : Nat → List Q → List (Handler.Ctx ids × Q)
  | _, [] => []
  | i, q :: qs => if h : i < n then (slice c ⟨i, h⟩, q) :: contexts c (i + 1) qs else []

variable {Q : Type}

/-- A batch of one is the call's own transaction, so a query stays one. -/
def batchTxn (p : Program Q A) (m : Merge p.handler) (b : Bounds)
    (c : Handler.Ctx (b.batch_max * p.handler.ids)) : List Q → Txn (List A)
  | [q] => (fun a => [a]) <$> p.handler.txnAt (slice c ⟨0, b.batch_pos⟩) q
  | qs =>
    if qs.length ≤ b.batch_max then m.merge (contexts c 0 qs)
    else .abort s!"a batch of {qs.length} calls, past batch_max {b.batch_max}"

def program (p : Program Q A) (m : Merge p.handler) (b : Bounds) : Program (List Q) (List A) where
  schema := p.schema
  handler := { ids := b.batch_max * p.handler.ids, txnAt := batchTxn p m b }
  queries
    | [q] => (p.queries q).map fun r =>
      ⟨(fun a => [a]) <$> r.val, fun c => by
        show batchTxn p m b c [q] = _
        rw [Query.txn_map, ← r.property (slice c ⟨0, b.batch_pos⟩)]
        rfl⟩
    | _ => none
  kind
    | q :: _ => p.kind q
    | [] => "all"

end Lanes.Db.HotRows
