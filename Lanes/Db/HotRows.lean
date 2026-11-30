/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Model
public import Lanes.Db.Program
public import Std.Data.HashMap

/-!
# Hot rows: the calls of one key one at a time, the queue behind one as one transaction

Calls that write one row at `SERIALIZABLE` conflict with each other, and past a few hundred a
second most fail at the retry bound (issue #545). A process that knows the row a call writes runs
the calls of one key one at a time, and the calls queued behind the running one as one
transaction of at most `batch_max`, merged by the application (`Merge`). The queue holds at most
`waiting_max`; a call past it is refused, answered `failed unavailable` (rule 2.6). Every
transaction stays `SERIALIZABLE`, and the store still retries a conflict with other processes
and other keys.

The machine of one key is `arrive`, `finish` and `restart`, pure; the runtime performs its
`Act`s (`Lanes.Web.IO.HotRows`). A merged batch that aborted, or that the store refused,
is run again one call at a time, in order, so that one call's abort fails only that call; a
batch that failed by conflicts or unavailability at `attempts_max`, or whose result is unknown,
answers every call of it so (`classify`). A restart answers every call held `unknown`.

`program` is the application's program with batches for requests: what the store runs.
-/

@[expose] public section

namespace Lanes.Db.HotRows

/-- How the calls a key runs run: merged into one transaction, or each alone, after a merged
batch of them aborted. -/
inductive Mode where
  | merged
  | alone
  deriving DecidableEq, Repr, Hashable

/-- The calls a key runs: `first :: rest` as one transaction when merged; when alone, `first`,
with `rest` to run alone after it, in order. -/
structure Running (C : Type) where
  mode : Mode
  first : C
  rest : List C
  deriving DecidableEq, Repr, Hashable

/-- A key with calls running and the calls queued behind them, oldest first. A key with none
running is absent from `State`. -/
structure Busy (C : Type) where
  running : Running C
  waiting : List C := []
  deriving DecidableEq, Repr, Hashable

structure Bounds where
  /-- Calls of one transaction, at most. -/
  batch_max : Nat := 64
  batch_pos : 0 < batch_max := by decide
  /-- Calls queued behind a key's running ones, at most: one more is refused. -/
  waiting_max : Nat := 8192

/-- What the runtime performs: run calls as one transaction, or answer a call. -/
inductive Act (C A : Type) where
  | run (cs : List C)
  | answer (c : C) (r : Result A)
  deriving DecidableEq, Repr, Hashable

/-- What a key does with a merged batch that ended so. -/
inductive Then where
  /-- Answer every call of it. -/
  | answer
  /-- Run its calls again, each alone, in order: it aborted, or the store refused a statement,
  maybe for one call's sake. -/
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

/-- The answers of calls run as one transaction that committed `as`, in order. A call it gave
no answer for is answered unknown: the transaction committed. -/
def committedEach : List C → List A → List (Act C A)
  | [], [] => []
  | [], _ :: _ => []
  | c :: cs, a :: as => .answer c (.committed a) :: committedEach cs as
  | c :: cs, [] => .answer c .unknown :: committedEach cs []

/-- The answers of calls run as one transaction that ended with `r`. -/
def answer (r : Result (List A)) (cs : List C) : List (Act C A) :=
  match r with
  | .committed as => committedEach cs as
  | .failed why => cs.map fun c => .answer c (.failed why)
  | .unknown => cs.map fun c => .answer c .unknown

/-- The calls `cs` run as one transaction now. -/
def Running.calls (r : Running C) : List C :=
  match r.mode with
  | .merged => r.first :: r.rest
  | .alone => [r.first]

/-- Every call a key holds, in the order they are answered. -/
def Busy.held (k : Busy C) : List C :=
  k.running.first :: k.running.rest ++ k.waiting

/-- Start the oldest of `waiting`, as many as a batch holds, merged; a key with none waiting
is idle. -/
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

/-- The key's running transaction ended with `r`. -/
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

/-- A restart answers every call held unknown: the running ones may have committed. -/
def restart (k : Busy C) : List (Act C A) :=
  k.held.map fun c => .answer c .unknown

/-! ## Every key of a process -/

/-- The keys with calls running, each with its calls. Each holds at least one call, so there
are no more of them than calls held. -/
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

/-- The running transaction of `key` ended with `r`. A key with none running has nothing to
finish. -/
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

/-- How the calls of a batch run as one transaction, each at its own context. The default runs
each call's transaction in turn. -/
structure Merge {Q A : Type} (h : Handler Q A) where
  merge : List (Handler.Ctx h.ids × Q) → Txn (List A) := fun cqs => cqs.mapM fun (c, q) => h.txnAt c q
  /-- The application's obligation, which its axiom gate lists: a merged batch is its calls'
  transactions in turn. -/
  sound : ∀ cqs db, (merge cqs).run db = (cqs.mapM fun (c, q) => h.txnAt c q).run db := by
    intros; rfl

/-- What an application gives for its hot rows. -/
structure Config (K : Type) {Q A : Type} (p : Program Q A) where
  /-- The key of the row a request writes, if it is one to queue by. -/
  key : Q → Option K
  merge : Merge p.handler := {}
  bounds : Bounds := {}

/-- The context of the call at position `i` of a batch: the batch's moment, a seed of its own,
and its share of the batch's ids. -/
def slice {ids n : Nat} (c : Handler.Ctx (n * ids)) (i : Fin n) : Handler.Ctx ids where
  now_ms := c.now_ms
  seed := c.seed + i.val.toUInt64 * 0x9E3779B97F4A7C15
  block := Vector.ofFn fun (j : Fin ids) => c.block[i.val * ids + j.val]'(by
    have := Nat.mul_le_mul_right ids (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at this
    omega)

/-- The contexts of a batch's calls from position `i`. -/
def contexts {Q : Type} {ids n : Nat} (c : Handler.Ctx (n * ids)) : Nat → List Q → List (Handler.Ctx ids × Q)
  | _, [] => []
  | i, q :: qs => if h : i < n then (slice c ⟨i, h⟩, q) :: contexts c (i + 1) qs else []

variable {Q : Type}

/-- The transaction of a batch of `p`'s calls: a batch of one is the call's transaction, and a
larger one the merged transaction of its calls. -/
def batchTxn (p : Program Q A) (m : Merge p.handler) (b : Bounds)
    (c : Handler.Ctx (b.batch_max * p.handler.ids)) : List Q → Txn (List A)
  | [q] => (fun a => [a]) <$> p.handler.txnAt (slice c ⟨0, b.batch_pos⟩) q
  | qs =>
    if qs.length ≤ b.batch_max then m.merge (contexts c 0 qs)
    else .abort s!"a batch of {qs.length} calls, past batch_max {b.batch_max}"

/-- The program `p` with a batch of at most `batch_max` calls for a request. A batch of one that
is a query of `p` is a query. -/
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
