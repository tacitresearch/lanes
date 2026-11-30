/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Jobs
public import Lanes.Db.Hub
public import Lanes.Db.Retry

/-! # Feed: a table of events, numbered one after another in the order their transactions commit -/

@[expose] public section

namespace Lanes.Db

open Jobs (Payload)

namespace Feed

structure Event (W : Type) where
  seq : Int64
  body : W
  deriving DecidableEq, Repr, Hashable

/-- A feed's events as the hub takes them. -/
def Event.item {W : Type} (e : Event W) : Hub.Item W := { seq := e.seq.toInt.toNat, body := e.body }

def columns : List Column := [{ name := "seq", ty := .int }, { name := "body", ty := .text }]

end Feed

structure Feed (W : Type) where
  /-- A PostgreSQL identifier. -/
  name : String
  payload : Payload W

namespace Feed

variable {W : Type} (f : Feed W)

def table : Table := { name := f.name, key := 1, columns, indexes := [] }

def toRow (e : Event W) : Row := [.int e.seq, .text (f.payload.encode e.body)]

def ofRow : Row → Option (Event W)
  | [.int seq, .text body] => do some { seq, body := ← f.payload.decode body }
  | _ => none

theorem ofRow_toRow (e : Event W) : f.ofRow (f.toRow e) = some e := by
  simp [ofRow, toRow, f.payload.decode_encode]

def rows : TableOf (Event W) where
  table := f.table
  toRow := f.toRow
  ofRow := f.ofRow
  ofRow_toRow := f.ofRow_toRow

def lastScan : Scan := { table := f.table, order := .desc, limit := 1 }

/-- Write `body` as the event after the last, in the caller's transaction: its sequence. -/
def publish (body : W) : Txn Int64 := do
  let seq := (match ← f.rows.scan f.lastScan with | e :: _ => e.seq | [] => 0) + 1
  -- Two writers of one next event: PostgreSQL fails one, and its driver tries it again.
  if ← f.rows.insert { seq, body } then pure seq else .abort "the event's sequence is taken"

/-- The sequence of the last event, 0 when there is none. -/
def head : Query Int64 := do
  match ← f.rows.query.scan f.lastScan with
  | e :: _ => pure e.seq
  | [] => pure 0

/-- The events after `seq`, in order, at most `limit`. -/
def after (seq : Int64) (limit : Nat) : Query (List (Event W)) :=
  f.rows.query.scan
    { table := f.table, lower := some { value := .int seq, inclusive := false }, limit := min limit Scan.limit_max }

inductive Ask where
  | head
  | after (seq : Int64) (limit : Nat)
  deriving DecidableEq, Repr, Hashable

inductive Answer (W : Type) where
  | head (seq : Int64)
  | events (events : List (Event W))
  deriving DecidableEq, Repr, Hashable

def query : Ask → Query (Answer W)
  | .head => .head <$> f.head
  | .after seq limit => .events <$> f.after seq limit

/-- The feed's reads, to run beside an application's handler (`Jobs.beside`). -/
def handler (a : Ask) : Txn (Answer W) := (f.query a).txn

def queries : Jobs.WorkerQueries f.handler := fun a => some ⟨f.query a, rfl⟩

variable {C W : Type}

def ask : Hub.Out C W → Option Ask
  | .head => some .head
  | .read after limit | .fetch _ after limit => some (.after (Int64.ofNat after) limit)
  | .send .. | .close _ | .resync _ => none

/-- The feed's answer in what the store answered a call beside an application's. -/
def classify {A : Type} : Result (A ⊕ Answer W) → Option (Answer W)
  | .committed (.inr a) => some a
  | .committed (.inl _) => none
  | .failed _ => none
  | .unknown => none

/-- What the hub is told of the store's answer to its request: none if the answer is not one. -/
def answer : Hub.Out C W → Answer W → Option (Hub.In C W)
  | .head, .head seq => some (.head seq.toInt.toNat)
  | .read .., .events es => some (.read (es.map (·.item)))
  | .fetch c .., .events es => some (.fetched c (es.map (·.item)))
  | .head, .events _ | .read .., .head _ | .fetch .., .head _ => none
  | .send .., .head _ | .send .., .events _ | .close _, .head _ | .close _, .events _
  | .resync _, .head _ | .resync _, .events _ => none

end Feed

end Lanes.Db
