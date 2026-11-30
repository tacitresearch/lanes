/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Jobs
public import Lanes.Db.Hub
public import Lanes.Db.Retry
public import Lanes.Db.Program

/-! # Feed: events written under ids of the writers' own, then numbered one after another in the order a sequencer's transactions commit -/

@[expose] public section

namespace Lanes.Db

open Jobs (Payload)

namespace Feed

structure Event (W : Type) where
  seq : Int64
  /-- The id it was written under (`Feed.publish`). -/
  id : Int64
  body : W
  deriving DecidableEq, Repr, Hashable

/-- A feed's events as the hub takes them. -/
def Event.item {W : Type} (e : Event W) : Hub.Item W := { seq := e.seq.toInt.toNat, body := e.body }

/-- An event written and not yet numbered. -/
structure Staged (W : Type) where
  id : Int64
  body : W
  deriving DecidableEq, Repr, Hashable

def columns : List Column :=
  [{ name := "seq", ty := .int }, { name := "id", ty := .int }, { name := "body", ty := .text }]

def stagedColumns : List Column := [{ name := "id", ty := .int }, { name := "body", ty := .text }]

end Feed

structure Feed (W : Type) where
  /-- A PostgreSQL identifier, with `_staged` after it too. -/
  name : String
  payload : Payload W

namespace Feed

variable {W : Type} (f : Feed W)

def table : Table := { name := f.name, key := 1, columns, indexes := [] }

def stagedTable : Table := { name := f.name ++ "_staged", key := 1, columns := stagedColumns, indexes := [] }

/-- The feed's tables. -/
def tables : List Table := [f.table, f.stagedTable]

def toRow (e : Event W) : Row := [.int e.seq, .int e.id, .text (f.payload.encode e.body)]

def ofRow : Row → Option (Event W)
  | [.int seq, .int id, .text body] => do some { seq, id, body := ← f.payload.decode body }
  | _ => none

theorem ofRow_toRow (e : Event W) : f.ofRow (f.toRow e) = some e := by
  simp [ofRow, toRow, f.payload.decode_encode]

def rows : TableOf (Event W) where
  table := f.table
  toRow := f.toRow
  ofRow := f.ofRow
  ofRow_toRow := f.ofRow_toRow

def stagedToRow (e : Staged W) : Row := [.int e.id, .text (f.payload.encode e.body)]

def stagedOfRow : Row → Option (Staged W)
  | [.int id, .text body] => do some { id, body := ← f.payload.decode body }
  | _ => none

theorem stagedOfRow_toRow (e : Staged W) : f.stagedOfRow (f.stagedToRow e) = some e := by
  simp [stagedOfRow, stagedToRow, f.payload.decode_encode]

def staged : TableOf (Staged W) where
  table := f.stagedTable
  toRow := f.stagedToRow
  ofRow := f.stagedOfRow
  ofRow_toRow := f.stagedOfRow_toRow

def lastScan : Scan := { table := f.table, order := .desc, limit := 1 }

/-- Write `body` under `id`, a fresh id of the caller's (`Handler.Ctx.id`), in the caller's
transaction. It touches no row another writer does: `sequence` numbers it later. -/
def publish (id : Int64) (body : W) : Txn Unit := do
  unless ← f.staged.insert { id, body } do .abort "the event's id is taken"

/-- 0 reads as 1, and more than `Scan.limit_max` as that. -/
def batch (limit : Nat) : Nat := min (max 1 limit) Scan.limit_max

/-- Number at most `limit` events written, in the order of their ids, after the last: how many. -/
def sequence (limit : Nat) : Txn Nat := do
  let staged ← f.staged.scan { table := f.stagedTable, limit := batch limit }
  let last := match ← f.rows.scan f.lastScan with | e :: _ => e.seq | [] => 0
  for (e, k) in staged.zipIdx do
    discard <| f.staged.delete [.int e.id]
    -- Two sequencers of one next event: PostgreSQL fails one, and its driver tries it again.
    unless ← f.rows.insert { seq := last + 1 + Int64.ofNat k, id := e.id, body := e.body } do
      .abort "the event's sequence is taken"
  return staged.length

/-- The sequence of the last event, 0 when there is none. -/
def head : Query Int64 := do
  match ← f.rows.query.scan f.lastScan with
  | e :: _ => pure e.seq
  | [] => pure 0

/-- The events after `seq`, in order, at most `limit`. -/
def after (seq : Int64) (limit : Nat) : Query (List (Event W)) :=
  f.rows.query.scan
    { table := f.table, lower := some { value := .int seq, inclusive := false }, limit := min limit Scan.limit_max }

/-- Whether an event waits to be numbered. -/
def waiting : Query Bool := do
  return !(← f.staged.query.scan { table := f.stagedTable, limit := 1 }).isEmpty

inductive Ask where
  | head
  | after (seq : Int64) (limit : Nat)
  | waiting
  deriving DecidableEq, Repr, Hashable

inductive Answer (W : Type) where
  | head (seq : Int64)
  | events (events : List (Event W))
  | waiting (yes : Bool)
  /-- How many events a `sequence` numbered. -/
  | numbered (n : Nat)
  deriving DecidableEq, Repr, Hashable

/-- The feed's reads, and `sequence`, the one call that writes. -/
inductive Op where
  | read (a : Ask)
  | sequence (limit : Nat)
  deriving DecidableEq, Repr, Hashable

def query : Ask → Query (Answer W)
  | .head => .head <$> f.head
  | .after seq limit => .events <$> f.after seq limit
  | .waiting => .waiting <$> f.waiting

/-- The feed's calls, to run beside an application's handler (`Jobs.beside`). -/
def handler : Op → Txn (Answer W)
  | .read a => (f.query a).txn
  | .sequence limit => .numbered <$> f.sequence limit

def queries : Jobs.WorkerQueries f.handler
  | .read a => some ⟨f.query a, rfl⟩
  | .sequence _ => none

/-- A handler that takes no request. -/
def nothing : Handler Empty Empty := { txn := (·.elim) }

/-- The feed's calls as a program of their own, for a store whose application writes the feed in
a program of its own (`publish`) and declares `stagedTable`. -/
def program : Program (Empty ⊕ Op) (Empty ⊕ Answer W) :=
  { schema := f.tables, handler := Jobs.beside nothing f.handler
    queries := Jobs.besideQueries (fun e => e.elim) f.queries }

/-- Whether the store answered that an event waits to be numbered. -/
def waits {A : Type} : Result (A ⊕ Answer W) → Bool
  | .committed (.inr (.waiting yes)) => yes
  | .committed (.inr (.head _)) | .committed (.inr (.events _)) | .committed (.inr (.numbered _)) => false
  | .committed (.inl _) | .failed _ | .unknown => false

/-- Whether a `sequence` numbered a full batch, so that more may wait. -/
def full {A : Type} (limit : Nat) : Result (A ⊕ Answer W) → Bool
  | .committed (.inr (.numbered n)) => n == batch limit
  | .committed (.inr (.head _)) | .committed (.inr (.events _)) | .committed (.inr (.waiting _)) => false
  | .committed (.inl _) | .failed _ | .unknown => false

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
  | .head, .waiting _ | .read .., .waiting _ | .fetch .., .waiting _ => none
  | .head, .numbered _ | .read .., .numbered _ | .fetch .., .numbered _ => none
  | .send .., .head _ | .send .., .events _ | .send .., .waiting _ | .send .., .numbered _
  | .close _, .head _ | .close _, .events _ | .close _, .waiting _ | .close _, .numbered _
  | .resync _, .head _ | .resync _, .events _ | .resync _, .waiting _ | .resync _, .numbered _ => none

end Feed

end Lanes.Db
