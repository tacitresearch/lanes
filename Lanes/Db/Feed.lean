/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Jobs
public import Lanes.Db.Hub

/-! # Feed: a table of events, numbered one after another in the order their transactions commit -/

@[expose] public section

namespace Lanes.Db.Feed

open Jobs (Payload)

structure Event (W : Type) where
  seq : Int64
  body : W
  deriving DecidableEq, Repr, Hashable

/-- A feed's events as the hub takes them. -/
def Event.item {W : Type} (e : Event W) : Hub.Item W := { seq := e.seq.toInt.toNat, body := e.body }

def columns : List Column := [{ name := "seq", ty := .int }, { name := "body", ty := .text }]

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
  -- At SERIALIZABLE, PostgreSQL fails the later of two transactions that insert one key.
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

end Feed

end Lanes.Db.Feed
