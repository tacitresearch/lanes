/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.ReadOnly

/-! # Sequenced tables: rows written under an order key, numbered one after another once committed, the oldest pruned past a retention bound -/

@[expose] public section

namespace Lanes.Db

/-- A row of a sequenced table with its number. -/
structure Numbered (α : Type) where
  seq : Int64
  row : α
  deriving DecidableEq, Repr, Hashable

/-- What a reader after a number is given. -/
inductive Page (α : Type) where
  /-- The rows after the number, in order, at most the limit. -/
  | rows (rows : List (Numbered α))
  /-- Rows after the number were pruned: read again from `head`, the last number. -/
  | startOver (head : Int64)
  deriving DecidableEq, Repr, Hashable

/-- A sequenced table of `α`: `base` gives its columns and indexes, which the numbered table keeps
after its number, and the staged table after the order key. -/
structure Sequenced (α : Type) where
  base : TableOf α
  /-- Numbered rows kept; 0 reads as 1. -/
  retain_max : Nat := 10000

namespace Sequenced

variable {α : Type} (s : Sequenced α)

def retain : Nat := min (max 1 s.retain_max) (2 ^ 63 - 1)

/-- An index of the base after the number, never unique: two rows staged apart may share a value,
and a refusal would stop the numbering for good. -/
def shift (i : Index) : Index := { i with columns := i.columns.map (· + 1), unique := false }

def numberedTable : Table :=
  { name := s.base.table.name, key := 1, columns := { name := "seq", ty := .int } :: s.base.table.columns
    indexes := s.base.table.indexes.map shift }

/-- Keyed by the order key and the row's own key, so that one call may write several rows. -/
def stagedTable : Table :=
  { name := s.base.table.name ++ "_staged", key := 1 + s.base.table.key
    columns := { name := "order_key", ty := .int } :: s.base.table.columns }

def tables : List Table := [s.numberedTable, s.stagedTable]

def ofNumbered : Row → Option (Numbered α)
  | .int seq :: rest => (s.base.ofRow rest).map ({ seq, row := · })
  | _ => none

def numbered : TableOf (Numbered α) where
  table := s.numberedTable
  toRow n := .int n.seq :: s.base.toRow n.row
  ofRow := s.ofNumbered
  ofRow_toRow n := by simp [ofNumbered, s.base.ofRow_toRow]

def ofStaged : Row → Option (Int64 × α)
  | .int k :: rest => (s.base.ofRow rest).map ((k, ·))
  | _ => none

def staged : TableOf (Int64 × α) where
  table := s.stagedTable
  toRow p := .int p.1 :: s.base.toRow p.2
  ofRow := s.ofStaged
  ofRow_toRow p := by simp [ofStaged, s.base.ofRow_toRow]

/-- Write `a` under the call's order (`Handler.Ctx.order`), which a call its program does not
name `ordered` lacks. It touches no row another writer does: `sequence` numbers it once committed. -/
def insert {ids : Nat} (c : Handler.Ctx ids) (a : α) : Txn Unit := do
  if c.order = 0 then .abort "the call has no order: its program names its request `ordered`"
  unless ← s.staged.insert (Int64.ofNat c.order, a) do .abort "the row is staged already"

def lastScan : Scan := { table := s.numberedTable, order := .desc, limit := 1 }

def firstScan : Scan := { table := s.numberedTable, limit := 1 }

/-- 0 reads as 1, and more than `Scan.limit_max` as that. -/
def batch (limit : Nat) : Nat := min (max 1 limit) Scan.limit_max

/-- Number at most `limit` staged rows after the last, in the order of their order keys, and
prune at most `limit` of the oldest past `retain_max`: how many were numbered. -/
def sequence (limit : Nat) : Txn Nat := do
  let staged ← s.staged.scan { table := s.stagedTable, limit := batch limit }
  let last := match ← s.numbered.scan s.lastScan with | n :: _ => n.seq | [] => 0
  for ((order, a), k) in staged.zipIdx do
    unless ← s.staged.delete (.int order :: s.base.table.keyOf (s.base.toRow a)) do
      .abort "the staged row is gone"
    -- Two sequencers of one next number: PostgreSQL fails one, and its driver tries it again.
    unless ← s.numbered.insert { seq := last + 1 + Int64.ofNat k, row := a } do
      .abort "the number is taken"
  let head := last + Int64.ofNat staged.length
  let old ← s.numbered.scan
    { table := s.numberedTable, upper := some { value := .int (head - Int64.ofNat s.retain) }
      limit := batch limit }
  for n in old do
    unless ← s.numbered.delete [.int n.seq] do .abort "the pruned row is gone"
  return staged.length

/-- The last number, 0 when none was given. -/
def head : Query Int64 := do
  match ← s.numbered.query.scan s.lastScan with
  | n :: _ => pure n.seq
  | [] => pure 0

/-- The rows after `seq`, in order, at most `limit` (0 reads as 1); or start over, when some were
pruned, or `seq` is past the last number, as after a reset. -/
def after (seq : Int64) (limit : Nat) : Query (Page α) := do
  let head ← s.head
  if head < seq then return .startOver head
  match ← s.numbered.query.scan s.firstScan with
  | first :: _ =>
    if seq + 1 < first.seq then return .startOver head
    else
      return .rows (← s.numbered.query.scan
        { table := s.numberedTable, lower := some { value := .int seq, inclusive := false }
          limit := batch limit })
  | [] => return .rows []

/-- Whether a row waits to be numbered. -/
def waiting : Query Bool := do
  return !(← s.staged.query.scan { table := s.stagedTable, limit := 1 }).isEmpty

end Sequenced

end Lanes.Db
