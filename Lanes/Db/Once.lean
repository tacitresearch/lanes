/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Jobs

/-!
# Acting once: an idempotency key stored in the transaction

A request that may arrive twice (a client that retries, a link that hands a message over again,
a call whose `COMMIT` was lost and that runs again) carries a key. `Keys.once key body` runs
`body` and stores the key with its answer in the same transaction; a later run under the key
finds it, runs nothing, and answers what the first answered. The key is the primary key of the
table, so a repeat that races the first is a serialization failure or a unique violation, which
the driver retries, and the retry finds the key. Because the keys are rows rather than in-memory
state, a restart forgets none.

`Lanes/Db/OnceSound.lean` proves that a run under a key that committed makes every later run
under it a no-op that answers the same (`Keys.once_again`).
-/

@[expose] public section

namespace Lanes.Db

/-- A table of keys acted on, with the answer each was given. -/
structure Keys (A : Type) where
  name : String
  payload : Jobs.Payload A

namespace Keys

variable {A : Type} (k : Keys A)

/-- Secondary index on `created_at_ms` for bounded TTL pruning (`pruneBefore`). -/
def byCreated : Index := { name := "by_created", columns := [2] }

def table : Table :=
  { name := k.name, key := 1,
    columns := [{ name := "key", ty := .text }, { name := "answer", ty := .text },
                { name := "created_at_ms", ty := .int }],
    indexes := [byCreated] }

def ofRow : Row → Option (String × A × Int64)
  | [.text key, .text answer, .int created_at_ms] => (k.payload.decode answer).map (key, ·, created_at_ms)
  | _ => none

def rows : TableOf (String × A × Int64) where
  table := k.table
  toRow p := [.text p.1, .text (k.payload.encode p.2.1), .int p.2.2]
  ofRow := k.ofRow
  ofRow_toRow p := by simp [ofRow, k.payload.decode_encode]

/-- Run `body` once under `key`, recording `now_ms`: a key already stored answers what it was
given, and runs nothing. -/
def once (key : String) (body : Txn A) (now_ms : Int64 := 0) : Txn A := do
  match ← k.rows.get [.text key] with
  | some (_, a, _) => pure a
  | none =>
    let a ← body
    if ← k.rows.insert (key, a, now_ms) then pure a
    else .abort s!"the key {key} was taken in its own transaction"

/-- Delete rows whose keys are listed, returning how many were removed. -/
def deleteKeys : List Row → Txn Nat
  | [] => pure 0
  | r :: rs => do
    let n ← match r with
      | [.text key] => do if ← Txn.delete k.table [.text key] then pure 1 else pure 0
      | _ => pure 0
    return n + (← deleteKeys rs)

/-- Delete up to `limit` idempotency keys strictly older than `cutoff_ms` (`created_at_ms < cutoff_ms`),
returning how many rows were removed. Scans only the key column so unreadable answers cannot block
pruning. -/
def pruneBefore (cutoff_ms : Int64) (limit : Nat) : Txn Nat := do
  if limit == 0 then pure 0
  else
    let scan : Scan :=
      { table := k.table, index := some byCreated,
        upper := some { value := .int cutoff_ms, inclusive := false },
        limit := min limit Scan.limit_max }
    let keys ← Txn.scanCols scan [0]
    k.deleteKeys keys

end Keys

end Lanes.Db
