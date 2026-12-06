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

/-! ## Native `DbM` / `TableRef` idempotency keys with payload-mismatch detection -/

/-- Typed idempotency-key row for `DbM` / `TableRef`, storing the request fingerprint
(`requestHash`) alongside the encoded `answer` so retrying the same key with a different payload
is detected and rejected cleanly. -/
structure KeyEntry where
  key : String
  requestHash : String
  answer : String
  created_at_ms : Int64 := 0
  deriving DecidableEq, Repr, Hashable

namespace KeyEntry

def byCreated : Index := { name := "by_created", columns := [3] }

def table (name : String) : Table :=
  { name, key := 1,
    columns := [{ name := "key", ty := .text }, { name := "request_hash", ty := .text },
                { name := "answer", ty := .text }, { name := "created_at_ms", ty := .int }],
    indexes := [byCreated] }

def toRow (e : KeyEntry) : Row :=
  [.text e.key, .text e.requestHash, .text e.answer, .int e.created_at_ms]

def ofRow : Row → Option KeyEntry
  | [.text key, .text requestHash, .text answer, .int created_at_ms] =>
    some { key, requestHash, answer, created_at_ms }
  | _ => none

def tableOf (name : String) : TableOf KeyEntry where
  table := table name
  toRow := toRow
  ofRow := ofRow
  ofRow_toRow _ := rfl

def keyOf (name : String) : KeyOf (tableOf name) String where
  encode s := [.text s]
  decode
    | [.text s] => some s
    | _ => none
  keyOf e := e.key
  decode_encode _ := rfl
  encode_decode {r k} h := by cases r with | nil => cases h | cons v rs => cases v <;> cases rs <;> simp_all
  encode_keyOf _ := rfl

def tableCodec (name : String) : TableCodec String KeyEntry where
  of := tableOf name
  key := keyOf name
  toRow_of_ofRow {r e} h := by
    dsimp only [tableOf, ofRow] at h
    split at h
    · cases h; rfl
    · cases h

def colCreatedAt {t : TableOf KeyEntry}
    (hget : ∀ e, (t.toRow e).getD 3 .null = .int e.created_at_ms := by intro e; rfl)
    (hset : ∀ e ts, (t.toRow e).set 3 (.int ts) = t.toRow { e with created_at_ms := ts } := by
      intro e ts; rfl)
    (hvalid : 3 < t.table.columns.length := by decide) : ColOf t Int64 :=
  ColOf.of t 3 "created_at_ms" (·.created_at_ms) (fun e ts => { e with created_at_ms := ts })
    hget hset hvalid

end KeyEntry

/-- Outcome of checking an idempotency key with its request payload fingerprint. -/
inductive CheckResult (A : Type) where
  | fresh
  | replay (answer : A)
  | mismatch
  deriving DecidableEq, Repr, Hashable

/-- Check an idempotency key and verify its `requestHash` fingerprint against any stored entry.
Returns `.fresh` if unused, `.replay a` if the same key and fingerprint were already recorded,
and `.mismatch` if the key was previously used with a different payload (or corrupt answer). -/
def checkM {Db E : Type} {eff : Effect} (ref : TableRef Db String KeyEntry)
    (key requestHash : String) : DbM eff Db E (CheckResult A) := do
  match ← ref.get key with
  | none => pure .fresh
  | some entry =>
    if entry.requestHash == requestHash then
      match k.payload.decode entry.answer with
      | some a => pure (.replay a)
      | none => pure .mismatch
    else
      pure .mismatch

/-- Record a fresh idempotency key with its `requestHash`, encoded `answer`, and timestamp.
Returns `false` without overwriting if the key already exists. -/
def recordM {Db E : Type} (ref : TableRef Db String KeyEntry)
    (key requestHash : String) (answer : A) (now_ms : Int64) : TxnME Db E Bool :=
  ref.insert { key, requestHash, answer := k.payload.encode answer, created_at_ms := now_ms }

/-- Execute `body` at most once under `(key, requestHash)`:
- if `key` was already recorded with the same `requestHash`, returns the recorded answer without
  running `body`;
- if `key` was already recorded with a different `requestHash`, aborts with `onMismatch`;
- if `key` is fresh, runs `body` and records `(key, requestHash, answer)` atomically in the same
  `SERIALIZABLE` transaction. -/
def onceM {Db E : Type} (ref : TableRef Db String KeyEntry)
    (key requestHash : String) (body : TxnME Db E A) (onMismatch : E) : TxnME Db E A := do
  match ← k.checkM ref key requestHash with
  | .replay a => pure a
  | .mismatch => .abort onMismatch
  | .fresh =>
    let now_ms ← DbM.nowMs
    let a ← body
    if ← k.recordM ref key requestHash a now_ms then pure a
    else .abort onMismatch

/-- Delete idempotency keys strictly older than `cutoff_ms` (`created_at_ms < cutoff_ms`),
returning how many entries were removed. -/
def pruneBeforeM {Db E : Type} (ref : TableRef Db String KeyEntry) (cutoff_ms : Int64)
    (hget : ∀ e, (ref.codec.of.toRow e).getD 3 .null = .int e.created_at_ms := by intro e; rfl)
    (hset : ∀ e ts, (ref.codec.of.toRow e).set 3 (.int ts) =
      ref.codec.of.toRow { e with created_at_ms := ts } := by intro e ts; rfl)
    (hvalid : 3 < ref.table.columns.length := by decide) :
    TxnME Db E Nat :=
  ref.deleteWhereCount ((KeyEntry.colCreatedAt hget hset hvalid).lt cutoff_ms)

end Keys

end Lanes.Db
