/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Jobs

/-!
# Acting once: an idempotency key stored in the transaction

A request that may arrive twice (a client that retries, a link that hands a message over again,
a call whose `COMMIT` was lost and that runs again) carries a key and a hash of what it asks.
`IdempotencyKeys.once ref key requestHash body` runs `body` and stores the key, the hash and the answer in
the same transaction; a later run under the key and the hash finds it, runs nothing, and answers
what the first answered, and one under the key with another hash aborts. The key is the primary
key of the table (`IdempotencyKeys.Entry.table`), so a repeat that races the first is a serialization
failure or a unique violation, which the driver retries, and the retry finds the key. Because the
keys are rows rather than in-memory state, a restart forgets none.

`Lanes/Db/IdempotencySound.lean` proves both (`Keys.once_replay`, `Keys.once_mismatch`).

Use it for a request a client may send again (a payment, an order) under an `Idempotency-Key`
header: parse the header with `IdempotencyKeys.Key.parse`, which refuses a key that is empty, longer
than 255 characters or not visible ASCII, and wrap the command's transaction in
`IdempotencyKeys.once`. Delete old keys with `IdempotencyKeys.pruneBefore`. Instead of: a table
of seen keys checked and written by hand, or a cache of seen requests in memory, which a restart
or a second instance does not share.
-/

@[expose] public section

namespace Lanes.Db

open Lanes.Db.Sql hiding Column

namespace IdempotencyKeys

/-- Typed idempotency-key row for `DbM` / `TableRef`, storing the request fingerprint
(`requestHash`) alongside the encoded `answer` so retrying the same key with a different payload
is detected and rejected cleanly. -/
structure Entry where
  key : String
  requestHash : String
  answer : String
  created_at_ms : Int64 := 0
  deriving DecidableEq, Repr, Hashable

namespace Entry

def byCreated : Index := { name := "by_created", columns := [3] }

open RowCodec in
/-- The columns of a keys table, as `lanes_data` writes a table's, whatever its name. -/
def columns : RowCodec Entry :=
  (column "key" |>.pair <| column "request_hash" |>.pair <| column "answer" |>.pair <|
    column "created_at_ms" |>.pair unit).map
    (fun e => (e.key, e.requestHash, e.answer, e.created_at_ms, ()))
    (fun (key, requestHash, answer, created_at_ms, ()) => { key, requestHash, answer, created_at_ms })
    (fun _ => rfl) (fun _ => rfl)

def tableCodec (name : String) : TableCodec String Entry :=
  RowCodec.tableCodec columns name 1 [byCreated] false (RowCodec.column "key") (·.key) fun _ => rfl

abbrev table (name : String) : Table := (tableCodec name).table

/-- `t` stores `created_at_ms` in column 3 and keys rows by `e.key`. -/
structure Layout (t : TableCodec String Entry) : Prop where
  createdGet : ∀ e, (t.toRow e).getD 3 .null = .int e.created_at_ms
  createdSet : ∀ e ts, (t.toRow e).set 3 (.int ts) = t.toRow { e with created_at_ms := ts }
  createdValid : 3 < t.table.columns.length
  keyOf_eq : ∀ e, t.keyOf e = e.key

theorem tableCodec_layout (name : String) : Layout (tableCodec name) where
  createdGet _ := rfl
  createdSet _ _ := rfl
  createdValid := (by decide : 3 < 4)
  keyOf_eq _ := rfl

def colCreatedAt {t : TableCodec String Entry} (layout : Layout t) : Column t Int64 :=
  Column.of t 3 "created_at_ms" (·.created_at_ms) (fun e ts => { e with created_at_ms := ts })
    layout.createdGet layout.createdSet layout.createdValid

end Entry

/-- Whether `c` is visible ASCII, `!` to `~`: what an idempotency key is written in. -/
def visible (c : Char) : Bool := '!' ≤ c && c ≤ '~'

/-- A client's idempotency key, as an `Idempotency-Key` header carries it: 1 to 255 visible
ASCII characters. It is the primary key of the keys table and comes back in errors, so it is
bounded where it is read, once. -/
abbrev Key := {s : String // 0 < s.length ∧ s.length ≤ 255 ∧ ∀ c ∈ s.toList, visible c}

/-- Why a text is no `Key`. -/
inductive KeyError where
  | empty
  | tooLong
  /-- A character that is not visible ASCII: a space, a control character or one past `~`. -/
  | notVisible
  deriving DecidableEq, Repr, Hashable

/-- What a `KeyError` says, to the client that sent the key. -/
def KeyError.message : KeyError → String
  | .empty => "the Idempotency-Key is empty"
  | .tooLong => "the Idempotency-Key is longer than 255 characters"
  | .notVisible => "the Idempotency-Key has a character that is not visible ASCII"

/-- The key `s` is, or why it is none. -/
def Key.parse (s : String) : Except KeyError Key :=
  if h₁ : 0 < s.length then
    if h₂ : s.length ≤ 255 then
      if h₃ : ∀ c ∈ s.toList, visible c then .ok ⟨s, h₁, h₂, h₃⟩ else .error .notVisible
    else .error .tooLong
  else .error .empty

/-- A key parses to itself. -/
theorem Key.parse_val (k : Key) : Key.parse k.val = .ok k := by
  obtain ⟨s, h₁, h₂, h₃⟩ := k
  simp only [Key.parse, h₁, h₂, dite_true]
  exact dite_eq_left_of_eq_true (eq_true h₃)

end IdempotencyKeys

/-- A table of idempotency keys bound to its `TableRef` and answer codec, with its layout proved once. -/
structure IdempotencyKeys (Db A : Type) [DbState Db] where
  ref : TableRef Db String IdempotencyKeys.Entry
  payload : Jobs.Payload A
  layout : IdempotencyKeys.Entry.Layout ref.codec := by
    first | exact Lanes.Db.IdempotencyKeys.Entry.tableCodec_layout _ | (constructor <;> first | decide | (intros; rfl))

/-- An idempotency-keys table whose answers are encoded as JSON (`Jobs.Payload.json`). -/
def IdempotencyKeys.json {Db A : Type} [DbState Db] [ToJson A] [FromJson A]
    (ref : TableRef Db String IdempotencyKeys.Entry)
    (layout : IdempotencyKeys.Entry.Layout ref.codec := by
      first | exact Lanes.Db.IdempotencyKeys.Entry.tableCodec_layout _ | (constructor <;> first | decide | (intros; rfl))) :
    IdempotencyKeys Db A where
  ref := ref
  payload := Jobs.Payload.json
  layout := layout

@[simp] theorem IdempotencyKeys.json_ref {Db A : Type} [DbState Db] [ToJson A] [FromJson A]
    (ref : TableRef Db String IdempotencyKeys.Entry)
    (layout : IdempotencyKeys.Entry.Layout ref.codec) :
    (IdempotencyKeys.json (A := A) ref layout).ref = ref := rfl

@[simp] theorem IdempotencyKeys.json_payload {Db A : Type} [DbState Db] [ToJson A] [FromJson A]
    (ref : TableRef Db String IdempotencyKeys.Entry)
    (layout : IdempotencyKeys.Entry.Layout ref.codec) :
    (IdempotencyKeys.json (A := A) ref layout).payload = Jobs.Payload.json := rfl

namespace IdempotencyKeys

variable {Db A : Type} [DbState Db] (k : IdempotencyKeys Db A)

abbrev name : String := k.ref.name
abbrev table : Table := k.ref.table

/-- Outcome of checking an idempotency key with its request payload fingerprint. -/
inductive CheckResult (A : Type) where
  | fresh
  | replay (answer : A)
  | mismatch
  deriving DecidableEq, Repr, Hashable

/-- Check an idempotency key and verify its `requestHash` fingerprint against any stored entry.
Returns `.fresh` if unused, `.replay a` if the same key and fingerprint were already recorded,
and `.mismatch` if the key was previously used with a different payload (or corrupt answer). -/
def check {E : Type} {eff : Effect} (key requestHash : String) : DbM eff Db E (CheckResult A) := do
  match ← k.ref.get key with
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
def record {E : Type} (key requestHash : String) (answer : A) (now_ms : Int64) : TxnM Db E Bool :=
  k.ref.insert { key, requestHash, answer := k.payload.encode answer, created_at_ms := now_ms }

/-- Execute `body` at most once under `(key, requestHash)`:
- if `key` was already recorded with the same `requestHash`, returns the recorded answer without
  running `body`;
- if `key` was already recorded with a different `requestHash`, aborts with `onMismatch`;
- if `key` is fresh, runs `body` and records `(key, requestHash, answer)` atomically in the same
  `SERIALIZABLE` transaction.

Use it instead of `check` and `record` written out in each command. -/
def once {E : Type} (key requestHash : String) (body : TxnM Db E A) (onMismatch : E) :
    TxnM Db E A := do
  match ← k.check key requestHash with
  | .replay a => pure a
  | .mismatch => .abort onMismatch
  | .fresh =>
    let now_ms ← DbM.nowMs
    let a ← body
    if ← k.record key requestHash a now_ms then pure a
    else .abort onMismatch

/-- Delete idempotency keys strictly older than `cutoff_ms` (`created_at_ms < cutoff_ms`),
returning how many entries were removed. -/
def pruneBefore {E : Type} (cutoff_ms : Int64) : TxnM Db E Nat :=
  k.ref.deleteWhereCount ((Entry.colCreatedAt k.layout).lt cutoff_ms)

end IdempotencyKeys

end Lanes.Db
