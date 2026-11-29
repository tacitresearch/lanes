/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
Which records the contract of a store (`Lanes/Db/Contract.lean`) takes and refuses, each refusal
beside a record one reply apart that it takes, and ids given twice.
-/

namespace Tests.Contract

open Lanes Lanes.Db

lanes_data structure Count where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable
  table counts key name

inductive Ask where
  | add
  | read
  | fail
  deriving DecidableEq, Repr, Hashable

def current : Query Int64 := do
  return ((← counts.query.get [.text "main"]).map (·.value)).getD 0

def handler : Handler Ask Int64 where
  txn
    | .add => do
      let n := (← current.txn) + 1
      let _ ← counts.upsert ⟨"main", n⟩
      return n
    | .read => current.txn
    | .fail => do
      let _ ← counts.upsert ⟨"main", 100⟩
      Txn.abort "no"

def start : Db := Db.empty [counts.table]

def call (id : Nat) (q : Ask) : Call Ask ⊕ Reply Int64 := .inl ⟨id, q⟩
def gave (id : Nat) (a : Int64) : Call Ask ⊕ Reply Int64 := .inr ⟨id, .committed a⟩
def failed (id : Nat) : Call Ask ⊕ Reply Int64 := .inr ⟨id, .failed .unavailable⟩
def unknown (id : Nat) : Call Ask ⊕ Reply Int64 := .inr ⟨id, .unknown⟩

/-- Whether `handler`, which reads no context and is given no ids, keeps the contract. -/
def takes (lifetime : Lifetime) (lives : List (Record Ask Int64)) : Bool :=
  let one := fun r => ((State.mk [{ db := start }]).run { calls_max := 8 } handler (fun _ => [{}]) r).isSome
  match lifetime with
  | .durable => one lives.flatten
  | .process => lives.all one

theorem takes_keeps {lifetime : Lifetime} {lives : List (Record Ask Int64)} (h : takes lifetime lives = true) :
    lifetime.Keeps handler start lives := by
  have fresh : ∀ r : Record Ask Int64, FreshIds handler (fun _ => {}) r := by
    intro r
    have : (r.calls.flatMap fun _ => (({} : Handler.Ctx handler.ids)).block.toList) = [] :=
      List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
    simp only [FreshIds, this, List.nodup_nil]
  cases lifetime with
  | durable => exact ⟨fun _ => {}, { calls_max := 8 }, fresh _, h⟩
  | process => exact fun life hl => ⟨fun _ => {}, { calls_max := 8 }, fresh _, List.all_eq_true.mp h life hl⟩

/-- Two adds at once, then a read that answers `n`. -/
def adds (n : Int64) : Record Ask Int64 :=
  [call 0 .add, call 1 .add, gave 1 2, gave 0 1, call 2 .read, gave 2 n]

def giving : Handler Unit Unit where
  ids := 2
  txnAt _ _ := return

def giving2 : Record Unit Unit := [.inl ⟨0, ()⟩, .inl ⟨1, ()⟩]

def given (ctx : Call Unit → Handler.Ctx 2) : List Int64 :=
  giving2.calls.flatMap fun c => (ctx c).block.toList

theorem fresh_given (ctx : Call Unit → Handler.Ctx 2) : FreshIds giving ctx giving2 ↔ (given ctx).Nodup :=
  Iff.rfl

def tests : List (String × Bool) :=
  let both := fun lives => (takes .durable lives, takes .process lives)
  [ ("contract: calls at once take effect one at a time, and a read after them sees both",
      takes .durable [adds 2] && !takes .durable [adds 1]),
    ("contract: an update is not lost: two adds at once do not both answer 1",
      !takes .durable [[call 0 .add, call 1 .add, gave 0 1, gave 1 1]]),
    ("contract: a call that failed did nothing, then or later",
      takes .durable [[call 0 .add, failed 0, call 1 .read, gave 1 0]]
        && !takes .durable [[call 0 .add, failed 0, call 1 .read, gave 1 1]]),
    ("contract: a transaction that aborts leaves nothing, and has no answer",
      takes .durable [[call 0 .fail, failed 0, call 1 .read, gave 1 0]]
        && !takes .durable [[call 0 .fail, failed 0, call 1 .read, gave 1 100]]
        && !takes .durable [[call 0 .fail, gave 0 100]]),
    ("contract: a commit that cannot be confirmed took effect, or takes effect later, or never",
      takes .durable [[call 0 .add, unknown 0, call 1 .read, gave 1 1]]
        && takes .durable [[call 0 .add, unknown 0, call 1 .read, gave 1 0, call 2 .read, gave 2 1]]
        && takes .durable [[call 0 .add, unknown 0, call 1 .read, gave 1 0]]
        && !takes .durable [[call 0 .add, unknown 0, call 1 .read, gave 1 1, call 2 .read, gave 2 0]]),
    ("contract: a reply answers one call, once",
      !takes .durable [[gave 0 1]] && !takes .durable [[call 0 .add, gave 0 1, gave 0 1]]),
    ("contract: what was committed survives the process in a durable store, and in no store in memory",
      both [[call 0 .add, gave 0 1], [call 1 .read, gave 1 1]] == (true, false)
        && both [[call 0 .add, gave 0 1], [call 1 .read, gave 1 0]] == (false, true)),
    ("contract: a call with no reply when a life ended may take effect in the next, in a durable store only",
      both [[call 0 .add], [call 1 .read, gave 1 0, call 2 .read, gave 2 1]] == (true, false)),
    ("contract: an id is given to one call, and once to it",
      (given fun c => { block := #v[.ofNat (2 * c.id), .ofNat (2 * c.id + 1)] }).Nodup
        && !decide (given fun c => { block := #v[.ofNat c.id, .ofNat (c.id + 1)] }).Nodup
        && !decide (given fun c => { block := #v[.ofNat c.id, .ofNat c.id] }).Nodup) ]

end Tests.Contract
