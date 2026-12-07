/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Crypto.Sha256
public import Lanes.Lib.Encoding.Digits

/-!
HMAC-SHA-256 (RFC 2104) in pure Lean, with what a signed token needs around it: a comparison
that reads every byte whatever it finds, and hex (`Bytes.hex`, from
`Lanes/Lib/Encoding/Digits.lean`).

These are the references: programs use OpenSSL's (`hmac`, `Bytes.same`,
`Lanes/Lib/Crypto/Native.lean`), and `LanesTests/Crypto.lean` checks they agree. Tested against RFC 4231.
-/

@[expose] public section

namespace Lanes

namespace Hmac

/-- The SHA-256 states after each padded key block. -/
structure Pads where
  inner : Sha256.State
  outer : Sha256.State

private def blockOf (key : ByteArray) (pad : UInt8) : Vector UInt32 16 :=
  let key := if key.size > 64 then Sha256.reference key else key
  let bytes : ByteArray := ⟨Array.ofFn fun (k : Fin 64) => (key[k.val]?.getD 0) ^^^ pad⟩
  have h : bytes.size = 64 := Array.size_ofFn
  Sha256.blockAt bytes 0 (by omega)

private def Pads.of (key : ByteArray) : Pads where
  inner := Sha256.compress Sha256.initial (blockOf key 0x36)
  outer := Sha256.compress Sha256.initial (blockOf key 0x5c)

@[no_expose] def reference (key msg : ByteArray) : ByteArray :=
  let pads := Pads.of key
  (Sha256.digestFrom pads.outer 64 (Sha256.digestFrom pads.inner 64 msg).bytes).bytes

theorem size_reference (key msg : ByteArray) : (reference key msg).size = 32 :=
  Sha256.size_bytes _

end Hmac

namespace Bytes

/-- Whether two byte strings are equal, reading every byte of `a` whatever it finds. -/
def sameReference (a b : ByteArray) : Bool :=
  a.size == b.size
    && (List.finRange a.size).foldl (fun acc k => acc ||| (a[k] ^^^ (b[k.val]?.getD 0))) 0 == 0

private theorem foldl_or_eq_zero {n : Nat} (f : Fin n → UInt8) (l : List (Fin n)) (acc : UInt8) :
    l.foldl (fun acc k => acc ||| f k) acc = 0 ↔ acc = 0 ∧ ∀ k ∈ l, f k = 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons k l ih => simp [ih, and_assoc]

theorem sameReference_iff (a b : ByteArray) : sameReference a b = true ↔ a = b := by
  simp only [sameReference, Bool.and_eq_true, beq_iff_eq, foldl_or_eq_zero, List.mem_finRange,
    forall_const, true_and, UInt8.xor_eq_zero_iff]
  constructor
  · rintro ⟨hsize, heach⟩
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    congr 1
    apply Array.ext hsize
    intro k ha hb
    have := heach ⟨k, ha⟩
    simp only [Fin.getElem_fin] at this
    rw [getElem?_pos (⟨b⟩ : ByteArray) k hb, Option.getD_some] at this
    exact this
  · rintro rfl
    exact ⟨rfl, fun k => by simp⟩

end Bytes

end Lanes
