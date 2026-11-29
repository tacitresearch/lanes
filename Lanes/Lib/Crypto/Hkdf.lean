/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Crypto.Native

/-!
HKDF with HMAC-SHA-256 (RFC 5869): a key of any length from keying material that is not
uniform, such as a shared secret of `X25519`. `expandReference` is the definition, and programs
run OpenSSL's (`native/lanes.c`), which `Tests/Hkdf.lean` compares with it.
-/

@[expose] public section

namespace Lanes.Hkdf

def bytes_max : Nat := 255 * 32

/-- RFC 5869 §2.2. An empty salt is the RFC's default, 32 zero bytes: HMAC pads its key with
zeros. -/
def extract (salt ikm : ByteArray) : ByteArray := hmac salt ikm

/-- The block `T(k + 1)` after `acc.1`, which is `T(k)`, appended to `acc.2`. -/
def block (prk info : ByteArray) (acc : ByteArray × ByteArray) (k : Nat) : ByteArray × ByteArray :=
  let t := hmac prk (acc.1 ++ info ++ ⟨#[(k + 1).toUInt8]⟩)
  (t, acc.2 ++ t)

/-- RFC 5869 §2.3. -/
def expandReference (prk info : ByteArray) (bytes : Nat) : ByteArray :=
  ((List.range ((bytes + 31) / 32)).foldl (block prk info) (.empty, .empty)).2.extract 0 bytes

theorem size_blocks (prk info : ByteArray) (ks : List Nat) (acc : ByteArray × ByteArray) :
    (ks.foldl (block prk info) acc).2.size = acc.2.size + 32 * ks.length := by
  induction ks generalizing acc with
  | nil => simp
  | cons k ks ih => simp [ih, block, ByteArray.size_append, Hmac.size_hmac]; omega

theorem size_expandReference (prk info : ByteArray) (bytes : Nat) :
    (expandReference prk info bytes).size = bytes := by
  simp [expandReference, ByteArray.size_extract, size_blocks]
  omega

@[extern "lanes_hkdf_expand"]
private def expandNative (prk info : @& ByteArray) (bytes : USize) : ByteArray :=
  expandReference prk info bytes.toNat

/-- RFC 5869 §2.3, from a pseudorandom key of at least a hash, as `extract` gives. -/
@[no_expose]
def expand (prk info : ByteArray) (bytes : Nat) (_ : 32 ≤ prk.size) (_ : bytes ≤ bytes_max) :
    ByteArray :=
  expandNative prk info bytes.toUSize

theorem expand_eq (prk info : ByteArray) (bytes : Nat) (hp : 32 ≤ prk.size)
    (h : bytes ≤ bytes_max) : expand prk info bytes hp h = expandReference prk info bytes := by
  have : bytes < 2 ^ 32 := by simp [bytes_max] at h; omega
  have : bytes % 2 ^ System.Platform.numBits = bytes :=
    Nat.mod_eq_of_lt (by cases System.Platform.numBits_eq with | _ h => rw [h]; omega)
  simp [expand, expandNative, this]

theorem size_expand (prk info : ByteArray) (bytes : Nat) (hp : 32 ≤ prk.size)
    (h : bytes ≤ bytes_max) : (expand prk info bytes hp h).size = bytes := by
  rw [expand_eq, size_expandReference]

/-- RFC 5869's HKDF: `expand` of `extract`. -/
def derive (salt ikm info : ByteArray) (bytes : Nat) (h : bytes ≤ bytes_max) : ByteArray :=
  expand (extract salt ikm) info bytes (Nat.le_of_eq (Hmac.size_hmac salt ikm).symm) h

end Lanes.Hkdf
