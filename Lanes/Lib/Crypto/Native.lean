/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Crypto.Hmac

/-!
Cryptography from OpenSSL's libcrypto, the copy Lean's toolchain ships (`native/lanes.c`),
because Lean's compiler promises nothing about how long code takes: a comparison or a hash
written in Lean may branch on a secret.

A function with a Lean reference has the reference as its body, so its theorems are about the
reference, and what is trusted is that the C computes the same (`LanesTests/Crypto.lean` compares
them). Argon2id has no reference here: it is tested against RFC 9106 and against hashes
libsodium made.
-/

@[expose] public section

namespace Lanes

/-- Abort the process fail-closed when OpenSSL fails unexpectedly in a total cryptographic
primitive, rather than silently falling back to a timing-unsafe pure-Lean reference. -/
@[extern "lanes_crypto_fatal"]
opaque cryptoFatal (msg : @& String) : ByteArray

@[extern "lanes_sha256"]
private opaque sha256Native (msg : @& ByteArray) : Option ByteArray

private def sha256Impl (msg : ByteArray) : ByteArray :=
  match sha256Native msg with
  | some out => out
  | none => cryptoFatal "Lanes.Sha256.hash: OpenSSL SHA256 failed"

@[implemented_by sha256Impl]
def Sha256.hash (msg : ByteArray) : ByteArray := Sha256.reference msg

theorem Sha256.size_hash (msg : ByteArray) : (hash msg).size = 32 := size_reference msg

/-- The SHA-256 of `text` in lowercase hex (used for migration digests in `Db.Migration.plan`). -/
def Sha256.hexOf (text : String) : String := Bytes.hex (Sha256.hash text.toUTF8)

@[extern "lanes_hmac_sha256"]
private opaque hmacNative (key msg : @& ByteArray) : Option ByteArray

private def hmacImpl (key msg : ByteArray) : ByteArray :=
  match hmacNative key msg with
  | some out => out
  | none => cryptoFatal "Lanes.hmac: OpenSSL HMAC-SHA256 failed"

@[implemented_by hmacImpl]
def hmac (key msg : ByteArray) : ByteArray := Hmac.reference key msg

theorem Hmac.size_hmac (key msg : ByteArray) : (hmac key msg).size = 32 := size_reference key msg

/-- Whether two byte strings are equal, in a time that depends on their lengths only. -/
@[extern "lanes_same"]
def Bytes.same (a b : @& ByteArray) : Bool := sameReference a b

theorem Bytes.same_iff (a b : ByteArray) : same a b = true ↔ a = b := sameReference_iff a b

/-- PBKDF2-HMAC-SHA-256 via OpenSSL (`PKCS5_PBKDF2_HMAC`); `none` if inputs exceed OpenSSL's
`int` limits or OpenSSL returns an error. -/
@[extern "lanes_pbkdf2_sha256"]
opaque pbkdf2Sha256 (password salt : @& ByteArray) (iterations length : UInt32) : Option ByteArray

/-- Cryptographically secure random bytes from the operating system (`IO.getRandomBytes`). -/
def randomBytes (size : USize) : IO ByteArray := IO.getRandomBytes size

def Argon2id.maxOps : UInt32 := 64

def Argon2id.maxMem_kib : UInt32 := 1048576

/-- The cost of an Argon2id hash: `ops` passes over `mem_kib` KiB of memory, within what
RFC 9106 allows for one lane and capped against memory/CPU exhaustion. -/
structure Argon2id where
  ops : UInt32
  mem_kib : UInt32
  ops_pos : 0 < ops := by decide
  ops_max : ops ≤ Argon2id.maxOps := by decide
  mem_min : 8 ≤ mem_kib := by decide
  mem_max : mem_kib ≤ Argon2id.maxMem_kib := by decide

theorem Argon2id.oneLane (cost : Argon2id) :
    0 < (1 : UInt32).toNat ∧ (1 : UInt32).toNat < 2 ^ 24 ∧ 8 * (1 : UInt32).toNat ≤ cost.mem_kib.toNat :=
  ⟨by decide, by decide, by have := UInt32.le_iff_toNat_le.mp cost.mem_min; simpa using this⟩

@[extern "lanes_argon2id"]
private opaque argon2id (password salt secret ad : @& ByteArray) (ops mem_kib lanes : UInt32) :
  Option ByteArray

/-- The 32-byte Argon2id tag of RFC 9106, version 19, with every input: a salt of at least 8
bytes, `lanes` lanes, which need `8 * lanes` KiB, a secret key and associated data; `none` if
OpenSSL cannot run Argon2id or allocate the requested memory. -/
@[no_expose]
def Argon2id.derive (cost : Argon2id) (lanes : UInt32) (password salt secret ad : ByteArray)
    (_ : 8 ≤ salt.size)
    (_ : 0 < lanes.toNat ∧ lanes.toNat < 2 ^ 24 ∧ 8 * lanes.toNat ≤ cost.mem_kib.toNat) :
    Option ByteArray :=
  argon2id password salt secret ad cost.ops cost.mem_kib lanes

/-- The 32-byte Argon2id hash of `password` with a 16-byte salt, in one lane and with no secret,
as libsodium's `crypto_pwhash` computes it. It is slow by design: run it where a request
arrives, not in a step. Returns `none` if the memory cannot be had. -/
def Argon2id.hash (cost : Argon2id) (password salt : ByteArray) (h : salt.size = 16) :
    Option ByteArray :=
  cost.derive 1 password salt .empty .empty (by omega) cost.oneLane

end Lanes
