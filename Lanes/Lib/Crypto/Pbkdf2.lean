/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Crypto.Native

/-!
PBKDF2 with HMAC-SHA-256 (RFC 8018), which SCRAM-SHA-256 calls `Hi`. It is for authenticating
to a server that asks for it, not for digesting passwords: those are Argon2id.

`deriveReference` is the pure Lean definition used for proofs; at runtime `derive` runs OpenSSL's
`PKCS5_PBKDF2_HMAC` (`lanes_pbkdf2_sha256` in `native/lanes.c`), aborting fail-closed via
`cryptoFatal` if an argument exceeds OpenSSL's `int` range or OpenSSL returns an error, rather
than silently executing the timing-unsafe Lean reference. Tested against RFC 7914's vectors,
`deriveReference`, and Python's `hashlib` (`LanesTests/Crypto.lean`).
-/

@[expose] public section

namespace Lanes.Pbkdf2

def xor (a b : ByteArray) : ByteArray :=
  ⟨(a.data.zip b.data).map fun (x, y) => x ^^^ y⟩

private def be32 (n : Nat) : ByteArray :=
  ⟨#[(n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8]⟩

/-- `U_1 ⊕ … ⊕ U_c` for the block numbered `index`, from one; empty when `iterations = 0`. -/
@[no_expose] def block (password salt : ByteArray) (iterations index : Nat) : ByteArray :=
  match iterations with
  | 0 => .empty
  | n + 1 =>
    let first := hmac password (salt ++ be32 index)
    let rec go : Nat → ByteArray → ByteArray → ByteArray
      | 0, _, acc => acc
      | m + 1, u, acc =>
        let u := hmac password u
        go m u (xor acc u)
    go n first first

/-- Pure Lean reference for PBKDF2-HMAC-SHA-256; empty when `iterations = 0`. -/
def deriveReference (password salt : ByteArray) (iterations length : Nat) : ByteArray :=
  if iterations == 0 then .empty
  else
    let blocks := (length + 31) / 32
    let key := (List.range blocks).foldl (fun acc k => acc ++ block password salt iterations (k + 1)) .empty
    key.extract 0 length

private def deriveImpl (password salt : ByteArray) (iterations length : Nat) : ByteArray :=
  if iterations == 0 || length == 0 then .empty
  else if iterations ≤ 0x7FFFFFFF && length ≤ 0x7FFFFFFF then
    match Lanes.pbkdf2Sha256 password salt iterations.toUInt32 length.toUInt32 with
    | some out => out
    | none => cryptoFatal "Lanes.Pbkdf2.derive: OpenSSL PKCS5_PBKDF2_HMAC failed"
  else
    cryptoFatal "Lanes.Pbkdf2.derive: iterations or length exceeds OpenSSL INT_MAX"

/-- The first `length` bytes of the key derived from `password` and `salt`; empty when
`iterations = 0`. -/
@[implemented_by deriveImpl]
def derive (password salt : ByteArray) (iterations length : Nat) : ByteArray :=
  deriveReference password salt iterations length

end Lanes.Pbkdf2
