/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.ByteArray

/-!
Ed25519 signatures (RFC 8032) by OpenSSL's libcrypto (`native/curve.c`). A secret key is the
32-byte seed, a public key the 32 bytes of its point, a signature 64 bytes. Signing is a
function: the nonce comes from the key and the message. There is no Lean reference.

A structure of bytes and a proof is the bytes to C, so each binding takes and gives keys as
Lean types them.
-/

@[expose] public section

namespace Lanes.Ed25519

structure SecretKey where
  seed : ByteArray
  size_eq : seed.size = 32

structure PublicKey where
  bytes : ByteArray
  size_eq : bytes.size = 32
  deriving DecidableEq

instance : Nonempty PublicKey := ⟨⟨⟨Array.replicate 32 0⟩, Array.size_replicate⟩⟩

def SecretKey.ofBytes? (seed : ByteArray) : Option SecretKey :=
  if h : seed.size = 32 then some ⟨seed, h⟩ else none

def PublicKey.ofBytes? (bytes : ByteArray) : Option PublicKey :=
  if h : bytes.size = 32 then some ⟨bytes, h⟩ else none

@[extern "lanes_ed25519_public"]
opaque SecretKey.publicKey (key : @& SecretKey) : PublicKey

/-- The 64-byte signature of `msg`. -/
@[extern "lanes_ed25519_sign"]
opaque SecretKey.sign (key : @& SecretKey) (msg : @& ByteArray) : ByteArray

/-- Whether `sig` signs `msg` under `key`, as OpenSSL checks it: `S` below the group's order,
and no cofactor in the equation. -/
@[extern "lanes_ed25519_verify"]
opaque PublicKey.verifies (key : @& PublicKey) (msg sig : @& ByteArray) : Bool

end Lanes.Ed25519
