/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.ByteArray

/-!
X25519 key agreement (RFC 7748) by OpenSSL's libcrypto (`native/curve.c`). Keys are 32 bytes,
and every 32 bytes are a secret key. There is no Lean reference.

A shared secret is not a key: it goes through `Hkdf` (`Lanes/Lib/Crypto/Hkdf.lean`) with both
public keys in `info` or in the salt.
-/

@[expose] public section

namespace Lanes.X25519

structure SecretKey where
  bytes : ByteArray
  size_eq : bytes.size = 32

structure PublicKey where
  bytes : ByteArray
  size_eq : bytes.size = 32
  deriving DecidableEq

instance : Nonempty PublicKey := ⟨⟨⟨Array.replicate 32 0⟩, Array.size_replicate⟩⟩

def SecretKey.ofBytes? (bytes : ByteArray) : Option SecretKey :=
  if h : bytes.size = 32 then some ⟨bytes, h⟩ else none

def PublicKey.ofBytes? (bytes : ByteArray) : Option PublicKey :=
  if h : bytes.size = 32 then some ⟨bytes, h⟩ else none

@[extern "lanes_x25519_public"]
opaque SecretKey.publicKey (key : @& SecretKey) : PublicKey

/-- The 32 bytes both sides compute, each from its secret key and the other's public key.
`none` when they are all zero, which a `peer` of small order makes them whatever the secret
(RFC 7748 §6.1). -/
@[extern "lanes_x25519_shared"]
opaque SecretKey.shared (key : @& SecretKey) (peer : @& PublicKey) : Option ByteArray

end Lanes.X25519
