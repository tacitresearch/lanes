/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Crypto.PublicKey

/-!
ECDH on P-256 (SEC 1 §3.3.1, NIST SP 800-56A) by OpenSSL's libcrypto (`native/curve.c`). Which
bytes are a key is decided here: a secret key is a number from 1 to the group's order less one,
and a public key a point of the curve, written in full. The arithmetic has no Lean reference.

A shared secret is not a key: it goes through `Hkdf` (`Lanes/Lib/Crypto/Hkdf.lean`) with both
public keys in `info` or in the salt.
-/

@[expose] public section

namespace Lanes.P256

def prime : Nat := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

def order : Nat := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

def b : Nat := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

/-- `y² = x³ - 3x + b` in the field, both coordinates below its prime (SEC 1 §3.2.2.1). The
group's order is prime, so a point of the curve is in the group. -/
def onCurve (x y : Nat) : Bool :=
  x < prime && y < prime && y * y % prime == (x * x * x + (prime - 3) * x + b) % prime

/-- A point as SEC 1 §2.3.3 writes it in full: `04`, then `x` and `y`. -/
def isPoint (bytes : ByteArray) : Bool :=
  bytes.size == 65 && bytes.data[0]? == some 4
    && onCurve (Bytes.toNat (bytes.extract 1 33)) (Bytes.toNat (bytes.extract 33 65))

def isScalar (bytes : ByteArray) : Bool :=
  bytes.size == 32 && 0 < Bytes.toNat bytes && Bytes.toNat bytes < order

structure SecretKey where
  bytes : ByteArray
  scalar : isScalar bytes = true

structure PublicKey where
  bytes : ByteArray
  point : isPoint bytes = true
  deriving DecidableEq

def SecretKey.ofBytes? (bytes : ByteArray) : Option SecretKey :=
  if h : isScalar bytes then some ⟨bytes, h⟩ else none

def PublicKey.ofBytes? (bytes : ByteArray) : Option PublicKey :=
  if h : isPoint bytes then some ⟨bytes, h⟩ else none

def generator : ByteArray :=
  ⟨#[4]⟩ ++ Bytes.ofNat 32 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
    ++ Bytes.ofNat 32 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

instance : Nonempty PublicKey := ⟨⟨generator, by decide +kernel⟩⟩

@[extern "lanes_p256_public"]
opaque SecretKey.publicKey (key : @& SecretKey) : PublicKey

/-- The 32 bytes both sides compute, each from its secret key and the other's public key: the
`x` of their product. -/
@[extern "lanes_p256_shared"]
opaque SecretKey.shared (key : @& SecretKey) (peer : @& PublicKey) : ByteArray

end Lanes.P256
