/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Secret

/-!
OS-backed cryptographic random bytes, unsigned integers and signing keys, built on Lean's
`IO.getRandomBytes`.
-/

public section

namespace Lanes.Random

/-- Read `size` bytes from the operating system's cryptographic random source. -/
def randomBytes (size : USize) : IO ByteArray := IO.getRandomBytes size

/-- Decode big-endian bytes as an unsigned `Nat`. -/
def natOfBytes (bytes : ByteArray) : Nat :=
  bytes.foldl (fun n b => 256 * n + b.toNat) 0

/-- Decode big-endian bytes as a `UInt64`. -/
def uint64OfBytes (bytes : ByteArray) : UInt64 :=
  bytes.foldl (fun s b => s <<< 8 ||| b.toUInt64) 0

/-- Read `bytes` random bytes and decode them as a big-endian `Nat`. -/
def randomNat (bytes : USize) : IO Nat :=
  return natOfBytes (← randomBytes bytes)

/-- Read `n` bytes from the operating system's cryptographic random source, failing closed if the
OS returns a different byte count. -/
def randomBytesExact (n : Nat) : IO { b : ByteArray // b.size = n } := do
  let b ← IO.getRandomBytes n.toUSize
  if h : b.size = n then return ⟨b, h⟩
  else throw (IO.userError s!"Random.randomBytesExact: requested {n} bytes, got {b.size}")

/-- Read 8 random bytes and decode them as a `UInt64`. -/
def randomUInt64 : IO UInt64 :=
  return uint64OfBytes (← randomBytes 8)

end Lanes.Random

/-- `Hmac.Key.bytes_min` secret bytes from the operating system's cryptographic random source, for
a process that shares them with no other and may lose them when it ends: a pepper made at this
start, under which nothing hashed before it checks. Use it instead of drawing random bytes and
checking their length by hand. -/
def Lanes.Secret.Bytes.fresh : IO Lanes.Secret.Bytes := do
  let bytes ← Lanes.Random.randomBytesExact Lanes.Hmac.Key.bytes_min
  return ⟨bytes.val, Nat.le_of_eq bytes.property.symm⟩

/-- A key of `Key.bytes_min` bytes from the operating system's cryptographic random source
(`Secret.Bytes.fresh`), for a process that shares it with no other and may lose it when it ends:
what it signs is refused after a restart and by every other replica. -/
def Lanes.Hmac.Key.fresh : IO Lanes.Hmac.Key :=
  Lanes.Hmac.Key.ofBytes <$> Lanes.Secret.Bytes.fresh
