/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Crypto.Native
public import Lanes.Lib.Encoding.Base64
public import Lanes.Lib.Encoding.Der

/-!
Public keys that check signatures: RSA, and ECDSA on P-256. A key is written as the DER
`SubjectPublicKeyInfo` OpenSSL reads (RFC 5280 §4.1.2.7, RFC 3279 §2.3.1, RFC 5480 §2), and an
ECDSA signature, which JWS writes as `r ‖ s`, as the DER `ECDSA-Sig-Value` (RFC 3279 §2.2.3),
so that the binding (`Lanes/Lib/Crypto/Verify.lean`) only hands them over.

Which keys are accepted is decided here: an RSA modulus of 2048 to 8192 bits with an odd
exponent above one, a P-256 point given in full. `Rsa.verifyReference` is RSASSA-PKCS1-v1_5
with SHA-256 (RFC 8017 §8.2.2) in Lean, the reference beside the binding.
-/

@[expose] public section

namespace Lanes

/-- The number a big-endian byte string spells. -/
def Bytes.toNat (bytes : ByteArray) : Nat :=
  bytes.data.foldl (fun n b => n * 256 + b.toNat) 0

/-- `n` in `size` big-endian bytes: its low `size` bytes if it needs more. -/
def Bytes.ofNat (size n : Nat) : ByteArray :=
  ⟨((List.range size).reverse.map fun i => (n / 256 ^ i % 256).toUInt8).toArray⟩

theorem Bytes.size_ofNat (size n : Nat) : (Bytes.ofNat size n).size = size := by
  simp [Bytes.ofNat, ByteArray.size]

/-- The bytes `n` takes, one for zero. -/
def Bytes.width (n : Nat) : Nat := (Digits.digits 256 n).length

inductive PublicKey where
  /-- RSA: the modulus and the public exponent, big-endian. -/
  | rsa (n e : ByteArray)
  /-- ECDSA on P-256: the point's coordinates, big-endian. -/
  | p256 (x y : ByteArray)
  /-- EdDSA on Ed25519: the 32-byte compressed public key (RFC 8032, RFC 8037). -/
  | ed25519 (x : ByteArray)

namespace PublicKey

/-- The bytes a signature has under an RSA modulus: those of the modulus. -/
private def rsaSize (n : ByteArray) : Nat := Bytes.width (Bytes.toNat n)

/-- Maximum byte length of an 8192-bit RSA modulus (allowing one leading sign byte). -/
private def maxRsaModulusBytes : Nat := 1025

/-- Maximum byte length of an RSA public exponent (256 bits). -/
private def maxRsaExponentBytes : Nat := 32

/-- Prime field modulus `p` of the NIST P-256 curve. -/
private def p256Prime : Nat :=
  0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

/-- Curve parameter `b` of NIST P-256 (`y² = x³ - 3x + b (mod p)`). -/
private def p256B : Nat :=
  0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

/-- Order `n` of the NIST P-256 curve. -/
private def p256Order : Nat :=
  0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

/-- An RSA modulus of 2048 to 8192 bits and an odd exponent above one; a point on NIST P-256
given as two 32-byte big-endian coordinates satisfying `y² ≡ x³ - 3x + b (mod p)`; or a 32-byte
Ed25519 public key. -/
@[no_expose] def valid : PublicKey → Bool
  | .rsa n e =>
    n.size ≤ maxRsaModulusBytes && e.size ≤ maxRsaExponentBytes
      && 2 ^ 2047 ≤ Bytes.toNat n && Bytes.toNat n < 2 ^ 8192
      && Bytes.toNat e % 2 == 1 && 1 < Bytes.toNat e
  | .p256 x y =>
    if x.size == 32 && y.size == 32 then
      let xn := Bytes.toNat x
      let yn := Bytes.toNat y
      xn < p256Prime && yn < p256Prime
        && (yn * yn) % p256Prime == (xn * xn % p256Prime * xn + (p256Prime - 3) * xn + p256B) % p256Prime
    else false
  | .ed25519 x => x.size == 32

/-- `rsaEncryption`, 1.2.840.113549.1.1.1, with its NULL parameters. -/
private def rsaAlgorithm : Der := .sequence [.oid [1, 2, 840, 113549, 1, 1, 1], .null]

/-- `id-ecPublicKey`, 1.2.840.10045.2.1, on the curve `prime256v1`, 1.2.840.10045.3.1.7. -/
private def p256Algorithm : Der :=
  .sequence [.oid [1, 2, 840, 10045, 2, 1], .oid [1, 2, 840, 10045, 3, 1, 7]]

/-- `id-Ed25519`, 1.3.101.112, with no parameters (RFC 8410 §3). -/
private def ed25519Algorithm : Der := .sequence [.oid [1, 3, 101, 112]]

@[no_expose] def spki : PublicKey → ByteArray
  | .rsa n e => (Der.sequence [rsaAlgorithm, .bits { bytes :=
      (Der.sequence [.int (Bytes.toNat n), .int (Bytes.toNat e)]).write }]).encode
  | .p256 x y => (Der.sequence [p256Algorithm,
      .bits { bytes := 0x04 :: x.data.toList ++ y.data.toList }]).encode
  | .ed25519 x => (Der.sequence [ed25519Algorithm, .bits { bytes := x.data.toList }]).encode

/-- The signature as OpenSSL reads it, if it has the size the key's signatures have: under RSA
as it is, under P-256 its two halves as a DER sequence of two integers in `(0, n)`, and under
Ed25519 its raw 64 bytes. -/
@[no_expose] def derSignature (key : PublicKey) (sig : ByteArray) : Option ByteArray :=
  match key with
  | .rsa n _ => if n.size ≤ maxRsaModulusBytes && sig.size == rsaSize n then some sig else none
  | .p256 .. =>
    if sig.size == 64 then
      let r := Bytes.toNat (sig.extract 0 32)
      let s := Bytes.toNat (sig.extract 32 64)
      if 0 < r && r < p256Order && 0 < s && s < p256Order then
        some (Der.sequence [.int r, .int s]).encode
      else none
    else none
  | .ed25519 _ => if sig.size == 64 then some sig else none

end PublicKey

namespace Rsa

/-- `b ^ e % m`, by squaring. -/
def powMod (b e m : Nat) : Nat :=
  if e = 0 then 1 % m
  else
    let half := powMod (b * b % m) (e / 2) m
    if e % 2 = 1 then b % m * half % m else half
termination_by e
decreasing_by omega

theorem powMod_eq (b e m : Nat) : powMod b e m = b ^ e % m := by
  induction e using Nat.strongRecOn generalizing b with
  | _ e ih =>
    unfold powMod
    split
    · subst_vars; simp
    · rename_i h
      have hlt : e / 2 < e := by omega
      rw [ih _ hlt]
      have he : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      have hsq : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, pow_mul_comm', Nat.pow_mul]
      split
      · rw [hsq, ← Nat.mul_mod]
        conv => rhs; rw [he]
        rename_i hodd
        rw [hodd, Nat.pow_succ, Nat.mul_comm (b ^ _)]
      · rename_i heven
        rw [hsq]
        conv => rhs; rw [he]
        simp [show e % 2 = 0 by omega]
where
  pow_mul_comm' {a k : Nat} : (a * a) ^ k = a ^ (2 * k) := by
    rw [Nat.pow_mul, Nat.pow_two]

/-- The DER prefix of a SHA-256 `DigestInfo` (RFC 8017 §9.2, note 1). -/
private def digestInfo : List UInt8 :=
  [0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01, 0x05,
    0x00, 0x04, 0x20]

/-- EMSA-PKCS1-v1_5 of `msg` with SHA-256 in `k` bytes (RFC 8017 §9.2). -/
@[no_expose] def encode (msg : ByteArray) (k : Nat) : ByteArray :=
  ⟨([0x00, 0x01] ++ List.replicate (k - 54) 0xff ++ [0x00] ++ digestInfo
    ++ (Sha256.hash msg).data.toList).toArray⟩

/-- RSASSA-PKCS1-v1_5-VERIFY with SHA-256 (RFC 8017 §8.2.2): the signature has the modulus's
size `k`, is below the modulus, and raised to the exponent it is the encoding of `msg`, which
leaves at least eight bytes of padding. -/
@[no_expose] def verifyReference (n e msg sig : ByteArray) : Bool :=
  let modulus := Bytes.toNat n
  let k := PublicKey.rsaSize n
  let s := Bytes.toNat sig
  62 ≤ k && sig.size == k && s < modulus
    && Bytes.ofNat k (powMod s (Bytes.toNat e) modulus) == encode msg k

end Rsa

end Lanes
