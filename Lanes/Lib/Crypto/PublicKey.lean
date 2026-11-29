/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Crypto.Native
public import Lanes.Lib.Encoding.Base64
public import Lanes.Lib.Encoding.Der
public import Lanes.Lib.Encoding.Pem

/-!
Public keys that check signatures: RSA, and ECDSA on P-256. A key is written as the DER
`SubjectPublicKeyInfo` OpenSSL reads (RFC 5280 §4.1.2.7, RFC 3279 §2.3.1, RFC 5480 §2), and an
ECDSA signature, which JWS writes as `r ‖ s`, as the DER `ECDSA-Sig-Value` (RFC 3279 §2.2.3),
so that the binding (`Lanes/Lib/Crypto/Verify.lean`) only hands them over.

A key is also read back from the DER OpenSSL writes for it (`PublicKey.ofSpki?`), for the
public half of a private key (`Lanes/Lib/Crypto/Sign.lean`), only when `spki` writes that DER
again, and written as PEM for whoever checks its signatures.

Which keys are accepted is decided here: an RSA modulus of 2048 to 8192 bits with an odd
exponent above one, a P-256 point given in full. `Rsa.verifyReference` is RSASSA-PKCS1-v1_5
with SHA-256 (RFC 8017 §8.2.2) in Lean, the reference beside the binding (rule 2.7).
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

namespace PublicKey

/-- The bytes a signature has under an RSA modulus: those of the modulus. -/
def rsaSize (n : ByteArray) : Nat := Bytes.width (Bytes.toNat n)

/-- An RSA modulus of 2048 to 8192 bits and an odd exponent above one; or a point of P-256
given as two coordinates of 32 bytes each. That the point is on the curve is OpenSSL's check. -/
def valid : PublicKey → Bool
  | .rsa n e =>
    2 ^ 2047 ≤ Bytes.toNat n && Bytes.toNat n < 2 ^ 8192 && Bytes.toNat e % 2 == 1 && 1 < Bytes.toNat e
  | .p256 x y => x.size == 32 && y.size == 32

/-- `rsaEncryption`, 1.2.840.113549.1.1.1, with its NULL parameters. -/
def rsaAlgorithm : Der := .sequence [.oid [1, 2, 840, 113549, 1, 1, 1], .null]

/-- `id-ecPublicKey`, 1.2.840.10045.2.1, on the curve `prime256v1`, 1.2.840.10045.3.1.7. -/
def p256Algorithm : Der :=
  .sequence [.oid [1, 2, 840, 10045, 2, 1], .oid [1, 2, 840, 10045, 3, 1, 7]]

def spki : PublicKey → ByteArray
  | .rsa n e => (Der.sequence [rsaAlgorithm, .bits { bytes :=
      (Der.sequence [.int (Bytes.toNat n), .int (Bytes.toNat e)]).write }]).encode
  | .p256 x y => (Der.sequence [p256Algorithm,
      .bits { bytes := 0x04 :: x.data.toList ++ y.data.toList }]).encode

/-- The signature as OpenSSL reads it, if it has the size the key's signatures have: under RSA
as it is, under P-256 its two halves as a DER sequence of two integers. -/
def derSignature (key : PublicKey) (sig : ByteArray) : Option ByteArray :=
  match key with
  | .rsa n _ => if sig.size == rsaSize n then some sig else none
  | .p256 .. =>
    if sig.size == 64 then
      some (Der.sequence [.int (Bytes.toNat (sig.extract 0 32)),
        .int (Bytes.toNat (sig.extract 32 64))]).encode
    else none

private def spkiFields (der : ByteArray) : Option PublicKey := do
  let [algorithm, key] ← (Der.read? der).bind Der.sequence? | none
  let bits ← Der.bits? key
  if algorithm = p256Algorithm then
    match bits.bytes with
    | 0x04 :: point => some (.p256 ⟨(point.take 32).toArray⟩ ⟨(point.drop 32).toArray⟩)
    | _ => none
  else if algorithm = rsaAlgorithm then do
    let [n, e] ← (Der.readList? bits.bytes).bind Der.sequence? | none
    let n ← Der.nat? n
    let e ← Der.nat? e
    some (.rsa (Bytes.ofNat (Bytes.width n) n) (Bytes.ofNat (Bytes.width e) e))
  else none

/-- The key `der` names: one whose `spki` is `der` again (`ofSpki?_spki`). -/
@[no_expose]
def ofSpki? (der : ByteArray) : Option PublicKey := do
  let key ← spkiFields der
  if key.spki = der then some key else none

theorem ofSpki?_spki {der : ByteArray} {key : PublicKey} (h : ofSpki? der = some key) :
    key.spki = der := by
  simp only [ofSpki?, bind, Option.bind_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  split at hk
  · cases hk; assumption
  · cases hk

/-- The key as a PEM `PUBLIC KEY`, as `openssl pkey -pubout` writes it. -/
def pem (key : PublicKey) : String := Pem.write "PUBLIC KEY" key.spki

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
def digestInfo : List UInt8 :=
  [0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01, 0x05,
    0x00, 0x04, 0x20]

/-- EMSA-PKCS1-v1_5 of `msg` with SHA-256 in `k` bytes (RFC 8017 §9.2). -/
def encode (msg : ByteArray) (k : Nat) : ByteArray :=
  ⟨([0x00, 0x01] ++ List.replicate (k - 54) 0xff ++ [0x00] ++ digestInfo
    ++ (Sha256.hash msg).data.toList).toArray⟩

/-- RSASSA-PKCS1-v1_5-VERIFY with SHA-256 (RFC 8017 §8.2.2): the signature has the modulus's
size `k`, is below the modulus, and raised to the exponent it is the encoding of `msg`, which
leaves at least eight bytes of padding. -/
def verifyReference (n e msg sig : ByteArray) : Bool :=
  let modulus := Bytes.toNat n
  let k := PublicKey.rsaSize n
  let s := Bytes.toNat sig
  62 ≤ k && sig.size == k && s < modulus
    && Bytes.ofNat k (powMod s (Bytes.toNat e) modulus) == encode msg k

end Rsa

end Lanes
