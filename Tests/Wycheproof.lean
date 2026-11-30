/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Lib.Crypto.Aead
import Lanes.Lib.Crypto.Ed25519
import Lanes.Lib.Crypto.Hkdf
import Lanes.Lib.Crypto.P256
import Lanes.Lib.Crypto.X25519

/-!
Project Wycheproof's vectors, as `scripts/wycheproof.py` wrote them to `oracles/wycheproof/`,
against the bindings of `Lanes/Lib/Crypto/`. Each test names how many vectors it ran and how
many its types refuse, and fails on another number.
-/

namespace Tests.Wycheproof

open Lanes

structure Case where
  group : Json
  test : Json

def cases (file : String) : List Case :=
  match Json.parse file with
  | .ok doc => ((doc.getObjValD "testGroups").getArr?.toOption.getD #[]).toList.flatMap fun group =>
    ((group.getObjValD "tests").getArr?.toOption.getD #[]).toList.map (⟨group, ·⟩)
  | .error _ => []

def hex? (j : Json) : Option ByteArray := j.getStr?.toOption.bind Bytes.unhex?

def Case.bytes? (c : Case) (key : String) : Option ByteArray := hex? (c.test.getObjValD key)

def Case.is (c : Case) (result : String) : Bool := c.test.getObjValD "result" == .str result

def Case.flagged (c : Case) (flag : String) : Bool :=
  ((c.test.getObjValD "flags").getArr?.toOption.getD #[]).contains (.str flag)

structure Tally where
  agreed : Nat := 0
  differed : Nat := 0
  /-- Vectors whose key, nonce or length the types do not hold. -/
  refused : Nat := 0
  deriving DecidableEq, Repr

def tally (cases : List Case) (verdict : Case → Option Bool) : Tally :=
  cases.foldl (init := {}) fun t c =>
    match verdict c with
    | some true => { t with agreed := t.agreed + 1 }
    | some false => { t with differed := t.differed + 1 }
    | none => { t with refused := t.refused + 1 }

/-- A valid vector encrypts to its ciphertext and tag and decrypts back; an invalid one does
not decrypt. -/
def sealed (encrypt : ByteArray → ByteArray → ByteArray) (decrypt : ByteArray → ByteArray → Option ByteArray)
    (c : Case) : Option Bool := do
  let ad ← c.bytes? "aad"
  let msg ← c.bytes? "msg"
  let sealed := (← c.bytes? "ct") ++ (← c.bytes? "tag")
  if c.is "valid" then encrypt ad msg == sealed && decrypt ad sealed == some msg
  else decrypt ad sealed == none

def aead (cipher : Aead.Cipher) (c : Case) : Option Bool := do
  let key : Aead.Key cipher ← (c.bytes? "key").bind Aead.Key.ofBytes?
  let nonce ← (c.bytes? "iv").bind Aead.Nonce.ofBytes?
  sealed (Aead.encrypt key nonce) (Aead.decrypt key nonce) c

def chaChaReference (c : Case) : Option Bool := do
  let key ← (c.bytes? "key").filter (·.size == 32)
  let nonce ← (c.bytes? "iv").filter (·.size == 12)
  sealed (ChaCha20Poly1305.encryptReference key nonce) (ChaCha20Poly1305.decryptReference key nonce) c

def ed25519 (c : Case) : Option Bool := do
  let key ← (hex? ((c.group.getObjValD "publicKey").getObjValD "pk")).bind Ed25519.PublicKey.ofBytes?
  key.verifies (← c.bytes? "msg") (← c.bytes? "sig") == !c.is "invalid"

def x25519 (c : Case) : Option Bool := do
  let key ← (c.bytes? "private").bind X25519.SecretKey.ofBytes?
  let peer ← (c.bytes? "public").bind X25519.PublicKey.ofBytes?
  let shared ← c.bytes? "shared"
  key.shared peer == if c.flagged "ZeroSharedSecret" then none else some shared

/-- A valid vector's keys give its secret. A key of another vector that the types take is a
difference. Wycheproof writes a secret key as a number, in as many bytes as it likes. -/
def p256 (c : Case) : Option Bool := do
  let secret ← (c.bytes? "private").map Bytes.toNat
  let key ← if secret < 2 ^ 256 then P256.SecretKey.ofBytes? (Bytes.ofNat 32 secret) else none
  let peer ← (c.bytes? "public").bind P256.PublicKey.ofBytes?
  if c.is "valid" then key.shared peer == (← c.bytes? "shared") else some false

def hkdf (c : Case) : Option Bool := do
  let size ← (c.test.getObjValD "size").getNat?.toOption
  let okm ← c.bytes? "okm"
  if h : size ≤ Hkdf.bytes_max then
    Hkdf.derive (← c.bytes? "salt") (← c.bytes? "ikm") (← c.bytes? "info") size h == okm
      && c.is "valid"
  else if c.is "invalid" then none else some false

def aesGcm : List Case := cases (include_str "../oracles/wycheproof/aes_gcm_test.json")
def chaCha : List Case := cases (include_str "../oracles/wycheproof/chacha20_poly1305_test.json")
def eddsa : List Case := cases (include_str "../oracles/wycheproof/ed25519_test.json")
def xdh : List Case := cases (include_str "../oracles/wycheproof/x25519_test.json")
def ecdhP256 : List Case := cases (include_str "../oracles/wycheproof/ecdh_secp256r1_ecpoint_test.json")
def hkdfSha256 : List Case := cases (include_str "../oracles/wycheproof/hkdf_sha256_test.json")

def tests : List (String × Bool) :=
  [ ("wycheproof: AES-256-GCM, 39 valid and 27 with a modified tag; 250 of another key or nonce size",
      tally aesGcm (aead .aes256Gcm) == { agreed := 66, refused := 250 }),
    ("wycheproof: ChaCha20-Poly1305, 256 valid and 60 with a modified tag; 9 of another nonce size",
      tally chaCha (aead .chaCha20Poly1305) == { agreed := 316, refused := 9 }),
    ("wycheproof: ChaCha20-Poly1305's reference, the same 316",
      tally chaCha chaChaReference == { agreed := 316, refused := 9 }),
    ("wycheproof: Ed25519, 117 valid, 64 invalid and 29 acceptable, keys of small or mixed order, which verify",
      tally eddsa ed25519 == { agreed := 210 }
        && (eddsa.filter (·.is "acceptable")).length == 29),
    ("wycheproof: X25519, 264 valid and 254 acceptable, of which the 31 of an all-zero secret are refused",
      tally xdh x25519 == { agreed := 518 }
        && (xdh.filter (·.flagged "ZeroSharedSecret")).length == 31),
    ("wycheproof: ECDH on P-256, 330 valid; the type refuses the 16 points off the curve, the 8 compressed and the empty one",
      tally ecdhP256 p256 == { agreed := 330, refused := 25 }
        && (ecdhP256.filter fun c => c.flagged "InvalidCurveAttack"
              && (c.bytes? "public").map (·.size) == some 65).length == 16
        && (ecdhP256.filter (·.flagged "CompressedPoint")).length == 8),
    ("wycheproof: HKDF-SHA-256, 83 valid; the type refuses the 3 longer than 255 hashes",
      tally hkdfSha256 hkdf == { agreed := 83, refused := 3 }) ]

end Tests.Wycheproof
