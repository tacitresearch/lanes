/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Lib.Crypto.Aead
import Lanes.Lib.Crypto.Hkdf

/-!
Project Wycheproof's vectors, as `scripts/wycheproof.py` wrote them to `oracles/wycheproof/`,
against the bindings of `Lanes/Lib/Crypto/`. Each test names how many vectors it ran and how
many its types refuse, and fails on another number.
-/

namespace LanesTests.Wycheproof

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
def sealed (encrypt : ByteArray → ByteArray → Option ByteArray) (decrypt : ByteArray → ByteArray → Option ByteArray)
    (c : Case) : Option Bool := do
  let ad ← c.bytes? "aad"
  let msg ← c.bytes? "msg"
  let sealed := (← c.bytes? "ct") ++ (← c.bytes? "tag")
  if c.is "valid" then encrypt ad msg == some sealed && decrypt ad sealed == some msg
  else decrypt ad sealed == none

def aead (cipher : Aead.Cipher) (c : Case) : Option Bool := do
  let key : Aead.Key cipher ← (c.bytes? "key").bind Aead.Key.ofBytes?
  let nonce ← (c.bytes? "iv").bind Aead.Nonce.ofBytes?
  sealed (Aead.encrypt? key nonce) (Aead.decrypt key nonce) c

def chaChaReference (c : Case) : Option Bool := do
  let key ← (c.bytes? "key").filter (·.size == 32)
  let nonce ← (c.bytes? "iv").filter (·.size == 12)
  sealed (fun ad msg => some (ChaCha20Poly1305.encryptReference key nonce ad msg))
    (ChaCha20Poly1305.decryptReference key nonce) c

def hkdf (c : Case) : Option Bool := do
  let size ← (c.test.getObjValD "size").getNat?.toOption
  let okm ← c.bytes? "okm"
  if h : size ≤ Hkdf.bytes_max then
    Hkdf.derive (← c.bytes? "salt") (← c.bytes? "ikm") (← c.bytes? "info") size h == okm
      && c.is "valid"
  else if c.is "invalid" then none else some false

def aesGcm : List Case := cases (include_str "../oracles/wycheproof/aes_gcm_test.json")
def chaCha : List Case := cases (include_str "../oracles/wycheproof/chacha20_poly1305_test.json")
def hkdfSha256 : List Case := cases (include_str "../oracles/wycheproof/hkdf_sha256_test.json")

def tests : List (String × Bool) :=
  [ ("wycheproof: AES-256-GCM, 39 valid and 27 with a modified tag; 250 of another key or nonce size",
      tally aesGcm (aead .aes256Gcm) == { agreed := 66, refused := 250 }),
    ("wycheproof: ChaCha20-Poly1305, 256 valid and 60 with a modified tag; 9 of another nonce size",
      tally chaCha (aead .chaCha20Poly1305) == { agreed := 316, refused := 9 }),
    ("wycheproof: ChaCha20-Poly1305's reference, the same 316",
      tally chaCha chaChaReference == { agreed := 316, refused := 9 }),
    ("wycheproof: HKDF-SHA-256, 83 valid; the type refuses the 3 longer than 255 hashes",
      tally hkdfSha256 hkdf == { agreed := 83, refused := 3 }) ]

end LanesTests.Wycheproof
