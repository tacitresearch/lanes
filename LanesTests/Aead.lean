/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Lib.Crypto.Aead
import LanesTests.Crypto

/-!
ChaCha20-Poly1305 against RFC 8439's vectors, on OpenSSL's and on the Lean reference, and the
two compared on random inputs of every length around a block. AES-256-GCM, which has no
reference, against the test cases of the GCM specification and for its properties.
-/

namespace LanesTests.Aead

open Lanes
open LanesTests.Crypto (noise inputs)

def unhex (s : String) : ByteArray := (Bytes.unhex? s).getD .empty

def key (cipher : Aead.Cipher) (hex : String) : Option (Aead.Key cipher) := Aead.Key.ofBytes? (unhex hex)

def nonce (hex : String) : Option Aead.Nonce := Aead.Nonce.ofBytes? (unhex hex)

def sunscreen : ByteArray :=
  ("Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the "
    ++ "future, sunscreen would be it.").toUTF8

def sunscreenSealed : String :=
  "d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d63dbea45e8ca9671282fafb69da92728b"
    ++ "1a71de0a9e060b2905d6a5b67ecd3b3692ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b"
    ++ "4831d7bc3ff4def08e4b7a9de576d26586cec64b6116" ++ "1ae10b594f09e26a7e902ecbd0600691"

def chaChaTests : List (String × Bool) :=
  let k := "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"
  let n := "070000004041424344454647"
  let ad := unhex "50515253c0c1c2c3c4c5c6c7"
  [ ("chacha20: RFC 8439 §2.3.2's block",
      Bytes.hex (ChaCha20Poly1305.block (unhex "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f")
          (unhex "000000090000004a00000000") 1)
        == "10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4e"
          ++ "d2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e"),
    ("poly1305: RFC 8439 §2.5.2's tag",
      Bytes.hex (ChaCha20Poly1305.poly1305
          (unhex "85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b")
          "Cryptographic Forum Research Group".toUTF8)
        == "a8061dc1305136c6c22b8baf0c0127a9"),
    ("chacha20-poly1305: RFC 8439 §2.8.2, encrypted and decrypted",
      (do let k ← key .chaCha20Poly1305 k
          let n ← nonce n
          pure (Bytes.hex (Aead.encrypt k n ad sunscreen) == sunscreenSealed
            && Aead.decrypt k n ad (unhex sunscreenSealed) == some sunscreen)) == some true),
    ("chacha20-poly1305 reference: RFC 8439 §2.8.2, encrypted and decrypted",
      Bytes.hex (ChaCha20Poly1305.encryptReference (unhex k) (unhex n) ad sunscreen) == sunscreenSealed
        && ChaCha20Poly1305.decryptReference (unhex k) (unhex n) ad (unhex sunscreenSealed)
          == some sunscreen) ]

/-- The test cases of McGrew and Viega's GCM specification with a 256-bit key and a 96-bit IV:
key, IV, associated data, plaintext, then ciphertext and tag. -/
def gcmVectors : List (String × String × String × String × String × String) :=
  let k := "feffe9928665731c6d6a8f9467308308feffe9928665731c6d6a8f9467308308"
  [ ("13", String.join (List.replicate 32 "00"), "000000000000000000000000", "", "",
      "530f8afbc74536b9a963b4f1c4cb738b"),
    ("14", String.join (List.replicate 32 "00"), "000000000000000000000000", "",
      "00000000000000000000000000000000",
      "cea7403d4d606b6e074ec5d3baf39d18" ++ "d0d1c8a799996bf0265b98b5d48ab919"),
    ("16", k, "cafebabefacedbaddecaf888", "feedfacedeadbeeffeedfacedeadbeefabaddad2",
      "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72"
        ++ "1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39",
      "522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa"
        ++ "8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662"
        ++ "76fc6ece0f4e1768cddf8853bb2d551b") ]

def gcmTests : List (String × Bool) :=
  gcmVectors.map fun (name, k, n, ad, msg, sealed) =>
    (s!"aes-256-gcm: the GCM specification's test case {name}, encrypted and decrypted",
      (do let k ← key .aes256Gcm k
          let n ← nonce n
          let out ← Aead.encrypt? k n (unhex ad) (unhex msg)
          pure (Bytes.hex out == sealed
            && Aead.decrypt k n (unhex ad) (unhex sealed) == some (unhex msg))) == some true)

structure Input (cipher : Aead.Cipher) where
  key : Aead.Key cipher
  nonce : Aead.Nonce
  ad : ByteArray
  msg : ByteArray

/-- A random key, nonce and associated data for each message of `inputs`: every length to 300,
then 500 to 1000 bytes. -/
def generated (cipher : Aead.Cipher) (seed : Nat) : List (Input cipher) :=
  ((inputs seed 500 1000 300).zip (inputs (seed + 1) 801 80 0)).filterMap fun (msg, ad) =>
    let (k, gen) := noise 32 (mkStdGen (seed + msg.size + 7 * ad.size))
    let (n, _) := noise 12 gen
    (Aead.Key.ofBytes? k).bind fun key => (Aead.Nonce.ofBytes? n).map fun nonce => ⟨key, nonce, ad, msg⟩

def flip (bytes : ByteArray) (i : Nat) : ByteArray := bytes.set! i (bytes[i]! ^^^ 1)

/-- What every cipher must do with an input: decrypt what it encrypted, 16 bytes longer, and
nothing after a change to the key, the nonce, the associated data, the ciphertext or the tag. -/
def holds {cipher : Aead.Cipher} (i : Input cipher) : Bool :=
  match Aead.encrypt? i.key i.nonce i.ad i.msg with
  | none => false
  | some sealed =>
    let other : Option Bool := do
      let key : Aead.Key cipher ← Aead.Key.ofBytes? (flip i.key.bytes 31)
      let nonce ← Aead.Nonce.ofBytes? (flip i.nonce.bytes 0)
      pure (Aead.decrypt key i.nonce i.ad sealed == none && Aead.decrypt i.key nonce i.ad sealed == none)
    sealed.size == i.msg.size + 16 && Aead.decrypt i.key i.nonce i.ad sealed == some i.msg
      && other == some true
      && Aead.decrypt i.key i.nonce (i.ad.push 0) sealed == none
      && Aead.decrypt i.key i.nonce i.ad (flip sealed 0) == none
      && Aead.decrypt i.key i.nonce i.ad (flip sealed (sealed.size - 1)) == none
      && Aead.decrypt i.key i.nonce i.ad (sealed.extract 0 (sealed.size - 1)) == none

def generatedTests : List (String × Bool) :=
  let chaCha := generated .chaCha20Poly1305 11
  let aes := generated .aes256Gcm 13
  [ ("openssl: chacha20-poly1305 equals the reference on 801 messages of every length to 300 and to 1000",
      chaCha.length == 801 && chaCha.all fun i =>
        Aead.encrypt i.key i.nonce i.ad i.msg
          == ChaCha20Poly1305.encryptReference i.key.bytes i.nonce.bytes i.ad i.msg),
    ("chacha20-poly1305: each decrypts, and not after a change to any part",
      chaCha.all holds),
    ("aes-256-gcm: 801 messages each decrypt, and not after a change to any part",
      aes.length == 801 && aes.all holds),
    ("aead: nothing shorter than a tag decrypts",
      (aes.head?.map fun i => (List.range 16).all fun n =>
        Aead.decrypt i.key i.nonce i.ad ⟨Array.replicate n 0⟩ == none) == some true
      && (chaCha.head?.map fun i => (List.range 16).all fun n =>
        Aead.decrypt i.key i.nonce i.ad ⟨Array.replicate n 0⟩ == none
          && ChaCha20Poly1305.decryptReference i.key.bytes i.nonce.bytes i.ad ⟨Array.replicate n 0⟩
            == none) == some true),
    ("aead: a key or a nonce of another length is no key and no nonce",
      (Aead.Key.ofBytes? (cipher := .aes256Gcm) ⟨Array.replicate 16 0⟩).isNone
        && (Aead.Key.ofBytes? (cipher := .chaCha20Poly1305) ⟨Array.replicate 33 0⟩).isNone
        && (Aead.Nonce.ofBytes? ⟨Array.replicate 8 0⟩).isNone
        && (Aead.Nonce.ofBytes? ⟨Array.replicate 16 0⟩).isNone),
    ("aead: encrypt? succeeds for AES-256-GCM and matches encrypt for ChaCha20-Poly1305",
      (aes.head?.map fun i => (Aead.encrypt? i.key i.nonce i.ad i.msg).isSome)
        == some true
      && (chaCha.head?.map fun i => Aead.encrypt? i.key i.nonce i.ad i.msg == some (Aead.encrypt i.key i.nonce i.ad i.msg))
        == some true) ]

def tests : List (String × Bool) := chaChaTests ++ gcmTests ++ generatedTests

end LanesTests.Aead
