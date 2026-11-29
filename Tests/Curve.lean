/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Lib.Crypto.Ed25519
import Lanes.Lib.Crypto.X25519
import Tests.Crypto

/-!
Ed25519 against RFC 8032's test vectors and X25519 against RFC 7748's, its thousand chained
multiplications included; then their properties on random keys. Neither has a Lean reference.
-/

namespace Tests.Curve

open Lanes
open Tests.Crypto (noise inputs)

def unhex (s : String) : ByteArray := (Bytes.unhex? s).getD .empty

/-- RFC 8032 §7.1: secret key, public key, message, signature. -/
def ed25519Vectors : List (String × String × String × ByteArray × String) :=
  [ ("test 1, the empty message",
      "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
      "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a", .empty,
      "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
        ++ "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"),
    ("test 2, one byte",
      "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
      "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c", unhex "72",
      "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
        ++ "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"),
    ("test 3, two bytes",
      "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
      "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025", unhex "af82",
      "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac"
        ++ "18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a"),
    ("test SHA(abc)",
      "833fe62409237b9d62ec77587520911e9a759cec1d19755b7da901b96dca3d42",
      "ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf",
      Sha512.hash "abc".toUTF8,
      "dc2a4459e7369633a52b1bf277839a00201009a3efbf3ecb69bea2186c26b589"
        ++ "09351fc9ac90b3ecfdfbc7c66431e0303dca179c138ac17ad9bef1177331a704") ]

def ed25519VectorTests : List (String × Bool) :=
  ed25519Vectors.map fun (name, secret, pub, msg, sig) =>
    (s!"ed25519: RFC 8032 {name}: the public key, the signature, and its check",
      (do let key ← Ed25519.SecretKey.ofBytes? (unhex secret)
          let pub ← Ed25519.PublicKey.ofBytes? (unhex pub)
          pure (key.publicKey == pub && Bytes.hex (key.sign msg) == sig
            && pub.verifies msg (unhex sig))) == some true)

def flip (bytes : ByteArray) (i : Nat) : ByteArray := bytes.set! i (bytes[i]! ^^^ 1)

/-- A signature checks under its key and message, and not after a change to the message, to
either half of the signature, to its length or to the key. -/
def signs (seed msg : ByteArray) : Bool :=
  (do let key ← Ed25519.SecretKey.ofBytes? seed
      let pub := key.publicKey
      let other ← Ed25519.PublicKey.ofBytes? (flip pub.bytes 0)
      let sig := key.sign msg
      pure (sig.size == 64 && pub.bytes.size == 32 && pub.verifies msg sig && sig == key.sign msg
        && !pub.verifies (msg.push 0) sig && !pub.verifies msg (flip sig 0)
        && !pub.verifies msg (flip sig 63) && !pub.verifies msg (sig.extract 0 63)
        && !pub.verifies msg (sig.push 0) && !other.verifies msg sig)) == some true

def ed25519Tests : List (String × Bool) :=
  [ ("ed25519: 301 keys each sign a message of another length, and no changed one checks",
      ((inputs 31 0 0 300).zipIdx.all fun (msg, k) => signs (noise 32 (mkStdGen k)).1 msg)),
    ("ed25519: a key of another length is no key",
      (Ed25519.SecretKey.ofBytes? ⟨Array.replicate 31 0⟩).isNone
        && (Ed25519.PublicKey.ofBytes? ⟨Array.replicate 33 0⟩).isNone) ]

def x25519 (secret pub : ByteArray) : Option ByteArray := do
  (← X25519.SecretKey.ofBytes? secret).shared (← X25519.PublicKey.ofBytes? pub)

/-- RFC 7748 §5.2: the secret after `count` multiplications, each of the last secret as the
scalar by the scalar before it as the point, from the base point for both. -/
def chained : Nat → ByteArray → ByteArray → Option ByteArray
  | 0, k, _ => some k
  | count + 1, k, u => (x25519 k u).bind (chained count · k)

def nine : ByteArray := (ByteArray.mk (Array.replicate 32 0)).set! 0 9

def x25519Tests : List (String × Bool) :=
  let alice := unhex "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a"
  let bob := unhex "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb"
  let alicePublic := unhex "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a"
  let bobPublic := unhex "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f"
  let shared := some (unhex "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742")
  [ ("x25519: RFC 7748 §5.2's first vector",
      x25519 (unhex "a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4")
          (unhex "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c")
        == some (unhex "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552")),
    ("x25519: its second, whose point has its top bit set, which is ignored",
      x25519 (unhex "4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d")
          (unhex "e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493")
        == some (unhex "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957")),
    ("x25519: one multiplication from the base point, and a thousand chained",
      chained 1 nine nine
          == some (unhex "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079")
        && chained 1000 nine nine
          == some (unhex "684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51")),
    ("x25519: RFC 7748 §6.1: both public keys, and the secret from either side",
      ((X25519.SecretKey.ofBytes? alice).map (·.publicKey.bytes)) == some alicePublic
        && ((X25519.SecretKey.ofBytes? bob).map (·.publicKey.bytes)) == some bobPublic
        && x25519 alice bobPublic == shared && x25519 bob alicePublic == shared),
    ("x25519: 200 pairs of keys agree on 32 bytes, from either side",
      (List.range 200).all fun k =>
        let (a, gen) := noise 32 (mkStdGen (k + 41))
        let (b, _) := noise 32 gen
        (do let a ← X25519.SecretKey.ofBytes? a
            let b ← X25519.SecretKey.ofBytes? b
            let ab ← a.shared b.publicKey
            pure (ab.size == 32 && b.shared a.publicKey == some ab)) == some true),
    ("x25519: the point of order one gives no secret",
      x25519 alice ⟨Array.replicate 32 0⟩ == none) ]

def tests : List (String × Bool) := ed25519VectorTests ++ ed25519Tests ++ x25519Tests

end Tests.Curve
