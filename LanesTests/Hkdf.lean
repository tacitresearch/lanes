/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Lib.Crypto.Hkdf
import LanesTests.Crypto

/-!
HKDF-SHA-256 against RFC 5869's test cases, and its lengths around a hash and at the limit, where
the digests are of what RFC 5869 §2.3 written over Python's `hmac` and `hashlib` gives.
`LanesTests/Wycheproof.lean` has the vectors at the limit and past it.
-/

namespace LanesTests.Hkdf

open Lanes
open LanesTests.Crypto (repeated)

def unhex (s : String) : ByteArray := (Bytes.unhex? s).getD .empty

def counting (first count : Nat) : ByteArray := ⟨(Array.range count).map fun k => (first + k).toUInt8⟩

/-- RFC 5869 Appendix A, the cases with SHA-256: keying material, salt, info, length, then the
pseudorandom key and the output. -/
def vectors : List (String × ByteArray × ByteArray × ByteArray × Nat × String × String) :=
  [ ("A.1", repeated 0x0b 22, counting 0 13, counting 0xf0 10, 42,
      "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5",
      "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865"),
    ("A.2, longer inputs and output", counting 0 80, counting 0x60 80, counting 0xb0 80, 82,
      "06a6b88c5853361a06104c9ceb35b45cef760014904671014a193f40c15fc244",
      "b11e398dc80327a1c8e7f78c596a49344f012eda2d4efad8a050cc4c19afa97c59045a99cac7827271cb41c65e"
        ++ "590e09da3275600c2f09b8367793a9aca3db71cc30c58179ec3e87c14c01d5c1f3434f1d87"),
    ("A.3, no salt and no info", repeated 0x0b 22, .empty, .empty, 42,
      "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04",
      "8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d9d201395faa4b61a96c8") ]

def expand? (prk info : ByteArray) (bytes : Nat) : Option ByteArray :=
  if h : 32 ≤ prk.size ∧ bytes ≤ Hkdf.bytes_max then some (Hkdf.expand prk info bytes h.1 h.2)
  else none

def vectorTests : List (String × Bool) :=
  vectors.map fun (name, ikm, salt, info, bytes, prk, okm) =>
    (s!"hkdf: RFC 5869 {name}",
      Bytes.hex (Hkdf.extract salt ikm) == prk
        && (expand? (unhex prk) info bytes).map Bytes.hex == some okm
        && if h : bytes ≤ Hkdf.bytes_max then Bytes.hex (Hkdf.derive salt ikm info bytes h) == okm
          else false)

def tests : List (String × Bool) :=
  let whole := expand? (repeated 7 32) (repeated 9 5) Hkdf.bytes_max
  vectorTests ++
  [ ("hkdf: each length to 100, and 8159 and the limit of 8160 bytes, gives that many, the first of the limit's",
      ((List.range 101) ++ [Hkdf.bytes_max - 1, Hkdf.bytes_max]).all fun n =>
        (expand? (repeated 7 32) (repeated 9 5) n) == whole.map (·.extract 0 n)
          && (whole.map (·.size)) == some Hkdf.bytes_max),
    ("hkdf: 8160 bytes, and 8159 from RFC 5869 A.1's inputs, have the SHA-256 that Python's hmac gives theirs",
      (whole.map fun out => Bytes.hex (Sha256.hash out))
          == some "b75f21e8a97e1a951ed0d5d395c1c55ec641d4ee8055216e47a14305eba7a38a"
        && Bytes.hex (Sha256.hash (Hkdf.derive (counting 0 13) (repeated 0x0b 22) (counting 0xf0 10)
            (Hkdf.bytes_max - 1) (by decide)))
          == "5e11b236dadf5e72c4369876f689119ef10b07d82a27e224d6201a8ebec862f8") ]

end LanesTests.Hkdf
