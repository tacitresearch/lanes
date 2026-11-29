/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Lib.Crypto.Hkdf
import Tests.Crypto

/-!
HKDF-SHA-256 against RFC 5869's test cases, on OpenSSL's and on the Lean reference, and the two
compared on random keys and on every length around a hash and at the limit.
-/

namespace Tests.Hkdf

open Lanes
open Tests.Crypto (inputs repeated)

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

def vectorTests : List (String × Bool) :=
  vectors.map fun (name, ikm, salt, info, bytes, prk, okm) =>
    (s!"hkdf: RFC 5869 {name}",
      Bytes.hex (Hkdf.extract salt ikm) == prk
        && Bytes.hex (Hkdf.expandReference (unhex prk) info bytes) == okm
        && if h : 32 ≤ (unhex prk).size ∧ bytes ≤ Hkdf.bytes_max then
            Bytes.hex (Hkdf.expand (unhex prk) info bytes h.1 h.2) == okm
              && Bytes.hex (Hkdf.derive salt ikm info bytes h.2) == okm
          else false)

def agrees (prk info : ByteArray) (bytes : Nat) : Bool :=
  if h : 32 ≤ prk.size ∧ bytes ≤ Hkdf.bytes_max then
    Hkdf.expand prk info bytes h.1 h.2 == Hkdf.expandReference prk info bytes
  else false

def generatedTests : List (String × Bool) :=
  let keys := (inputs 21 200 200 130).map (repeated 3 32 ++ ·)
  let infos := inputs 22 331 300 0
  [ ("openssl: hkdf's expansion equals the reference on 331 keys of every length from 32 to 162, each with an info and a length to 330",
      ((keys.zip infos).zipIdx.all fun ((prk, info), k) => agrees prk info k) && keys.length == 331),
    ("openssl: and at every length to 100, at the limit of 8160 bytes and one below",
      ((List.range 101) ++ [Hkdf.bytes_max - 1, Hkdf.bytes_max]).all (agrees (repeated 7 32) (repeated 9 5))),
    ("hkdf: the length asked is the length given",
      [0, 1, 32, 33, 8160].all fun n => (Hkdf.expandReference (repeated 7 32) .empty n).size == n) ]

def tests : List (String × Bool) := vectorTests ++ generatedTests

end Tests.Hkdf
