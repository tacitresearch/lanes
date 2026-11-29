/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Crypto.Sha512
public import Lanes.Lib.Crypto.Native
public import Lanes.Lib.Encoding.Der

/-!
What channel binding of type `tls-server-end-point` (RFC 5929 §4.1) binds to: the hash of the
server's certificate, as DER, with the hash function of the certificate's signature algorithm,
or SHA-256 when that is MD5 or SHA-1. The algorithm is read from the certificate's outer
`signatureAlgorithm` (RFC 5280 §4.1.1.2), and a certificate that is not DER has none. An algorithm whose
hash is not one of SHA-256, SHA-384 and SHA-512 (RSASSA-PSS, whose hash is in its parameters,
Ed25519, which has none, SHA-224) gives no binding, as libpq gives none.
-/

@[expose] public section

namespace Lanes.Certificate

inductive Hash where
  | sha256
  | sha384
  | sha512
  deriving DecidableEq, Repr

def Hash.apply : Hash → ByteArray → ByteArray
  | .sha256 => Sha256.hash
  | .sha384 => Sha512.hash384
  | .sha512 => Sha512.hash

def maxOidBytes : Nat := 32

/-- The object identifier of a certificate's `signatureAlgorithm`, of at most `maxOidBytes` bytes. -/
def signatureAlgorithm (der : ByteArray) : Option (List Nat) := do
  let [tbs, algorithm, _] ← (Der.read? der).bind Der.sequence? | none
  let _ ← Der.sequence? tbs
  let oid :: _ ← Der.sequence? algorithm | none
  let content ← Der.prim? .oid oid
  if content.length ≤ maxOidBytes then Der.oid? oid else none

/-- `1.2.840.113549.1.1`, PKCS #1. -/
def pkcs1 : List Nat := [1, 2, 840, 113549, 1, 1]

/-- `1.2.840.10045.4`, ECDSA's signatures. -/
def ecdsa : List Nat := [1, 2, 840, 10045, 4]

/-- The hash RFC 5929 says to use for a signature algorithm: MD5 and SHA-1 become SHA-256. -/
def hashOf (oid : List Nat) : Option Hash :=
  if oid = pkcs1 ++ [4] ∨ oid = pkcs1 ++ [5] ∨ oid = pkcs1 ++ [11] then some .sha256
  else if oid = pkcs1 ++ [12] then some .sha384
  else if oid = pkcs1 ++ [13] then some .sha512
  else if oid = ecdsa ++ [1] ∨ oid = ecdsa ++ [3, 2] then some .sha256
  else if oid = ecdsa ++ [3, 3] then some .sha384
  else if oid = ecdsa ++ [3, 4] then some .sha512
  else none

/-- The channel binding data of `tls-server-end-point` for the certificate `der`. -/
def endPoint (der : ByteArray) : Option ByteArray := do
  let hash ← (signatureAlgorithm der).bind hashOf
  pure (hash.apply der)

end Lanes.Certificate
