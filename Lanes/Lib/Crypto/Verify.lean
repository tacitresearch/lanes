/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Crypto.PublicKey

/-!
A signature checked under a public key, by OpenSSL's libcrypto (`native/verify.c`): the copy
Lean's toolchain ships, as the TLS client uses. Everything but the arithmetic is decided in
`Lanes/Lib/Crypto/PublicKey.lean`: the key's DER, the signature's, and the size a signature must
have; RSA's arithmetic has a Lean reference there too, `Rsa.verifyReference`, which
`LanesTests/Signature.lean` compares with this.
-/

@[expose] public section

namespace Lanes

@[extern "lanes_verify_sha256"]
private opaque verifySpki (spki msg sig : @& ByteArray) : Bool

@[extern "lanes_verify_pss_sha256"]
private opaque verifyPssSpki (spki msg sig : @& ByteArray) : Bool

@[extern "lanes_verify_ed25519"]
private opaque verifyEd25519Spki (spki msg sig : @& ByteArray) : Bool

/-- Whether `sig` signs `msg` under `key`: RSASSA-PKCS1-v1_5 with SHA-256 under an RSA key,
ECDSA with SHA-256 under a P-256 key (`r ‖ s` as JWS writes it), or Ed25519 under an Ed25519 key. -/
@[no_expose]
def PublicKey.verifies (key : PublicKey) (msg sig : ByteArray) : Bool :=
  if !key.valid then false
  else
    match key.derSignature sig with
    | some der =>
      match key with
      | .ed25519 _ => verifyEd25519Spki key.spki msg der
      | .rsa .. | .p256 .. => verifySpki key.spki msg der
    | none => false

/-- Whether `sig` signs `msg` under an RSA key with RSASSA-PSS, SHA-256, MGF1-SHA256, and a
32-byte salt (RFC 7518 §3.5, PS256). Always `false` for non-RSA keys. -/
@[no_expose]
def PublicKey.verifiesPss (key : PublicKey) (msg sig : ByteArray) : Bool :=
  match key with
  | .rsa .. =>
    if !key.valid then false
    else
      match key.derSignature sig with
      | some der => verifyPssSpki key.spki msg der
      | none => false
  | .p256 .. | .ed25519 _ => false

end Lanes
