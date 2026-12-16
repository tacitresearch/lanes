/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Crypto.ChaCha20Poly1305
import Lanes.Lib.Crypto.Native

/-!
Authenticated encryption with associated data (RFC 5116) by OpenSSL's libcrypto
(`native/aead.c`): AES-256-GCM and ChaCha20-Poly1305, each with a 32-byte key, a 12-byte nonce
and a 16-byte tag after the ciphertext. ChaCha20-Poly1305 has its Lean reference as its body
(`Lanes/Lib/Crypto/ChaCha20Poly1305.lean`); AES-256-GCM has none.

A nonce used twice under one key gives away the two messages' difference and lets tags be
forged: the types do not prevent it.
-/

@[expose] public section

namespace Lanes.Aead

inductive Cipher where
  | aes256Gcm
  | chaCha20Poly1305
  deriving DecidableEq, Repr

/-- A key of one cipher, so that no key is used under two. -/
structure Key (cipher : Cipher) where
  bytes : ByteArray
  size_eq : bytes.size = 32

structure Nonce where
  bytes : ByteArray
  size_eq : bytes.size = 12

def Key.ofBytes? {cipher : Cipher} (bytes : ByteArray) : Option (Key cipher) :=
  if h : bytes.size = 32 then some ⟨bytes, h⟩ else none

def Nonce.ofBytes? (bytes : ByteArray) : Option Nonce :=
  if h : bytes.size = 12 then some ⟨bytes, h⟩ else none

@[extern "lanes_aes_256_gcm_seal"]
private opaque aesEncryptNative (key nonce ad msg : @& ByteArray) : Option ByteArray

@[extern "lanes_aes_256_gcm_open"]
private opaque aesDecrypt (key nonce ad sealed : @& ByteArray) : Option ByteArray

@[extern "lanes_chacha20_poly1305_seal"]
private opaque chaChaEncryptNative (key nonce ad msg : @& ByteArray) : Option ByteArray

private def chaChaEncryptImpl (key nonce ad msg : ByteArray) : ByteArray :=
  match chaChaEncryptNative key nonce ad msg with
  | some out => out
  | none => cryptoFatal "Lanes.Aead.encrypt: OpenSSL ChaCha20-Poly1305 seal failed"

@[implemented_by chaChaEncryptImpl]
private def chaChaEncrypt (key nonce ad msg : ByteArray) : ByteArray :=
  ChaCha20Poly1305.encryptReference key nonce ad msg

@[extern "lanes_chacha20_poly1305_open"]
private def chaChaDecrypt (key nonce ad sealed : @& ByteArray) : Option ByteArray :=
  ChaCha20Poly1305.decryptReference key nonce ad sealed

/-- The ciphertext of `msg`, as long as it, then the tag over it and `ad`; `none` if OpenSSL
cannot seal `msg` (fails closed for both AES-256-GCM and ChaCha20-Poly1305). -/
@[no_expose]
def encrypt? {cipher : Cipher} (key : Key cipher) (nonce : Nonce) (ad msg : ByteArray) :
    Option ByteArray :=
  match cipher with
  | .aes256Gcm => aesEncryptNative key.bytes nonce.bytes ad msg
  | .chaCha20Poly1305 => chaChaEncryptNative key.bytes nonce.bytes ad msg

/-- The ciphertext of `msg`, as long as it, then the tag over it and `ad`. Restricted to
ChaCha20-Poly1305, which has a total proved Lean reference (aborts fail-closed if OpenSSL cannot
seal, rather than running the timing-unsafe Lean reference); AES-256-GCM must use `encrypt?` and
fail closed on `none`. -/
@[no_expose]
def encrypt (key : Key .chaCha20Poly1305) (nonce : Nonce) (ad msg : ByteArray) : ByteArray :=
  chaChaEncrypt key.bytes nonce.bytes ad msg

/-- The message `sealed` holds, if its tag is the one of its ciphertext and `ad` under the key
and the nonce. -/
@[no_expose]
def decrypt {cipher : Cipher} (key : Key cipher) (nonce : Nonce) (ad sealed : ByteArray) :
    Option ByteArray :=
  match cipher with
  | .aes256Gcm => aesDecrypt key.bytes nonce.bytes ad sealed
  | .chaCha20Poly1305 => chaChaDecrypt key.bytes nonce.bytes ad sealed

/-- ChaCha20-Poly1305 decrypts what it encrypted, under the same key, nonce and associated
data. -/
theorem decrypt_encrypt (key : Key .chaCha20Poly1305) (nonce : Nonce) (ad msg : ByteArray) :
    decrypt key nonce ad (encrypt key nonce ad msg) = some msg := by
  simp only [decrypt, encrypt, chaChaDecrypt, chaChaEncrypt]
  exact ChaCha20Poly1305.decryptReference_encryptReference ..

theorem size_encrypt (key : Key .chaCha20Poly1305) (nonce : Nonce) (ad msg : ByteArray) :
    (encrypt key nonce ad msg).size = msg.size + 16 := by
  simp only [encrypt, chaChaEncrypt]
  exact ChaCha20Poly1305.size_encryptReference ..

end Lanes.Aead
