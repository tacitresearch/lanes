/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Crypto.Hmac

/-!
ChaCha20-Poly1305 (RFC 8439) in pure Lean: the reference for OpenSSL's, which programs use
(`Lanes/Lib/Crypto/Aead.lean`) and `LanesTests/Aead.lean` compares with it. Its time depends on the
key, so it is not for a program to run.
-/

@[expose] public section

namespace Lanes.ChaCha20Poly1305

private def le32 (b : ByteArray) (i : Nat) : UInt32 :=
  (b[i]?.getD 0).toUInt32 ||| (b[i + 1]?.getD 0).toUInt32 <<< 8
    ||| (b[i + 2]?.getD 0).toUInt32 <<< 16 ||| (b[i + 3]?.getD 0).toUInt32 <<< 24

private def rotl (x n : UInt32) : UInt32 := x <<< n ||| x >>> (32 - n)

@[no_expose] def quarter (s : Vector UInt32 16) (a b c d : Fin 16) : Vector UInt32 16 :=
  let s := s.set a (s[a] + s[b])
  let s := s.set d (rotl (s[d] ^^^ s[a]) 16)
  let s := s.set c (s[c] + s[d])
  let s := s.set b (rotl (s[b] ^^^ s[c]) 12)
  let s := s.set a (s[a] + s[b])
  let s := s.set d (rotl (s[d] ^^^ s[a]) 8)
  let s := s.set c (s[c] + s[d])
  s.set b (rotl (s[b] ^^^ s[c]) 7)

private def doubleRound (s : Vector UInt32 16) : Vector UInt32 16 :=
  let s := quarter (quarter (quarter (quarter s 0 4 8 12) 1 5 9 13) 2 6 10 14) 3 7 11 15
  quarter (quarter (quarter (quarter s 0 5 10 15) 1 6 11 12) 2 7 8 13) 3 4 9 14

/-- RFC 8439 §2.3: the 64 bytes of the block numbered `counter`. -/
@[no_expose] def block (key nonce : ByteArray) (counter : UInt32) : ByteArray :=
  let start : Vector UInt32 16 :=
    #v[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
      le32 key 0, le32 key 4, le32 key 8, le32 key 12,
      le32 key 16, le32 key 20, le32 key 24, le32 key 28,
      counter, le32 nonce 0, le32 nonce 4, le32 nonce 8]
  let words := Vector.zipWith (· + ·) (Nat.repeat doubleRound 10 start) start
  ⟨Array.ofFn fun (i : Fin 64) => (words[i.val / 4] >>> (8 * (i.val % 4)).toUInt32).toUInt8⟩

/-- At least `bytes` bytes of the blocks from `counter` on. -/
private def keystream (key nonce : ByteArray) (counter bytes : Nat) : ByteArray :=
  (List.range ((bytes + 63) / 64)).foldl
    (fun acc k => acc ++ block key nonce (counter + k).toUInt32) .empty

private def xor (data stream : ByteArray) : ByteArray :=
  ⟨Array.ofFn fun (i : Fin data.size) => data[i] ^^^ stream[i.val]?.getD 0⟩

private def littleEndian (b : ByteArray) : Nat := b.data.foldr (fun x acc => acc * 256 + x.toNat) 0

private def bytesOf (count n : Nat) : ByteArray := ⟨Array.ofFn fun (i : Fin count) => (n >>> (8 * i.val)).toUInt8⟩

/-- RFC 8439 §2.5: the 16-byte tag of `msg` under a 32-byte one-time key. -/
@[no_expose] def poly1305 (key msg : ByteArray) : ByteArray :=
  let r := littleEndian (key.extract 0 16) &&& 0x0ffffffc0ffffffc0ffffffc0fffffff
  let acc := (List.range ((msg.size + 15) / 16)).foldl (init := 0) fun acc k =>
    let piece := msg.extract (16 * k) (16 * k + 16)
    (acc + littleEndian piece + 2 ^ (8 * piece.size)) * r % (2 ^ 130 - 5)
  bytesOf 16 (acc + littleEndian (key.extract 16 32))

private def pad16 (bytes : ByteArray) : ByteArray := bytes ++ bytesOf ((16 - bytes.size % 16) % 16) 0

/-- RFC 8439 §2.8: the tag of a ciphertext and its associated data. -/
private def tag (key nonce ad ciphertext : ByteArray) : ByteArray :=
  poly1305 ((block key nonce 0).extract 0 32)
    (pad16 ad ++ pad16 ciphertext ++ bytesOf 8 ad.size ++ bytesOf 8 ciphertext.size)

@[no_expose] def encryptReference (key nonce ad msg : ByteArray) : ByteArray :=
  let ciphertext := xor msg (keystream key nonce 1 msg.size)
  ciphertext ++ tag key nonce ad ciphertext

@[no_expose] def decryptReference (key nonce ad sealed : ByteArray) : Option ByteArray :=
  let ciphertext := sealed.extract 0 (sealed.size - 16)
  if Bytes.sameReference (sealed.extract (sealed.size - 16) sealed.size) (tag key nonce ad ciphertext)
  then some (xor ciphertext (keystream key nonce 1 ciphertext.size))
  else none

private theorem size_xor (data stream : ByteArray) : (xor data stream).size = data.size :=
  Array.size_ofFn

private theorem getElem_xor (data stream : ByteArray) (i : Nat) (h : i < (xor data stream).size) :
    (xor data stream)[i] = data[i]'(size_xor data stream ▸ h) ^^^ stream[i]?.getD 0 :=
  Array.getElem_ofFn ..

private theorem xor_xor (data stream : ByteArray) : xor (xor data stream) stream = data := by
  apply ByteArray.ext
  apply Array.ext
  · exact (size_xor _ _).trans (size_xor _ _)
  · intro i h₁ h₂
    change (xor (xor data stream) stream)[i]'h₁ = data[i]'h₂
    simp [getElem_xor, UInt8.xor_assoc]

private theorem size_tag (key nonce ad ciphertext : ByteArray) : (tag key nonce ad ciphertext).size = 16 :=
  Array.size_ofFn

theorem size_encryptReference (key nonce ad msg : ByteArray) :
    (encryptReference key nonce ad msg).size = msg.size + 16 := by
  simp [encryptReference, ByteArray.size_append, size_xor, size_tag]

/-- What was encrypted is decrypted, under the same key, nonce and associated data. -/
theorem decryptReference_encryptReference (key nonce ad msg : ByteArray) :
    decryptReference key nonce ad (encryptReference key nonce ad msg) = some msg := by
  have ht := size_tag key nonce ad (xor msg (keystream key nonce 1 msg.size))
  simp only [decryptReference, encryptReference, ByteArray.size_append, ht, Nat.add_sub_cancel]
  rw [ByteArray.extract_append_eq_left rfl, ByteArray.extract_append_eq_right rfl (by rw [ht]),
    (Bytes.sameReference_iff _ _).mpr rfl, size_xor, xor_xor]
  rfl

end Lanes.ChaCha20Poly1305
