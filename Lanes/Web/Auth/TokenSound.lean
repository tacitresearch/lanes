/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.Token
public import Lanes.Proof.Utf8
public import Lanes.Lib.Encoding.Json.PlainSound
import all Lanes.Web.Auth.Token

/-!
What signed tokens and form tokens accept, up to the one assumption `TRUST.md` makes of
HMAC-SHA-256: that nobody without the key finds two messages with one tag. `verify` accepts
exactly the tokens `Signer.sign` makes, before their expiry, with a key the keys name by its id
(`verify_eq_some`); one made for another purpose passes only if two different messages have one
tag (`verify_sign_other`, through `message_inj`). `checkForm` accepts exactly the form tokens of
its session under such a key (`checkForm_iff`); another session's passes only if two different
messages have one tag (`checkForm_other`).

A typed `Box α` opens what it sealed as that value, before expiry and across a rotation
(`Box.unbox?_box`, `Box.unbox?_box_rotate`), for every lawful, plain `α`, and refuses it once
expired (`Box.unbox?_box_expired`), under another purpose or scope where the bytes under it are
refused (`Box.unbox?_eq_some`), and past `box_max` bytes (`Box.box_eq_none`, `Box.unbox?_oversize`); it seals every value whose
token fits (`Box.box_eq_some_of_size`).
-/

@[expose] public section

namespace Lanes.Auth

private theorem toList_length_tag (key : Hmac.Key) (purpose payload : String) :
    (tag key purpose payload).toList.length = 64 := by
  rw [String.length_toList]; exact length_tag key purpose payload

private theorem eq_of_toByteArray {s t : String} (h : s.toByteArray = t.toByteArray) : s = t := by
  have := congrArg String.fromUTF8? h
  rw [fromUTF8?_toByteArray, fromUTF8?_toByteArray] at this
  exact Option.some.inj this

/-- `verify` accepts a token exactly when it is what `Signer.sign` makes of its payload, for that
purpose, with a key the keys name by its id, and it has not expired. -/
theorem verify_eq_some {keys : Keys} {purpose : Purpose} {now_s : Nat} {token payload : String} :
    verify keys purpose now_s token = some payload
      ↔ ∃ id key expires_s, keys.find? id = some key ∧ now_s < expires_s
        ∧ token = Signer.sign ⟨id, key⟩ purpose expires_s payload := by
  constructor
  · intro h
    unfold verify at h
    split at h
    · rename_i idChars expChars payload' _
      split at h
      · rename_i id _
        split at h
        · rename_i key hk
          split at h
          · rename_i hc
            cases h
            simp only [Bool.and_eq_true] at hc
            obtain ⟨expires_s, hexp⟩ := Digits.exists_toChars_of_canonicalDec hc.1.1
            have hlt : now_s < expires_s := by
              have hdec := hc.1.2
              rw [← hexp, Digits.ltDec_toChars, decide_eq_true_eq] at hdec
              exact hdec
            have htok : token = Signer.sign ⟨id, key⟩ purpose expires_s payload := by
              have hsame := (eq_of_toByteArray ((Bytes.same_iff _ _).mp hc.2)).symm
              rw [hsame]
              simp [Signer.sign, decimal, hexp]
            exact ⟨id, key, expires_s, hk, hlt, htok⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · rintro ⟨id, key, expires_s, hk, hlt, rfl⟩
    exact verify_signerSign (s := ⟨id, key⟩) hk purpose hlt payload

private theorem toChars_inj {a b : Nat} (h : Digits.toChars 10 a = Digits.toChars 10 b) : a = b := by
  have := congrArg (Digits.ofChars? 10) h
  simp only [Digits.ofChars?_toChars (b := 10) (by omega) (by omega), Option.some.injEq] at this
  exact this

/-- Two tokens are one only with one key id, expiry and payload. -/
theorem signerSign_inj {s s' : Signer} {purpose purpose' : Purpose} {e e' : Nat} {p p' : String}
    (h : Signer.sign s purpose e p = Signer.sign s' purpose' e' p') : s.id = s'.id ∧ e = e' ∧ p = p' := by
  have := congrArg fieldsRaw h
  rw [fieldsRaw_signerSign, fieldsRaw_signerSign] at this
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  exact ⟨toChars_inj this.1, toChars_inj this.2.1, this.2.2⟩

private theorem zero_not_mem {s : String} (h : '\x00' ∉ s.toList) : (0 : UInt8) ∉ s.toUTF8.data.toList := by
  intro hmem
  rw [String.toUTF8_eq_toByteArray, data_toList_toByteArray, List.mem_flatMap] at hmem
  obtain ⟨c, hc, hb⟩ := hmem
  have := utf8EncodeChar_ascii hb (by decide)
  have hc0 : c = '\x00' := Char.toNat_inj.mp (by rw [← this]; rfl)
  exact h (hc0 ▸ hc)

/-- Different purposes without a zero byte, or different payloads, make different messages. -/
theorem message_inj {purpose purpose' payload payload' : String} (hp : '\x00' ∉ purpose.toList)
    (hp' : '\x00' ∉ purpose'.toList) (h : message purpose payload = message purpose' payload') :
    purpose = purpose' ∧ payload = payload' := by
  have hdata := congrArg (fun b : ByteArray => b.data.toList) h
  simp only [message, ByteArray.data_append, Array.toList_append, List.append_assoc] at hdata
  have hstop : ∀ s : String, '\x00' ∉ s.toList → ∀ b ∈ s.toUTF8.data.toList, (b != 0) = true :=
    fun s hs b hb => bne_iff_ne.mpr fun e => zero_not_mem hs (e ▸ hb)
  have htake := congrArg (List.takeWhile (· != 0)) hdata
  have hdrop := congrArg (List.dropWhile (· != 0)) hdata
  rw [List.takeWhile_append_of_pos (hstop _ hp), List.takeWhile_append_of_pos (hstop _ hp')]
    at htake
  rw [List.dropWhile_append_of_pos (hstop _ hp), List.dropWhile_append_of_pos (hstop _ hp')]
    at hdrop
  simp only [List.takeWhile_cons,
    List.dropWhile_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.cons_append, List.nil_append, List.cons.injEq, true_and] at htake hdrop
  refine ⟨eq_of_toByteArray ?_, eq_of_toByteArray ?_⟩
  · exact ByteArray.ext (Array.ext' (by simpa [String.toUTF8_eq_toByteArray] using htake))
  · exact ByteArray.ext (Array.ext' (by simpa [String.toUTF8_eq_toByteArray] using hdrop))

private theorem tag_of_signerSign {s s' : Signer} {purpose purpose' : Purpose} {e : Nat} {p : String}
    (hid : s.id = s'.id) (h : Signer.sign s purpose e p = Signer.sign s' purpose' e p) :
    tag s.key purpose.name (head s.id e ++ "." ++ p)
      = tag s'.key purpose'.name (head s'.id e ++ "." ++ p) := by
  have hl := congrArg String.toList h
  rw [toList_signerSign, toList_signerSign, hid] at hl
  simp only [List.cons.injEq, List.append_cancel_left_eq, true_and] at hl
  have := List.append_cancel_right hl
  rw [hid]
  exact String.toList_inj.mp this

private theorem hex_inj {a b : ByteArray} (h : Bytes.hex a = Bytes.hex b) : a = b := by
  have := congrArg Bytes.unhex? h
  rw [Bytes.unhex?_hex, Bytes.unhex?_hex] at this
  exact Option.some.inj this

/-- A token signed for one purpose passes for another only if HMAC gives two different messages
one tag, which `TRUST.md` assumes nobody without the key can bring about. -/
theorem verify_sign_other {keys : Keys} {s : Signer} (hk : keys.find? s.id = some s.key)
    {purpose purpose' : Purpose} {payload payload' : String} {now_s expires_s : Nat}
    (hne : purpose.name ≠ purpose'.name)
    (h : verify keys purpose' now_s (Signer.sign s purpose expires_s payload) = some payload') :
    payload' = payload
      ∧ message purpose.name (head s.id expires_s ++ "." ++ payload)
        ≠ message purpose'.name (head s.id expires_s ++ "." ++ payload)
      ∧ s.key.mac (message purpose.name (head s.id expires_s ++ "." ++ payload))
        = s.key.mac (message purpose'.name (head s.id expires_s ++ "." ++ payload)) := by
  obtain ⟨id, key, e, hk', _, heq⟩ := verify_eq_some.mp h
  obtain ⟨hid, rfl, rfl⟩ := signerSign_inj heq
  have hkey : key = s.key := by
    simp only at hid
    rw [← hid, hk] at hk'
    exact (Option.some.inj hk').symm
  subst hkey
  have htag := tag_of_signerSign (s' := ⟨id, s.key⟩) hid heq
  simp only [tag] at htag hid
  rw [← hid] at htag
  exact ⟨rfl, fun e => hne (message_inj purpose.noZero purpose'.noZero e).1, hex_inj htag⟩

/-- A key id and the rest of a form token read apart. -/
private theorem signerFormToken_inj {s s' : Signer} {session session' : String}
    (h : Signer.formToken s session = Signer.formToken s' session') :
    s.id = s'.id ∧ formTag s.key (formHead s.id ++ "." ++ session)
      = formTag s'.key (formHead s'.id ++ "." ++ session') := by
  have hid : s.id = s'.id := by
    have := congrArg formIdRaw h
    rw [formIdRaw_signerFormToken, formIdRaw_signerFormToken] at this
    exact toChars_inj (Option.some.inj this)
  refine ⟨hid, ?_⟩
  have hl := congrArg String.toList h
  simp only [Signer.formToken, String.toList_append, hid, List.append_assoc,
    List.append_cancel_left_eq] at hl
  rw [hid]
  exact String.toList_inj.mp hl

theorem formMessage_inj {a b : String} (h : formMessage a = formMessage b) : a = b := by
  have hdata := congrArg (fun x : ByteArray => x.data.toList) h
  simp only [formMessage, ByteArray.data_append, Array.toList_append, List.append_assoc,
    List.append_cancel_left_eq] at hdata
  exact eq_of_toByteArray (ByteArray.ext (Array.ext' (by simpa [String.toUTF8_eq_toByteArray] using hdata)))

/-- `checkForm` accepts exactly the form tokens of its session under a key the keys name by its
id. -/
theorem checkForm_iff {keys : Keys} {session field : String} :
    checkForm keys session field = true
      ↔ ∃ id key, keys.find? id = some key ∧ field = Signer.formToken ⟨id, key⟩ session := by
  constructor
  · intro h
    unfold checkForm at h
    split at h
    · rename_i id key hf
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
        Prod.mk.injEq] at hf
      obtain ⟨id', _, key', hk, rfl, rfl⟩ := hf
      exact ⟨id', key', hk, (eq_of_toByteArray ((Bytes.same_iff _ _).mp h)).symm⟩
    · cases h
  · rintro ⟨id, key, hk, rfl⟩
    exact checkForm_signerFormToken (s := ⟨id, key⟩) hk session

/-- The form token of one session passes for another only if HMAC gives two different messages
one tag. -/
theorem checkForm_other {keys : Keys} {s : Signer} (hk : keys.find? s.id = some s.key)
    {session session' : String} (hne : session ≠ session')
    (h : checkForm keys session (Signer.formToken s session') = true) :
    formMessage (formHead s.id ++ "." ++ session) ≠ formMessage (formHead s.id ++ "." ++ session')
      ∧ s.key.mac (formMessage (formHead s.id ++ "." ++ session))
        = s.key.mac (formMessage (formHead s.id ++ "." ++ session')) := by
  obtain ⟨id, key, hk', heq⟩ := checkForm_iff.mp h
  obtain ⟨hid, htag⟩ := signerFormToken_inj heq
  have hkey : key = s.key := by
    simp only at hid
    rw [← hid, hk] at hk'
    exact (Option.some.inj hk').symm
  subst hkey
  simp only [formTag] at htag hid
  rw [← hid] at htag
  refine ⟨fun e => hne ?_, hex_inj htag.symm⟩
  have := formMessage_inj e
  have hl := congrArg String.toList this
  simp only [String.toList_append, List.append_cancel_left_eq] at hl
  exact String.toList_inj.mp hl

private theorem ff_not_mem_utf8EncodeChar (c : Char) :
    (0xff : UInt8) ∉ String.utf8EncodeChar c := by
  intro hb
  have h255 : (0xff : UInt8).toNat = 255 := rfl
  simp only [String.utf8EncodeChar] at hb
  split at hb
  · rename_i hv
    simp only [List.mem_singleton] at hb
    have h := congrArg UInt8.toNat hb
    simp only [UInt8.toNat_ofNat', h255] at h
    have : c.val.toNat ≤ 0x7f := hv
    omega
  · split at hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with h | h <;>
        (have h' := congrArg UInt8.toNat h; simp only [UInt8.toNat_ofNat', h255] at h'; omega)
    · split at hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with h | h | h <;>
          (have h' := congrArg UInt8.toNat h; simp only [UInt8.toNat_ofNat', h255] at h'; omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with h | h | h | h <;>
          (have h' := congrArg UInt8.toNat h; simp only [UInt8.toNat_ofNat', h255] at h'; omega)

private theorem ff_not_mem_toUTF8 (s : String) : (0xff : UInt8) ∉ s.toUTF8.data.toList := by
  rw [String.toUTF8_eq_toByteArray, data_toList_toByteArray, List.mem_flatMap]
  rintro ⟨c, _, hb⟩
  exact ff_not_mem_utf8EncodeChar c hb

/-- A form token's MAC input never collides with any application token's MAC input, whatever
the purpose (even `"form"` or `""`) and payloads. -/
theorem formMessage_ne_message (formPayload purpose payload : String) :
    formMessage formPayload ≠ message purpose payload := by
  intro h
  have hmem : (0xff : UInt8) ∈ (formMessage formPayload).data.toList := by
    simp [formMessage]
  rw [h] at hmem
  simp only [message, ByteArray.data_append, Array.toList_append, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with (h1 | h2) | h3
  · exact ff_not_mem_toUTF8 purpose h1
  · cases h2
  · exact ff_not_mem_toUTF8 payload h3

private theorem zero_not_mem_decimal (n : Nat) : '\x00' ∉ (decimal n).toList := by
  intro h
  simp only [decimal, String.toList_ofList] at h
  have := Digits.mem_toChars (by omega) (by omega) h
  simp [Digits.lower] at this

private theorem decimal_inj {a b : Nat} (h : decimal a = decimal b) : a = b := by
  have := congrArg (fun s : String => Digits.ofChars? 10 s.toList) h
  simp only [decimal, String.toList_ofList, Digits.ofChars?_toChars (b := 10) (by omega) (by omega),
    Option.some.injEq] at this
  exact this

private theorem nulSplit_inj {s s' : String} {r r' : ByteArray}
    (hs : '\x00' ∉ s.toList) (hs' : '\x00' ∉ s'.toList)
    (h : s.toUTF8 ++ ⟨#[0]⟩ ++ r = s'.toUTF8 ++ ⟨#[0]⟩ ++ r') :
    s = s' ∧ r = r' := by
  have hdata := congrArg (fun b : ByteArray => b.data.toList) h
  simp only [ByteArray.data_append, Array.toList_append, List.append_assoc] at hdata
  have hstop : ∀ t : String, '\x00' ∉ t.toList → ∀ b ∈ t.toUTF8.data.toList, (b != 0) = true :=
    fun t ht b hb => bne_iff_ne.mpr fun e => zero_not_mem ht (e ▸ hb)
  have htake := congrArg (List.takeWhile (· != 0)) hdata
  have hdrop := congrArg (List.dropWhile (· != 0)) hdata
  rw [List.takeWhile_append_of_pos (hstop _ hs), List.takeWhile_append_of_pos (hstop _ hs')]
    at htake
  rw [List.dropWhile_append_of_pos (hstop _ hs), List.dropWhile_append_of_pos (hstop _ hs')]
    at hdrop
  simp only [List.takeWhile_cons, List.dropWhile_cons, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, List.append_nil, List.cons_append, List.nil_append, List.cons.injEq,
    true_and] at htake hdrop
  refine ⟨eq_of_toByteArray ?_, ByteArray.ext (Array.ext' hdrop)⟩
  exact ByteArray.ext (Array.ext' (by simpa [String.toUTF8_eq_toByteArray] using htake))

/-- Length-prefixed byte frames concatenate unambiguously for arbitrary byte arrays. -/
theorem frame_append_inj {a a' r r' : ByteArray} (h : frame a ++ r = frame a' ++ r') :
    a = a' ∧ r = r' := by
  have h' : (decimal a.size).toUTF8 ++ ⟨#[0]⟩ ++ (a ++ r)
      = (decimal a'.size).toUTF8 ++ ⟨#[0]⟩ ++ (a' ++ r') := by
    simpa [frame, ByteArray.append_assoc] using h
  obtain ⟨hdec, hrest⟩ := nulSplit_inj (zero_not_mem_decimal _) (zero_not_mem_decimal _) h'
  have hsz : a.size = a'.size := decimal_inj hdec
  have hlist := congrArg (fun b : ByteArray => b.data.toList) hrest
  simp only [ByteArray.data_append, Array.toList_append] at hlist
  have hlen : a.data.toList.length = a'.data.toList.length := by
    simp only [Array.length_toList]; exact hsz
  obtain ⟨ha, hr⟩ := List.append_inj hlist hlen
  exact ⟨ByteArray.ext (Array.ext' ha), ByteArray.ext (Array.ext' hr)⟩

private theorem byteArray_append_cancel_left {p a b : ByteArray} (h : p ++ a = p ++ b) : a = b := by
  have hlist := congrArg (fun x : ByteArray => x.data.toList) h
  simp only [ByteArray.data_append, Array.toList_append] at hlist
  exact ByteArray.ext (Array.ext' (List.append_cancel_left hlist))

/-- Distinct `(id, expires_s, purpose, scope)` tuples produce distinct `v2` AEAD associated data. -/
theorem boxAd_inj {id id' expires_s expires_s' : Nat} {purpose purpose' : Purpose}
    {scope scope' : String}
    (h : boxAd id expires_s purpose scope = boxAd id' expires_s' purpose' scope') :
    id = id' ∧ expires_s = expires_s' ∧ purpose = purpose' ∧ scope = scope' := by
  have h0 : "v2\x00".toUTF8 ++ ((decimal id).toUTF8 ++ ⟨#[0]⟩ ++ ((decimal expires_s).toUTF8 ++ ⟨#[0]⟩
      ++ (frame purpose.name.toUTF8 ++ frame scope.toUTF8)))
    = "v2\x00".toUTF8 ++ ((decimal id').toUTF8 ++ ⟨#[0]⟩ ++ ((decimal expires_s').toUTF8 ++ ⟨#[0]⟩
      ++ (frame purpose'.name.toUTF8 ++ frame scope'.toUTF8))) := by
    simpa [boxAd, boxAdRaw, ByteArray.append_assoc] using h
  have h1 := byteArray_append_cancel_left h0
  obtain ⟨hid, h2⟩ := nulSplit_inj (zero_not_mem_decimal _) (zero_not_mem_decimal _) h1
  obtain ⟨hexp, h3⟩ := nulSplit_inj (zero_not_mem_decimal _) (zero_not_mem_decimal _) h2
  obtain ⟨hp, h4⟩ := frame_append_inj h3
  have h4' : frame scope.toUTF8 ++ .empty = frame scope'.toUTF8 ++ .empty := by
    simpa using h4
  obtain ⟨hs, _⟩ := frame_append_inj h4'
  have hpname : purpose.name = purpose'.name :=
    eq_of_toByteArray (by simpa [String.toUTF8_eq_toByteArray] using hp)
  have hpurp : purpose = purpose' := by
    cases purpose; cases purpose'; simp only at hpname; subst hpname; rfl
  exact ⟨decimal_inj hid, decimal_inj hexp, hpurp,
    eq_of_toByteArray (by simpa [String.toUTF8_eq_toByteArray] using hs)⟩

/-- Distinct `(ad, plain)` pairs produce distinct `boxNonce` MAC inputs. -/
theorem boxNonceInput_inj {ad ad' plain plain' : ByteArray}
    (h : boxNonceInput ad plain = boxNonceInput ad' plain') :
    ad = ad' ∧ plain = plain' := by
  have h0 : (⟨#[0xff]⟩ ++ "lanes-aead-nonce\x00".toUTF8) ++ (frame ad ++ frame plain)
      = (⟨#[0xff]⟩ ++ "lanes-aead-nonce\x00".toUTF8) ++ (frame ad' ++ frame plain') := by
    simpa [boxNonceInput, ByteArray.append_assoc] using h
  have h1 := byteArray_append_cancel_left h0
  obtain ⟨had, h2⟩ := frame_append_inj h1
  have h2' : frame plain ++ .empty = frame plain' ++ .empty := by simpa using h2
  obtain ⟨hpl, _⟩ := frame_append_inj h2'
  exact ⟨had, hpl⟩

/-- Distinct `(id, expires_s, purpose, scope, plain)` tuples produce distinct `v2` nonce MAC
inputs, preventing ChaCha20-Poly1305 nonce reuse across scope/plaintext boundaries. -/
theorem boxNonceInput_boxAd_inj {id id' expires_s expires_s' : Nat}
    {purpose purpose' : Purpose} {scope scope' : String} {plain plain' : ByteArray}
    (h : boxNonceInput (boxAd id expires_s purpose scope) plain
       = boxNonceInput (boxAd id' expires_s' purpose' scope') plain') :
    id = id' ∧ expires_s = expires_s' ∧ purpose = purpose' ∧ scope = scope' ∧ plain = plain' := by
  obtain ⟨had, hpl⟩ := boxNonceInput_inj h
  obtain ⟨hid, hexp, hp, hs⟩ := boxAd_inj had
  exact ⟨hid, hexp, hp, hs, hpl⟩

/-- A `v2` nonce MAC input never collides with any `v1` application token's MAC input. -/
theorem boxNonceInput_ne_message (ad plain : ByteArray) (purpose payload : String) :
    boxNonceInput ad plain ≠ message purpose payload := by
  intro h
  have hmem : (0xff : UInt8) ∈ (boxNonceInput ad plain).data.toList := by
    simp [boxNonceInput]
  rw [h] at hmem
  simp only [message, ByteArray.data_append, Array.toList_append, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with (h1 | h2) | h3
  · exact ff_not_mem_toUTF8 purpose h1
  · cases h2
  · exact ff_not_mem_toUTF8 payload h3

namespace Box

variable {α : Type} [ToJson α] [FromJson α]

omit [FromJson α] in
/-- What `box` makes is the bytes token of the value's text, at most `box_max` bytes. -/
theorem box_eq_some {b : Box α} {keys : Keys} {expires_s : Nat} {a : α} {scope t : String}
    (h : b.box keys expires_s a scope = some t) :
    t = Auth.box keys b.purpose expires_s (Json.text a).toUTF8 scope ∧ t.utf8ByteSize ≤ box_max := by
  simp only [box] at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

omit [FromJson α] in
/-- `box` makes the token of every value whose token fits in `box_max` bytes. -/
theorem box_eq_some_of_size {b : Box α} {keys : Keys} {expires_s : Nat} {a : α} {scope : String}
    (h : (Auth.box keys b.purpose expires_s (Json.text a).toUTF8 scope).utf8ByteSize ≤ box_max) :
    b.box keys expires_s a scope = some (Auth.box keys b.purpose expires_s (Json.text a).toUTF8 scope) := by
  simp only [box]
  exact ite_eq_left h

omit [FromJson α] in
/-- `box` refuses a value exactly when its token would pass `box_max` bytes. -/
theorem box_eq_none {b : Box α} {keys : Keys} {expires_s : Nat} {a : α} {scope : String} :
    b.box keys expires_s a scope = none
      ↔ box_max < (Auth.box keys b.purpose expires_s (Json.text a).toUTF8 scope).utf8ByteSize := by
  simp only [box]
  split <;> simp_all

private theorem unbox?_of_bytes {b : Box α} [LawfulJson α] [PlainJson α] {keys : Keys}
    {now_s : Nat} {a : α} {scope t : String} (ht : t.utf8ByteSize ≤ box_max)
    (hb : Auth.unbox? keys b.purpose now_s t scope = some (Json.text a).toUTF8) :
    b.unbox? keys now_s t scope = some a := by
  have hu : String.fromUTF8? (Json.text a).toUTF8 = some (Json.text a) := by
    simp [String.fromUTF8?, (Json.text a).isValidUTF8, String.fromUTF8]
  simp only [unbox?, ht, ↓reduceIte, hb, Option.bind_some]
  rw [hu, Option.bind_some, Json.ofText?_text]

/-- What `box` makes opens as the value it sealed, for its purpose and scope, before its expiry. -/
theorem unbox?_box [LawfulJson α] [PlainJson α] (b : Box α) (keys : Keys) {now_s expires_s : Nat}
    (h : now_s < expires_s) {a : α} {scope t : String} (ht : b.box keys expires_s a scope = some t) :
    b.unbox? keys now_s t scope = some a := by
  obtain ⟨rfl, hs⟩ := box_eq_some ht
  exact unbox?_of_bytes hs (Auth.unbox?_box keys b.purpose h _ scope)

/-- A token made before a rotation to a new key id still opens after it. -/
theorem unbox?_box_rotate [LawfulJson α] [PlainJson α] (b : Box α) (keys : Keys) {next : Signer}
    (hid : next.id ≠ keys.current.id) {now_s expires_s : Nat} (h : now_s < expires_s) {a : α}
    {scope t : String} (ht : b.box keys expires_s a scope = some t) :
    b.unbox? (keys.rotate next) now_s t scope = some a := by
  obtain ⟨rfl, hs⟩ := box_eq_some ht
  exact unbox?_of_bytes hs (Auth.unbox?_box_rotate keys hid b.purpose h _ scope)

/-- From its expiry on, a token is refused under any keys. -/
theorem unbox?_box_expired (b : Box α) (keys keys' : Keys) {now_s expires_s : Nat}
    (h : expires_s ≤ now_s) {a : α} {scope t : String} (ht : b.box keys expires_s a scope = some t) :
    b.unbox? keys' now_s t scope = none := by
  obtain ⟨rfl, _⟩ := box_eq_some ht
  simp [unbox?, Auth.box, Auth.unbox?_box_expired keys' keys.current b.purpose h _ scope]

omit [ToJson α] in
/-- A token opens as a value only where the bytes under it open for `b`'s purpose and that very
scope: what refuses a token of another purpose or scope (`boxAd_inj`, and the AEAD's
authentication) refuses it here. -/
theorem unbox?_eq_some {b : Box α} {keys : Keys} {now_s : Nat} {token scope : String} {a : α}
    (h : b.unbox? keys now_s token scope = some a) :
    token.utf8ByteSize ≤ box_max ∧ ∃ bytes, Auth.unbox? keys b.purpose now_s token scope = some bytes := by
  unfold unbox? at h
  split at h
  · rename_i hs
    obtain ⟨bytes, hb, _⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨hs, bytes, hb⟩
  · cases h

omit [ToJson α] in
/-- A token of more than `box_max` bytes is refused before it is decrypted. -/
theorem unbox?_oversize (b : Box α) (keys : Keys) (now_s : Nat) {token : String}
    (h : box_max < token.utf8ByteSize) (scope : String := "") :
    b.unbox? keys now_s token scope = none := by
  simp [unbox?, Nat.not_le.mpr h]

end Box

end Lanes.Auth
