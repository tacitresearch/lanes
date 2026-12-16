/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Secret
public import Lanes.Lib.Crypto.Aead
public import Lanes.Lib.Crypto.Native
public import Lanes.Lib.Encoding.Base64
public import Lanes.Lib.Encoding.Digits
public import Lanes.Lib.Encoding.Json.Text

/-!
# Signed and sealed tokens: `Auth.Keys`, `Auth.Box`

Use it for anything the server hands a client and reads back: a session, a preference, a
sign-in's ticket. Read the server's key from the environment (`Environment.key`) into
`Auth.Keys.of key` (`Keys.rotate` adds the next while the one before is still accepted), name a
purpose with an `Auth.Box α` per kind of value, seal a value with `Box.box` and open it with
`Box.unbox?`, which gives it back only before its expiry and only for its purpose and scope; a
value a cookie carries is an `Http.SealedCookie`, which seals and opens it with its box. A
form's CSRF token is `Auth.formToken`, which the router checks. Instead of: an id or a JSON
value in a cookie in plain text, fields joined with `.` and an HMAC computed by hand, or a
lookup of a table to read what a sealed token can carry.

Signed tokens: a payload and its HMAC-SHA-256 tag under a server key, for a named purpose, so a
token made for one purpose (a session cookie) is no token for another (a form). The bridge of a
web application verifies a token where a request enters and hands the system what it carried,
never what the request body claims.

A token is `v1.<key id>.<expiry>.<tag>.<payload>`. The version says how to read the rest; the key
id picks the key it is checked with, so a key can be rotated while the tokens of the one before
are still accepted (`Keys.rotate`, `verify_rotate`); the expiry, in seconds since the Unix epoch,
is under the tag, and a token is refused from then on (`verify_expired`). A form token is
`v1.<key id>.<tag>`, bound to a session, and ends with it.

`verify_sign` proves a token reads back as its payload. That nobody without the key can make a
token is the assumption that HMAC-SHA-256 is a pseudorandom function (`TRUST.md`).

An encrypted token (`v2`, `box`) carries bytes. `Box α` names a purpose whose tokens carry a value
of `α` as JSON text (`Json.text`), at most `box_max` bytes, what a browser keeps of a cookie's value:
`Box.unbox?_box` (`Lanes/Web/Auth/TokenSound.lean`) proves the round trip once for every
`lanes_data` type of plain fields.
-/

@[expose] public section

namespace Lanes.Auth

/-- A key under the id the tokens it signs carry. -/
structure Signer where
  id : Nat
  key : Hmac.Key

/-- The keys of a deployment: `current` signs, and a token of any of them is checked with the
key its id names, the first of that id. -/
structure Keys where
  current : Signer
  previous : List Signer := []

namespace Keys

/-- One key, as id 0: for a key that is never rotated, such as one drawn at each start. -/
def of (key : Hmac.Key) : Keys := ⟨⟨0, key⟩, []⟩

def find? (keys : Keys) (id : Nat) : Option Hmac.Key :=
  ((keys.current :: keys.previous).find? (·.id == id)).map (·.key)

/-- `next` signs from now on; the keys before it still verify until they are dropped. -/
def rotate (keys : Keys) (next : Signer) : Keys := ⟨next, keys.current :: keys.previous⟩

theorem find?_current (keys : Keys) : keys.find? keys.current.id = some keys.current.key := by
  simp [find?]

/-- After a rotation to a new id, a key keeps its id. -/
theorem find?_rotate {keys : Keys} {next : Signer} {id : Nat} (h : next.id ≠ id) :
    (keys.rotate next).find? id = keys.find? id := by
  simp [find?, rotate, List.find?_cons, beq_iff_eq, h]

/-- The longest decimal representation of any key id in `keys`. -/
def maxIdDigits (keys : Keys) : Nat :=
  (keys.current :: keys.previous).foldl (fun m s => max m (Digits.toChars 10 s.id).length) 0

private theorem foldl_max_ge (l : List Signer) (m : Nat) :
    m ≤ l.foldl (fun acc s => max acc (Digits.toChars 10 s.id).length) m := by
  induction l generalizing m with
  | nil => exact Nat.le_refl _
  | cons s rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_mem {l : List Signer} {s : Signer} (h : s ∈ l) (m : Nat) :
    (Digits.toChars 10 s.id).length ≤ l.foldl (fun acc s => max acc (Digits.toChars 10 s.id).length) m := by
  induction l generalizing m with
  | nil => cases h
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge rest _)
    · exact ih h _

theorem length_le_maxIdDigits {keys : Keys} {id : Nat} {k : Hmac.Key} (h : keys.find? id = some k) :
    (Digits.toChars 10 id).length ≤ keys.maxIdDigits := by
  simp only [find?, Option.map_eq_some_iff] at h
  obtain ⟨s, hs, _⟩ := h
  have hmem := List.mem_of_find?_eq_some hs
  have hid : s.id = id := by simpa using List.find?_some hs
  rw [← hid]
  exact foldl_max_mem hmem 0

end Keys

/-- What a token is for: a name the application fixes, without a zero byte, so the zero byte
after it in `message` keeps two purposes apart whatever the payloads (`message_inj`). -/
structure Purpose where
  name : String
  noZero : '\x00' ∉ name.toList := by decide

def message (purpose payload : String) : ByteArray :=
  purpose.toUTF8 ++ ⟨#[0]⟩ ++ payload.toUTF8

/-- The tag of `payload` for `purpose`: 64 hex digits. -/
def tag (key : Hmac.Key) (purpose payload : String) : String :=
  Bytes.hex (key.mac (message purpose payload))

/-- A number in decimal, with no leading zero. -/
def decimal (n : Nat) : String := String.ofList (Digits.toChars 10 n)

/-- What comes before a token's tag, and is under it, given the expiry text. -/
private def headRaw (id : Nat) (expires : String) : String := "v1." ++ decimal id ++ "." ++ expires

/-- What comes before a token's tag, and is under it: the version, the key's id and the second
the token expires at. -/
@[no_expose] def head (id expires_s : Nat) : String := headRaw id (decimal expires_s)

private def Signer.signRaw (s : Signer) (purpose : Purpose) (expires payload : String) : String :=
  headRaw s.id expires ++ "." ++ tag s.key purpose.name (headRaw s.id expires ++ "." ++ payload) ++ "."
    ++ payload

@[no_expose] def Signer.sign (s : Signer) (purpose : Purpose) (expires_s : Nat) (payload : String) : String :=
  Signer.signRaw s purpose (decimal expires_s) payload

/-- A token of `payload` for `purpose`, under the current key, refused from `expires_s`. -/
def sign (keys : Keys) (purpose : Purpose) (expires_s : Nat) (payload : String) : String :=
  Signer.sign keys.current purpose expires_s payload

/-- Tail-recursive accumulator helper for `splitDot`. -/
private def splitDotGo (acc : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | '.' :: b => some (acc.reverse, b)
  | c :: rest => splitDotGo (c :: acc) rest

/-- The text before the first `.`, and the text after it. -/
@[no_expose] def splitDot (cs : List Char) : Option (List Char × List Char) := splitDotGo [] cs

private theorem splitDotGo_append {a b : List Char} (acc : List Char) (h : '.' ∉ a) :
    splitDotGo acc (a ++ '.' :: b) = some (acc.reverse ++ a, b) := by
  induction a generalizing acc with
  | nil => simp [splitDotGo]
  | cons c a ih =>
    have hc : c ≠ '.' := fun e => h (e ▸ List.mem_cons_self)
    rw [List.cons_append, splitDotGo.eq_3 acc c _ hc,
      ih (c :: acc) (fun m => h (List.mem_cons_of_mem _ m))]
    simp [List.append_assoc]

/-- Maximum decimal digits accepted by `fields`, `formId`, and `boxedFields` (covers all `UInt64`). -/
private def maxDecimalDigits : Nat := 20

/-- The raw key id digits, expiry digits, and payload a `v1` token names. -/
private def fieldsRaw (token : String) : Option (List Char × List Char × String) :=
  match token.toList with
  | 'v' :: '1' :: '.' :: rest => do
    let (id, rest) ← splitDot rest
    let (expires, rest) ← splitDot rest
    match rest.drop 64 with
    | '.' :: payload => some (id, expires, String.ofList payload)
    | _ => none
  | _ => none

/-- The key id, expiry and payload a token names where `Signer.sign` writes them (refusing fields
longer than `maxDecimalDigits` before bignum conversion). -/
@[no_expose] def fields (token : String) : Option (Nat × Nat × String) := do
  let (id, expires, payload) ← fieldsRaw token
  let id ← Digits.ofCharsBounded? 10 maxDecimalDigits id
  let expires_s ← Digits.ofCharsBounded? 10 maxDecimalDigits expires
  some (id, expires_s, payload)

/-- The payload of a token, if it is what its key makes of it for `purpose` and has not expired
at `now_s`. The token is compared whole, in time that depends on its length only, without
constructing unbounded bignums from untrusted digits. -/
@[no_expose] def verify (keys : Keys) (purpose : Purpose) (now_s : Nat) (token : String) : Option String :=
  match fieldsRaw token with
  | some (idChars, expChars, payload) =>
    match Digits.ofCharsBounded? 10 keys.maxIdDigits idChars with
    | some id =>
      match keys.find? id with
      | some key =>
        if Digits.canonicalDec expChars && Digits.ltDec now_s expChars
            && Bytes.same (Signer.signRaw ⟨id, key⟩ purpose (String.ofList expChars) payload).toUTF8
              token.toUTF8 then
          some payload
        else none
      | none => none
    | none => none
  | none => none

theorem length_hex (bytes : ByteArray) : (Bytes.hex bytes).length = 2 * bytes.size := by
  simp only [Bytes.hex, String.length_ofList, List.length_flatMap, List.length_cons,
    List.length_nil]
  show _ = 2 * bytes.data.size
  simp [List.map_const', Nat.mul_comm]

theorem length_tag (key : Hmac.Key) (purpose payload : String) :
    (tag key purpose payload).length = 64 := by
  simp [tag, length_hex, Hmac.size_mac]

theorem splitDot_append {a b : List Char} (h : '.' ∉ a) : splitDot (a ++ '.' :: b) = some (a, b) := by
  simpa [splitDot] using splitDotGo_append [] h

theorem dot_not_mem_toChars (n : Nat) : '.' ∉ Digits.toChars 10 n := by
  intro h
  have := Digits.mem_toChars (by omega) (by omega) h
  simp [Digits.lower] at this

theorem toList_signerSign (s : Signer) (purpose : Purpose) (expires_s : Nat) (payload : String) :
    (Signer.sign s purpose expires_s payload).toList
      = 'v' :: '1' :: '.' :: ((decimal s.id).toList ++ '.' :: ((decimal expires_s).toList
        ++ '.' :: ((tag s.key purpose.name (head s.id expires_s ++ "." ++ payload)).toList
          ++ '.' :: payload.toList))) := by
  simp [Signer.sign, Signer.signRaw, head, headRaw]

private theorem fieldsRaw_signerSign (s : Signer) (purpose : Purpose) (expires_s : Nat) (payload : String) :
    fieldsRaw (Signer.sign s purpose expires_s payload)
      = some (Digits.toChars 10 s.id, Digits.toChars 10 expires_s, payload) := by
  have hlen : (tag s.key purpose.name (head s.id expires_s ++ "." ++ payload)).toList.length = 64 := by
    rw [String.length_toList]; exact length_tag ..
  simp only [fieldsRaw, toList_signerSign, decimal, String.toList_ofList,
    splitDot_append (dot_not_mem_toChars _),
    List.drop_append_of_le_length (Nat.le_of_eq hlen.symm),
    List.drop_eq_nil_of_le (Nat.le_of_eq hlen), List.nil_append, String.ofList_toList,
    Option.bind_eq_bind, Option.bind_some]

private theorem fields_signerSign (s : Signer) (purpose : Purpose) (expires_s : Nat) (payload : String)
    (hid : (Digits.toChars 10 s.id).length ≤ maxDecimalDigits)
    (hexp : (Digits.toChars 10 expires_s).length ≤ maxDecimalDigits) :
    fields (Signer.sign s purpose expires_s payload) = some (s.id, expires_s, payload) := by
  simp only [fields, fieldsRaw_signerSign, Option.bind_eq_bind, Option.bind_some,
    Digits.ofCharsBounded?_toChars (b := 10) (by omega) (by omega) hid,
    Digits.ofCharsBounded?_toChars (b := 10) (by omega) (by omega) hexp]

/-- A token verifies, until it expires, under keys in which its key's id names its key. -/
theorem verify_signerSign {keys : Keys} {s : Signer} (hk : keys.find? s.id = some s.key)
    (purpose : Purpose) {now_s expires_s : Nat} (h : now_s < expires_s) (payload : String) :
    verify keys purpose now_s (Signer.sign s purpose expires_s payload) = some payload := by
  have hlen := keys.length_le_maxIdDigits hk
  simp [verify, fieldsRaw_signerSign,
    Digits.ofCharsBounded?_toChars (b := 10) (by omega) (by omega) hlen,
    hk, Digits.canonicalDec_toChars, Digits.ltDec_toChars, h,
    show Signer.signRaw ⟨s.id, s.key⟩ purpose (String.ofList (Digits.toChars 10 expires_s)) payload
      = Signer.sign s purpose expires_s payload from rfl,
    (Bytes.same_iff _ _).mpr]

theorem verify_sign (keys : Keys) (purpose : Purpose) {now_s expires_s : Nat} (h : now_s < expires_s)
    (payload : String) : verify keys purpose now_s (sign keys purpose expires_s payload) = some payload :=
  verify_signerSign keys.find?_current purpose h payload

/-- A token signed before a rotation to a new id still verifies after it. -/
theorem verify_rotate (keys : Keys) {next : Signer} (hid : next.id ≠ keys.current.id)
    (purpose : Purpose) {now_s expires_s : Nat} (h : now_s < expires_s) (payload : String) :
    verify (keys.rotate next) purpose now_s (sign keys purpose expires_s payload) = some payload :=
  verify_signerSign (by rw [Keys.find?_rotate hid]; exact keys.find?_current) purpose h payload

/-- From its expiry on, a token is refused under any keys. -/
theorem verify_expired (keys : Keys) (s : Signer) (purpose : Purpose) {now_s expires_s : Nat}
    (h : expires_s ≤ now_s) (payload : String) :
    verify keys purpose now_s (Signer.sign s purpose expires_s payload) = none := by
  have hlt : ¬ now_s < expires_s := by omega
  simp only [verify, fieldsRaw_signerSign, Digits.canonicalDec_toChars, Digits.ltDec_toChars, hlt,
    decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · split <;> rfl
  · rfl

/-- The prefix of a form token, under its tag: the version and the key's id. -/
def formHead (id : Nat) : String := "v1." ++ decimal id

/-- Distinct MAC input for form tokens: the leading `0xff` byte never occurs in valid UTF-8 or in
`message` (`formMessage_ne_message`), so no application `Purpose` can collide with a form token. -/
def formMessage (payload : String) : ByteArray :=
  ⟨#[0xff]⟩ ++ "lanes-form\x00".toUTF8 ++ payload.toUTF8

def formTag (key : Hmac.Key) (payload : String) : String :=
  Bytes.hex (key.mac (formMessage payload))

/-- The token a form carries for a session, so that a page on another site, which cannot read
the session's cookie, cannot make a request that passes as the user's. Its tag uses a
domain-separated MAC input (`formMessage`) disjoint from every application `Purpose`. -/
def Signer.formToken (s : Signer) (session : String) : String :=
  formHead s.id ++ "." ++ formTag s.key (formHead s.id ++ "." ++ session)

def formToken (keys : Keys) (session : String) : String := Signer.formToken keys.current session

/-- The raw key id digits a form token names. -/
private def formIdRaw (field : String) : Option (List Char) :=
  match field.toList with
  | 'v' :: '1' :: '.' :: rest => (splitDot rest).map (·.1)
  | _ => none

/-- The key id a form token names, bounded to `maxDigits` before bignum conversion. -/
private def formIdBounded (maxDigits : Nat) (field : String) : Option Nat :=
  (formIdRaw field).bind (Digits.ofCharsBounded? 10 maxDigits)

/-- The key id a form token names (capped at `maxDecimalDigits` digits to prevent bignum DoS). -/
@[no_expose] def formId (field : String) : Option Nat :=
  formIdBounded maxDecimalDigits field

/-- Whether `field` is the form token of `session` under the key its id names, compared whole in
time that depends on its length only. -/
@[no_expose] def checkForm (keys : Keys) (session field : String) : Bool :=
  match formIdBounded keys.maxIdDigits field >>= fun id => (keys.find? id).map (id, ·) with
  | some (id, key) => Bytes.same (Signer.formToken ⟨id, key⟩ session).toUTF8 field.toUTF8
  | none => false

private theorem formIdRaw_signerFormToken (s : Signer) (session : String) :
    formIdRaw (Signer.formToken s session) = some (Digits.toChars 10 s.id) := by
  have : (Signer.formToken s session).toList = 'v' :: '1' :: '.' :: ((decimal s.id).toList
      ++ '.' :: (formTag s.key (formHead s.id ++ "." ++ session)).toList) := by
    simp [Signer.formToken, formHead]
  simp only [formIdRaw, this, decimal, String.toList_ofList, splitDot_append (dot_not_mem_toChars _),
    Option.map_some]

private theorem formId_signerFormToken (s : Signer) (session : String)
    (hid : (Digits.toChars 10 s.id).length ≤ maxDecimalDigits) :
    formId (Signer.formToken s session) = some s.id := by
  simp only [formId, formIdBounded, formIdRaw_signerFormToken, Option.bind_some,
    Digits.ofCharsBounded?_toChars (b := 10) (by omega) (by omega) hid]

theorem checkForm_signerFormToken {keys : Keys} {s : Signer} (hk : keys.find? s.id = some s.key)
    (session : String) : checkForm keys session (Signer.formToken s session) = true := by
  have hlen := keys.length_le_maxIdDigits hk
  simp [checkForm, formIdBounded, formIdRaw_signerFormToken,
    Digits.ofCharsBounded?_toChars (b := 10) (by omega) (by omega) hlen,
    hk, (Bytes.same_iff _ _).mpr]

theorem checkForm_formToken (keys : Keys) (session : String) :
    checkForm keys session (formToken keys session) = true :=
  checkForm_signerFormToken keys.find?_current session

/-! ## Encrypted, scope-bound tokens (`v2`) and at-rest AEAD (`v1`) -/

/-- Length-prefixed byte frame: decimal byte count, NUL, then the bytes. -/
def frame (b : ByteArray) : ByteArray :=
  (decimal b.size).toUTF8 ++ ⟨#[0]⟩ ++ b

def boxKeyInput (purpose : Purpose) : ByteArray :=
  ⟨#[0xff]⟩ ++ "lanes-aead-key\x00".toUTF8 ++ purpose.name.toUTF8

/-- Derived 32-byte ChaCha20-Poly1305 key for `purpose`, domain-separated from `v1` MACs and
from every other purpose. -/
def boxKey (key : Hmac.Key) (purpose : Purpose) : Aead.Key .chaCha20Poly1305 :=
  ⟨key.mac (boxKeyInput purpose), Hmac.size_mac _ _⟩

def boxAdRaw (id : Nat) (expires : String) (purpose : Purpose) (scope : String) : ByteArray :=
  "v2\x00".toUTF8 ++ (decimal id).toUTF8 ++ ⟨#[0]⟩ ++ expires.toUTF8 ++ ⟨#[0]⟩
    ++ frame purpose.name.toUTF8 ++ frame scope.toUTF8

def boxAd (id expires_s : Nat) (purpose : Purpose) (scope : String) : ByteArray :=
  boxAdRaw id (decimal expires_s) purpose scope

def boxNonceInput (ad plain : ByteArray) : ByteArray :=
  ⟨#[0xff]⟩ ++ "lanes-aead-nonce\x00".toUTF8 ++ frame ad ++ frame plain

def boxNonce (key : Hmac.Key) (ad plain : ByteArray) : Aead.Nonce :=
  ⟨(key.mac (boxNonceInput ad plain)).extract 0 12,
    by simp [ByteArray.size_extract, Hmac.size_mac]⟩

/-- Seal `plain` with ChaCha20-Poly1305 under `(key, nonce, ad)` as unpadded URL-safe Base64 of
`nonce || ciphertext || tag`. -/
@[no_expose] def aeadSealBody (key : Aead.Key .chaCha20Poly1305) (nonce : Aead.Nonce)
    (ad plain : ByteArray) : String :=
  Base64.encode .rawUrl (nonce.bytes ++ Aead.encrypt key nonce ad plain)

/-- Open an `aeadSealBody` ciphertext under `(key, ad)`. -/
@[no_expose] def aeadOpenBody? (key : Aead.Key .chaCha20Poly1305) (ad : ByteArray)
    (body : String) : Option ByteArray :=
  (Base64.decode .rawUrl body).bind fun raw =>
    (Aead.Nonce.ofBytes? (raw.extract 0 12)).bind fun nonce =>
      Aead.decrypt key nonce ad (raw.extract 12 raw.size)

@[no_expose] def Signer.box (s : Signer) (purpose : Purpose) (expires_s : Nat) (plain : ByteArray)
    (scope : String := "") : String :=
  let ad := boxAd s.id expires_s purpose scope
  let nonce := boxNonce s.key ad plain
  "v2." ++ decimal s.id ++ "." ++ decimal expires_s ++ "."
    ++ aeadSealBody (boxKey s.key purpose) nonce ad plain

/-- Encrypt and authenticate `plain` for `purpose` under the current key, bound to `scope` and
refused from `expires_s`. -/
def box (keys : Keys) (purpose : Purpose) (expires_s : Nat) (plain : ByteArray)
    (scope : String := "") : String :=
  Signer.box keys.current purpose expires_s plain scope

private def boxedFieldsRaw (token : String) : Option (List Char × List Char × String) :=
  match token.toList with
  | 'v' :: '2' :: '.' :: rest => do
    let (id, rest) ← splitDot rest
    let (expires, body) ← splitDot rest
    some (id, expires, String.ofList body)
  | _ => none

@[no_expose] def boxedFields (token : String) : Option (Nat × Nat × String) := do
  let (id, expires, body) ← boxedFieldsRaw token
  let id ← Digits.ofCharsBounded? 10 maxDecimalDigits id
  let expires_s ← Digits.ofCharsBounded? 10 maxDecimalDigits expires
  some (id, expires_s, body)

/-- Decrypt and authenticate a token created by `box` for `purpose` and `scope` before expiry. -/
@[no_expose] def unbox? (keys : Keys) (purpose : Purpose) (now_s : Nat) (token : String)
    (scope : String := "") : Option ByteArray :=
  match boxedFieldsRaw token with
  | some (idChars, expChars, body) =>
    match Digits.ofCharsBounded? 10 keys.maxIdDigits idChars with
    | some id =>
      match keys.find? id with
      | some key =>
        if Digits.canonicalDec expChars && Digits.ltDec now_s expChars then
          aeadOpenBody? (boxKey key purpose) (boxAdRaw id (String.ofList expChars) purpose scope) body
        else none
      | none => none
    | none => none
  | none => none

private theorem byteArray_extract_append_left (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  apply ByteArray.ext
  apply Array.ext
  · change ((a ++ b).extract 0 a.size).size = a.size
    rw [ByteArray.size_extract, ByteArray.size_append]
    omega
  · intro i hi1 hi2
    have hlt : i < a.size := hi2
    have h1 : ((a ++ b).extract 0 a.size)[i]'hi1 =
        (a ++ b)[0 + i]'(by rw [ByteArray.size_append]; omega) :=
      ByteArray.getElem_extract hi1
    have h2 : (a ++ b)[0 + i]'(by rw [ByteArray.size_append]; omega) = a[i]'hlt := by
      simpa using ByteArray.getElem_append_left hlt (b := b)
    exact h1.trans h2

private theorem byteArray_extract_append_right (a b : ByteArray) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  apply ByteArray.ext
  apply Array.ext
  · change ((a ++ b).extract a.size (a ++ b).size).size = b.size
    rw [ByteArray.size_extract, ByteArray.size_append]
    omega
  · intro i hi1 hi2
    have hlt : i < b.size := hi2
    have h1 : ((a ++ b).extract a.size (a ++ b).size)[i]'hi1 =
        (a ++ b)[a.size + i]'(by rw [ByteArray.size_append]; omega) :=
      ByteArray.getElem_extract hi1
    have h2 : (a ++ b)[a.size + i]'(by rw [ByteArray.size_append]; omega) = b[i]'hlt := by
      rw [ByteArray.getElem_append_right (by omega)]
      simp
    exact h1.trans h2

private theorem boxedFieldsRaw_signerBox (s : Signer) (purpose : Purpose) (expires_s : Nat)
    (plain : ByteArray) (scope : String) :
    boxedFieldsRaw (Signer.box s purpose expires_s plain scope) =
      some (Digits.toChars 10 s.id, Digits.toChars 10 expires_s,
        aeadSealBody (boxKey s.key purpose)
          (boxNonce s.key (boxAd s.id expires_s purpose scope) plain)
          (boxAd s.id expires_s purpose scope) plain) := by
  have hlist :
      (Signer.box s purpose expires_s plain scope).toList =
        'v' :: '2' :: '.' :: ((decimal s.id).toList ++ '.' :: ((decimal expires_s).toList
          ++ '.' :: (aeadSealBody (boxKey s.key purpose)
            (boxNonce s.key (boxAd s.id expires_s purpose scope) plain)
            (boxAd s.id expires_s purpose scope) plain).toList)) := by
    simp [Signer.box]
  simp only [boxedFieldsRaw, hlist, decimal, String.toList_ofList,
    splitDot_append (dot_not_mem_toChars _),
    String.ofList_toList, Option.bind_eq_bind, Option.bind_some]

theorem aeadOpenBody?_seal (key : Aead.Key .chaCha20Poly1305) (nonce : Aead.Nonce)
    (ad plain : ByteArray) :
    aeadOpenBody? key ad (aeadSealBody key nonce ad plain) = some plain := by
  simp only [aeadOpenBody?, aeadSealBody, Base64.decode_encode, Option.bind_some]
  have hn : nonce.bytes.size = 12 := nonce.size_eq
  have hl : (nonce.bytes ++ Aead.encrypt key nonce ad plain).extract 0 12 = nonce.bytes := by
    rw [← hn]; exact byteArray_extract_append_left nonce.bytes _
  have hr : (nonce.bytes ++ Aead.encrypt key nonce ad plain).extract 12
      (nonce.bytes ++ Aead.encrypt key nonce ad plain).size = Aead.encrypt key nonce ad plain := by
    rw [← hn]; exact byteArray_extract_append_right nonce.bytes _
  rw [hl, hr]
  simp only [Aead.Nonce.ofBytes?, hn, ↓reduceDIte, Option.bind_some]
  exact Aead.decrypt_encrypt key nonce ad plain

theorem unbox?_signerBox {keys : Keys} {s : Signer} (hk : keys.find? s.id = some s.key)
    (purpose : Purpose) {now_s expires_s : Nat} (h : now_s < expires_s) (plain : ByteArray)
    (scope : String := "") :
    unbox? keys purpose now_s (Signer.box s purpose expires_s plain scope) scope = some plain := by
  have hlen := keys.length_le_maxIdDigits hk
  simp only [unbox?, boxedFieldsRaw_signerBox,
    Digits.ofCharsBounded?_toChars (b := 10) (by omega) (by omega) hlen,
    hk, Digits.canonicalDec_toChars, Digits.ltDec_toChars, h, decide_true, Bool.and_true,
    ↓reduceIte]
  exact aeadOpenBody?_seal (boxKey s.key purpose)
    (boxNonce s.key (boxAd s.id expires_s purpose scope) plain)
    (boxAd s.id expires_s purpose scope) plain

theorem unbox?_box (keys : Keys) (purpose : Purpose) {now_s expires_s : Nat} (h : now_s < expires_s)
    (plain : ByteArray) (scope : String := "") :
    unbox? keys purpose now_s (box keys purpose expires_s plain scope) scope = some plain :=
  unbox?_signerBox keys.find?_current purpose h plain scope

theorem unbox?_box_rotate (keys : Keys) {next : Signer} (hid : next.id ≠ keys.current.id)
    (purpose : Purpose) {now_s expires_s : Nat} (h : now_s < expires_s) (plain : ByteArray)
    (scope : String := "") :
    unbox? (keys.rotate next) purpose now_s (box keys purpose expires_s plain scope) scope =
      some plain :=
  unbox?_signerBox (by rw [Keys.find?_rotate hid]; exact keys.find?_current) purpose h plain scope

theorem unbox?_box_expired (keys : Keys) (s : Signer) (purpose : Purpose) {now_s expires_s : Nat}
    (h : expires_s ≤ now_s) (plain : ByteArray) (scope : String := "") :
    unbox? keys purpose now_s (Signer.box s purpose expires_s plain scope) scope = none := by
  have hlt : ¬ now_s < expires_s := by omega
  simp only [unbox?, boxedFieldsRaw_signerBox, Digits.canonicalDec_toChars, Digits.ltDec_toChars, hlt,
    decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  split
  · split <;> rfl
  · rfl

/-- Derive a 32-byte ChaCha20-Poly1305 key using domain-separated KDF label `kdfPrefix`
(leading `0xff` never occurs in UTF-8, separating derived keys from `v1` MACs). -/
def aeadKey (key : Hmac.Key) (kdfPrefix : ByteArray) : Aead.Key .chaCha20Poly1305 :=
  ⟨key.mac (⟨#[0xff]⟩ ++ kdfPrefix), Hmac.size_mac _ _⟩

/-- Seal `plain` under the current key using KDF label `kdfPrefix`, an explicit 12-byte `nonce`,
and key-id-bound associated data `ad`, without an expiry timestamp (for at-rest secrets). -/
@[no_expose] def aeadSealWithNonce (keys : Keys) (kdfPrefix : ByteArray) (nonce : Aead.Nonce)
    (ad : Nat → ByteArray) (plain : ByteArray) : String :=
  let s := keys.current
  "v1." ++ decimal s.id ++ "." ++ aeadSealBody (aeadKey s.key kdfPrefix) nonce (ad s.id) plain

/-- Seal `plain` under the current key using KDF label `kdfPrefix`, a deterministic SIV-like nonce
derived from `(key, noncePrefix, ad, plain)`, and key-id-bound associated data `ad`, without an
expiry timestamp. -/
@[no_expose] def aeadSeal (keys : Keys) (kdfPrefix : ByteArray) (ad : Nat → ByteArray)
    (plain : ByteArray) (noncePrefix : ByteArray := "lanes-aead-nonce\x00".toUTF8) : String :=
  let s := keys.current
  let associated := ad s.id
  let nonce : Aead.Nonce :=
    ⟨(s.key.mac (⟨#[0xff]⟩ ++ noncePrefix ++ frame associated ++ frame plain)).extract 0 12,
      by simp [ByteArray.size_extract, Hmac.size_mac]⟩
  aeadSealWithNonce keys kdfPrefix nonce ad plain

private def sealedFieldsRaw (sealed : String) : Option (List Char × String) :=
  match sealed.toList with
  | 'v' :: '1' :: '.' :: rest =>
    (splitDot rest).map fun (idChars, bodyChars) => (idChars, String.ofList bodyChars)
  | _ => none

/-- Open a ciphertext produced by `aeadSeal` or `aeadSealWithNonce` using KDF label `kdfPrefix`
and key-id-bound `ad`. -/
@[no_expose] def aeadOpen? (keys : Keys) (kdfPrefix : ByteArray) (ad : Nat → ByteArray)
    (sealed : String) : Option ByteArray :=
  match sealedFieldsRaw sealed with
  | some (idChars, body) =>
    match Digits.ofCharsBounded? 10 keys.maxIdDigits idChars with
    | some id =>
      match keys.find? id with
      | some k => aeadOpenBody? (aeadKey k kdfPrefix) (ad id) body
      | none => none
    | none => none
  | none => none

private theorem sealedFieldsRaw_aeadSealWithNonce (keys : Keys) (kdfPrefix : ByteArray)
    (nonce : Aead.Nonce) (ad : Nat → ByteArray) (plain : ByteArray) :
    sealedFieldsRaw (aeadSealWithNonce keys kdfPrefix nonce ad plain) =
      some (Digits.toChars 10 keys.current.id,
        aeadSealBody (aeadKey keys.current.key kdfPrefix) nonce (ad keys.current.id) plain) := by
  have hlist :
      (aeadSealWithNonce keys kdfPrefix nonce ad plain).toList =
        'v' :: '1' :: '.' :: ((decimal keys.current.id).toList ++ '.' ::
          (aeadSealBody (aeadKey keys.current.key kdfPrefix) nonce (ad keys.current.id) plain).toList) := by
    simp [aeadSealWithNonce]
  simp only [sealedFieldsRaw, hlist, decimal, String.toList_ofList,
    splitDot_append (dot_not_mem_toChars _), String.ofList_toList, Option.map_some]

theorem aeadOpen?_sealWithNonce_of {keys seals : Keys}
    (hk : keys.find? seals.current.id = some seals.current.key)
    (kdfPrefix : ByteArray) (nonce : Aead.Nonce) (ad : Nat → ByteArray) (plain : ByteArray) :
    aeadOpen? keys kdfPrefix ad (aeadSealWithNonce seals kdfPrefix nonce ad plain) = some plain := by
  have hlen := keys.length_le_maxIdDigits hk
  simp only [aeadOpen?, sealedFieldsRaw_aeadSealWithNonce,
    Digits.ofCharsBounded?_toChars (b := 10) (by omega) (by omega) hlen, hk]
  exact aeadOpenBody?_seal (aeadKey seals.current.key kdfPrefix) nonce (ad seals.current.id) plain

theorem aeadOpen?_sealWithNonce (keys : Keys) (kdfPrefix : ByteArray) (nonce : Aead.Nonce)
    (ad : Nat → ByteArray) (plain : ByteArray) :
    aeadOpen? keys kdfPrefix ad (aeadSealWithNonce keys kdfPrefix nonce ad plain) = some plain :=
  aeadOpen?_sealWithNonce_of keys.find?_current kdfPrefix nonce ad plain

theorem aeadOpen?_seal (keys : Keys) (kdfPrefix : ByteArray) (ad : Nat → ByteArray)
    (plain : ByteArray) (noncePrefix : ByteArray := "lanes-aead-nonce\x00".toUTF8) :
    aeadOpen? keys kdfPrefix ad (aeadSeal keys kdfPrefix ad plain noncePrefix) = some plain :=
  aeadOpen?_sealWithNonce keys kdfPrefix _ ad plain

theorem aeadOpen?_seal_rotate (keys : Keys) {next : Signer} (hid : next.id ≠ keys.current.id)
    (kdfPrefix : ByteArray) (ad : Nat → ByteArray) (plain : ByteArray)
    (noncePrefix : ByteArray := "lanes-aead-nonce\x00".toUTF8) :
    aeadOpen? (keys.rotate next) kdfPrefix ad (aeadSeal keys kdfPrefix ad plain noncePrefix) =
      some plain :=
  aeadOpen?_sealWithNonce_of (by rw [Keys.find?_rotate hid]; exact keys.find?_current)
    kdfPrefix _ ad plain

theorem aeadOpen?_eq_some {keys : Keys} {kdfPrefix : ByteArray} {ad : Nat → ByteArray}
    {sealed : String} {plain : ByteArray}
    (h : aeadOpen? keys kdfPrefix ad sealed = some plain) :
    ∃ (id : Nat) (k : Hmac.Key) (nonce : Aead.Nonce) (raw : ByteArray),
      keys.find? id = some k ∧
      Aead.decrypt (aeadKey k kdfPrefix) nonce (ad id) (raw.extract 12 raw.size) = some plain := by
  unfold aeadOpen? at h
  split at h
  · split at h
    · rename_i id _
      split at h
      · rename_i k hk
        simp only [aeadOpenBody?, Option.bind_eq_some_iff] at h
        obtain ⟨raw, -, nonce, -, hdec⟩ := h
        exact ⟨id, k, nonce, raw, hk, hdec⟩
      · cases h
    · cases h
  · cases h

/-! ## Typed encrypted tokens -/

/-- The most bytes of a token `Box.box` makes and `Box.unbox?` reads. A browser keeps a cookie of
4096 bytes, its name, value and attributes together (RFC 6265 §6.1), and drops a longer one
without a word: this leaves 296 of them for the name and attributes. -/
def box_max : Nat := 3800

/-- A purpose whose tokens carry a value of `α`, written as JSON text. A token opens only under the
purpose it was sealed for, so what a box seals opens as its `α` or not at all, provided no other
box shares its purpose's name: the type does not enforce that, the names do. The library's own
purposes are named `lanes-…` (`Http.Flash.box`, `OAuth.Ticket.box`, the live tokens), a prefix an
application leaves to it. The scope a token is bound to, such as a session, is given where it is
made and opened. Use it instead of a token or cookie value built by hand, such as an id in plain
text or fields joined with `.`. -/
structure Box (α : Type) where
  purpose : Purpose

namespace Box

variable {α : Type} [ToJson α] [FromJson α]

/-- `a` encrypted for `b`'s purpose under the current key, bound to `scope` and refused from
`expires_s`; `none` when the token would pass `box_max` bytes. -/
def box (b : Box α) (keys : Keys) (expires_s : Nat) (a : α) (scope : String := "") :
    Option String :=
  let t := Auth.box keys b.purpose expires_s (Json.text a).toUTF8 scope
  if t.utf8ByteSize ≤ box_max then some t else none

/-- The value a token carries, if it is at most `box_max` bytes, decrypts and authenticates for
`b`'s purpose and `scope` before its expiry, and reads as an `α`. -/
def unbox? (b : Box α) (keys : Keys) (now_s : Nat) (token : String) (scope : String := "") :
    Option α :=
  if token.utf8ByteSize ≤ box_max then
    (Auth.unbox? keys b.purpose now_s token scope).bind fun bytes =>
      (String.fromUTF8? bytes).bind Json.ofText?
  else none

end Box

end Lanes.Auth
