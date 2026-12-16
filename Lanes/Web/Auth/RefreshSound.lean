/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.Refresh
public import Lanes.Web.Auth.TokenSound
import all Lanes.Web.Auth.Refresh

/-!
Soundness theorems for `Lanes/Web/Auth/Refresh.lean`:

- **Encrypted token round-trip & rotation (`TokenCipher.decrypt?_encrypt`,
  `TokenCipher.decrypt?_encryptWithNonce`, `TokenCipher.decrypt?_encrypt_rotate`):** encrypting a
  `Secret` token under `(provider, subject, kind)` decrypts back to the exact `Secret`, including
  after key rotation.
- **AAD user/provider/kind binding (`TokenCipher.ad_inj`, `TokenCipher.decrypt?_eq_some`):**
  distinct `(keyId, provider, subject, kind)` tuples produce distinct AEAD associated data, and
  `decrypt?` succeeds only when ChaCha20-Poly1305 authenticates the ciphertext under that exact AAD.
- **Refresh protocol classification (`Refresh.answer_revoked_iff`, `Refresh.answer_refreshed_iff`,
  `Refresh.answer_error_transient`, `Refresh.parse_5xx_transient`, `Refresh.parse_429_transient`,
  `Refresh.needsRefresh_iff`):** transport errors, HTTP 429, and HTTP 5xx are always `.transient`
  (never `.revoked`); `.revoked` occurs iff the provider returned `invalid_grant`; `.refreshed`
  occurs iff the provider returned HTTP 200 with a bearer `access_token` and no `error`.
-/

@[expose] public section

namespace Lanes.OAuth

namespace TokenCipher

private theorem decrypt?_of_open? {keys : Auth.Keys} {provider subject : String} {kind : TokenKind}
    {sealed : String} {token : Secret}
    (h : Auth.aeadOpen? keys keyPrefix (ad · provider subject kind) sealed = some token.reveal.toUTF8) :
    decrypt? keys provider subject kind sealed = some token := by
  simp only [decrypt?, h, Option.bind_some, String.toUTF8_eq_toByteArray, fromUTF8?_toByteArray,
    Option.map_some]

/-- Encrypting a token with an explicit nonce decrypts back to the exact `Secret`. -/
theorem decrypt?_encryptWithNonce (keys : Auth.Keys) (nonce : Aead.Nonce)
    (provider subject : String) (kind : TokenKind) (token : Secret) :
    decrypt? keys provider subject kind (encryptWithNonce keys nonce provider subject kind token) =
      some token :=
  decrypt?_of_open? (Auth.aeadOpen?_sealWithNonce keys keyPrefix nonce _ _)

/-- Encrypting a token with the derived nonce decrypts back to the exact `Secret`. -/
theorem decrypt?_encrypt (keys : Auth.Keys) (provider subject : String) (kind : TokenKind)
    (token : Secret) :
    decrypt? keys provider subject kind (encrypt keys provider subject kind token) = some token :=
  decrypt?_of_open? (Auth.aeadOpen?_seal keys keyPrefix _ _ noncePrefix)

/-- A token encrypted before a key rotation to a new id still decrypts after the rotation. -/
theorem decrypt?_encrypt_rotate (keys : Auth.Keys) {next : Auth.Signer} (hid : next.id ≠ keys.current.id)
    (provider subject : String) (kind : TokenKind) (token : Secret) :
    decrypt? (keys.rotate next) provider subject kind (encrypt keys provider subject kind token) =
      some token :=
  decrypt?_of_open? (Auth.aeadOpen?_seal_rotate keys hid keyPrefix _ _ noncePrefix)

private theorem eq_of_toUTF8 {a b : String} (h : a.toUTF8 = b.toUTF8) : a = b := by
  have h' : a.toByteArray = b.toByteArray := by
    simpa only [String.toUTF8_eq_toByteArray] using h
  have := congrArg String.fromUTF8? h'
  rw [fromUTF8?_toByteArray, fromUTF8?_toByteArray] at this
  exact Option.some.inj this

private theorem decimal_inj {a b : Nat} (h : Auth.decimal a = Auth.decimal b) : a = b := by
  have h1 : Digits.toChars 10 a = Digits.toChars 10 b := by
    have := congrArg String.toList h
    simpa [Auth.decimal] using this
  have h2 := congrArg (Digits.ofChars? 10) h1
  simp only [Digits.ofChars?_toChars (b := 10) (by omega) (by omega), Option.some.injEq] at h2
  exact h2

private theorem byteArray_append_left_cancel {p a b : ByteArray} (h : p ++ a = p ++ b) : a = b := by
  have hd := congrArg (fun x : ByteArray => x.data.toList) h
  simp only [ByteArray.data_append, Array.toList_append] at hd
  exact ByteArray.ext (Array.ext' (List.append_cancel_left hd))

/-- **AAD binding injectivity:** distinct `(keyId, provider, subject, kind)` tuples always produce
distinct AEAD associated data, so a ciphertext cannot be transplanted across keys, providers,
subjects, or token kinds (`refresh` vs `access`). -/
theorem ad_inj {id1 id2 : Nat} {p1 p2 s1 s2 : String} {k1 k2 : TokenKind}
    (h : ad id1 p1 s1 k1 = ad id2 p2 s2 k2) :
    id1 = id2 ∧ p1 = p2 ∧ s1 = s2 ∧ k1 = k2 := by
  unfold ad at h
  simp only [ByteArray.append_assoc] at h
  have h1 := byteArray_append_left_cancel h
  obtain ⟨hid, h2⟩ := Auth.frame_append_inj h1
  obtain ⟨hp, h3⟩ := Auth.frame_append_inj h2
  obtain ⟨hs, h4⟩ := Auth.frame_append_inj h3
  have hk : k1.label.toUTF8 = k2.label.toUTF8 := by
    have h4' : Auth.frame k1.label.toUTF8 ++ ByteArray.empty =
        Auth.frame k2.label.toUTF8 ++ ByteArray.empty := by
      simpa using h4
    exact (Auth.frame_append_inj h4').1
  exact ⟨decimal_inj (eq_of_toUTF8 hid), eq_of_toUTF8 hp, eq_of_toUTF8 hs,
    TokenKind.label_inj (eq_of_toUTF8 hk)⟩

/-- `decrypt?` succeeds only when `keys` contains the ciphertext's key id and ChaCha20-Poly1305
authenticates the ciphertext under the exact `(id, provider, subject, kind)` AAD. -/
theorem decrypt?_eq_some {keys : Auth.Keys} {provider subject : String} {kind : TokenKind}
    {sealed : String} {token : Secret}
    (h : decrypt? keys provider subject kind sealed = some token) :
    ∃ (id : Nat) (k : Hmac.Key) (nonce : Aead.Nonce) (raw plain : ByteArray), keys.find? id = some k ∧
      Aead.decrypt (key k) nonce (ad id provider subject kind) (raw.extract 12 raw.size) =
        some plain ∧
      String.fromUTF8? plain = some token.reveal := by
  simp only [decrypt?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨plain, hopen, s, hutf8, htok⟩ := h
  subst htok
  obtain ⟨id, k, nonce, raw, hk, hdec⟩ := Auth.aeadOpen?_eq_some hopen
  exact ⟨id, k, nonce, raw, plain, hk, hdec, hutf8⟩

end TokenCipher

namespace Refresh

/-- `needsRefresh` holds iff `expiresAt_s ≤ now_s + skew_s` in exact integers. -/
theorem needsRefresh_iff (now_s expiresAt_s skew_s : Int64) :
    needsRefresh now_s expiresAt_s skew_s = true ↔ expiresAt_s.toInt ≤ now_s.toInt + skew_s.toInt := by
  simp [needsRefresh]

/-- Transport/timeout errors from the HTTP client are always `.transient` (never `.revoked`). -/
theorem answer_error_transient (why : Http.Client.Failure) :
    answer (.error why) = .transient s!"no answer: {why}" := rfl

/-- HTTP 5xx responses are always `.transient` regardless of body (never `.revoked`). -/
theorem parse_5xx_transient {status : Nat} (h : 500 ≤ status) (body : ByteArray) :
    parse status body = .transient s!"status {status}" := by
  simp [parse, h]

/-- HTTP 429 Too Many Requests responses are always `.transient` (never `.revoked`). -/
theorem parse_429_transient (body : ByteArray) :
    parse 429 body = .transient s!"status {429}" := by
  simp [parse]

/-- `Refresh.answer` classifies a reply as `.revoked` iff the provider returned a non-transient
HTTP status (`≠ 429` and `< 500`) with a JSON body containing `"error": "invalid_grant"`. -/
theorem answer_revoked_iff {resp : Except Http.Client.Failure Http.Response} {err : String} :
    answer resp = .revoked err ↔
      err = "invalid_grant" ∧
      ∃ r j, resp = .ok r ∧ r.status ≠ 429 ∧ r.status < 500 ∧
        (String.fromUTF8? r.body).map Json.parse = some (.ok j) ∧
        Jose.str? j "error" = some "invalid_grant" := by
  constructor
  · intro h
    cases resp with
    | error why => simp [answer] at h
    | ok r =>
      simp only [answer, parse] at h
      split at h
      · cases h
      · rename_i hnt
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hnt
        have h429 : r.status ≠ 429 := hnt.1
        have h500 : r.status < 500 := Nat.lt_of_not_le hnt.2
        split at h
        · rename_i j hj
          split at h
          · cases h
            exact ⟨rfl, r, j, rfl, h429, h500, hj, ‹_›⟩
          · cases h
          · cases h
          · split at h
            · split at h <;> cases h
            · split at h <;> cases h
        · split at h <;> cases h
  · rintro ⟨rfl, r, j, rfl, h429, h500, hj, herr⟩
    have hnt : ¬ ((r.status == 429 || decide (500 ≤ r.status)) = true) := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]
      exact ⟨h429, by omega⟩
    simp [answer, parse, hnt, hj, herr]

/-- `Refresh.answer` classifies a reply as `.refreshed` iff the provider returned HTTP 200 with a
JSON body containing no `"error"`, a `"bearer"` `"token_type"` (case-insensitive), and an
`"access_token"` matching `access`, along with the parsed `expires_in`, `refresh_token`, and
`scope`. -/
theorem answer_refreshed_iff {resp : Except Http.Client.Failure Http.Response}
    {access : Secret} {expiresIn_s : Option Nat} {rotatedRefresh : Option Secret}
    {scope : Option String} :
    answer resp = .refreshed access expiresIn_s rotatedRefresh scope ↔
      ∃ r j kind, resp = .ok r ∧ r.status = 200 ∧
        (String.fromUTF8? r.body).map Json.parse = some (.ok j) ∧
        Jose.str? j "error" = none ∧
        Jose.str? j "access_token" = some access.reveal ∧
        Jose.str? j "token_type" = some kind ∧
        kind.toLower = "bearer" ∧
        expiresIn_s = (j.getObjValAs? Nat "expires_in").toOption ∧
        rotatedRefresh = (Jose.str? j "refresh_token").map (⟨·⟩) ∧
        scope = Jose.str? j "scope" := by
  constructor
  · intro h
    cases resp with
    | error why => simp [answer] at h
    | ok r =>
      simp only [answer, parse] at h
      split at h
      · cases h
      · split at h
        · rename_i j hj
          split at h
          · cases h
          · cases h
          · cases h
          · rename_i hnoerr
            split at h
            · rename_i tok kind htok hkind
              split at h
              · rename_i hok
                cases h
                simp only [Bool.and_eq_true, beq_iff_eq] at hok
                exact ⟨r, j, kind, rfl, hok.1, hj, hnoerr, htok, hkind, hok.2, rfl, rfl, rfl⟩
              · cases h
            · split at h <;> cases h
        · split at h <;> cases h
  · rintro ⟨r, j, kind, rfl, h200, hj, hnoerr, htok, hkind, hbearer, hexp, hrot, hscope⟩
    cases access with
    | mk acc =>
      subst hexp hrot hscope
      simp [answer, parse, h200, hj, hnoerr, htok, hkind, hbearer]

end Refresh

end Lanes.OAuth
