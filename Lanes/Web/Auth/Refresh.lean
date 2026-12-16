/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.OAuth
public import Lanes.Lib.Crypto.Aead

/-!
# OAuth token encryption at rest and refresh protocol

Pure decisions for keeping OAuth refresh and access tokens encrypted in the database and refreshing
expired access tokens (RFC 6749 §5.1, §5.2, §6):

- **`TokenCipher`** seals and opens `Secret` tokens with ChaCha20-Poly1305 (`Lanes.Aead`) under
  key-rotated `Auth.Keys`. Associated data binds `(keyId, provider, subject, kind)` using
  length-prefixed framing (`Auth.frame`), so a ciphertext cannot be transplanted across users,
  providers, or token kinds (`refresh` vs `access`).
- **`Refresh`** builds the `grant_type=refresh_token` form body (`Refresh.request`), classifies
  the token endpoint's HTTP response into a typed sum type (`Refresh.Result`: `.refreshed`,
  `.revoked`, `.transient`, `.rejected`) so `invalid_grant` revokes the grant while network errors,
  HTTP 429, and HTTP 5xx never revoke it, and decides whether a cached access token needs
  refreshing (`Refresh.needsRefresh`).

`Lanes/Web/Auth/Rows.lean` provides the `OAuthTokens` table, `Lanes/Web/Auth/RefreshSound.lean`
proves the round-trip, AAD injectivity, and classification theorems, and `Lanes/Web/IO/SignIn.lean`
performs the outbound HTTP refresh and user-authenticated API calls (`SignIn.refresh`,
`SignIn.callAsUser`).
-/

@[expose] public section

namespace Lanes.OAuth

/-- Which OAuth token a ciphertext holds, bound into its AEAD associated data so an access-token
ciphertext cannot be substituted for a refresh-token ciphertext. -/
inductive TokenKind where
  | refresh
  | access
  deriving DecidableEq, Repr, Hashable

def TokenKind.label : TokenKind → String
  | .refresh => "refresh"
  | .access => "access"

theorem TokenKind.label_inj {a b : TokenKind} (h : a.label = b.label) : a = b := by
  cases a <;> cases b <;> simp [label] at h <;> rfl

namespace TokenCipher

/-- KDF label for OAuth `v1` tokens encrypted at rest, domain-separated from `Auth.message`
(leading `0xff` never occurs in UTF-8), `Auth.formMessage`, and `Auth.boxKeyInput`. -/
def keyPrefix : ByteArray := "lanes-oauth-token-key\x00".toUTF8

/-- Nonce-derivation label for deterministic OAuth `v1` token encryption. -/
def noncePrefix : ByteArray := "lanes-oauth-token-nonce\x00".toUTF8

/-- Derive the 32-byte ChaCha20-Poly1305 key from `k`, preserving the `v1` derivation
(`0xff || "lanes-oauth-token-key\x00"`). -/
def key (k : Hmac.Key) : Aead.Key .chaCha20Poly1305 :=
  Auth.aeadKey k keyPrefix

/-- Length-prefixed AEAD associated data binding `(keyId, provider, subject, kind)` so a ciphertext
cannot be transplanted across keys, providers, users, or token kinds. -/
def ad (keyId : Nat) (provider subject : String) (kind : TokenKind) : ByteArray :=
  "lanes-oauth-v1\x00".toUTF8
    ++ Auth.frame (Auth.decimal keyId).toUTF8
    ++ Auth.frame provider.toUTF8
    ++ Auth.frame subject.toUTF8
    ++ Auth.frame kind.label.toUTF8

/-- Encrypt and authenticate `token` for `(provider, subject, kind)` using the current signer in
`keys` and an explicit 12-byte `nonce`. -/
def encryptWithNonce (keys : Auth.Keys) (nonce : Aead.Nonce)
    (provider subject : String) (kind : TokenKind) (token : Secret) : String :=
  Auth.aeadSealWithNonce keys keyPrefix nonce (ad · provider subject kind) token.reveal.toUTF8

/-- Encrypt and authenticate `token` for `(provider, subject, kind)` using the current signer in
`keys` and a deterministic SIV-like nonce derived from `(key, ad, plaintext)`. -/
def encrypt (keys : Auth.Keys) (provider subject : String) (kind : TokenKind)
    (token : Secret) : String :=
  Auth.aeadSeal keys keyPrefix (ad · provider subject kind) token.reveal.toUTF8 noncePrefix

/-- Decrypt and authenticate a ciphertext produced by `encrypt` or `encryptWithNonce`, verifying
that it matches `(provider, subject, kind)` under the key named by its key id. -/
def decrypt? (keys : Auth.Keys) (provider subject : String) (kind : TokenKind)
    (sealed : String) : Option Secret :=
  (Auth.aeadOpen? keys keyPrefix (ad · provider subject kind) sealed).bind fun plain =>
    (String.fromUTF8? plain).map (⟨·⟩)

end TokenCipher

namespace Refresh

/-- The form posted to the token endpoint to refresh an access token (RFC 6749 §6), authenticating
the client with `client_secret_post` matching `OAuth.tokenForm`. -/
def request (client : Client) (refreshToken : Secret) (scope : Option String := none) :
    List (String × String) :=
  let base := [
    ("grant_type", "refresh_token"),
    ("refresh_token", refreshToken.reveal),
    ("client_id", client.id),
    ("client_secret", client.secret.reveal)
  ]
  match scope with
  | some s => base ++ [("scope", s)]
  | none => base

/-- Classified outcome of an OAuth 2.0 refresh-token exchange (RFC 6749 §5.1, §5.2, §6).
Plaintext tokens are wrapped in `Secret`, so `Repr` never leaks them. -/
inductive Result where
  /-- Provider issued a fresh bearer access token (and optionally rotated the refresh token). -/
  | refreshed (access : Secret) (expiresIn_s : Option Nat)
      (rotatedRefresh : Option Secret) (scope : Option String)
  /-- Provider returned OAuth `invalid_grant`: the grant or refresh token is revoked or expired, so
  the caller should mark the stored grant revoked. -/
  | revoked (error : String)
  /-- Transient failure (network error, timeout, HTTP 429/5xx, or `temporarily_unavailable`):
  callers must NOT revoke the stored grant. -/
  | transient (reason : String)
  /-- Other non-transient 4xx or malformed reply (not `invalid_grant`). -/
  | rejected (reason : String)
  deriving DecidableEq, Repr

/-- Classify a token endpoint HTTP status and body for a `refresh_token` request.
HTTP 429 and 5xx are always `.transient` (even with non-JSON bodies from proxies/load balancers).
OAuth `error = "invalid_grant"` is `.revoked`; `error = "temporarily_unavailable"` is `.transient`. -/
def parse (status : Nat) (body : ByteArray) : Result :=
  if status == 429 || 500 ≤ status then
    .transient s!"status {status}"
  else
    match (String.fromUTF8? body).map Json.parse with
    | some (.ok j) =>
      match Jose.str? j "error" with
      | some "invalid_grant" => .revoked "invalid_grant"
      | some "temporarily_unavailable" => .transient "temporarily_unavailable"
      | some e => .rejected e
      | none =>
        match Jose.str? j "access_token", Jose.str? j "token_type" with
        | some access, some kind =>
          if status == 200 && kind.toLower == "bearer" then
            let expiresIn_s := (j.getObjValAs? Nat "expires_in").toOption
            let rotatedRefresh := (Jose.str? j "refresh_token").map (⟨·⟩)
            let scope := Jose.str? j "scope"
            .refreshed ⟨access⟩ expiresIn_s rotatedRefresh scope
          else
            .rejected "no bearer token"
        | _, _ =>
          if status == 200 then .rejected "no access token"
          else .rejected s!"status {status}"
    | _ =>
      if status == 200 then .rejected "not JSON"
      else .rejected s!"status {status}"

/-- Classify the HTTP client's answer to a `refresh_token` request: transport/timeout failures are
`.transient` and never revoke the grant. -/
def answer : Except Http.Client.Failure Http.Response → Result
  | .error why => .transient s!"no answer: {why}"
  | .ok r => parse r.status r.body

/-- Whether an access token expiring at `expiresAt_s` should be refreshed at `now_s`, allowing
`skew_s` seconds of clock skew / safety margin. Computed in `Int` to avoid `Int64` overflow. -/
def needsRefresh (now_s expiresAt_s skew_s : Int64) : Bool :=
  expiresAt_s.toInt ≤ now_s.toInt + skew_s.toInt

/-- Compute the access token's expiry timestamp in Unix seconds from `now_s` and the provider's
optional `expires_in` (falling back to `defaultTtl_s`). -/
def expiresAt (now_s : Int64) (expiresIn_s : Option Nat) (defaultTtl_s : Nat := 3600) : Int64 :=
  Int64.ofInt (now_s.toInt + (expiresIn_s.getD defaultTtl_s : Int))

end Refresh

end Lanes.OAuth
