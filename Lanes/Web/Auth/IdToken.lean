/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.Jose
public import Lanes.Lib.Crypto.Sha512
public import Lanes.Data.Secret

/-!
An OpenID Connect ID token (OpenID Connect Core §2, §3.1.3.6, §3.1.3.7): a JWS whose claims say
who signed in, for which client, until when, when issued/authenticated, under what context class
(`acr`), for which access token (`at_hash`), and in answer to which request (its nonce). `verify`
checks the signature (`Jose.verify`), reads the claims and checks each; `verify_accepted` says that
a token it accepts is signed by a key of the set for an algorithm of the allow-list (RS256, ES256,
PS256, or EdDSA) and that every check of `Accepted` holds.
-/

@[expose] public section

namespace Lanes.OAuth

def DisplayName.maxChars : Nat := 64

/-- Not a control character (C0, DEL, C1), a line or paragraph separator, or a mark that
reorders the text around it (bidirectional embeddings, overrides and isolates). -/
def DisplayName.allowed (c : Char) : Bool :=
  let v := c.val
  !(v < 0x20 || (0x7f ≤ v && v < 0xa0) || v == 0x2028 || v == 0x2029
    || (0x202a ≤ v && v ≤ 0x202e) || (0x2066 ≤ v && v ≤ 0x2069))

def DisplayName.Valid (s : String) : Prop :=
  0 < s.length ∧ s.length ≤ DisplayName.maxChars ∧ s.all DisplayName.allowed = true

/-- A name to show for a user, as the provider gave it: text nobody checked, of at most
`maxChars` characters, none of them a control character. Show it as text, which `Html` escapes,
and never as markup, a URL or a header of a response. -/
structure DisplayName where
  val : String
  valid : DisplayName.Valid val
  deriving DecidableEq, Repr, Hashable

namespace DisplayName

instance (s : String) : Decidable (Valid s) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def of? (s : String) : Option DisplayName :=
  if h : Valid s then some ⟨s, h⟩ else none

/-- What a provider sends, made a name: its control characters dropped, blanks trimmed, cut to
`maxChars`; none when nothing is left. -/
def clean (raw : String) : Option DisplayName :=
  let kept := String.ofList (raw.toList.filter allowed)
  of? (String.ofList (kept.trimAscii.toString.toList.take maxChars))

theorem of?_val (n : DisplayName) : of? n.val = some n := by
  simp [of?, n.valid]

theorem length_le (n : DisplayName) : n.val.length ≤ maxChars := n.valid.2.1

end DisplayName

/-- Who signed in. A user is named by `issuer` and `subject` together, which do not change; the
email is the provider's, and `emailVerified` whether the provider says it checked the address.
`name` is what the provider calls the user, for display only: anyone may choose it.
`hostedDomain` is the domain the provider says administers the account, such as a Google Workspace
domain (Google's `hd` claim): an address at a domain that its owner controls, unlike a verified
address alone, which a personal account may keep after the domain's owner has let it go. A
provider that attests no domain leaves it `none`. `picture` carries a profile picture URL when
returned by the provider's UserInfo endpoint. `acr` and `authTime` carry the provider's
Authentication Context Class Reference and authentication timestamp (seconds since the epoch)
when present in the ID token. -/
structure Identity where
  issuer : String
  subject : String
  email : Option String := none
  emailVerified : Bool := false
  name : Option DisplayName := none
  picture : Option String := none
  hostedDomain : Option String := none
  acr : Option String := none
  authTime : Option Nat := none
  deriving DecidableEq, Repr, Hashable

namespace IdToken

/-- The claims that are checked or used. Times are seconds since the epoch. -/
structure Claims where
  iss : String
  sub : String
  aud : List String
  azp : Option String := none
  exp : Nat
  nbf : Option Nat := none
  /-- Time at which the JWT was issued (`iat`, RFC 7519 §4.1.6, OIDC Core §2). -/
  iat : Option Nat := none
  /-- Time when the end-user authentication occurred (`auth_time`, OIDC Core §2). -/
  authTime : Option Nat := none
  /-- Authentication Context Class Reference (`acr`, OIDC Core §2). -/
  acr : Option String := none
  /-- Access Token hash value (`at_hash`, OIDC Core §3.1.3.6). -/
  atHash : Option String := none
  nonce : Option String := none
  email : Option String := none
  emailVerified : Bool := false
  /-- OpenID Connect's `name`, which the `profile` scope asks for. -/
  name : Option String := none
  /-- Google's `hd`: the Workspace domain of the account, absent for a personal one. -/
  hd : Option String := none
  deriving DecidableEq, Repr

def Claims.identity (c : Claims) : Identity :=
  { issuer := c.iss, subject := c.sub, email := c.email, emailVerified := c.emailVerified
    name := c.name.bind DisplayName.clean, hostedDomain := c.hd, acr := c.acr,
    authTime := c.authTime }

/-- Expected `at_hash` value for an access token under `alg` (OpenID Connect Core §3.1.3.6):
base64url without padding of the left-most half of the hash associated with `alg` (SHA-256 for
RS256/ES256/PS256; SHA-512 for EdDSA/Ed25519). -/
def atHash (alg : Jose.Alg) (accessToken : String) : String :=
  let half := match alg with
    | .rs256 | .es256 | .ps256 => (Sha256.hash accessToken.toUTF8).extract 0 16
    | .eddsa => (Sha512.hash accessToken.toUTF8).extract 0 32
  Base64.encode .rawUrl half

/-- How the `at_hash` claim (OpenID Connect Core §3.1.3.6) is checked against an access token.
Carries `Secret` so `Repr` never prints the access token. -/
inductive AtHashCheck where
  /-- Do not check `at_hash`. -/
  | ignore
  /-- If `at_hash` is present in the ID token, it must match `atHash alg accessToken.reveal`. -/
  | ifPresent (accessToken : Secret)
  /-- `at_hash` must be present in the ID token and match `atHash alg accessToken.reveal`. -/
  | required (accessToken : Secret)
  deriving DecidableEq, Repr

/-- What a token must say to be accepted now. -/
structure Expect where
  issuers : List String
  clientId : String
  nonce : String
  now_s : Nat
  /-- How far the provider's clock may be from this one, either way. -/
  skew_s : Nat
  /-- If `some maxAge`, require `auth_time` present and `now_s ≤ auth_time + maxAge + skew_s`
  (OpenID Connect Core §3.1.3.7 item 13). -/
  maxAge_s : Option Nat := none
  /-- If non-empty, require `acr` present and in this list (OpenID Connect Core §2). -/
  allowedAcrs : List String := []
  /-- How `at_hash` is checked against the companion access token (OpenID Connect Core §3.1.3.6). -/
  atHash : AtHashCheck := .ignore

inductive Refusal where
  | jose (why : Jose.Refusal)
  /-- The payload is not JSON with the claims as their types, or `sub` is empty. -/
  | malformed
  | issuer
  | audience
  | authorizedParty
  | expired
  | notYetValid
  | issuedInFuture
  | authTime
  | acr
  | atHash
  | nonce
  deriving DecidableEq, Repr

/-- A member that is absent, or of the type `read` reads. -/
def optional (j : Json) (name : String) (read : Json → Option α) : Option (Option α) :=
  match j.getObjVal? name with
  | .error _ => some none
  | .ok v => (read v).map some

def string? : Json → Option String
  | .str s => some s
  | _ => none

private def nat? (j : Json) : Option Nat := j.getNat?.toOption

/-- `aud`: one string, or an array of strings. -/
private def audience? : Json → Option (List String)
  | .str s => some [s]
  | .arr xs => xs.toList.mapM string?
  | _ => none

/-- `exp`, `nbf`, `iat` and `auth_time` must be whole seconds; `email_verified` a Boolean, `false`
when absent; `acr`, `at_hash`, `name` and `hd` strings when present. -/
@[no_expose] def Claims.read (payload : ByteArray) : Option Claims := do
  let j ← (String.fromUTF8? payload).bind fun text => (Json.parseUnique text).toOption
  let iss ← (j.getObjVal? "iss").toOption.bind string?
  let sub ← (j.getObjVal? "sub").toOption.bind string?
  if sub.isEmpty then none
  let aud ← (j.getObjVal? "aud").toOption.bind audience?
  let exp ← (j.getObjVal? "exp").toOption.bind nat?
  let nbf ← optional j "nbf" nat?
  let iat ← optional j "iat" nat?
  let authTime ← optional j "auth_time" nat?
  let acr ← optional j "acr" string?
  let atHash ← optional j "at_hash" string?
  let azp ← optional j "azp" string?
  let nonce ← optional j "nonce" string?
  let email ← optional j "email" string?
  let verified ← optional j "email_verified" fun | .bool b => some b | _ => none
  let name ← optional j "name" string?
  let hd ← optional j "hd" string?
  return { iss, sub, aud, azp, exp, nbf, iat, authTime, acr, atHash, nonce, email,
           emailVerified := verified.getD false, name, hd }

/-- Every check of OpenID Connect Core §3.1.3.7 and §3.1.3.6 that is about the claims (issuer,
audience, authorized party, `exp`, `nbf`, `iat`, `auth_time` / `max_age`, `acr`, `at_hash`, and
`nonce`). A token for several audiences must name this client its authorized party. -/
structure Accepted (x : Expect) (c : Claims) (alg : Jose.Alg := .rs256) : Prop where
  issuer : c.iss ∈ x.issuers
  audience : x.clientId ∈ c.aud
  authorizedParty : c.azp = some x.clientId ∨ (c.azp = none ∧ c.aud = [x.clientId])
  unexpired : x.now_s < c.exp + x.skew_s
  started : ∀ nbf, c.nbf = some nbf → nbf ≤ x.now_s + x.skew_s
  issued : ∀ iat, c.iat = some iat → iat ≤ x.now_s + x.skew_s
  authTimeNotFuture : ∀ at_, c.authTime = some at_ → at_ ≤ x.now_s + x.skew_s
  authTimeFresh : ∀ maxAge, x.maxAge_s = some maxAge →
    ∃ at_, c.authTime = some at_ ∧ x.now_s ≤ at_ + maxAge + x.skew_s
  acr : x.allowedAcrs ≠ [] → ∃ a, c.acr = some a ∧ a ∈ x.allowedAcrs
  atHash : match x.atHash with
    | .ignore => True
    | .ifPresent tok => ∀ h, c.atHash = some h → h = IdToken.atHash alg tok.reveal
    | .required tok => c.atHash = some (IdToken.atHash alg tok.reveal)
  nonce : c.nonce = some x.nonce

def authTimeOk (x : Expect) (c : Claims) : Bool :=
  !c.authTime.any (x.now_s + x.skew_s < ·) &&
    match x.maxAge_s, c.authTime with
    | none, _ => true
    | some _, none => false
    | some maxAge, some at_ => decide (x.now_s ≤ at_ + maxAge + x.skew_s)

private theorem authTimeOk_eq_true {x : Expect} {c : Claims} :
    authTimeOk x c = true ↔
      (∀ at_, c.authTime = some at_ → at_ ≤ x.now_s + x.skew_s)
      ∧ (∀ maxAge, x.maxAge_s = some maxAge →
          ∃ at_, c.authTime = some at_ ∧ x.now_s ≤ at_ + maxAge + x.skew_s) := by
  unfold authTimeOk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.any_eq_false, decide_eq_false_iff_not,
    Nat.not_lt]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun maxAge hma => ?_⟩
    rw [hma] at h2
    cases hat : c.authTime with
    | none => simp [hat] at h2
    | some at_ =>
      simp only [hat, decide_eq_true_eq] at h2
      exact ⟨at_, rfl, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    cases hma : x.maxAge_s with
    | none => rfl
    | some maxAge =>
      obtain ⟨at_, hat, hle⟩ := h2 maxAge hma
      simp [hat, hle]

def acrOk (x : Expect) (c : Claims) : Bool :=
  x.allowedAcrs.isEmpty || c.acr.any (· ∈ x.allowedAcrs)

private theorem acrOk_eq_true {x : Expect} {c : Claims} :
    acrOk x c = true ↔ (x.allowedAcrs ≠ [] → ∃ a, c.acr = some a ∧ a ∈ x.allowedAcrs) := by
  unfold acrOk
  cases hxs : x.allowedAcrs with
  | nil => simp
  | cons hd tl =>
    simp [Option.any_eq_true]

def atHashOk (x : Expect) (c : Claims) (alg : Jose.Alg) : Bool :=
  match x.atHash, c.atHash with
  | .ignore, _ => true
  | .ifPresent _, none => true
  | .ifPresent tok, some h => Bytes.same h.toUTF8 (IdToken.atHash alg tok.reveal).toUTF8
  | .required _, none => false
  | .required tok, some h => Bytes.same h.toUTF8 (IdToken.atHash alg tok.reveal).toUTF8

private theorem atHashOk_eq_true {x : Expect} {c : Claims} {alg : Jose.Alg} :
    atHashOk x c alg = true ↔
      match x.atHash with
      | .ignore => True
      | .ifPresent tok => ∀ h, c.atHash = some h → h = IdToken.atHash alg tok.reveal
      | .required tok => c.atHash = some (IdToken.atHash alg tok.reveal) := by
  unfold atHashOk
  cases hx : x.atHash with
  | ignore => simp
  | ifPresent tok =>
    cases hc : c.atHash with
    | none => simp
    | some ah => simp [Bytes.same_iff, String.toByteArray_inj]
  | required tok =>
    cases hc : c.atHash with
    | none => simp
    | some ah => simp [Bytes.same_iff, String.toByteArray_inj]

def check (x : Expect) (c : Claims) (alg : Jose.Alg := .rs256) : Except Refusal Identity :=
  if c.iss ∉ x.issuers then .error .issuer
  else if x.clientId ∉ c.aud then .error .audience
  else if !(c.azp == some x.clientId || (c.azp == none && c.aud == [x.clientId])) then
    .error .authorizedParty
  else if c.exp + x.skew_s ≤ x.now_s then .error .expired
  else if c.nbf.any (x.now_s + x.skew_s < ·) then .error .notYetValid
  else if c.iat.any (x.now_s + x.skew_s < ·) then .error .issuedInFuture
  else if !authTimeOk x c then .error .authTime
  else if !acrOk x c then .error .acr
  else if !atHashOk x c alg then .error .atHash
  else if c.nonce != some x.nonce then .error .nonce
  else .ok c.identity

theorem check_ok_iff {x : Expect} {c : Claims} {alg : Jose.Alg} {id : Identity} :
    check x c alg = .ok id ↔ Accepted x c alg ∧ id = c.identity := by
  unfold check
  constructor
  · intro h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    cases h
    rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, Option.any_eq_true, not_exists, not_and, bne_iff_ne, ne_eq,
      Decidable.not_not, decide_eq_true_eq] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    obtain ⟨hAuthFut, hAuthFresh⟩ := authTimeOk_eq_true.mp h7
    exact ⟨⟨h1, h2, h3.imp id id, by omega,
      fun n hn => by have := h5 n hn; omega,
      fun i hi => by have := h6 i hi; omega,
      hAuthFut, hAuthFresh,
      acrOk_eq_true.mp h8, atHashOk_eq_true.mp h9, h10⟩, rfl⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7a, h7b, h8, h9, h10⟩, rfl⟩
    have h3' : (c.azp == some x.clientId || (c.azp == none && c.aud == [x.clientId])) = true := by
      rcases h3 with h | ⟨ha, hb⟩ <;> simp_all
    have h4' : ¬ c.exp + x.skew_s ≤ x.now_s := by omega
    have h5' : c.nbf.any (x.now_s + x.skew_s < ·) = false := by
      cases hn : c.nbf with | none => rfl | some n => have := h5 n hn; simp; omega
    have h6' : c.iat.any (x.now_s + x.skew_s < ·) = false := by
      cases hi : c.iat with | none => rfl | some i => have := h6 i hi; simp; omega
    have h7' : authTimeOk x c = true := authTimeOk_eq_true.mpr ⟨h7a, h7b⟩
    have h8' : acrOk x c = true := acrOk_eq_true.mpr h8
    have h9' : atHashOk x c alg = true := atHashOk_eq_true.mpr h9
    simp only [h1, h2, h3', h4', h5', h6', h7', h8', h9', h10,
      not_true_eq_false, Bool.not_true, ite_false, bne_self_eq_false, Bool.false_eq_true]

def accept (keys : List Jose.Jwk) (x : Expect) (c : Jose.Compact) : Except Refusal Identity :=
  match c.verify keys with
  | .error why => .error (.jose why)
  | .ok () =>
    match Claims.read c.payload with
    | none => .error .malformed
    | some claims => check x claims c.alg

theorem accept_ok_iff {keys : List Jose.Jwk} {x : Expect} {c : Jose.Compact} {id : Identity} :
    accept keys x c = .ok id ↔ c.verify keys = .ok ()
      ∧ ∃ claims, Claims.read c.payload = some claims ∧ Accepted x claims c.alg
        ∧ id = claims.identity := by
  unfold accept
  constructor
  · intro h
    split at h
    · cases h
    · rename_i hv
      split at h
      · cases h
      · rename_i claims hc
        exact ⟨hv, claims, hc, check_ok_iff.mp h⟩
  · rintro ⟨hv, claims, hc, ha⟩
    simp only [hv, hc]
    exact check_ok_iff.mpr ha

/-- The identity a token signed by a key of `keys` gives, if every claim passes. -/
def verify (keys : List Jose.Jwk) (x : Expect) (token : String) : Except Refusal Identity :=
  match Jose.Compact.read token with
  | .error why => .error (.jose why)
  | .ok c => accept keys x c

/-- An accepted token: its header names RS256, ES256, PS256, or EdDSA, a key of `keys` of that
algorithm and of its `kid` checks its signature, and every claim passes. -/
theorem verify_accepted {keys : List Jose.Jwk} {x : Expect} {token : String} {id : Identity}
    (h : verify keys x token = .ok id) :
    ∃ c claims, Jose.Compact.read token = .ok c
      ∧ (c.header.getObjVal? "alg" = .ok (.str "RS256")
        ∨ c.header.getObjVal? "alg" = .ok (.str "ES256")
        ∨ c.header.getObjVal? "alg" = .ok (.str "PS256")
        ∨ c.header.getObjVal? "alg" = .ok (.str "EdDSA"))
      ∧ (∃ k ∈ keys, k.fits c.alg ∧ (c.kid = none ∨ k.kid = c.kid)
        ∧ k.verifies c.alg c.signed c.signature)
      ∧ Claims.read c.payload = some claims ∧ Accepted x claims c.alg ∧ id = claims.identity := by
  unfold verify at h
  split at h
  · cases h
  · rename_i c hr
    obtain ⟨hv, claims, hc, ha, hid⟩ := accept_ok_iff.mp h
    have halg := Jose.Compact.read_alg hr
    refine ⟨c, claims, hr, ?_, Jose.Compact.verify_ok hv, hc, ha, hid⟩
    cases hcalg : c.alg <;> rw [hcalg] at halg <;> simp_all [Jose.Alg.name]

end IdToken

end Lanes.OAuth
