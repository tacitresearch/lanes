/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.IdToken
public import Lanes.Web.Auth.Token
public import Lanes.Data.Declare
public import Lanes.Web.Http.SealedCookie
public import Lanes.Web.Http.Client
public import Lanes.Lib.Net.Url
public import Lanes.Data.Secret

/-!
Sign-in with another service: OAuth 2.0's authorization code flow with PKCE (RFC 6749 §4.1,
RFC 7636), and OpenID Connect on it, as pure decisions. `Lanes/Web/IO/SignIn.lean` performs them:
it draws the random bytes and calls the provider, while `Lanes/Web/Auth/Rows.lean` claims callback
states durably in the store (`OAuthStates.claim`).

A sign-in begun is a `Ticket`, a random `state` with its provider and expiry, which the browser
keeps in a cookie under the server's tag: the server keeps nothing for it, so beginnings, however
many, crowd out no one. A callback is accepted only with the ticket of its browser's cookie, for
its state and provider, before it expires (`check_ok`), and its state is claimed once in the store
before exchanging the code with the provider.

A provider is OpenID Connect (an ID token, checked by `IdToken.verify`, optionally enriched by a
UserInfo response checked by `UserInfo.verify`) or OAuth 2.0 alone, whose user is known by calling
its API with the access token (`Source.userApi`). Endpoints may be given explicitly or fetched at
run time from the provider's OpenID Connect Discovery document (`Discovery.verify`, `SignIn.discover`).

Use it to sign users in with Google, GitHub or any OpenID Connect provider: `OAuth.subRouter`
(`Lanes.Web.Auth.Callback`) mounts the sign-in and callback endpoints, and the application says what
a signed-in identity becomes. Instead of: the authorization code flow, PKCE, `state` or ID-token
checks written by hand.
-/

@[expose] public section

namespace Lanes.OAuth

open Http

/-- How a provider says who signed in. -/
inductive Source where
  /-- OpenID Connect: an ID token from one of `issuers`, signed by a key of the JWK Set at the
  URL `jwks`. -/
  | idToken (issuers : List String) (jwks : String)
  /-- OAuth 2.0 alone: the access token is shown to each URL of `urls`, and `read` makes an
  identity of their JSON answers, in that order. -/
  | userApi (urls : List String) (read : List Json → Except String Identity)

/-- How RFC 9207's `iss` authorization-response parameter is checked on a callback. -/
inductive IssuerCheck where
  /-- Do not check `iss` on the callback (e.g. an OAuth 2.0 provider without an issuer). -/
  | ignore
  /-- If `iss` is present on the callback, it must be in `issuers` (exact string match,
  RFC 9207 §2.4). -/
  | ifPresent (issuers : List String)
  /-- `iss` must be present on the callback and in `issuers` (RFC 9207 §2.4, when the
  authorization server advertises `authorization_response_iss_parameter_supported: true`). -/
  | required (issuers : List String)
  deriving DecidableEq, Repr

structure Provider where
  /-- The name in its routes: `/sign-in/<name>` and `/sign-in/<name>/callback`. -/
  name : String
  /-- The authorization endpoint. -/
  authorize : String
  /-- The token endpoint. -/
  token : String
  scopes : List String
  source : Source
  /-- Optional OpenID Connect UserInfo endpoint (OIDC Core §5.3). When `some url` on an
  `.idToken` provider, `SignIn` calls `url` with the Bearer access token after ID-token
  verification, enforces `userinfo.sub == idToken.sub` (OIDC Core §5.3.4), and merges profile
  claims into the `Identity`. -/
  userinfo : Option String := none
  /-- Parameters the authorization request also carries. -/
  extra : List (String × String) := []
  /-- RFC 9207 `iss` callback parameter check (defaults via `effectiveIssuerCheck` to
  `.ifPresent issuers` for `.idToken` providers and `.ignore` for `.userApi` providers). -/
  issuerCheck : IssuerCheck := .ignore
  /-- If `some maxAge`, send `max_age=<maxAge>` on the authorization request and require
  `auth_time` within `maxAge + skew_s` in the ID token (OpenID Connect Core §3.1.2.1, §3.1.3.7). -/
  maxAge_s : Option Nat := none
  /-- If non-empty, send `acr_values` on the authorization request and require `acr` in the ID
  token to be one of these values (OpenID Connect Core §3.1.2.1, §2). -/
  allowedAcrs : List String := []

/-- The effective RFC 9207 `iss` check for `p`: an explicit `issuerCheck`, or `.ifPresent issuers`
for OpenID Connect `.idToken` providers so mix-up attacks are rejected whenever the provider sends
`iss` on the callback. -/
def Provider.effectiveIssuerCheck (p : Provider) : IssuerCheck :=
  match p.issuerCheck with
  | .ignore => match p.source with
    | .idToken issuers _ => .ifPresent issuers
    | .userApi .. => .ignore
  | other => other

def Provider.called (p : Provider) : List String :=
  p.token :: (match p.source with
    | .idToken _ jwks => [jwks]
    | .userApi urls _ => urls) ++ p.userinfo.toList

/-- What the deployment registered with a provider. -/
structure Client where
  id : String
  secret : Secret
  /-- The redirect URI registered: the URL of the provider's callback route. -/
  redirect : String
  deriving Repr

/-- Every limit is explicit. -/
structure Settings where
  /-- How long a sign-in begun waits for its callback. -/
  ttl_ms : Nat := 600000
  /-- How far a provider's clock may be from this one. -/
  skew_s : Nat := 60
  /-- A JWK Set is fetched again at most this often, however many tokens name keys it lacks. -/
  minRefresh_ms : Nat := 60000
  /-- Keys older than this are fetched again before they are used. -/
  maxAge_ms : Nat := 3600000
  deriving Repr

def b64 (bytes : ByteArray) : String := Base64.encode .rawUrl bytes

/-- The S256 challenge of a PKCE verifier (RFC 7636 §4.2). -/
def challenge (verifier : String) : String := b64 (Sha256.hash verifier.toUTF8)

/-- What a callback accepted gives: what the code is exchanged with and the ID token checked
against. -/
structure Grant where
  provider : String
  nonce : String
  verifier : Secret
  deriving DecidableEq, Repr, Hashable

/-- A sign-in begun, which the browser keeps in its binding cookie, sealed under the server's key
(`Ticket.toCookie`, `Auth.Box`), so that the server keeps nothing for a sign-in until its callback is accepted.
The nonce and the PKCE verifier are tags of the state under the server's key (`Ticket.grant`):
neither is in the cookie, which the request carries into the system. -/
lanes_data structure Ticket where
  provider : String
  state : String
  expires_ms : Nat
  deriving ToJson, FromJson, DecidableEq, Repr, Hashable

/-- Two values compared in a time that does not depend on where they differ. -/
def same (a b : String) : Bool := Bytes.same a.toUTF8 b.toUTF8

theorem same_iff (a b : String) : same a b = true ↔ a = b := by
  simp [same, Bytes.same_iff, String.toByteArray_inj]

/-- Claims returned by an OpenID Connect UserInfo endpoint (OIDC Core §5.3.2). -/
structure UserInfo where
  sub : String
  email : Option String := none
  emailVerified : Option Bool := none
  name : Option String := none
  picture : Option String := none
  hd : Option String := none
  deriving DecidableEq, Repr

namespace UserInfo

inductive Refusal where
  /-- Network or HTTP client failure calling the UserInfo endpoint (never carries tokens). -/
  | http (why : String)
  /-- Non-200 HTTP status from the UserInfo endpoint. -/
  | status (code : Nat)
  /-- Response body is not valid UTF-8 / unique-key JSON with a non-empty `sub` and well-typed claims. -/
  | malformed
  /-- UserInfo `sub` did not match the ID token's `sub` (OIDC Core §5.3.4). -/
  | subjectMismatch
  deriving DecidableEq, Repr

def Refusal.describe : Refusal → String
  | .http why => s!"no answer: {why}"
  | .status code => s!"status {code}"
  | .malformed => "malformed"
  | .subjectMismatch => "subject mismatch"

/-- Parse a JSON UserInfo response (OIDC Core §5.3.2). Rejects duplicate JSON keys, missing or
empty `sub`, and mistyped optional claims. -/
@[no_expose] def parse (body : ByteArray) : Option UserInfo := do
  let j ← (String.fromUTF8? body).bind fun text => (Json.parseUnique text).toOption
  let sub ← (j.getObjVal? "sub").toOption.bind IdToken.string?
  if sub.isEmpty then none
  let email ← IdToken.optional j "email" IdToken.string?
  let emailVerified ← IdToken.optional j "email_verified" fun | .bool b => some b | _ => none
  let name ← IdToken.optional j "name" IdToken.string?
  let picture ← IdToken.optional j "picture" IdToken.string?
  let hd ← IdToken.optional j "hd" IdToken.string?
  return { sub, email, emailVerified, name, picture, hd }

/-- Parse `body` and enforce OIDC Core §5.3.4: `userinfo.sub == expectedSub` (exact match,
failing closed on mismatch to prevent account takeover via swapped UserInfo responses). -/
def verify (expectedSub : String) (body : ByteArray) : Except Refusal UserInfo :=
  match parse body with
  | none => .error .malformed
  | some u =>
    if same u.sub expectedSub then .ok u
    else .error .subjectMismatch

theorem verify_ok_iff {expectedSub : String} {body : ByteArray} {u : UserInfo} :
    verify expectedSub body = .ok u ↔ parse body = some u ∧ u.sub = expectedSub := by
  unfold verify
  cases hp : parse body with
  | none => simp
  | some u' =>
    by_cases hs : same u'.sub expectedSub = true
    · have hsub := (same_iff _ _).mp hs
      simp only [hs, ↓reduceIte, Except.ok.injEq, Option.some.injEq]
      exact ⟨fun h => ⟨h, h ▸ hsub⟩, fun ⟨h, _⟩ => h⟩
    · have hsub : u'.sub ≠ expectedSub := fun h => hs ((same_iff _ _).mpr h)
      simp only [hs, ↓reduceIte, reduceCtorEq, Option.some.injEq, false_iff, not_and]
      rintro rfl
      exact hsub

/-- Validate an HTTP response from the UserInfo endpoint against `expectedSub` (OIDC Core §5.3.4). -/
def answer (expectedSub : String) : Except Client.Failure Response → Except Refusal UserInfo
  | .error why => .error (.http s!"{why}")
  | .ok r =>
    if r.status != 200 then .error (.status r.status)
    else verify expectedSub r.body

theorem answer_ok_iff {expectedSub : String} {resp : Except Client.Failure Response} {u : UserInfo} :
    answer expectedSub resp = .ok u ↔
      ∃ r, resp = .ok r ∧ r.status = 200 ∧ parse r.body = some u ∧ u.sub = expectedSub := by
  cases resp with
  | error why => simp [answer]
  | ok r =>
    unfold answer
    by_cases hst : r.status = 200
    · simp [hst, verify_ok_iff]
    · simp [hst]

/-- Merge verified UserInfo profile claims into `id`. Never alters `issuer`, `subject`, `acr`, or
`authTime`. When UserInfo supplies a different `email` than `id.email`, `emailVerified` is taken
only from `u.emailVerified` (defaulting to `false`), never inherited from `id`. -/
def merge (u : UserInfo) (id : Identity) : Identity :=
  let (email, emailVerified) := match u.email with
    | none => (id.email, id.emailVerified)
    | some e =>
      if id.email == some e then (some e, u.emailVerified.getD id.emailVerified)
      else (some e, u.emailVerified.getD false)
  { id with
    email
    emailVerified
    name := (u.name.bind DisplayName.clean).orElse (fun _ => id.name)
    picture := u.picture.orElse (fun _ => id.picture)
    hostedDomain := u.hd.orElse (fun _ => id.hostedDomain) }

theorem merge_preserves_key (u : UserInfo) (id : Identity) :
    (u.merge id).issuer = id.issuer ∧ (u.merge id).subject = id.subject := by
  unfold merge
  cases u.email <;> simp

theorem merge_emailVerified_safe {u : UserInfo} {id : Identity} {e : String}
    (he : u.email = some e) (hne : id.email ≠ some e)
    (hv : (u.merge id).emailVerified = true) : u.emailVerified = some true := by
  unfold merge at hv
  rw [he] at hv
  have hbeq : (id.email == some e) = false := by
    cases h : (id.email == some e) with
    | false => rfl
    | true => exact absurd (beq_iff_eq.mp h) hne
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hv
  cases huv : u.emailVerified with
  | none => simp [huv] at hv
  | some b => cases b <;> simp_all

end UserInfo

inductive Refusal where
  | unknownProvider
  /-- The browser holds no sign-in of the server's: none begun there, or begun before a restart. -/
  | unknownState
  /-- The state was issued to another browser. -/
  | otherBrowser
  /-- The state was issued for another provider's sign-in. -/
  | otherProvider
  | expired
  /-- A callback under the state was accepted already. -/
  | used
  /-- The provider's answer is an error, such as the user's refusal. -/
  | denied (error : String)
  /-- The callback has no code or no state, or duplicate `iss` parameters. -/
  | malformed
  /-- The callback's `iss` parameter did not match the provider's expected issuer (RFC 9207). -/
  | issuerMismatch
  /-- The provider requires RFC 9207's `iss` parameter on the callback, and none was sent. -/
  | missingIssuer
  /-- The token endpoint gave no token: its error code, or why its answer is none. -/
  | token (why : String)
  | idToken (why : IdToken.Refusal)
  /-- The UserInfo endpoint failed, returned malformed JSON, or its `sub` did not match the ID token. -/
  | userInfo (why : UserInfo.Refusal)
  | userApi (why : String)
  /-- The state was claimed, and the store failed after it, in `onSignedIn`: the ticket is spent,
  so the sign-in is begun again, not retried. -/
  | unfinished
  deriving DecidableEq, Repr

/-- Verify a UserInfo HTTP response against `id.subject` and merge its claims into `id`. -/
def UserInfo.apply (id : Identity) (resp : Except Client.Failure Response) :
    Except OAuth.Refusal Identity :=
  match UserInfo.answer id.subject resp with
  | .error why => .error (.userInfo why)
  | .ok u => .ok (u.merge id)

theorem UserInfo.apply_ok_iff {id out : Identity} {resp : Except Client.Failure Response} :
    UserInfo.apply id resp = .ok out ↔
      ∃ r u, resp = .ok r ∧ r.status = 200 ∧ UserInfo.parse r.body = some u
        ∧ u.sub = id.subject ∧ out = u.merge id := by
  unfold UserInfo.apply
  cases ha : UserInfo.answer id.subject resp with
  | error why =>
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro r u hr hst hp hsub _
    have hok := (UserInfo.answer_ok_iff (expectedSub := id.subject) (resp := resp) (u := u)).mpr
      ⟨r, hr, hst, hp, hsub⟩
    rw [ha] at hok
    cases hok
  | ok u =>
    have ⟨r, hr, hst, hp, hsub⟩ := (UserInfo.answer_ok_iff).mp ha
    constructor
    · intro h
      cases h
      exact ⟨r, u, hr, hst, hp, hsub, rfl⟩
    · rintro ⟨r', u', hr', _, hp', _, hout⟩
      rw [hr] at hr'
      cases hr'
      rw [hp] at hp'
      cases hp'
      simp [hout]

namespace Ticket

/-- The binding cookie's tokens: a ticket, sealed for sign-in. -/
def box : Auth.Box Ticket := ⟨{ name := "lanes-sign-in" }⟩

/-- The binding cookie's value: a token that outlives its ticket by an hour, so that a callback
in that hour is told the ticket expired (`check`), and a later one that it is unknown; `none` when
it would pass `Auth.box_max` bytes, as only a provider name of thousands of bytes makes it. -/
def toCookie (key : Hmac.Key) (t : Ticket) : Option String :=
  box.box (.of key) (t.expires_ms / 1000 + 3600) t

/-- The ticket of a binding cookie, if the server's key sealed it and it has not expired at
`now_ms`. -/
@[no_expose] def ofCookie (key : Hmac.Key) (now_ms : Nat) (cookie : String) : Option Ticket :=
  box.unbox? (.of key) (now_ms / 1000) cookie

def derive (key : Hmac.Key) (purpose state : String) : String :=
  b64 (key.mac (Auth.message purpose state))

/-- The nonce and the PKCE verifier (43 characters, RFC 7636 §4.1) of the sign-in. -/
def grant (key : Hmac.Key) (t : Ticket) : Grant :=
  { provider := t.provider, nonce := derive key "sign-in nonce" t.state,
    verifier := ⟨derive key "sign-in verifier" t.state⟩ }

end Ticket

/-- The provider's callback for `state`, on the route of `provider`, from a browser whose binding
cookie is `cookie`: its ticket, if the server tagged it for this state, this provider, and it has
not expired. -/
def check (key : Hmac.Key) (now_ms : Nat) (provider : String) (cookie : Option String)
    (state : String) : Except Refusal Ticket :=
  match cookie.bind (Ticket.ofCookie key now_ms) with
  | none => .error .unknownState
  | some t =>
    if !same t.state state then .error .otherBrowser
    else if t.provider != provider then .error .otherProvider
    else if t.expires_ms ≤ now_ms then .error .expired
    else .ok t

/-- A callback is accepted only with a ticket that the server's key tagged and that this
request's cookie carries, for its state, on its provider's route, before its expiry. -/
theorem check_ok {key : Hmac.Key} {now_ms : Nat} {provider : String} {cookie : Option String}
    {state : String} {t : Ticket} (h : check key now_ms provider cookie state = .ok t) :
    (∃ c, cookie = some c ∧ Ticket.ofCookie key now_ms c = some t) ∧ t.state = state
      ∧ t.provider = provider ∧ now_ms < t.expires_ms := by
  unfold check at h
  split at h
  · cases h
  · rename_i t' hc
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    rename_i hs hp hx
    cases h
    simp only [Bool.not_eq_true', Bool.not_eq_false, bne_iff_ne, ne_eq, Decidable.not_not] at hs hp hx
    obtain ⟨c, rfl, hu⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨⟨c, rfl, hu⟩, (same_iff _ _).mp hs, hp, by omega⟩

/-- The URL the browser is sent to (RFC 6749 §4.1.1, RFC 7636 §4.3, OpenID Connect Core
§3.1.2.1); a nonce only for OpenID Connect. -/
private def authorizeUrl (provider : Provider) (client : Client) (state : String) (g : Grant) : String :=
  let nonce := match provider.source with
    | .idToken .. => [("nonce", g.nonce)]
    | .userApi .. => []
  let maxAge := match provider.maxAge_s with
    | some m => [("max_age", toString m)]
    | none => []
  let acrs := if provider.allowedAcrs.isEmpty then []
    else [("acr_values", " ".intercalate provider.allowedAcrs)]
  let params := [("response_type", "code"), ("client_id", client.id),
    ("redirect_uri", client.redirect), ("scope", " ".intercalate provider.scopes),
    ("state", state), ("code_challenge", challenge g.verifier.reveal),
    ("code_challenge_method", "S256")] ++ nonce ++ maxAge ++ acrs ++ provider.extra
  provider.authorize ++ (if provider.authorize.contains '?' then "&" else "?") ++ encodeForm params

/-- What a provider's discovery document (OpenID Connect Discovery 1.0 §3, RFC 9207 §3) says that
sign-in uses. May be read from a copy kept with the deployment or fetched at run time via
`SignIn.discover` / `Provider.discover` and validated by `Discovery.verify`. -/
structure Discovery where
  issuer : String
  authorize : String
  token : String
  jwks : String
  /-- `userinfo_endpoint` (OpenID Connect Discovery 1.0 §3), if advertised. -/
  userinfo : Option String := none
  /-- `id_token_signing_alg_values_supported`. -/
  algs : List String
  /-- `code_challenge_methods_supported`. -/
  challenges : List String
  /-- `authorization_response_iss_parameter_supported` (RFC 9207 §3). -/
  issuerParamSupported : Bool := false
  deriving DecidableEq, Repr

/-- The well-known discovery URL for `issuer` (OpenID Connect Discovery 1.0 §4.1):
`<issuer>/.well-known/openid-configuration` (stripping a single trailing `/`). -/
def Discovery.url (issuer : String) : String :=
  let base := if issuer.endsWith "/" then (issuer.dropEnd 1).toString else issuer
  base ++ "/.well-known/openid-configuration"

def Discovery.read (text : String) : Option Discovery := do
  let j ← (Json.parse text).toOption
  let strings (name : String) : List String := match j.getObjVal? name with
    | .ok (.arr xs) => xs.toList.filterMap IdToken.string?
    | _ => []
  let issuerParamSupported := match j.getObjVal? "authorization_response_iss_parameter_supported" with
    | .ok (.bool b) => b
    | _ => false
  let userinfo ← IdToken.optional j "userinfo_endpoint" IdToken.string?
  return { issuer := ← Jose.str? j "issuer", authorize := ← Jose.str? j "authorization_endpoint",
           token := ← Jose.str? j "token_endpoint", jwks := ← Jose.str? j "jwks_uri",
           userinfo,
           algs := strings "id_token_signing_alg_values_supported",
           challenges := strings "code_challenge_methods_supported",
           issuerParamSupported }

/-- How discovery-configured providers handle the optional OpenID Connect `userinfo_endpoint`
(OIDC Discovery 1.0 §3, OIDC Core §5.3). -/
inductive UserInfoPolicy where
  /-- Do not call the UserInfo endpoint, even if the discovery document advertises one. -/
  | ignore
  /-- Call `userinfo_endpoint` when advertised in the discovery document; proceed without it if absent. -/
  | ifAdvertised
  /-- Require `userinfo_endpoint` in the discovery document; fail closed with
  `Discovery.Refusal.missingUserInfoEndpoint` if absent. -/
  | required
  deriving DecidableEq, Repr

/-- A sign-in begun now under the random bytes `state`: the URL to send the browser to, and the
value of the cookie that binds it to the browser; `none` when that cookie would pass
`Auth.box_max` bytes. -/
@[no_expose] def begin (settings : Settings) (key : Hmac.Key) (provider : Provider) (client : Client)
    (now_ms : Nat) (state : ByteArray) : Option (String × String) :=
  let t : Ticket := { provider := provider.name, state := b64 state,
                      expires_ms := now_ms + settings.ttl_ms }
  (t.toCookie key).map (authorizeUrl provider client t.state (t.grant key), ·)

/-- The issuers of one provider name the same users: an identity from any of them names the
first, so that a user has one key whichever the token named. -/
def Identity.under (issuers : List String) (id : Identity) : Identity :=
  match issuers with
  | first :: _ => if id.issuer ∈ issuers then { id with issuer := first } else id
  | [] => id

theorem Identity.under_cons {first : String} {rest : List String} {id : Identity}
    (h : id.issuer ∈ first :: rest) : Identity.under (first :: rest) id = { id with issuer := first } := by
  simp only [under, h, ite_true]

/-- What the provider sent the browser back with (RFC 6749 §4.1.2, §4.1.2.1, RFC 9207 §2). -/
inductive Answer where
  | code (code : Secret) (state : String) (iss : Option String := none)
  | error (error : String) (state : Option String) (iss : Option String := none)
  | malformed

def Answer.state : Answer → Option String
  | .code _ state _ => some state
  | .error _ state _ => state
  | .malformed => none

def Answer.iss : Answer → Option String
  | .code _ _ iss => iss
  | .error _ _ iss => iss
  | .malformed => none

def Answer.read (query : List (String × String)) : Answer :=
  let get (name : String) := (query.find? (·.1 == name)).map (·.2)
  let issValues := query.filterMap fun (k, v) => if k == "iss" then some v else none
  match issValues with
  | _ :: _ :: _ => .malformed
  | _ =>
    let iss := issValues.head?
    match get "error", get "code", get "state" with
    | some e, _, state => .error e state iss
    | none, some c, some state => .code ⟨c⟩ state iss
    | none, _, _ => .malformed

/-- Specification of RFC 9207 §2.4 `iss` callback parameter validation. -/
def IssuerAccepted (policy : IssuerCheck) (iss : Option String) : Prop :=
  match policy with
  | .ignore => True
  | .ifPresent issuers => ∀ i, iss = some i → i ∈ issuers
  | .required issuers => ∃ i, iss = some i ∧ i ∈ issuers

/-- Check the callback's `iss` parameter against `policy` (RFC 9207 §2.4). -/
def checkIssuer (policy : IssuerCheck) (iss : Option String) : Except Refusal Unit :=
  match policy, iss with
  | .ignore, _ => .ok ()
  | .ifPresent _, none => .ok ()
  | .ifPresent issuers, some i => if i ∈ issuers then .ok () else .error .issuerMismatch
  | .required _, none => .error .missingIssuer
  | .required issuers, some i => if i ∈ issuers then .ok () else .error .issuerMismatch

theorem checkIssuer_ok_iff {policy : IssuerCheck} {iss : Option String} :
    checkIssuer policy iss = .ok () ↔ IssuerAccepted policy iss := by
  cases policy with
  | ignore => simp [checkIssuer, IssuerAccepted]
  | ifPresent issuers =>
    cases iss with
    | none => simp [checkIssuer, IssuerAccepted]
    | some i => by_cases h : i ∈ issuers <;> simp [checkIssuer, IssuerAccepted, h]
  | required issuers =>
    cases iss with
    | none => simp [checkIssuer, IssuerAccepted]
    | some i => by_cases h : i ∈ issuers <;> simp [checkIssuer, IssuerAccepted, h]

/-- The form posted to the token endpoint (RFC 6749 §4.1.3, RFC 7636 §4.5), the client
authenticated by its secret in the body (`client_secret_post`). -/
def tokenForm (client : Client) (code verifier : Secret) : List (String × String) :=
  [("grant_type", "authorization_code"), ("code", code.reveal), ("redirect_uri", client.redirect),
    ("client_id", client.id), ("client_secret", client.secret.reveal),
    ("code_verifier", verifier.reveal)]

structure Tokens where
  access : Secret
  idToken : Option Secret := none
  refresh : Option Secret := none
  expiresIn_s : Option Nat := none
  scope : Option String := none
  deriving Repr

/-- The token endpoint's answer (RFC 6749 §5.1, §5.2): a bearer access token, optional refresh
token, lifetime, scope, and for OpenID Connect an ID token; or the provider's error code. -/
def Tokens.read (status : Nat) (body : ByteArray) : Except Refusal Tokens :=
  match (String.fromUTF8? body).map Json.parse with
  | some (.ok j) =>
    match Jose.str? j "error", Jose.str? j "access_token", Jose.str? j "token_type" with
    | some e, _, _ => .error (.token e)
    | none, some access, some kind =>
      if status == 200 && kind.toLower == "bearer" then
        .ok {
          access := ⟨access⟩
          idToken := (Jose.str? j "id_token").map (⟨·⟩)
          refresh := (Jose.str? j "refresh_token").map (⟨·⟩)
          expiresIn_s := (j.getObjValAs? Nat "expires_in").toOption
          scope := Jose.str? j "scope"
        }
      else .error (.token "no bearer token")
    | none, _, _ => .error (.token "no access token")
  | _ => .error (.token "not JSON")

/-- What the token endpoint answered, or `none` if it did not. -/
def tokenAnswer : Except Client.Failure Response → Except Refusal Tokens
  | .error why => .error (.token s!"no answer: {why}")
  | .ok r => Tokens.read r.status r.body

/-- What a user API answered: JSON, with status 200. -/
def userAnswer : Except Client.Failure Response → Except Refusal Json
  | .error why => .error (.userApi s!"no answer: {why}")
  | .ok r =>
    if r.status != 200 then .error (.userApi s!"status {r.status}")
    else match (String.fromUTF8? r.body).map Json.parse with
      | some (.ok j) => .ok j
      | _ => .error (.userApi "not JSON")

/-- The keys a JWK Set's URL answered with, if it answered one. -/
def keysAnswer : Except Client.Failure Response → Option (List Jose.Jwk)
  | .ok r =>
    if r.status == 200 then (String.fromUTF8? r.body).bind fun text => (Jose.readKeys text).toOption
    else none
  | .error .unwritable | .error (.noAddress _) | .error (.connect _) | .error (.proxyRejected _)
  | .error (.proxyFailed _) | .error (.tls _) | .error .timedOut | .error .incomplete
  | .error (.broken _) | .error .poolFull | .error .poolClosed | .error .noConnection => none

/-- A provider's keys, when a fetch of them was last begun (`fetched_ms`), and when the keys
held came (`since_ms`): a fetch that fails leaves the keys as old as they were. -/
structure Keys where
  keys : List Jose.Jwk := []
  fetched_ms : Option Nat := none
  since_ms : Option Nat := none

inductive Lookup where
  | use (keys : List Jose.Jwk)
  | fetch

/-- Whether to check a token with the keys held or to fetch the set first: fetch when none was
fetched, or when the keys are old or lack the token's `kid`, but never sooner than
`minRefresh_ms` after the last fetch, so tokens naming unknown keys cannot make a server call the
provider more often. Keys older than `maxAge_ms` check no token: while a fetch may not yet be
made again, a token is checked with no keys, and fails. -/
def Keys.lookup (k : Keys) (settings : Settings) (now_ms : Nat) (kid : Option String) : Lookup :=
  match k.fetched_ms with
  | none => .fetch
  | some t =>
    let fresh := k.since_ms.any (fun since => now_ms < since + settings.maxAge_ms)
    if !k.keys.isEmpty && fresh && kid.all (fun id => k.keys.any (·.kid == some id)) then
      .use k.keys
    else if t + settings.minRefresh_ms ≤ now_ms then .fetch
    else .use (if fresh then k.keys else [])

/-- After a fetch at `now_ms`: the keys it gave, new as of now, or those held, as old as they
were, if it gave none. -/
def Keys.fetched (k : Keys) (now_ms : Nat) (got : Option (List Jose.Jwk)) : Keys :=
  { keys := got.getD k.keys, fetched_ms := some now_ms
    since_ms := if got.isSome then some now_ms else k.since_ms }

theorem Keys.lookup_fetch {k : Keys} {settings : Settings} {now_ms : Nat} {kid : Option String}
    (h : k.lookup settings now_ms kid = .fetch) :
    ∀ t, k.fetched_ms = some t → t + settings.minRefresh_ms ≤ now_ms := by
  intro t ht
  simp only [lookup, ht] at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

/-- Once fetched, the set is not fetched again within `minRefresh_ms`, whatever tokens come. -/
theorem Keys.no_fetch_within (k : Keys) (settings : Settings) (t : Nat)
    (got : Option (List Jose.Jwk)) (now_ms : Nat) (kid : Option String)
    (h : now_ms < t + settings.minRefresh_ms) :
    (k.fetched t got).lookup settings now_ms kid ≠ .fetch := fun hf => by
  have := Keys.lookup_fetch hf t rfl
  omega

/-- No token is checked with keys older than `maxAge_ms`, however long the provider's keys
cannot be fetched: the keys a lookup gives came less than `maxAge_ms` ago, or are none. -/
theorem Keys.lookup_use_fresh {k : Keys} {settings : Settings} {now_ms : Nat}
    {kid : Option String} {keys : List Jose.Jwk} (h : k.lookup settings now_ms kid = .use keys) :
    keys = [] ∨ ∃ since, k.since_ms = some since ∧ now_ms < since + settings.maxAge_ms := by
  unfold lookup at h
  split at h
  · cases h
  · by_cases hf : (k.since_ms.any fun since => decide (now_ms < since + settings.maxAge_ms)) = true
    · right
      cases hs : k.since_ms with
      | none => simp [hs] at hf
      | some since => exact ⟨since, rfl, by simpa [hs] using hf⟩
    · left
      simp only [hf, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> simp_all

/-- A fetch that failed does not make old keys new: once `minRefresh_ms` has passed, keys
older than `maxAge_ms` are fetched again, not used for another `maxAge_ms`. -/
theorem Keys.failed_fetch_again (k : Keys) (settings : Settings) (t now_ms : Nat)
    (kid : Option String) (hold : ∀ since, k.since_ms = some since → since + settings.maxAge_ms ≤ now_ms)
    (h : t + settings.minRefresh_ms ≤ now_ms) :
    (k.fetched t none).lookup settings now_ms kid = .fetch := by
  have hstale : (k.since_ms.any fun since => decide (now_ms < since + settings.maxAge_ms)) = false := by
    cases hs : k.since_ms with
    | none => rfl
    | some since => have := hold since hs; simp; omega
  simp [fetched, lookup, hstale, h]

def Keys.claim (all : List (String × Keys)) (settings : Settings) (provider : String) (now_ms : Nat)
    (kid : Option String) : Lookup × List (String × Keys) :=
  let held := (all.lookup provider).getD {}
  match held.lookup settings now_ms kid with
  | .use keys => (.use keys, all)
  | .fetch => (.fetch, (provider, held.fetched now_ms none) :: all.filter (·.1 != provider))

/-- The keys a token is checked with now: those held, unless they came `maxAge_ms` ago or
more. -/
def Keys.usable (k : Keys) (settings : Settings) (now_ms : Nat) : List Jose.Jwk :=
  if k.since_ms.any (fun since => now_ms < since + settings.maxAge_ms) then k.keys else []

/-- A fetch answered at `now_ms`: the keys to check with, and what is held now. A fetch that
gave none leaves those held, which check the token only while they are not too old. -/
def Keys.put (all : List (String × Keys)) (settings : Settings) (provider : String) (now_ms : Nat)
    (got : Option (List Jose.Jwk)) : List Jose.Jwk × List (String × Keys) :=
  let prev := (all.lookup provider).getD {}
  let k := prev.fetched now_ms got
  (k.usable settings now_ms, (provider, k) :: all.filter (·.1 != provider))

/-- After a fetch that failed, a token is not checked with keys older than `maxAge_ms`. -/
theorem Keys.put_failed_old {all : List (String × Keys)} {settings : Settings} {provider : String}
    {now_ms : Nat}
    (hold : ∀ since, ((all.lookup provider).getD {}).since_ms = some since →
      since + settings.maxAge_ms ≤ now_ms) :
    (Keys.put all settings provider now_ms none).1 = [] := by
  simp only [put, usable, fetched, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  cases hs : ((all.lookup provider).getD {}).since_ms with
  | none => simp
  | some since => have := hold since hs; simp; omega

/-- After a callback is told to fetch a provider's keys, none is told so within `minRefresh_ms`,
whether or not the fetch has answered. -/
theorem Keys.claim_once {all : List (String × Keys)} {settings : Settings} {provider : String}
    {now_ms : Nat} {kid : Option String} (h : (claim all settings provider now_ms kid).1 = .fetch)
    (later_ms : Nat) (kid' : Option String) (hl : later_ms < now_ms + settings.minRefresh_ms) :
    (claim (claim all settings provider now_ms kid).2 settings provider later_ms kid').1 ≠ .fetch := by
  simp only [claim] at h ⊢
  cases hf : ((all.lookup provider).getD {}).lookup settings now_ms kid with
  | use keys => simp [hf] at h
  | fetch =>
    have := no_fetch_within ((all.lookup provider).getD {}) settings now_ms none later_ms kid' hl
    simp only [List.lookup_cons_self, Option.getD_some]
    split <;> simp_all

/-- The cookie named `cookie` that binds a sign-in to the browser, a `SealedCookie` of its ticket
(`Ticket.box`): sent back on the provider's redirect, a top-level navigation, so `SameSite=Lax`;
over HTTPS a `__Host-` cookie, which no other site or subdomain can set; held for the sign-in's
`ttl_ms`. -/
def bindingCookie (cookie : String) (secure : Bool) (settings : Settings) : SealedCookie Ticket :=
  { box := Ticket.box, name := cookie, secure, lifetime := .maxAge (settings.ttl_ms / 1000) }

/-- The redirect that begins a sign-in, with the binding cookie of `ticket` (`Ticket.toCookie`). -/
def beginResponse (binding : SealedCookie Ticket) (url ticket : String) : Response :=
  (Response.redirect url 302).setCookie (binding.withValue ticket)

/-- Clear the sign-in browser-binding cookie on a callback response. -/
def clearCookieResponse (binding : SealedCookie Ticket) (r : Response) : Response :=
  r.setCookie binding.clear

def Refusal.describe : Refusal → String
  | .unknownProvider => "unknown provider"
  | .unknownState => "no sign-in waits for this answer"
  | .used => "the sign-in was used already"
  | .otherBrowser => "the sign-in was begun in another browser"
  | .otherProvider => "the sign-in was begun with another provider"
  | .expired => "the sign-in took too long"
  | .denied error => s!"the provider said {error}"
  | .malformed => "the provider's answer has no code"
  | .issuerMismatch => "the callback's issuer did not match the provider"
  | .missingIssuer => "the callback did not name the provider's issuer"
  | .token why => s!"no token: {why}"
  | .idToken why => s!"the ID token is refused: {repr why}"
  | .userInfo why => s!"the provider's UserInfo endpoint: {why.describe}"
  | .userApi why => s!"the provider's user API: {why}"
  | .unfinished => "the sign-in was not finished; begin it again"

def refusedResponse (why : Refusal) : Response :=
  .text s!"sign-in refused: {why.describe}\n" 403

/-- Where an endpoint's URL calls: `https` or `http`, the host, the port, and the path and query
of the request to make. -/
structure Endpoint where
  https : Bool
  host : String
  port : UInt16
  path : List String
  query : List (String × String)
  deriving DecidableEq, Repr

/-- Parse a provider endpoint URL. When `requireHttps` is `true`, cleartext `http://` URLs are
refused so `client_secret` and `Bearer` tokens are never sent in cleartext. -/
def Endpoint.parse (url : String) (requireHttps : Bool := false) : Option Endpoint := do
  let u ← Url.parse url
  let https ← match u.scheme with
    | some "https" => some true
    | some "http" => if requireHttps then none else some false
    | _ => none
  let a ← u.authority
  unless a.userinfo.isNone && u.fragment.isNone do none
  let host ← match a.host with
    | .ip (.v4 n) => some (String.ofList (Ip.print4 n.val))
    | .ip (.v6 _) => none
    | .name s => if s.isEmpty || s.contains '%' then none else some s
  let port ← match a.port.filter (· != "") with
    | none => some (if https then 443 else 80)
    | some digits => digits.toNat?.filter (fun n => 0 < n && n < 65536) |>.map (·.toUInt16)
  let path ← ((u.path.splitOn "/").drop 1).mapM (percentDecode ·)
  let path := if path == [""] then [] else path
  return { https, host, port, path, query := (u.query.map parseForm).getD [] }

namespace Discovery

inductive Refusal where
  /-- Network or HTTP client failure fetching the discovery document. -/
  | http (why : String)
  /-- Non-200 HTTP status from the discovery endpoint. -/
  | status (code : Nat)
  /-- Response body is not valid UTF-8 or does not parse as a discovery document. -/
  | malformed
  /-- The document's `issuer` did not match `expectedIssuer` (OIDC Discovery 1.0 §4.3). -/
  | issuerMismatch (expected actual : String)
  /-- The discovery URL or an endpoint URL in the document is invalid or not HTTPS when required. -/
  | invalidUrl (url : String)
  /-- `UserInfoPolicy.required` was requested, and the discovery document omitted `userinfo_endpoint`. -/
  | missingUserInfoEndpoint
  deriving DecidableEq, Repr

def Refusal.describe : Refusal → String
  | .http why => s!"no answer: {why}"
  | .status code => s!"status {code}"
  | .malformed => "malformed discovery document"
  | .issuerMismatch expected actual => s!"issuer mismatch: expected {expected}, got {actual}"
  | .invalidUrl url => s!"invalid endpoint URL: {url}"
  | .missingUserInfoEndpoint => "discovery document omits userinfo_endpoint"

/-- Build a `Provider` from a `Discovery` document under an explicit `UserInfoPolicy`.
When the document advertises `authorization_response_iss_parameter_supported: true` (RFC 9207 §3),
the callback requires `iss == d.issuer`; otherwise it checks `iss` when present.
Fails closed with `.missingUserInfoEndpoint` when `userInfo = .required` and `d.userinfo = none`. -/
def provider (d : Discovery) (name : String) (scopes : List String := ["openid", "email"])
    (userInfo : UserInfoPolicy := .ignore) : Except Refusal Provider :=
  let base : Provider :=
    { name, authorize := d.authorize, token := d.token, scopes,
      source := .idToken [d.issuer] d.jwks,
      issuerCheck := if d.issuerParamSupported then .required [d.issuer] else .ifPresent [d.issuer] }
  match userInfo, d.userinfo with
  | .ignore, _ => .ok base
  | .ifAdvertised, u => .ok { base with userinfo := u }
  | .required, some u => .ok { base with userinfo := some u }
  | .required, none => .error .missingUserInfoEndpoint

theorem provider_ok_iff {d : Discovery} {name : String} {scopes : List String}
    {userInfo : UserInfoPolicy} {p : Provider} :
    d.provider name scopes userInfo = .ok p ↔
      let base : Provider :=
        { name, authorize := d.authorize, token := d.token, scopes,
          source := .idToken [d.issuer] d.jwks,
          issuerCheck := if d.issuerParamSupported then .required [d.issuer] else .ifPresent [d.issuer] }
      match userInfo with
      | .ignore => p = base
      | .ifAdvertised => p = { base with userinfo := d.userinfo }
      | .required => ∃ u, d.userinfo = some u ∧ p = { base with userinfo := some u } := by
  unfold provider
  cases userInfo with
  | ignore => simp only [Except.ok.injEq]; exact eq_comm
  | ifAdvertised => simp only [Except.ok.injEq]; exact eq_comm
  | required =>
    cases hu : d.userinfo with
    | none => simp
    | some u => simp only [Except.ok.injEq, Option.some.injEq, exists_eq_left']; exact eq_comm

/-- Parse a discovery document and validate it per OpenID Connect Discovery 1.0 §4.3:
`doc.issuer == expectedIssuer` (exact string match, preventing mix-up attacks), every endpoint
URL (`authorize`, `token`, `jwks`, and optional `userinfo`) parses under `Endpoint.parse` with
`requireHttps`, and when `userInfo = .required`, `userinfo_endpoint` must be present. -/
def verify (expectedIssuer text : String) (requireHttps : Bool := true)
    (userInfo : UserInfoPolicy := .ignore) : Except Refusal Discovery :=
  match Discovery.read text with
  | none => .error .malformed
  | some d =>
    if d.issuer != expectedIssuer then .error (.issuerMismatch expectedIssuer d.issuer)
    else if (Endpoint.parse d.authorize requireHttps).isNone then .error (.invalidUrl d.authorize)
    else if (Endpoint.parse d.token requireHttps).isNone then .error (.invalidUrl d.token)
    else if (Endpoint.parse d.jwks requireHttps).isNone then .error (.invalidUrl d.jwks)
    else match d.userinfo with
      | some u =>
        if (Endpoint.parse u requireHttps).isNone then .error (.invalidUrl u)
        else .ok d
      | none =>
        if userInfo == .required then .error .missingUserInfoEndpoint
        else .ok d

theorem verify_ok_iff {expectedIssuer text : String} {requireHttps : Bool}
    {userInfo : UserInfoPolicy} {d : Discovery} :
    verify expectedIssuer text requireHttps userInfo = .ok d ↔
      Discovery.read text = some d
        ∧ d.issuer = expectedIssuer
        ∧ (Endpoint.parse d.authorize requireHttps).isSome = true
        ∧ (Endpoint.parse d.token requireHttps).isSome = true
        ∧ (Endpoint.parse d.jwks requireHttps).isSome = true
        ∧ (∀ u, d.userinfo = some u → (Endpoint.parse u requireHttps).isSome = true)
        ∧ (userInfo = .required → d.userinfo.isSome = true) := by
  constructor
  · intro h
    unfold verify at h
    cases hr : Discovery.read text with
    | none => simp [hr] at h
    | some d' =>
      rw [hr] at h
      by_cases hiss : d'.issuer = expectedIssuer
      · simp only [hiss, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        split at h; · cases h
        split at h; · cases h
        split at h; · cases h
        rename_i ha ht hj
        have ha' : (Endpoint.parse d'.authorize requireHttps).isSome = true := by
          cases heq : Endpoint.parse d'.authorize requireHttps <;> simp [heq] at ha ⊢
        have ht' : (Endpoint.parse d'.token requireHttps).isSome = true := by
          cases heq : Endpoint.parse d'.token requireHttps <;> simp [heq] at ht ⊢
        have hj' : (Endpoint.parse d'.jwks requireHttps).isSome = true := by
          cases heq : Endpoint.parse d'.jwks requireHttps <;> simp [heq] at hj ⊢
        cases hu : d'.userinfo with
        | none =>
          rw [hu] at h
          cases userInfo with
          | required => simp at h
          | ignore =>
            cases h
            exact ⟨rfl, hiss, ha', ht', hj', fun _ h' => by simp [hu] at h', fun hreq => by cases hreq⟩
          | ifAdvertised =>
            cases h
            exact ⟨rfl, hiss, ha', ht', hj', fun _ h' => by simp [hu] at h', fun hreq => by cases hreq⟩
        | some u =>
          rw [hu] at h
          by_cases hue : (Endpoint.parse u requireHttps).isNone = true
          · simp [hue] at h
          · simp only [hue] at h
            cases h
            have hue' : (Endpoint.parse u requireHttps).isSome = true := by
              cases heq : Endpoint.parse u requireHttps <;> simp [heq] at hue ⊢
            exact ⟨rfl, hiss, ha', ht', hj',
              fun u' h' => by rw [hu] at h'; cases h'; exact hue',
              fun _ => by simp [hu]⟩
      · simp [hiss] at h
  · rintro ⟨hr, hiss, ha, ht, hj, hu, hreq⟩
    unfold verify
    rw [hr]
    have ha' : (Endpoint.parse d.authorize requireHttps).isNone = false := by simp [ha]
    have ht' : (Endpoint.parse d.token requireHttps).isNone = false := by simp [ht]
    have hj' : (Endpoint.parse d.jwks requireHttps).isNone = false := by simp [hj]
    simp only [hiss, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ha', ht', hj']
    cases hdu : d.userinfo with
    | none =>
      cases userInfo with
      | ignore => rfl
      | ifAdvertised => rfl
      | required => have := hreq rfl; simp [hdu] at this
    | some u =>
      have hue : (Endpoint.parse u requireHttps).isNone = false := by simp [hu u hdu]
      simp [hue]

/-- Validate an HTTP response from the discovery endpoint against `expectedIssuer` and `userInfo`. -/
def answer (expectedIssuer : String) (requireHttps : Bool := true)
    (userInfo : UserInfoPolicy := .ignore) :
    Except Client.Failure Response → Except Refusal Discovery
  | .error why => .error (.http s!"{why}")
  | .ok r =>
    if r.status != 200 then .error (.status r.status)
    else match String.fromUTF8? r.body with
      | none => .error .malformed
      | some text => verify expectedIssuer text requireHttps userInfo

theorem answer_ok {expectedIssuer : String} {requireHttps : Bool} {userInfo : UserInfoPolicy}
    {resp : Except Client.Failure Response} {d : Discovery}
    (h : answer expectedIssuer requireHttps userInfo resp = .ok d) :
    ∃ r text, resp = .ok r ∧ r.status = 200 ∧ String.fromUTF8? r.body = some text
      ∧ Discovery.read text = some d ∧ d.issuer = expectedIssuer
      ∧ (Endpoint.parse d.authorize requireHttps).isSome = true
      ∧ (Endpoint.parse d.token requireHttps).isSome = true
      ∧ (Endpoint.parse d.jwks requireHttps).isSome = true
      ∧ (∀ u, d.userinfo = some u → (Endpoint.parse u requireHttps).isSome = true)
      ∧ (userInfo = .required → d.userinfo.isSome = true) := by
  cases resp with
  | error why => simp [answer] at h
  | ok r =>
    unfold answer at h
    by_cases hst : r.status = 200
    · simp only [hst, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      cases hutf : String.fromUTF8? r.body with
      | none => simp [hutf] at h
      | some text =>
        rw [hutf] at h
        obtain ⟨hread, hiss, ha, ht, hj, hu, hreq⟩ := verify_ok_iff.mp h
        exact ⟨r, text, rfl, hst, hutf, hread, hiss, ha, ht, hj, hu, hreq⟩
    · simp [hst] at h

end Discovery

end Lanes.OAuth
