/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Testing.Browser
public import Lanes.Web.IO.SignIn

/-!
A fake identity provider for tests, on a local port, of both kinds `Lanes.OAuth` signs in with:
OpenID Connect, with a discovery document, whose token endpoint gives an ID token signed with
RS256 under an RSA key made by the `openssl` command, with a JWK Set; and OAuth 2.0 with a user API shaped as GitHub's
(`/api/user`, `/api/emails`). The test plays the user at the authorization endpoint:
`Fake.approve` reads the redirect a sign-in began with and issues a code for a user. The token
endpoint checks what a provider checks: the code is one it issued and not used before, for this
client and secret, for the redirect URI it was issued to, with the PKCE verifier of its
challenge. A code may be issued for a faulty ID token (`Token`), which the sign-in must refuse.
-/

@[expose] public section

namespace Lanes.Testing.OAuth

open Lanes Lanes.Http Lanes.OAuth Std Std.Async

/-- Whom the provider signs in. -/
structure User where
  /-- The provider's number or name for the user: an ID token's `sub`, the user API's `id`. -/
  subject : String
  /-- The user API's `login`. -/
  login : String := subject
  name : Option String := none
  email : Option String := some (subject ++ "@example.com")
  emailVerified : Bool := true
  /-- Optional profile picture URL returned by `/oidc/userinfo`. -/
  picture : Option String := none
  /-- The domain the provider says administers the account (an ID token's `hd`), if any. -/
  hostedDomain : Option String := none

/-- How the fake provider's `/oidc/userinfo` endpoint answers. -/
inductive UserInfoMode where
  | normal
  /-- Return a mismatched `sub` claim (OIDC Core §5.3.4). -/
  | wrongSub (sub : String)
  /-- Return a non-200 HTTP status. -/
  | status (code : Nat)
  /-- Delay the response by `delay_ms` milliseconds. -/
  | slow (delay_ms : Nat)
  deriving DecidableEq, Repr

/-- What the token endpoint puts in the ID token of a code. -/
inductive Token where
  | good
  | expired
  | wrongAudience
  | wrongIssuer
  | wrongNonce
  | algNone
  /-- HS256, with the provider's RSA public key, as PEM, for the HMAC secret. -/
  | hs256
  | unknownKid
  /-- The payload changed after it was signed. -/
  | tampered
  deriving DecidableEq, Repr

/-- A code the provider issued. -/
structure Code where
  user : User
  token : Token
  nonce : String
  challenge : String
  redirect : String
  used : Bool := false

/-- How the fake token endpoint behaves on `grant_type=refresh_token`. -/
inductive RefreshMode where
  /-- Issue a new access token, keeping the existing refresh token valid. -/
  | normal
  /-- Issue a new access token and rotate the refresh token (invalidating the old one). -/
  | rotate
  /-- Simulate a revoked grant (`400 {"error":"invalid_grant"}`). -/
  | revoke
  /-- Simulate a transient server outage (`503 Service Unavailable`). -/
  | transient503
  deriving DecidableEq, Repr

structure Fake where
  server : TCP.Socket.Server
  port : UInt16
  /-- The directory of the RSA key, `key.pem` and `pub.pem`, and of the JWK Set; none without
  the `openssl` command, and then no ID token is issued. -/
  keys : Option System.FilePath
  codes : IO.Ref (List (String × Code))
  issued : IO.Ref Nat
  jwksFetches : IO.Ref Nat
  userInfoFetches : IO.Ref Nat
  userInfoMode : IO.Ref UserInfoMode
  /-- Whether to advertise `authorization_response_iss_parameter_supported: true` and send `iss`
  on callbacks (RFC 9207). -/
  sendIss : Bool := false
  refreshTokens : IO.Ref (List (String × User))
  accessTokens : IO.Ref (List (String × User))
  refreshMode : IO.Ref RefreshMode
  refreshCalls : IO.Ref Nat
  /-- The issuer its ID tokens name. -/
  issuer : String
  clientId : String
  clientSecret : String

def hasOpenssl : IO Bool := do
  try return (← IO.Process.output { cmd := "openssl", args := #["version"] }).exitCode == 0
  catch _ => return false

/-- What `openssl args` prints, run in `dir`; an error when it fails. -/
def openssl (dir : System.FilePath) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := "openssl", args, cwd := dir }
  unless out.exitCode == 0 do throw (.userError s!"openssl {args}: {out.stderr}")
  return out.stdout

def Fake.at (f : Fake) (path : String) : String := s!"http://127.0.0.1:{f.port}/{path}"

/-- The authorization endpoint it names. The test plays the user there (`Fake.approve`), so it
is never fetched. -/
def Fake.authorization (_ : Fake) : String := "https://id.example/authorize"

/-- The provider of OpenID Connect, to sign in with as `name`. -/
def Fake.oidc (f : Fake) (name : String := "id") (scopes : List String := ["openid", "email"]) :
    Provider :=
  { name, authorize := f.authorization, token := f.at "oidc/token", scopes
    source := .idToken [f.issuer] (f.at "oidc/jwks") }

def str (s : String) : String := Json.renderString s

/-- Its discovery document (OpenID Connect Discovery 1.0 §3), served at
`/.well-known/openid-configuration`: the fields the specification requires, and what the token
endpoint takes. `OAuth.Discovery.read` of it gives the provider `Fake.oidc` gives. -/
def Fake.discovery (f : Fake) : String :=
  let strs (l : List String) : Json := .arr (l.map Json.str).toArray
  (Json.mkObj [("issuer", .str f.issuer), ("authorization_endpoint", .str f.authorization),
    ("token_endpoint", .str (f.at "oidc/token")), ("jwks_uri", .str (f.at "oidc/jwks")),
    ("userinfo_endpoint", .str (f.at "oidc/userinfo")),
    ("authorization_response_iss_parameter_supported", .bool f.sendIss),
    ("response_types_supported", strs ["code"]), ("subject_types_supported", strs ["public"]),
    ("id_token_signing_alg_values_supported", strs ["RS256"]),
    ("code_challenge_methods_supported", strs ["S256"]),
    ("grant_types_supported", strs ["authorization_code"]),
    ("token_endpoint_auth_methods_supported", strs ["client_secret_post"]),
    ("scopes_supported", strs ["openid", "email", "profile"]),
    ("claims_supported", strs ["iss", "sub", "aud", "exp", "iat", "nonce", "email",
      "email_verified", "name", "picture", "hd"])]).compress

def yes (j : Json) (key : String) : Bool := (j.getObjValAs? Bool key).toOption == some true

/-- An identity of the user API's answers, as the GitHub preset reads GitHub's
(`Lanes/Services/Oidc/GitHub.lean`): the user's `id`, the primary address if it is verified, the
`name` or else the `login`. -/
def readUser (issuer : String) : List Json → Except String Identity
  | [user, emails] => do
    let subject ← match user.getObjValAs? Nat "id" with
      | .ok n => pure (toString n)
      | .error _ => user.getObjValAs? String "id"
    let primary := match emails with
      | .arr all => all.toList.find? (yes · "primary")
      | _ => none
    let name := ((user.getObjValAs? String "name").toOption.bind DisplayName.clean).orElse
      fun _ => (user.getObjValAs? String "login").toOption.bind DisplayName.clean
    return {
      issuer, subject, email := primary.bind fun e => (e.getObjValAs? String "email").toOption,
      emailVerified := primary.any (yes · "verified"), name }
  | _ => .error "two answers expected"

/-- The provider with a user API, to sign in with as `name`; its answers are read by `read`. -/
def Fake.userApi (f : Fake) (name : String := "hub")
    (read : List Json → Except String Identity := readUser "https://hub.example") : Provider :=
  { name, authorize := "https://hub.example/authorize", token := f.at "api/token"
    scopes := ["read:user"], source := .userApi [f.at "api/user", f.at "api/emails"] read }

/-- `name` as a path segment: a test names its providers with literals. One that is no segment
is the test's mistake, and reads as `_`, which names no provider, so its sign-in fails. -/
def slug! (name : String) : Http.Slug :=
  (Http.Slug.ofString? name).getD default

/-- The client the provider knows, for a site at `origin` whose sign-in is at `OAuth.beginRoute`,
signing in as `name`. -/
def Fake.client (f : Fake) (origin name : String) : Client :=
  { id := f.clientId, secret := ⟨f.clientSecret⟩
    redirect := origin ++ (OAuth.callbackRoute).link (slug! name) }

def b64s (s : String) : String := b64 s.toUTF8

def nowSeconds : IO Nat :=
  return (← Clock.wallMs) / 1000

/-- An ID token for the code, signed with the provider's key, or faulty as the code says. -/
def Fake.mint (f : Fake) (dir : System.FilePath) (c : Code) : IO String := do
  let now ← nowSeconds
  let kind := c.token
  let iss := if kind == .wrongIssuer then "https://evil.example" else f.issuer
  let aud := if kind == .wrongAudience then "other" else f.clientId
  let exp := if kind == .expired then now - 3600 else now + 600
  let nonce := if kind == .wrongNonce then "forged" else c.nonce
  let u := c.user
  let payload (sub : String) :=
    s!"\{\"iss\":{str iss},\"sub\":{str sub},\"aud\":{str aud},\"azp\":{str aud},\"exp\":{exp},\
      \"iat\":{now},\"nonce\":{str nonce}"
      ++ ((u.email.map fun e => s!",\"email\":{str e},\"email_verified\":{u.emailVerified}").getD "")
      ++ ((u.name.map fun n => s!",\"name\":{str n}").getD "")
      ++ ((u.hostedDomain.map fun d => s!",\"hd\":{str d}").getD "") ++ "}"
  let header := match kind with
    | .algNone => "{\"alg\":\"none\",\"kid\":\"k1\"}"
    | .hs256 => "{\"alg\":\"HS256\",\"kid\":\"k1\"}"
    | .unknownKid => "{\"alg\":\"RS256\",\"kid\":\"k9\"}"
    | _ => "{\"alg\":\"RS256\",\"kid\":\"k1\",\"typ\":\"JWT\"}"
  let input := b64s header ++ "." ++ b64s (payload u.subject)
  let signature ← match kind with
    | .algNone => pure ByteArray.empty
    | .hs256 => pure (hmac (← IO.FS.readBinFile (dir / "pub.pem")) input.toUTF8)
    | .good | .expired | .wrongAudience | .wrongIssuer | .wrongNonce | .unknownKid | .tampered => do
      let n ← f.issued.modifyGet fun n => (n, n + 1)
      IO.FS.writeFile (dir / s!"msg-{n}") input
      discard <| openssl dir #["dgst", "-sha256", "-sign", "key.pem", "-out", s!"sig-{n}", s!"msg-{n}"]
      IO.FS.readBinFile (dir / s!"sig-{n}")
  let body := if kind == .tampered then b64s (payload "admin") else b64s (payload u.subject)
  return b64s header ++ "." ++ body ++ "." ++ b64 signature

/-- The user API's answer of `/api/user`: `id` a number when the subject is one. -/
def userJson (u : User) : String :=
  let id := if u.subject.toNat?.isSome then u.subject else str u.subject
  s!"\{\"id\":{id},\"login\":{str u.login},\"name\":{(u.name.map str).getD "null"}}"

def emailsJson (u : User) : String :=
  match u.email with
  | some e => s!"[\{\"email\":{str e},\"primary\":true,\"verified\":{u.emailVerified}}]"
  | none => "[]"

/-- Takes the code named, once: the second time it is marked used. -/
def Fake.take (f : Fake) (code : String) : IO (Option Code) :=
  f.codes.modifyGet fun codes =>
    match codes.lookup code with
    | some c => (some c, (code, { c with used := true }) :: codes.filter (·.1 != code))
    | none => (none, codes)

def Fake.user? (f : Fake) (r : Request) : IO (Option User) := do
  let some auth := r.header? "authorization" | return none
  let [_, tok] := auth.splitOn "Bearer " | return none
  if let some u := (← f.accessTokens.get).lookup tok then
    return some u
  if let [_, code] := tok.splitOn "at-" then
    return ((← f.codes.get).lookup code).map (·.user)
  return none

/-- Invalidate a specific access token so protected API endpoints return 401 for it. -/
def Fake.expireAccess (f : Fake) (token : String) : IO Unit :=
  f.accessTokens.modify (·.filter (·.1 != token))

/-- Revoke a specific refresh token so refreshing with it returns `invalid_grant`. -/
def Fake.revokeRefresh (f : Fake) (token : String) : IO Unit :=
  f.refreshTokens.modify (·.filter (·.1 != token))

/-- Configure how the fake token endpoint responds to `grant_type=refresh_token`. -/
def Fake.setRefreshMode (f : Fake) (mode : RefreshMode) : IO Unit :=
  f.refreshMode.set mode

/-- The OIDC UserInfo response for `u` (with `sub` optionally overridden for mismatch testing). -/
def userInfoJson (u : User) (subOverride : Option String := none) : String :=
  let sub := subOverride.getD u.subject
  s!"\{\"sub\":{str sub}"
    ++ ((u.email.map fun e => s!",\"email\":{str e},\"email_verified\":{u.emailVerified}").getD "")
    ++ ((u.name.map fun n => s!",\"name\":{str n}").getD "")
    ++ ((u.picture.map fun p => s!",\"picture\":{str p}").getD "")
    ++ ((u.hostedDomain.map fun d => s!",\"hd\":{str d}").getD "") ++ "}"

/-- The discovery document, the token endpoint, the JWK Set, UserInfo, and the user API. -/
def Fake.handle (f : Fake) (r : Request) : IO Response := do
  match r.method, r.path with
  | .get, [".well-known", "openid-configuration"] => return json f.discovery
  | .get, ["oidc", "jwks"] =>
    f.jwksFetches.modify (· + 1)
    match f.keys with
    | some dir => return json (← IO.FS.readFile (dir / "jwks.json"))
    | none => return json "{\"keys\":[]}"
  | .get, ["oidc", "userinfo"] =>
    f.userInfoFetches.modify (· + 1)
    match ← f.user? r with
    | none => return json "{\"error\":\"invalid_token\"}" 401
    | some u =>
      match ← f.userInfoMode.get with
      | .normal => return json (userInfoJson u)
      | .wrongSub badSub => return json (userInfoJson u (some badSub))
      | .status code => return json "{\"error\":\"server_error\"}" code
      | .slow delay_ms =>
        IO.sleep delay_ms.toUInt32
        return json (userInfoJson u)
  | .post, [kind, "token"] =>
    let form := parseForm ((String.fromUTF8? r.body).getD "")
    let field (name : String) := form.lookup name
    if field "grant_type" == some "refresh_token" then
      f.refreshCalls.modify (· + 1)
      unless field "client_id" == some f.clientId && field "client_secret" == some f.clientSecret do
        return json "{\"error\":\"invalid_client\"}" 401
      match ← f.refreshMode.get with
      | .transient503 => return .text "Service Unavailable" 503
      | .revoke => return json "{\"error\":\"invalid_grant\"}" 400
      | mode =>
        let rt := (field "refresh_token").getD ""
        let some u := (← f.refreshTokens.get).lookup rt
          | return json "{\"error\":\"invalid_grant\"}" 400
        let n ← f.issued.modifyGet fun n => (n, n + 1)
        let newAt := s!"at-refreshed-{n}"
        f.accessTokens.modify ((newAt, u) :: ·)
        match mode with
        | .rotate =>
          let newRt := s!"rt-rotated-{n}"
          f.refreshTokens.modify fun rs => (newRt, u) :: rs.filter (·.1 != rt)
          return json s!"\{\"access_token\":{str newAt},\"token_type\":\"Bearer\",\
            \"expires_in\":3600,\"refresh_token\":{str newRt},\"scope\":\"read:user\"}"
        | _ =>
          return json s!"\{\"access_token\":{str newAt},\"token_type\":\"Bearer\",\
            \"expires_in\":3600,\"scope\":\"read:user\"}"
    else
      let code := (field "code").getD ""
      let some c ← f.take code | return json "{\"error\":\"invalid_grant\"}" 400
      unless !c.used && field "grant_type" == some "authorization_code"
          && field "client_id" == some f.clientId && field "client_secret" == some f.clientSecret
          && field "redirect_uri" == some c.redirect
          && (field "code_verifier").any (challenge · == c.challenge) do
        return json "{\"error\":\"invalid_grant\"}" 400
      let atTok := s!"at-{code}"
      let rtTok := s!"rt-{code}"
      f.accessTokens.modify ((atTok, c.user) :: ·)
      f.refreshTokens.modify ((rtTok, c.user) :: ·)
      if kind == "api" then
        return json s!"\{\"access_token\":{str atTok},\"token_type\":\"bearer\",\
          \"expires_in\":3600,\"refresh_token\":{str rtTok},\"scope\":\"read:user\"}"
      let some dir := f.keys | return json "{\"error\":\"server_error\"}" 500
      return json s!"\{\"access_token\":{str atTok},\"token_type\":\"Bearer\",\"expires_in\":3600,\
        \"refresh_token\":{str rtTok},\"id_token\":\"{← f.mint dir c}\"}"
  | .get, ["api", "user"] =>
    match ← f.user? r with
    | some u => return json (userJson u)
    | none => return json "{\"message\":\"Bad credentials\"}" 401
  | .get, ["api", "emails"] =>
    match ← f.user? r with
    | some u => return json (emailsJson u)
    | none => return json "{\"message\":\"Bad credentials\"}" 401
  | .get, ["api", "protected"] =>
    match r.header? "authorization" with
    | some auth =>
      match auth.splitOn "Bearer " with
      | [_, tok] =>
        match (← f.accessTokens.get).lookup tok with
        | some u => return json s!"\{\"subject\":{str u.subject},\"token\":{str tok}}"
        | none => return json "{\"error\":\"invalid_token\"}" 401
      | _ => return json "{\"error\":\"invalid_token\"}" 401
    | none => return json "{\"error\":\"missing_token\"}" 401
  | _, _ => return .text "not found" 404

/-- `handle`, and under `slow/` the same after 2.5 s: a token endpoint that answers after a
sign-in's ticket expired. -/
def Fake.answer (f : Fake) (r : Request) : IO Response := do
  if r.path.head? == some "slow" then
    IO.sleep 2500
    f.handle { r with path := r.path.drop 1 }
  else f.handle r

/-- Makes the provider's RSA key and its JWK Set in `dir`, with a second key of another type
under the same `kid`, which a sign-in must not take for it. -/
def makeKeys (dir : System.FilePath) : IO Unit := do
  discard <| openssl dir #["genrsa", "-out", "key.pem", "2048"]
  discard <| openssl dir #["rsa", "-in", "key.pem", "-pubout", "-out", "pub.pem"]
  let printed ← openssl dir #["rsa", "-in", "key.pem", "-noout", "-modulus"]
  let n := b64 ((Bytes.unhex? ((printed.trimAscii.toString.drop 8).toString.toLower)).getD .empty)
  IO.FS.writeFile (dir / "jwks.json") s!"\{\"keys\":[\{\"kty\":\"RSA\",\"kid\":\"k1\",\
    \"use\":\"sig\",\"alg\":\"RS256\",\"n\":\"{n}\",\"e\":\"AQAB\"},\
    \{\"kty\":\"oct\",\"kid\":\"k1\",\"k\":\"c2VjcmV0\"}]}"

/-- The provider on a local port. With `oidc` and the `openssl` command it makes a key, in a
directory of its own that `stop` removes, and issues ID tokens. When `localIssuer` is `true`,
`issuer` is set to `http://127.0.0.1:<port>` so `SignIn.discover f.issuer` hits this server. -/
def Fake.start (oidc : Bool := true) (clientId : String := "app")
    (clientSecret : String := "s3cret") (issuer : String := "https://id.example")
    (sendIss : Bool := false) (localIssuer : Bool := false) : Async Fake := do
  let ssl ← if oidc then hasOpenssl else pure false
  let keys ← if ssl then do
      let tmp := match (← IO.getEnv "TMPDIR").filter (!·.isEmpty),
          (← IO.getEnv "TEMP").filter (!·.isEmpty), (← IO.getEnv "TMP").filter (!·.isEmpty) with
        | some d, _, _ | none, some d, _ | none, none, some d => d
        | none, none, none => "/tmp"
      let dir : System.FilePath := System.FilePath.mk tmp / s!"lanes-provider-{← IO.monoNanosNow}"
      IO.FS.createDirAll dir
      makeKeys dir
      pure (some dir)
    else pure none
  let codes ← IO.mkRef []
  let issued ← IO.mkRef 0
  let jwksFetches ← IO.mkRef 0
  let userInfoFetches ← IO.mkRef 0
  let userInfoMode ← IO.mkRef UserInfoMode.normal
  let refreshTokens ← IO.mkRef []
  let accessTokens ← IO.mkRef []
  let refreshMode ← IO.mkRef RefreshMode.normal
  let refreshCalls ← IO.mkRef 0
  let handler ← IO.mkRef (fun (_ : Request) => (pure (.text "starting" 503) : IO Response))
  let (server, port) ← listen fun r => do (← handler.get) r
  let issuer := if localIssuer then s!"http://127.0.0.1:{port}" else issuer
  let f : Fake := {
    server, port, keys, codes, issued, jwksFetches, userInfoFetches, userInfoMode,
    sendIss, refreshTokens, accessTokens, refreshMode, refreshCalls,
    issuer, clientId, clientSecret }
  handler.set f.answer
  return f

def Fake.stop (f : Fake) : Async Unit := do
  f.server.close
  if let some dir := f.keys then IO.FS.removeDirAll dir

/-- Plays the user who agrees at the authorization endpoint the redirect `location` names:
issues a code for `user`, whose ID token is as `token` says, and gives the callback's query,
the code and the state the redirect carried (plus `iss` when `f.sendIss` is `true`). -/
def Fake.approve (f : Fake) (location : String) (user : User) (token : Token := .good) :
    IO (List (String × String)) := do
  let q := queryOf location
  let get (name : String) := (q.lookup name).getD ""
  let n ← f.issued.modifyGet fun n => (n, n + 1)
  let code := s!"code-{n}"
  f.codes.modify ((code, {
    user, token, nonce := get "nonce", challenge := get "code_challenge"
    redirect := get "redirect_uri" }) :: ·)
  let base := [("code", code), ("state", get "state")]
  return if f.sendIss then base ++ [("iss", f.issuer)] else base

/-- Signs `b` in with `provider` as `user`, as a browser: begins at `OAuth.beginRoute`,
agrees at the provider, and comes back to the callback with the ticket the beginning set in its
cookie (`__Host-lanes-sign-in` over HTTPS), which the browser keeps. The callback's answer is
given, with the session cookie it sets kept by the browser. -/
def signIn (b : Browser) (f : Fake) (provider : String) (user : User) (token : Token := .good) :
    Async (Option Response) := do
  let begun ← b.get ((OAuth.beginRoute).path.print (slug! provider))
  let query ← f.approve (location begun) user token
  b.get ((OAuth.callbackRoute).path.print (slug! provider)) query

end Lanes.Testing.OAuth
