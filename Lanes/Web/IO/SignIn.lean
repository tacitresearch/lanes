/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.Callback
public import Lanes.Web.IO.Client

/-!
Sign-in with another service, performed: runtime OIDC discovery (`SignIn.discover`,
`Provider.discover`), outbound token exchange, JWK Set fetching/caching (`SignIn.warmJwks`),
optional UserInfo fetching (`SignIn.fetchUserInfo`), and OAuth 2.0 user-endpoint HTTP adapter
(`SignIn.performCall`) backing pure `OAuth.subRouter` (`Lanes/Web/Auth/Callback.lean`).
Verified identities are passed directly as typed `OAuth.Identity` values; no code, token or secret
reaches the system, and nothing here is printed.
-/

public section

namespace Lanes.OAuth

open Std.Async Lanes.Http

structure SignIn where
  config : SignIn.Config
  key : Hmac.Key
  keys : IO.Ref (List (String × Keys) × List (String × IO.Promise (List Jose.Jwk)))

def SignIn.start (config : SignIn.Config) : IO SignIn := do
  let urls := config.providers.flatMap fun (p, _) => p.authorize :: p.called
  if let some url := urls.find? (Endpoint.parse · config.secure |>.isNone) then
    throw (IO.userError s!"sign-in: {url} is not a URL to call")
  return { config, key := config.key, keys := ← IO.mkRef ([], []) }

namespace SignIn

private def callEndpoint (config : Client.Config) (e : Endpoint) (method : Http.Method)
    (headers : List (String × String)) (body : ByteArray := .empty) :
    IO (Except Client.Failure Response) := do
  let request : Request := {
    method, path := e.path, query := e.query, body
    headers := headers ++ [("accept", "application/json"), ("user-agent", "lanes")] }
  let call : Client.Call :=
    { host := e.host, port := e.port, request, scheme := if e.https then .https else .http }
  (Client.exchange call config).block

private def call (config : Client.Config) (requireHttps : Bool) (url : String) (method : Http.Method)
    (headers : List (String × String)) (body : ByteArray := .empty) :
    IO (Except Client.Failure Response) := do
  let some e := Endpoint.parse url requireHttps | throw (IO.userError s!"sign-in: {url} is not a URL to call")
  callEndpoint config e method headers body

/-- Fetch and validate an OpenID Connect Discovery document from `discoveryUrl`, enforcing
`doc.issuer == expectedIssuer` (OIDC Discovery 1.0 §4.3), `Endpoint.parse _ requireHttps` on
every endpoint URL, and `userInfo` (failing closed with `.missingUserInfoEndpoint` when
`userInfo = .required` and `userinfo_endpoint` is absent), bounded by `http.timeout_ms` and
`http.maxResponseBytes`. -/
def discoverAt (expectedIssuer discoveryUrl : String) (http : Http.Client.Config := {})
    (requireHttps : Bool := true) (userInfo : UserInfoPolicy := .ignore) :
    IO (Except Discovery.Refusal Discovery) := do
  let some e := Endpoint.parse discoveryUrl requireHttps
    | return .error (.invalidUrl discoveryUrl)
  let answered ← callEndpoint http e .get []
  return Discovery.answer expectedIssuer requireHttps userInfo answered

/-- Fetch and validate `<issuer>/.well-known/openid-configuration` (OIDC Discovery 1.0 §4.1, §4.3),
bounded by `http.timeout_ms` and `http.maxResponseBytes`. -/
def discover (issuer : String) (http : Http.Client.Config := {}) (requireHttps : Bool := true)
    (userInfo : UserInfoPolicy := .ignore) : IO (Except Discovery.Refusal Discovery) :=
  discoverAt issuer (Discovery.url issuer) http requireHttps userInfo

private inductive JwksAction where
  | use (keys : List Jose.Jwk)
  | wait (promise : IO.Promise (List Jose.Jwk))
  | fetch (promise : IO.Promise (List Jose.Jwk))

private def keysFor (s : SignIn) (p : Provider) (jwks : String) (kid : Option String) (now : Nat) :
    IO (List Jose.Jwk) := do
  let fresh ← IO.Promise.new
  let action : JwksAction ← s.keys.modifyGet fun (all, inflight) =>
    match inflight.lookup p.name with
    | some wait => (.wait wait, (all, inflight))
    | none =>
      let (res, all') := Keys.claim all s.config.settings p.name now kid
      match res with
      | .use keys => (.use keys, (all', inflight))
      | .fetch => (.fetch fresh, (all', (p.name, fresh) :: inflight))
  match action with
  | .use keys => return keys
  | .wait promise => return (← IO.wait promise.result?).getD []
  | .fetch promise =>
    let finish (got : Option (List Jose.Jwk)) : BaseIO (List Jose.Jwk) := do
      let keys ← match ← Clock.wallMs.toBaseIO with
        | .ok fetchedAt =>
          s.keys.modifyGet fun (all, inflight) =>
            let (ks, all') := Keys.put all s.config.settings p.name fetchedAt got
            (ks, (all', inflight.filter (·.1 != p.name)))
        | .error _ =>
          s.keys.modify fun (all, inflight) => (all, inflight.filter (·.1 != p.name))
          pure []
      promise.resolve keys
      return keys
    let done ← IO.mkRef false
    try
      let got ← call s.config.http s.config.secure jwks .get []
      done.set true
      finish (keysAnswer got)
    finally
      if !(← done.get) then discard <| finish none

/-- Pre-fetch the initial JWK Set for every configured OpenID Connect provider via the bounded
JWKS cache (`Keys.claim` / `Keys.put`). Failures leave the cache ready to retry after
`settings.minRefresh_ms`. -/
def warmJwks (s : SignIn) : IO Unit := do
  for (p, _) in s.config.providers do
    match p.source with
    | .idToken _ jwks =>
      let now ← Clock.wallMs
      discard <| keysFor s p jwks none now
    | .userApi .. => pure ()

/-- Call an OpenID Connect UserInfo endpoint with `Authorization: Bearer <access>`, enforce
`userinfo.sub == id.subject` (OIDC Core §5.3.4) via `UserInfo.apply`, and merge profile claims
into `id`. Bounded by `http.timeout_ms` and `http.maxResponseBytes`; never leaks tokens in errors. -/
def fetchUserInfo (http : Http.Client.Config) (requireHttps : Bool) (url : String)
    (access : Secret) (id : Identity) : IO (Except Refusal Identity) := do
  let some e := Endpoint.parse url requireHttps
    | return .error (.userInfo (.http "invalid URL"))
  let answered ← callEndpoint http e .get [("authorization", s!"Bearer {access.reveal}")]
  return UserInfo.apply id answered

private def identify (s : SignIn) (p : Provider) (c : Client) (t : Ticket) (now : Nat) :
    Callback.Ask → IO (Except Refusal Identity)
  | .keys issuers jwks token access => do
    let keys ← keysFor s p jwks token.kid now
    let checkAt ← Clock.wallMs
    match Callback.known s.config.settings c s.key t checkAt issuers keys token
        (some access) p.maxAge_s p.allowedAcrs with
    | .error why => return .error why
    | .ok id =>
      match p.userinfo with
      | none => return .ok id
      | some url => fetchUserInfo s.config.http s.config.secure url access id
  | .users urls read access => do
    let mut answers := []
    for _ in urls do
      let some url := Callback.next urls answers | break
      let answered ← call s.config.http s.config.secure url .get [("authorization", s!"Bearer {access.reveal}")]
      answers := answers ++ [answered]
    return Callback.told read answers

/-- Exchange a validated, already-claimed callback with `(p, c)` and verify the resulting
identity before `x.ticket.expires_ms`. -/
def exchange (s : SignIn) (p : Provider) (c : Client) (x : Callback.Exchange) :
    IO (Except Refusal Identity) := do
  let answered ← call s.config.http s.config.secure p.token .post
    [("content-type", "application/x-www-form-urlencoded")] (encodeForm x.form).toUTF8
  match Callback.exchanged p.source answered with
  | .error why => return .error why
  | .ok ask =>
    let afterExchange ← Clock.wallMs
    match ← identify s p c x.ticket afterExchange ask with
    | .error why => return .error why
    | .ok id =>
      let later ← Clock.wallMs
      return Callback.finish later x.ticket id

/-- Exchange a validated, already-claimed callback for the configured provider named `provider`. -/
def exchangeNamed (s : SignIn) (provider : String) (x : Callback.Exchange) :
    IO (Except Refusal Identity) := do
  match s.config.providers.find? (·.1.name == provider) with
  | some (p, c) => s.exchange p c x
  | none => return .error .unknownProvider

/-- Single-attempt adapter for `RouterOptions.call` handling `OAuth.Call` requests within `deadline_ms`. -/
def performCall (s : SignIn) (req : OAuth.Call) (deadline_ms : Nat) :
    IO (Lanes.Rpc.Reply CallReply) := do
  let timeout_ms := if deadline_ms == 0 then s.config.http.timeout_ms else min s.config.http.timeout_ms deadline_ms
  let s' : SignIn := { s with config := { s.config with http := { s.config.http with timeout_ms } } }
  return .answer (← s'.exchangeNamed req.provider req.exchange)

end SignIn

/-- Discover an OpenID Connect provider at run time from `<issuer>/.well-known/openid-configuration`,
validating issuer match (OIDC Discovery 1.0 §4.3), endpoint URLs, and `userInfo` policy (failing
closed with `Discovery.Refusal.missingUserInfoEndpoint` when `userInfo = .required` and the
discovery document omits `userinfo_endpoint`). -/
def Provider.discover (name issuer : String) (scopes : List String := ["openid", "email"])
    (userInfo : UserInfoPolicy := .ignore) (http : Http.Client.Config := {})
    (requireHttps : Bool := true) : IO (Except Discovery.Refusal Provider) := do
  match ← SignIn.discover issuer http requireHttps userInfo with
  | .error why => return .error why
  | .ok d => return d.toProvider name scopes userInfo

end Lanes.OAuth
