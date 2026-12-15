/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.Callback
public import Lanes.Web.Auth.Refresh
public import Lanes.Web.Auth.Rows
public import Lanes.Db.Backend
public import Lanes.Lib.Crypto.Random
public import Lanes.Web.IO.Client

/-!
Sign-in with another service, performed: runtime OIDC discovery (`SignIn.discover`,
`Provider.discover`), outbound token exchange, JWK Set fetching/caching (`SignIn.warmJwks`),
optional UserInfo fetching (`SignIn.fetchUserInfo`), OAuth 2.0 user-endpoint HTTP adapter
(`SignIn.performCall`) backing pure `OAuth.subRouter` (`Lanes/Web/Auth/Callback.lean`),
access-token refresh (`SignIn.refresh`), encrypted grant persistence (`SignIn.storeTokens`), and
a small user-authenticated API client (`SignIn.callAsUser`).

Verified identities are passed directly as typed `OAuth.Identity` values; tokens are kept in
`Secret` values in memory and AEAD-encrypted via `TokenCipher` in the store. Nothing here prints a
code, token, or secret.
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

/-- Configuration for storing encrypted OAuth grants and calling provider APIs on a user's behalf. -/
structure ApiClient.Config where
  /-- Key-rotated signing/encryption keys for `TokenCipher`. -/
  tokenKeys : Auth.Keys
  /-- Refresh a cached access token when within this many seconds of expiry. -/
  refreshSkew_s : Int64 := 60
  /-- Fallback access-token TTL in seconds when the provider omits `expires_in`. -/
  defaultAccessTtl_s : Nat := 3600
  /-- Refresh once and retry the API request on HTTP 401 Unauthorized (bounded to 1 retry). -/
  retryOn401 : Bool := true
  /-- Duration in seconds of the durable refresh lease (`OAuthTokens.claimRefresh`) held while
  exchanging a refresh token with the provider. -/
  refreshLease_s : Int64 := 15
  /-- Maximum number of polls when waiting for an in-flight refresh held by another caller. -/
  inFlightMaxPolls : Nat := 20
  /-- Delay in milliseconds between polls while waiting for an in-flight refresh. -/
  inFlightPollMs : Nat := 50

/-- Typed error returned by `SignIn.callAsUser` (and `SignIn.storeTokens`). Plaintext tokens never
appear in `Repr`. -/
inductive ApiCallError where
  | unknownProvider (provider : String)
  | invalidUrl (url : String)
  | noGrant
  | grantRevoked (error : String)
  | decryptFailed
  | storeFailed (reason : String)
  | refreshTransient (reason : String)
  | refreshRejected (reason : String)
  | httpFailed (failure : Http.Client.Failure)
  deriving Repr

namespace SignIn

private def callEndpoint (config : Client.Config) (e : Endpoint) (method : Http.Method)
    (headers : List (String × String)) (body : ByteArray := .empty) :
    IO (Except Client.Failure Response) := do
  let request : Request := {
    method, path := e.path, query := e.query, body
    headers := headers ++ [("accept", "application/json"), ("user-agent", "lanes")] }
  let req : Client.Call :=
    { host := e.host, port := e.port, request, scheme := if e.https then .https else .http }
  (Client.exchange req config).block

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
identity before `x.ticket.expires_ms`, returning both the verified `Identity` and the provider's
`Tokens` (including any `refresh` token, `expiresIn_s`, and `scope`). -/
def exchangeWithTokens (s : SignIn) (p : Provider) (c : Client) (x : Callback.Exchange) :
    IO (Except Refusal (Identity × Tokens)) := do
  let answered ← call s.config.http s.config.secure p.token .post
    [("content-type", "application/x-www-form-urlencoded")] (encodeForm x.form).toUTF8
  match Callback.exchangedTokens p.source answered with
  | .error why => return .error why
  | .ok (ask, tokens) =>
    let afterExchange ← Clock.wallMs
    match ← identify s p c x.ticket afterExchange ask with
    | .error why => return .error why
    | .ok id =>
      let later ← Clock.wallMs
      return (Callback.finish later x.ticket id).map (·, tokens)

/-- Exchange a validated, already-claimed callback for the configured provider named `provider`,
returning both the verified `Identity` and the provider's `Tokens`. -/
def exchangeNamedWithTokens (s : SignIn) (provider : String) (x : Callback.Exchange) :
    IO (Except Refusal (Identity × Tokens)) := do
  match s.config.providers.find? (·.1.name == provider) with
  | some (p, c) => s.exchangeWithTokens p c x
  | none => return .error .unknownProvider

/-- Exchange a validated, already-claimed callback with `(p, c)` and verify the resulting
identity before `x.ticket.expires_ms`. -/
def exchange (s : SignIn) (p : Provider) (c : Client) (x : Callback.Exchange) :
    IO (Except Refusal Identity) := do
  return (← s.exchangeWithTokens p c x).map (·.1)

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

/-- Perform an RFC 6749 §6 `grant_type=refresh_token` POST to `p.token` (bounded by `s.config.http`
and HTTPS-checked by `s.config.secure`) and classify the reply via pure `Refresh.answer`. -/
def refresh (s : SignIn) (p : Provider) (c : Client) (refreshToken : Secret)
    (scope : Option String := none) : IO Refresh.Result := do
  let some e := Endpoint.parse p.token s.config.secure
    | return .rejected s!"invalid token endpoint URL: {p.token}"
  let form := Refresh.request c refreshToken scope
  let answered ← callEndpoint s.config.http e .post
    [("content-type", "application/x-www-form-urlencoded")] (encodeForm form).toUTF8
  return Refresh.answer answered

/-- Perform an RFC 6749 §6 refresh for the configured provider named `provider`. -/
def refreshNamed (s : SignIn) (provider : String) (refreshToken : Secret)
    (scope : Option String := none) : IO Refresh.Result := do
  match s.config.providers.find? (·.1.name == provider) with
  | some (p, c) => s.refresh p c refreshToken scope
  | none => return .rejected s!"unknown provider: {provider}"

/-- Encrypt `token` with `TokenCipher` using a fresh random 12-byte nonce, bound via AAD to
`(provider, subject, kind)`. -/
def encryptToken (keys : Auth.Keys) (provider subject : String) (kind : TokenKind)
    (token : Secret) : IO String := do
  let raw ← Random.randomBytesExact 12
  return TokenCipher.encryptWithNonce keys ⟨raw.val, raw.property⟩ provider subject kind token

private def momentNow : IO (Moment × Int64) := do
  let now_ms ← Clock.wallMs
  let seed ← Random.randomUInt64
  return ({ now_ms, seed }, Int64.ofNat (now_ms / 1000))

private def storeOutcome {E α : Type} (out : Db.Outcome E α) : Except ApiCallError α :=
  match out with
  | .ok a => .ok a
  | .aborted _ => .error (.storeFailed "transaction aborted")
  | .failed why => .error (.storeFailed (toString (repr why)))
  | .unknown why => .error (.storeFailed why)

/-- Encrypt and store an OAuth grant (access + refresh tokens) in `ref` for `(provider, subject)`.
Requires `tokens.refresh = some refreshToken` (returns `.error .noGrant` if absent). -/
def storeTokens {S E : Type} [Db.DbState S] (apiCfg : ApiClient.Config)
    (store : Db.Store S E) (ref : Db.TableRef S (String × String) Auth.Rows.OAuthTokenRow)
    (provider subject : String) (tokens : Tokens) : IO (Except ApiCallError Unit) := do
  let some refreshTok := tokens.refresh | return .error .noGrant
  let (moment, now_s) ← momentNow
  let refreshEnc ← encryptToken apiCfg.tokenKeys provider subject .refresh refreshTok
  let accessEnc ← encryptToken apiCfg.tokenKeys provider subject .access tokens.access
  let expiresAt_s := Refresh.expiresAt now_s tokens.expiresIn_s apiCfg.defaultAccessTtl_s
  let out ← (store.txn "oauth.store_tokens" moment
    (Auth.Rows.OAuthTokens.store ref provider subject refreshEnc (some accessEnc)
      expiresAt_s tokens.scope now_s)).block
  return storeOutcome out

/-- Re-read the active grant once after a concurrent writer won the CAS race (`CasResult.stale`),
decrypting its updated access token if present. -/
private def readConcurrentAccess {S E : Type} [Db.DbState S] (apiCfg : ApiClient.Config)
    (store : Db.Store S E) (ref : Db.TableRef S (String × String) Auth.Rows.OAuthTokenRow)
    (provider subject : String) (fallbackErr : ApiCallError) : IO (Except ApiCallError Secret) := do
  let (moment, _) ← momentNow
  let grantOut ← (store.query "oauth.get_token_after_stale" moment
    (Auth.Rows.OAuthTokens.getActive ref provider subject)).block
  match storeOutcome grantOut with
  | .error e => return .error e
  | .ok none => return .error fallbackErr
  | .ok (some row) =>
    match row.accessTokenEnc.bind (TokenCipher.decrypt? apiCfg.tokenKeys provider subject .access) with
    | some tok => return .ok tok
    | none => return .error .decryptFailed

private def usableAccess? (apiCfg : ApiClient.Config) (provider subject : String)
    (row : Auth.Rows.OAuthTokenRow) (now_s : Int64) (staleAccess : Option Secret) : Option Secret :=
  if Refresh.needsRefresh now_s row.expiresAt_s apiCfg.refreshSkew_s then
    none
  else
    match row.accessTokenEnc.bind (TokenCipher.decrypt? apiCfg.tokenKeys provider subject .access) with
    | some tok => if staleAccess.any (· == tok) then none else some tok
    | none => none

private def releaseLeaseBestEffort {S E : Type} [Db.DbState S] (store : Db.Store S E)
    (ref : Db.TableRef S (String × String) Auth.Rows.OAuthTokenRow)
    (provider subject : String) (expectedVersion : Int64) : IO Unit := do
  let (moment, _) ← momentNow
  discard <| (store.txn "oauth.release_refresh_lease" moment
    (Auth.Rows.OAuthTokens.releaseRefreshLease ref provider subject expectedVersion)).block

private def performClaimedRefresh {S E : Type} [Db.DbState S] (s : SignIn)
    (apiCfg : ApiClient.Config) (store : Db.Store S E)
    (ref : Db.TableRef S (String × String) Auth.Rows.OAuthTokenRow)
    (p : Provider) (c : Client) (subject : String)
    (claimedRow : Auth.Rows.OAuthTokenRow) (claimNow_s : Int64) (staleAccess : Option Secret) :
    IO (Except ApiCallError Secret) := do
  -- If a concurrent caller already rotated the grant just before we acquired the lease,
  -- release our lease immediately and use the fresh access token without hitting the provider.
  if let some fresh := usableAccess? apiCfg p.name subject claimedRow claimNow_s staleAccess then
    releaseLeaseBestEffort store ref p.name subject claimedRow.version
    return .ok fresh
  let some refreshTok :=
      TokenCipher.decrypt? apiCfg.tokenKeys p.name subject .refresh claimedRow.refreshTokenEnc
    | do
        releaseLeaseBestEffort store ref p.name subject claimedRow.version
        return .error .decryptFailed
  let res ← s.refresh p c refreshTok
  let (moment, now_s) ← momentNow
  match res with
  | .refreshed newAccess expiresIn_s rotatedRefresh newScope =>
    let newAccessEnc ← encryptToken apiCfg.tokenKeys p.name subject .access newAccess
    let rotatedEnc ← match rotatedRefresh with
      | some rt => some <$> encryptToken apiCfg.tokenKeys p.name subject .refresh rt
      | none => pure none
    let newExp := Refresh.expiresAt now_s expiresIn_s apiCfg.defaultAccessTtl_s
    let out ← (store.txn "oauth.rotate_token" moment
      (Auth.Rows.OAuthTokens.rotate ref p.name subject claimedRow.version newAccessEnc newExp
        rotatedEnc newScope now_s)).block
    match storeOutcome out with
    | .error e => return .error e
    | .ok .applied => return .ok newAccess
    | .ok .absent => return .error .noGrant
    | .ok .revoked => return .error (.grantRevoked "grant no longer active")
    | .ok .stale =>
      -- A concurrent request already updated the grant: adopt its fresh access token once.
      readConcurrentAccess apiCfg store ref p.name subject (.grantRevoked "grant no longer active")
  | .revoked err =>
    let out ← (store.txn "oauth.revoke_token" moment
      (Auth.Rows.OAuthTokens.revoke ref p.name subject claimedRow.version now_s)).block
    match storeOutcome out with
    | .error e => return .error e
    | .ok .applied | .ok .revoked => return .error (.grantRevoked err)
    | .ok .absent => return .error .noGrant
    | .ok .stale =>
      -- A concurrent request rotated the refresh token before this stale `invalid_grant` arrived:
      -- do NOT revoke the newer grant; re-read its active access token once.
      readConcurrentAccess apiCfg store ref p.name subject (.grantRevoked err)
  | .transient reason =>
    -- Transient failure (5xx, 429, network error): release lease and do NOT revoke the stored grant.
    releaseLeaseBestEffort store ref p.name subject claimedRow.version
    return .error (.refreshTransient reason)
  | .rejected reason =>
    releaseLeaseBestEffort store ref p.name subject claimedRow.version
    return .error (.refreshRejected reason)

private inductive WaitInFlightOutcome where
  | done (result : Except ApiCallError Secret)
  | retryClaim

private def waitInFlightRefresh {S E : Type} [Db.DbState S] (apiCfg : ApiClient.Config)
    (store : Db.Store S E) (ref : Db.TableRef S (String × String) Auth.Rows.OAuthTokenRow)
    (provider subject : String) (staleAccess : Option Secret) : IO WaitInFlightOutcome := do
  for _ in [:apiCfg.inFlightMaxPolls] do
    IO.sleep (UInt32.ofNat apiCfg.inFlightPollMs)
    let (moment, pollNow_s) ← momentNow
    let grantOut ← (store.query "oauth.poll_inflight_refresh" moment
      (Auth.Rows.OAuthTokens.get ref provider subject)).block
    match storeOutcome grantOut with
    | .error e => return .done (.error e)
    | .ok none => return .done (.error .noGrant)
    | .ok (some r) =>
      if r.state != .active then
        return .done (.error (.grantRevoked "grant revoked during in-flight refresh"))
      if let some fresh := usableAccess? apiCfg provider subject r pollNow_s staleAccess then
        return .done (.ok fresh)
      if r.refreshLeaseUntil_s ≤ pollNow_s then
        return .retryClaim
  return .done (.error (.refreshTransient "oauth token refresh already in flight"))

private def refreshAndPersist {S E : Type} [Db.DbState S] (s : SignIn)
    (apiCfg : ApiClient.Config) (store : Db.Store S E)
    (ref : Db.TableRef S (String × String) Auth.Rows.OAuthTokenRow)
    (p : Provider) (c : Client) (subject : String) (staleAccess : Option Secret) :
    IO (Except ApiCallError Secret) := do
  let claimOnce : IO (Except ApiCallError Auth.Rows.ClaimRefreshResult × Int64) := do
    let (moment, now_s) ← momentNow
    let out ← (store.txn "oauth.claim_refresh_lease" moment
      (Auth.Rows.OAuthTokens.claimRefresh ref p.name subject now_s apiCfg.refreshLease_s)).block
    return (storeOutcome out, now_s)
  let (res1, now1) ← claimOnce
  match res1 with
  | .error e => return .error e
  | .ok .absent => return .error .noGrant
  | .ok .revoked => return .error (.grantRevoked "grant no longer active")
  | .ok (.claimed row) =>
    performClaimedRefresh s apiCfg store ref p c subject row now1 staleAccess
  | .ok (.inFlight _) =>
    match ← waitInFlightRefresh apiCfg store ref p.name subject staleAccess with
    | .done result => return result
    | .retryClaim =>
      let (res2, now2) ← claimOnce
      match res2 with
      | .error e => return .error e
      | .ok .absent => return .error .noGrant
      | .ok .revoked => return .error (.grantRevoked "grant no longer active")
      | .ok (.claimed row) =>
        performClaimedRefresh s apiCfg store ref p c subject row now2 staleAccess
      | .ok (.inFlight _) =>
        return .error (.refreshTransient "oauth token refresh already in flight")

/-- Call a provider's API at `url` on behalf of `(provider, subject)`:
reads the active encrypted grant from `store`, decrypts tokens, and when the access token is
missing or within `apiCfg.refreshSkew_s` of expiry, acquires a bounded durable refresh lease
(`OAuthTokens.claimRefresh`) so at most one caller/replica exchanges a rotating refresh token at a
time (other concurrent callers wait in a bounded poll loop for the fresh access token). Persists
rotated refresh + new access tokens under compare-and-swap on `row.version`, marks the grant
`.revoked` and clears tokens on `invalid_grant` only if `version` still matches, and releases the
lease on transient/rejected failures. Sends the HTTP request with `Authorization: Bearer
<access_token>`. When `apiCfg.retryOn401` is `true` and the cached token was used without a prior
refresh, performs at most one refresh-and-retry on HTTP 401. -/
def callAsUser {S E : Type} [Db.DbState S] (s : SignIn) (apiCfg : ApiClient.Config)
    (store : Db.Store S E) (ref : Db.TableRef S (String × String) Auth.Rows.OAuthTokenRow)
    (provider subject url : String) (method : Http.Method := .get)
    (headers : List (String × String) := []) (body : ByteArray := .empty) :
    IO (Except ApiCallError Response) := do
  let some (p, c) := s.config.providers.find? (·.1.name == provider)
    | return .error (.unknownProvider provider)
  let some endpoint := Endpoint.parse url s.config.secure
    | return .error (.invalidUrl url)
  let (moment, now_s) ← momentNow
  let grantOut ← (store.query "oauth.get_token" moment
    (Auth.Rows.OAuthTokens.getActive ref provider subject)).block
  let row ← match storeOutcome grantOut with
    | .error e => return .error e
    | .ok none => return .error .noGrant
    | .ok (some r) => pure r
  let (accessTok, refreshedAlready) ← match usableAccess? apiCfg provider subject row now_s none with
    | some tok => pure (tok, false)
    | none =>
      match ← refreshAndPersist s apiCfg store ref p c subject none with
      | .ok fresh => pure (fresh, true)
      | .error e => return .error e
  let sendWith (tok : Secret) : IO (Except ApiCallError Response) := do
    match ← callEndpoint s.config.http endpoint method
        (("authorization", s!"Bearer {tok.reveal}") :: headers) body with
    | .ok resp => return .ok resp
    | .error f => return .error (.httpFailed f)
  match ← sendWith accessTok with
  | .error e => return .error e
  | .ok resp =>
    if resp.status == 401 && apiCfg.retryOn401 && !refreshedAlready then
      match ← refreshAndPersist s apiCfg store ref p c subject (some accessTok) with
      | .ok fresh => sendWith fresh
      | .error e => return .error e
    else
      return .ok resp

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
