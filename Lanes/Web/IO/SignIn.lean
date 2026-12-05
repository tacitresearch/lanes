/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.Callback
public import Lanes.Web.IO.Client

/-!
Sign-in with another service, performed: what `Lanes/Web/Auth/OAuth.lean` and
`Lanes/Web/Auth/Callback.lean` decide, driven by typed `EdgeRoute`s (`OAuth.SignIn.routes` in
`Lanes/Web/IO/Router.lean`). It draws the random bytes and the key that tags the browsers' tickets,
claims callback states before contacting the identity provider, caches providers' JWK Sets, and
calls the token endpoint, the JWK Set and the user API through the HTTP client. Verified
identities are passed directly as typed `OAuth.Identity` values; no code, token or secret reaches
the system, and nothing here is printed.

A sign-in begun is kept by the browser, in its cookie. Unless `claimUsed` and `key` are configured
for a shared store, the key and the states used live in process memory: after a restart the
callbacks of sign-ins begun before are refused, as tagged by another key, and the user begins
again.
-/

public section

namespace Lanes.OAuth

open Std.Async Lanes.Http

structure SignIn.Config where
  providers : List (Provider × Client)
  settings : Settings := {}
  /-- Shared HMAC key for signing browser-binding tickets across instances; if `none`, a fresh
  random 32-byte key is generated at startup. When set in a multi-instance deployment, also supply
  `claimUsed` backed by a shared store (PostgreSQL, Redis) so callback states cannot be replayed
  across instances. -/
  key : Option Hmac.Key := none
  /-- Optional shared replay-protection hook: `claimUsed state expires_ms` atomically claims
  `state` until `expires_ms`, returning `true` if unclaimed and `false` if already used. When
  `none`, replay tracking uses process-local memory only. -/
  claimUsed : Option (String → Nat → IO Bool) := none
  /-- The first segment of the sign-in's routes. -/
  pathPrefix : String := "sign-in"
  /-- The cookie that binds a sign-in to the browser it was begun in, `__Host-` before it when
  `secure`. -/
  cookie : String := "lanes-sign-in"
  /-- Whether HTTPS is required for provider URLs and the binding cookie; `false` only to test
  against a local HTTP server. -/
  secure : Bool := true
  http : Client.Config := {}

structure SignIn where
  config : SignIn.Config
  key : Hmac.Key
  used : IO.Ref Used
  keys : IO.Ref (List (String × Keys) × List (String × IO.Promise (List Jose.Jwk)))

def SignIn.start (config : SignIn.Config) : IO SignIn := do
  let urls := config.providers.flatMap fun (p, _) => p.authorize :: p.called
  if let some url := urls.find? (Endpoint.parse · config.secure |>.isNone) then
    throw (IO.userError s!"sign-in: {url} is not a URL to call")
  if config.key.isSome && config.claimUsed.isNone then
    IO.eprintln "sign-in: shared key configured without claimUsed; OAuth state replay protection is process-local only"
  let key ← match config.key with
    | some k => pure k
    | none => pure (.of (← randomBytes 32))
  return { config, key, used := ← IO.mkRef {}, keys := ← IO.mkRef ([], []) }

namespace SignIn

private def call (config : Client.Config) (requireHttps : Bool) (url : String) (method : Http.Method)
    (headers : List (String × String)) (body : ByteArray := .empty) : IO (Option Response) := do
  let some e := Endpoint.parse url requireHttps | throw (IO.userError s!"sign-in: {url} is not a URL to call")
  let request : Request := {
    method, path := e.path, query := e.query, body
    headers := headers ++ [("accept", "application/json"), ("user-agent", "lanes")] }
  let call : Client.Call :=
    { host := e.host, port := e.port, request, scheme := if e.https then .https else .http }
  (Client.exchange call config).block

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
    let finish (got : Option Response) : BaseIO (List Jose.Jwk) := do
      let keys ← match ← Clock.wallMs.toBaseIO with
        | .ok fetchedAt =>
          s.keys.modifyGet fun (all, inflight) =>
            let (ks, all') := Keys.put all p.name fetchedAt got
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
      finish got
    finally
      if !(← done.get) then discard <| finish none

private def identify (s : SignIn) (p : Provider) (c : Client) (t : Ticket) (now : Nat) :
    Callback.Ask → IO (Except Refusal Identity)
  | .keys issuers jwks token => do
    let keys ← keysFor s p jwks token.kid now
    let checkAt ← Clock.wallMs
    return Callback.known s.config.settings c s.key t checkAt issuers keys token
  | .users urls read access => do
    let mut answers := []
    for _ in urls do
      let some url := Callback.next urls answers | break
      let answered ← call s.config.http s.config.secure url .get [("authorization", s!"Bearer {access.reveal}")]
      answers := answers ++ [answered]
    return Callback.told read answers

def finish (s : SignIn) (p : Provider) (c : Client) (r : Request) :
    IO (Except Refusal Identity) := do
  let now ← Clock.wallMs
  let limit := s.config.settings.maxUsed
  let cookie := r.cookie? (hostCookie s.config.cookie s.config.secure)
  -- Claim state locally and in any shared store before contacting the IdP to prevent replay races.
  match ← s.used.modifyGet (Callback.claim s.key limit p.name c · now cookie r.query) with
  | .error why => return .error why
  | .ok x =>
    if let some claim := s.config.claimUsed then
      unless ← claim x.ticket.state x.ticket.expires_ms do
        return .error .used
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

end SignIn

end Lanes.OAuth
