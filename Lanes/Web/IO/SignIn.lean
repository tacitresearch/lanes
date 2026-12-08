/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.Callback
public import Lanes.Web.IO.Client

/-!
Sign-in with another service, performed: what `Lanes/Web/Auth/OAuth.lean` and
`Lanes/Web/Auth/Callback.lean` decide, driven by `Router` endpoints (`RouteProgram.runExt`).
It draws the random bytes and the key that tags the browsers' tickets,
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
  /-- Explicit HMAC key for signing browser-binding tickets (shared across instances). -/
  key : Hmac.Key
  /-- Replay-protection hook backed by durable storage (e.g. `Auth.Rows.OAuthStates.claimM`):
  `claimUsed state expires_ms` atomically claims `state` until `expires_ms`, returning `true`
  if unclaimed and `false` if already used. -/
  claimUsed : String → Nat → IO Bool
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
  keys : IO.Ref (List (String × Keys) × List (String × IO.Promise (List Jose.Jwk)))

def SignIn.start (config : SignIn.Config) : IO SignIn := do
  let urls := config.providers.flatMap fun (p, _) => p.authorize :: p.called
  if let some url := urls.find? (Endpoint.parse · config.secure |>.isNone) then
    throw (IO.userError s!"sign-in: {url} is not a URL to call")
  return { config, key := config.key, keys := ← IO.mkRef ([], []) }

namespace SignIn

private def call (config : Client.Config) (requireHttps : Bool) (url : String) (method : Http.Method)
    (headers : List (String × String)) (body : ByteArray := .empty) :
    IO (Except Client.Failure Response) := do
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
    let finish (got : Option (List Jose.Jwk)) : BaseIO (List Jose.Jwk) := do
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
      finish (keysAnswer got)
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
  let cookie := r.cookie? (hostCookie s.config.cookie s.config.secure)
  -- Validate ticket & query purely, then claim state in the durable store before contacting the IdP.
  match (Callback.claim s.key 1 p.name c {} now cookie r.query).1 with
  | .error why => return .error why
  | .ok x =>
    unless ← s.config.claimUsed x.ticket.state x.ticket.expires_ms do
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
