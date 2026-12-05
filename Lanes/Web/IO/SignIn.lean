/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.Callback
public import Lanes.Web.IO.Client

/-!
Sign-in with another service, performed: what `Lanes/Web/Auth/OAuth.lean` and
`Lanes/Web/Auth/Callback.lean` decide, done where a
request arrives, before the system sees it (`serve`'s `arrive`). It draws the random bytes and
the key that tags the browsers' tickets, keeps the states used and the providers' keys, and calls
the token endpoint, the JWK Set and the user API through the HTTP client. A request to begin is answered here with the redirect; a
callback enters the system with the identity verified in its headers (`OAuth.identity?`) and
without its code, or is answered here with the refusal. So no code, token or secret reaches the
system, and nothing here is printed.

A sign-in begun is kept by the browser, in its cookie. The key and the states used live in
memory: after a restart the callbacks of sign-ins begun before are refused, as tagged by another
key, and the user begins again.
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
  /-- Whether that cookie is sent over HTTPS only; `false` only to test over plain HTTP. -/
  secure : Bool := true
  http : Client.Config := {}

structure SignIn where
  config : SignIn.Config
  key : Hmac.Key
  used : IO.Ref Used
  keys : IO.Ref (List (String × Keys) × List (String × IO.Promise (List Jose.Jwk)))

def SignIn.start (config : SignIn.Config) : IO SignIn := do
  if let some url := (config.providers.flatMap (·.1.called)).find? (Endpoint.parse · |>.isNone) then
    throw (IO.userError s!"sign-in: {url} is not a URL to call")
  if config.key.isSome && config.claimUsed.isNone then
    IO.eprintln "sign-in: shared key configured without claimUsed; OAuth state replay protection is process-local only"
  let key ← match config.key with
    | some k => pure k
    | none => pure (.of (← randomBytes 32))
  return { config, key, used := ← IO.mkRef {}, keys := ← IO.mkRef ([], []) }

namespace SignIn

private def call (config : Client.Config) (url : String) (method : Http.Method)
    (headers : List (String × String)) (body : ByteArray := .empty) : IO (Option Response) := do
  let some e := Endpoint.parse url | throw (IO.userError s!"sign-in: {url} is not a URL to call")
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
      let fetchedAt ← Log.wallMs
      let keys ← s.keys.modifyGet fun (all, inflight) =>
        let (ks, all') := Keys.put all p.name fetchedAt got
        (ks, (all', inflight.filter (·.1 != p.name)))
      promise.resolve keys
      return keys
    let done ← IO.mkRef false
    try
      let got ← call s.config.http jwks .get []
      done.set true
      finish got
    finally
      if !(← done.get) then discard <| finish none

private def identify (s : SignIn) (p : Provider) (c : Client) (t : Ticket) (now : Nat) :
    Callback.Ask → IO (Except Refusal Identity)
  | .keys issuers jwks token => do
    let keys ← keysFor s p jwks token.kid now
    let checkAt ← Log.wallMs
    return Callback.known s.config.settings c s.key t checkAt issuers keys token
  | .users urls read access => do
    let mut answers := []
    for _ in urls do
      let some url := Callback.next urls answers | break
      let answered ← call s.config.http url .get [("authorization", s!"Bearer {access.reveal}")]
      answers := answers ++ [answered]
    return Callback.told read answers

def finish (s : SignIn) (p : Provider) (c : Client) (r : Request) :
    IO (Except Refusal Identity) := do
  let now ← Log.wallMs
  let limit := s.config.settings.maxUsed
  let cookie := r.cookie? (hostCookie s.config.cookie s.config.secure)
  match Callback.arrived s.key limit p.name c (← s.used.get) now cookie r.query with
  | .error why => return .error why
  | .ok x =>
    let answered ← call s.config.http p.token .post
      [("content-type", "application/x-www-form-urlencoded")] (encodeForm x.form).toUTF8
    match Callback.exchanged p.source answered with
    | .error why => return .error why
    | .ok ask =>
      let afterExchange ← Log.wallMs
      match ← identify s p c x.ticket afterExchange ask with
      | .error why => return .error why
      | .ok id =>
        let later ← Log.wallMs
        match ← s.used.modifyGet (Callback.done · limit later x.ticket id) with
        | .error why => return .error why
        | .ok accepted =>
          match s.config.claimUsed with
          | none => return .ok accepted
          | some claim =>
            if ← claim x.ticket.state x.ticket.expires_ms then return .ok accepted
            else return .error .used

/-- What the server does with a request before it enters the system (`serve`'s `arrive`). -/
def arrive (s : SignIn) (r : Request) : IO (Except Response Request) := do
  let r := strip r
  let provider (name : String) := s.config.providers.find? (·.1.name == name)
  match route s.config.pathPrefix r with
  | .other => return .ok r
  | .begin name =>
    let some (p, c) := provider name | return .ok r
    let (url, ticket) := begin s.config.settings s.key p c (← Log.wallMs) (← randomBytes 32)
    return .error (beginResponse s.config.cookie s.config.secure s.config.settings url ticket)
  | .callback name =>
    let some (p, c) := provider name | return .ok r
    match ← s.finish p c r with
    | .ok id => return .ok (withIdentity r id)
    | .error why =>
      return .error (clearCookieResponse s.config.cookie s.config.secure (refusedResponse why))

end SignIn

end Lanes.OAuth
