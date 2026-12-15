/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.Callback
public import Lanes.Web.IO.Client

/-!
Sign-in with another service, performed: outbound token exchange and JWK Set / user-endpoint HTTP
adapter (`SignIn.performCall`) backing pure `OAuth.subRouter` (`Lanes/Web/Auth/Callback.lean`).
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

private def identify (s : SignIn) (p : Provider) (c : Client) (t : Ticket) (now : Nat) :
    Callback.Ask → IO (Except Refusal Identity)
  | .keys issuers jwks token access => do
    let keys ← keysFor s p jwks token.kid now
    let checkAt ← Clock.wallMs
    return Callback.known s.config.settings c s.key t checkAt issuers keys token
      (some access) p.maxAge_s p.allowedAcrs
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

end Lanes.OAuth
