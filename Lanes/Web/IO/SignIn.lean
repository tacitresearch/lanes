/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Crypto.Random
public import Lanes.Web.Auth.Callback
public import Lanes.Web.Http.Router
public import Lanes.Web.IO.Client

/-!
Sign-in with another service, performed: what `Lanes/Web/Auth/OAuth.lean` and
`Lanes/Web/Auth/Callback.lean` decide, mounted as an `Http.SubRouter` (`OAuth.subRouter`) using
`RouteProgram.randomBytes` for browser-bound tickets, `TxnM` (`Auth.Rows.OAuthStates.claimM`) to
claim callback states durably in `App.Spec`, and modelled `OAuth.Call` (`.call`) for code exchange
and JWK Set / user verification (`SignIn.performCall`). Verified identities are passed directly as
typed `OAuth.Identity` values; no code, token or secret reaches the system, and nothing here is
printed.
-/

public section

namespace Lanes.OAuth

open Std.Async Lanes.Http

universe v

structure SignIn.Config where
  providers : List (Provider × Client)
  settings : Settings := {}
  /-- Explicit HMAC key for signing browser-binding tickets (shared across instances). -/
  key : Hmac.Key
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

/-- `Set-Cookie` header pair clearing the browser-binding ticket cookie (`Max-Age=0`). -/
def clearCookieHeader (cfg : SignIn.Config) : String × String :=
  let c : Cookie :=
    { name := hostCookie cfg.cookie cfg.secure, value := "", path := "/",
      secure := cfg.secure, sameSite := .lax }
  ("set-cookie", c.expired.header)

/-- Clear the browser-binding ticket cookie on `r`. -/
def clearCookie (cfg : SignIn.Config) (r : Response) : Response :=
  clearCookieResponse cfg.cookie cfg.secure r

/-- Mint a random browser-bound authorization redirect for `provider` (`302` with binding cookie,
or `404` if `provider` is not configured). -/
def begin (s : SignIn) (provider : String) (now_ms : Option Nat := none) : IO Response := do
  match s.config.providers.find? (·.1.name == provider) with
  | none => return Response.text "not found\n" 404
  | some (p, c) =>
    let now ← match now_ms with
      | some ms => pure ms
      | none => Clock.wallMs
    let seed ← Random.randomBytes 32
    let (url, ticket) := OAuth.begin s.config.settings s.key p c now seed
    return OAuth.beginResponse s.config.cookie s.config.secure s.config.settings url ticket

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

/-- Single-attempt adapter for `ServeOptions.call` handling `OAuth.Call` requests within `deadline_ms`. -/
def performCall (s : SignIn) (req : OAuth.Call) (deadline_ms : Nat) :
    IO (Lanes.Rpc.Reply CallReply) := do
  let timeout_ms := if deadline_ms == 0 then s.config.http.timeout_ms else min s.config.http.timeout_ms deadline_ms
  let s' : SignIn := { s with config := { s.config with http := { s.config.http with timeout_ms } } }
  return .answer (← s'.exchangeNamed req.provider req.exchange)

end SignIn

/-- Mountable `Http.SubRouter` serving `GET /<pathPrefix>/<provider>` and
`GET /<pathPrefix>/<provider>/callback`: draws random ticket bytes via `RouteProgram.randomBytes`,
validates the callback ticket purely (`Callback.validate`), claims `ticket.state` in `App.Spec` via
`claimState` (`TxnM`) *before* exchanging the authorization code via modelled `OAuth.Call`
(`RouteProgram.call`), clears the binding cookie, and delegates session creation / redirect to
`onSignedIn` (or refusal rendering to `onRefused`). Compose into a wider call algebra with
`SubRouter.mapCall`. -/
def subRouter {S : Type} [Db.Tables S] {Cmd : Type → Type v} {E : Type}
    (cfg : SignIn.Config)
    (prefixSegs : List String := ["sign-in"])
    (prefixClean : ∀ seg ∈ prefixSegs, Http.Segment.Clean seg := by decide +revert)
    (claimState : String → Int64 → Cmd Bool)
    (onAbort : E → Http.Response := fun _ => Http.Response.text "sign-in failed" 500)
    (onSignedIn : String → Identity → Http.Ctx Unit →
      Http.RouteProgram S Cmd E Http.Response)
    (onRefused : String → Refusal → Http.Ctx Unit → Http.Response :=
      fun _ why _ => refusedResponse why) :
    Http.SubRouter S Cmd Unit E Unit Call CallReply :=
  let baseName := if prefixSegs.isEmpty then cfg.pathPrefix else ".".intercalate prefixSegs
  let policy : Http.RoutePolicy := { auth := .any, csrf := false }
  let clear (r : Http.Response) : Http.Response := SignIn.clearCookie cfg r
  { prefixSegs
    prefixClean
    endpoints := [
      Http.Endpoint.read s!"{baseName}.begin" (Http.TypedRoute.get .slug) .anon policy
        fun slug () ctx () =>
          match cfg.providers.find? (·.1.name == slug.text) with
          | none => .done (Http.Response.text "not found\n" 404)
          | some (p, c) => do
            let seed ← Http.RouteProgram.randomBytes 32
            let (url, ticket) := OAuth.begin cfg.settings cfg.key p c ctx.request.arrived_ms seed.val
            return OAuth.beginResponse cfg.cookie cfg.secure cfg.settings url ticket,
      Http.Endpoint.write s!"{baseName}.callback"
        (Http.TypedRoute.get (Http.Path.post .slug "callback")) .anon policy
        (allowGet := true)
        fun slug () ctx () =>
          match cfg.providers.find? (·.1.name == slug.text) with
          | none => .done (Http.Response.text "not found\n" 404)
          | some (p, c) =>
            let cookie := ctx.request.cookie? (hostCookie cfg.cookie cfg.secure)
            let now_ms := ctx.request.arrived_ms
            match Callback.validate cfg.key p.name c now_ms cookie ctx.request.query with
            | .error why => .done (clear (onRefused p.name why ctx))
            | .ok x =>
              Http.RouteProgram.withTxn
                (claimState x.ticket.state (Int64.ofNat x.ticket.expires_ms)) fun
                | .error e => .done (onAbort e)
                | .ok false => .done (clear (onRefused p.name .used ctx))
                | .ok true => do
                  match ← Http.RouteProgram.runCall ⟨p.name, x⟩ cfg.http.timeout_ms with
                  | .unknown => return clear (Http.Response.text "sign-in outcome unknown\n" 504)
                  | .answer (.error why) => return clear (onRefused p.name why ctx)
                  | .answer (.ok id) =>
                    let resp ← (onSignedIn p.name id ctx).mapCall Empty.elim (fun _ => .unknown)
                    return clear resp
    ] }

end Lanes.OAuth
