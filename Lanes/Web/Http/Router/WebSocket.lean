/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Policy

/-!
Fail-closed Cross-Site WebSocket Hijacking (CSWSH) origin check (`checkWsOrigin`) for stateless,
actor-free `Endpoint.ws` routes.

`WsConnect`, `WsStep`, `WsProgram`, and `RouteResult.ws` live in `Lanes.Web.Http.Router.RouteM`
so `Endpoint.ws` dispatches through the single `Router.decide` / `Policy.guard` / `Serving.enter`
pipeline (sharing rate limits, CORS, trailing-slash rules, `routesDisjoint`, auth, `AuthResolver.db`,
`authz`, and `Router.commands_allowed`).
-/

@[expose] public section

namespace Lanes.Http

open Lanes.Db

/-- Fail-closed Cross-Site WebSocket Hijacking (CSWSH) origin check for `Endpoint.ws` upgrades:
when `policy.csrf = true`, any browser upgrade (carrying an `Origin` header) or cookie-authenticated
upgrade requires `scheme.origin = some orig` and `req.sameOrigin orig = true`. Non-browser clients
without `Origin` using non-cookie credentials (or `.anon`) are allowed, matching `defaultCheckCsrf`. -/
def checkWsOrigin {S U E Cred : Type} [DbState S] (scheme : AuthScheme S U E Cred)
    (policy : RoutePolicy) (req : Request) (auth : Option (AuthenticatedAs U)) : Bool :=
  if !policy.csrf then true
  else
    let isCookie := auth.any fun a => match a.source with | .cookie _ => true | _ => false
    let hasOrigin := (req.header? "origin").isSome
    if isCookie || hasOrigin then
      match scheme.origin with
      | some orig => req.sameOrigin orig
      | none => false
    else
      true

end Lanes.Http
