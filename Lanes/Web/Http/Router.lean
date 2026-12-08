/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Effect
public import Lanes.Web.Http.Router.Policy
public import Lanes.Web.Http.Router.Endpoint
public import Lanes.Web.Http.Router.Loopback

/-!
Unified effect-algebra HTTP router (`Lanes.Http.Effect`):
- Capability-typed authentication (`AuthenticatedAs`), `AnonCsrf`, `RoutePolicy`, `RateLimitPolicy`,
  request context (`Ctx`), `AuthScheme`, `guard`, and `finalizeResponse`,
- `RouteProgram Q Cmd Ext E α`, a `Db.Program.Of` (`query`, `watch`, `txn`, and offloaded
  `hashPassword`, `verifyPassword`, `randomBytes`, `httpCall`, `liveToken`, `ext`) ending in a terminal
  `RouteResult` (`response`/`stream`/`streamPull`), universe-polymorphic over
  `Q : Type → Type u` and `Cmd : Type → Type v` and preserving all 4 `Db.Outcome E β` outcomes
  (`.ok`, `.aborted e`, `.failed why` [503], `.unknown why` [504]),
- Mounted `SubRouter`s each owning their own `AuthScheme` (with optional DB-backed session
  revocation `checkDb` and composable AuthZ narrowing `U → Option Role`), `Cors`, `RateLimit`,
  security headers + flash clearing (`finalizeResponse`), middleware, and error formatter, while
  preserving typed `TypedRoute.link` prefixes,
- Automatic `405 Method Not Allowed` (`Allow`), `TrailingSlashPolicy` (`strict | strip | redirect`),
  `Accept` negotiation, trusted-proxy client resolution, single-pass multipart parsing, plain HTML
  `Form.overrideMethod`, and
- Pure deterministic `Loopback` folding route programs (`Db.Program.Of.fold`, as production
  `Lanes/Web/IO/Router/Serve.lean` does) with zero sockets.

Soundness theorems are proved in `Lanes/Web/Http/RouterSound.lean`.
-/

@[expose] public section

namespace Lanes.Http

export Effect (Router SubRouter DbRouter DbSubRouter Endpoint MountedEndpoint
  RouteProgram RouteResult OffloadOp Ctx AuthScheme LiveToken Loopback
  OutboundHttpReq OutboundHttpResp NoExt PullStep StreamSource)

namespace RouteProgram
export Effect.RouteProgram (mapResponse runQuery runLiveQuery runTxn hashPw verifyPw randBytes fetch
  streamResp streamPullResp runExt withQuery withLiveQuery withTxn withRead)
end RouteProgram

namespace Router
export Effect.Router (empty of mount route decide duplicateNames)
end Router

namespace Loopback
export Effect.Loopback (ofSchema send atTime)
end Loopback

namespace Endpoint
export Effect.Endpoint (eff effAuth effRole effResult effAuthResult effRoleResult static)
end Endpoint

end Lanes.Http
