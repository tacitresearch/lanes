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
Unified effect-algebra HTTP & WebSocket router (`Lanes.Http.Effect`):
- Capability-typed authentication (`AuthenticatedAs`), `AnonCsrf`, `RoutePolicy`, `RateLimitPolicy`,
  request context (`Ctx`), `AuthScheme`, `guard`, and `finalizeResponse`,
- `RouteEff Q Cmd Ext E α` (`pure`, `query`, `liveQuery`, `txn`, `hashPassword`, `verifyPassword`,
  `randomBytes`, `httpCall`, terminal `stream`/`streamPull`/`ws`, and optional `ext`),
  universe-polymorphic over `Q : Type → Type u` and `Cmd : Type → Type v` (so `QueryM Db : Type → Type 1`
  and `TxnM Db : Type → Type 1` pass directly with zero boxing) and preserving all 4 `Db.Outcome E β`
  outcomes (`.ok`, `.aborted e`, `.failed why` [503], `.unknown why` [504]),
- Mounted `SubRouter`s each owning their own `AuthScheme` (with optional DB-backed session
  revocation `checkDb` and composable AuthZ narrowing `U → Option Role`), `Cors`, `RateLimit`,
  security headers + flash clearing (`finalizeResponse`), middleware, and error formatter, while
  preserving typed `TypedRoute.link` prefixes,
- First-class typed WebSocket endpoints inheriting `AuthScheme`, CSWSH origin checks, DB
  pre-upgrade authorization, and per-socket correlated DB calls admitted, completed and expired by
  the one pure `WsCalls` machine that `Loopback` and production both run,
- Automatic `405 Method Not Allowed` (`Allow`), `TrailingSlashPolicy` (`strict | strip | redirect`),
  `Accept` negotiation, trusted-proxy client resolution, single-pass multipart parsing, plain HTML
  `Form.overrideMethod`, and
- Pure deterministic `Loopback` executing the entire effect algebra and WebSocket sessions with
  zero sockets and 100% header/finalizer parity with production `Lanes/Web/IO/Router/Serve.lean`.

Soundness theorems are proved in `Lanes/Web/Http/RouterSound.lean`.
-/

@[expose] public section

namespace Lanes.Http

export Effect (Router SubRouter DbRouter DbSubRouter Endpoint MountedEndpoint
  RouteEff RouteResult OffloadOp Ctx AuthScheme LiveToken Loopback
  WsEndpoint WsAction WsSession
  OutboundHttpReq OutboundHttpResp NoExt PullStep StreamSource)

namespace RouteEff
export Effect.RouteEff (pure query liveQuery txn offload bind map mapResponse respond
  runQuery runLiveQuery runTxn hashPw verifyPw randBytes fetch streamResp streamPullResp
  wsUpgrade runExt withQuery withLiveQuery withTxn withRead isPure)
end RouteEff

namespace Router
export Effect.Router (empty of mount route decide duplicateNames)
end Router

namespace Loopback
export Effect.Loopback (ofSchema send openWs sendWsMessage closeWs atTime)
end Loopback

namespace Endpoint
export Effect.Endpoint (eff effAuth effRole effResult effAuthResult effRoleResult wsAuth wsRole static)
end Endpoint

end Lanes.Http
