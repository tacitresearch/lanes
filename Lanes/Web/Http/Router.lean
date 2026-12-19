/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.RouteM
public import Lanes.Web.Http.Router.Policy
public import Lanes.Web.Http.Router.Endpoint
public import Lanes.Web.Http.Router.Loopback

/-!
# The router: routes, endpoints, handlers

An application's HTTP surface is one pure value, a `Router`, which the server serves
(`App.run`), `Loopback` runs in a test with no socket, the model check explores, and the proofs
state what it answers. Build it as the `lanes new` template does:

- each URL shape once, as a typed `Route` (`Lanes.Web.Http.Route`, `docs/ROUTES.md`), which both
  matches requests and prints links;
- each route an `Endpoint`: `Endpoint.read` (`GET`/`HEAD`, a `ReadHandlerM` that cannot write),
  `Endpoint.write` (a `HandlerM` that issues the application's commands), `Endpoint.writeGet`
  (a state-changing `GET`, such as a sign-in callback), `Endpoint.static` (assets) and
  `Endpoint.ws`, each with its `Access` (`.anon`, `.required`, `.optional`);
- endpoints grouped in a `SubRouter`, which owns their `AuthScheme` (session, origin check,
  CSRF), policy, CORS, rate limit and error formatter, and `Router.of` over the mounted
  sub-routers (`SubRouter.mount`);
- a handler reads its captures, parameters and caller from one record (`In`: `r.captures`,
  `r.params`, `r.me`, `r.env`) and runs in `HandlerM` (`Lanes.Web.Http.Router.RouteM`):
  `HandlerM.query`, `HandlerM.total`, `HandlerM.cmd`, `HandlerM.live`, `HandlerM.liveTotal`;
- an answer is a `Response`: `Response.view` (the fragment to htmx, the page otherwise),
  `Response.redirectFor` (to a typed route), `Response.json`, `Response.html`.

The router answers what no handler should: `405` with `Allow`, a store fault as `503`/`504`, a
malformed typed parameter as `400`, a write that fails the scheme's CSRF check (another origin, no
token) with `AuthScheme.onForbidden` (`403` by default), and the security headers. Instead of:
matching `request.path` by hand, a handler that checks the origin or the session itself, an `IO`
action in a handler, or a status for a store fault written by the application.

## The parts

Unified HTTP router (`Lanes.Http`):
- Capability-typed authentication (`AuthenticatedAs`, `Access`, `Auth.Source`, `Auth.Verified`),
  `AnonCsrf`, fail-closed `RoutePolicy`, `RateLimitPolicy`, auth-free request context (`Ctx`),
  `AuthResolver`, `AuthScheme`, `guard`, and `finalizeResponse`,
- Handlers given one record (`In`: `r.me`, `r.captures`, `r.params`, `r.env`) that run in
  `HandlerM S E Cmd` / `HandlerM.Of S E Cmd C A L` (`ReadHandlerM` when `Cmd = Db.NoCmd`), whose
  store faults (`StoreFault`) the endpoint answers `503`/`504` with its sub-router's formatter, over
- `RouteM S E Cmd` / `RouteM.Of S E Cmd C A L` (`ReadRouteM` / `ReadRouteM.Of` when
  `Cmd = Db.NoCmd`), a `Db.Workflow.Of`
  (`query`, `watch`, `txn`, modelled `.call`s, and parameterless `liveToken`, `randomBytes`,
  `compute` offloads) ending in a terminal `RouteResult` (`response`/`stream`/`streamPull`) over
  typed `QueryM S E` queries and `Cmd : Type → Type v`, preserving all 4 `Db.Outcome E β` outcomes,
- `Endpoint` (`read`, `write`, `writeGet`, `ws`, `static`) and mounted `SubRouter`s (`mapCmd`,
  `mapCall`), each owning their own `AuthScheme`, `defaultPolicy`, `Cors`, `RateLimit`, security
  headers + flash clearing (`finalizeResponse`), middleware, and error formatter,
- Automatic `405 Method Not Allowed` (`Allow`), `TrailingSlashPolicy` (`strict | strip | redirect`),
  `Accept` negotiation, trusted-proxy client resolution, single-pass multipart parsing, plain HTML
  `Form.overrideMethod`, and
- Pure deterministic `Loopback` folding route programs (`Db.Workflow.Of.fold`, as production
  `Lanes/Web/IO/Router/Serve.lean` does) with zero sockets.

Soundness theorems are proved in `Lanes/Web/Http/RouterSound.lean`.
-/

@[expose] public section
