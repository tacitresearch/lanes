/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Program
public import Lanes.Web.Http.Router.Policy
public import Lanes.Web.Http.Router.Endpoint
public import Lanes.Web.Http.Router.Loopback

/-!
Unified HTTP router (`Lanes.Http`):
- Capability-typed authentication (`AuthenticatedAs`, `Access`, `Auth.Source`, `Auth.Verified`),
  `AnonCsrf`, fail-closed `RoutePolicy`, `RateLimitPolicy`, auth-free request context (`Ctx`),
  `AuthResolver`, `AuthScheme`, `guard`, and `finalizeResponse`,
- `RouteProgram S E Cmd` / `RouteProgram.Of S E Cmd C A` (`ReadProgram` / `ReadProgram.Of` when
  `Cmd = Db.NoCmd`), a `Db.Program.Of`
  (`query`, `watch`, `txn`, modelled `.call`s, and parameterless `liveToken`, `randomBytes`,
  `compute` offloads) ending in a terminal `RouteResult` (`response`/`stream`/`streamPull`) over
  typed `QueryM S E` queries and `Cmd : Type → Type v`, preserving all 4 `Db.Outcome E β` outcomes,
- 3-constructor `Endpoint` (`read`, `write`, `static`) and mounted `SubRouter`s (`mapCmd`,
  `mapCall`), each owning their own `AuthScheme`, `defaultPolicy`, `Cors`, `RateLimit`, security
  headers + flash clearing (`finalizeResponse`), middleware, and error formatter,
- Automatic `405 Method Not Allowed` (`Allow`), `TrailingSlashPolicy` (`strict | strip | redirect`),
  `Accept` negotiation, trusted-proxy client resolution, single-pass multipart parsing, plain HTML
  `Form.overrideMethod`, and
- Pure deterministic `Loopback` folding route programs (`Db.Program.Of.fold`, as production
  `Lanes/Web/IO/Router/Serve.lean` does) with zero sockets.

Soundness theorems are proved in `Lanes/Web/Http/RouterSound.lean`.
-/

@[expose] public section
