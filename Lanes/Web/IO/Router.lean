/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.IO.App
public import Lanes.Web.IO.Router.Run
public import Lanes.Web.IO.Router.Serve

/-!
Serving typed `Effect.Router` on per-core event loops (`Lanes/Web/IO/Cores.lean`):
`App.serve` serves a router on a `Db.Store` (`App.serveBackend` on the store's per-core drivers). It executes pure routes inline on the core loop, DB `.query`/`.liveQuery`/`.txn` directly on each core's `Cores.EffectDriver`,
crypto/HTTP/extension effects on offload threads, chunked streaming via typed `onPull`, live
subscriptions via `Live.Runner`, and first-class WebSockets via typed `Upgrade`.
-/

