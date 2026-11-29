/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.IO.Db
public import Lanes.Web.IO.Store

/-! An application whose logic is a handler, served over HTTP with its transactions on
PostgreSQL: the core's `Http.serveHandler` with the driver's `Store.call`. A system that is more
than the relay is served by `Http.serveStore` with the same `Store.call`. -/

public section

namespace Lanes.Postgres.Typed

open Std.Async Lanes.Http

/-- Serve the application whose handler is `store`'s behind the gate, each request's transaction
run on PostgreSQL. -/
def serve {Q A : Type} [DecidableEq Q] [DecidableEq A] (bridge : Bridge (Db.Relay.sig Q A))
    (store : Store Q A) (config : ServerConfig := {})
    (arrive : Option (Http.Request → IO (Except Http.Response Http.Request)) := none) :
    Async (Server (admittedFronted (Db.Relay.system Q A) bridge)) :=
  serveHandler bridge store.call config arrive

end Lanes.Postgres.Typed
