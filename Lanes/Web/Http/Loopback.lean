/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.StoreLoopback

/-!
A handler-backed application's front end with no socket, for tests (`Lanes/Web/Http/StoreLoopback.lean`):
requests go through `Conn.step`, `Bridge.prepare`, `Gate.step`, and `Direct.memory` on a database in
memory, and responses are read back by `Response.read`.
-/

@[expose] public section

namespace Lanes.Http

abbrev Loopback := @StoreLoopback

namespace Loopback

/-- The front end of an application whose logic is `handler`, on the database `db`, with no
socket (`StoreLoopback`). -/
def handler {Q A : Type} [DecidableEq Q] [DecidableEq A] (bridge : Bridge (Db.Relay.sig Q A))
    (handler : Db.Handler Q A) (db : Db.Db) (gate : GateConfig := {}) (conn : Conn.Config := {}) :
    StoreLoopback bridge gate :=
  StoreLoopback.start bridge handler db gate conn

end Loopback

end Lanes.Http
