/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.IO.Db
public import Lanes.Web.IO.Store

/-! A system served over HTTP whose calls to the typed store run on PostgreSQL: the core's
`Http.serveStore` with the driver's `Store.call`. -/

public section

namespace Lanes.Postgres.Typed

open Std.Async Lanes.Http

/-- Serve `sys` behind the gate, its calls to the store run on PostgreSQL by `store`. -/
def serve {σ : Signature} (sys : System σ) [Hashable σ.Id] {Q A : Type} (bridge : Bridge σ)
    (port : Db.Port σ Q A) (store : Store Q A) (config : ServerConfig := {})
    (runtimeConfig : Runtime.Config := {}) (onOutput : σ.Out → Async Unit := fun _ => pure ())
    (arrive : Option (Http.Request → IO (Except Http.Response Http.Request)) := none) :
    Async (Server (admittedFronted sys bridge)) :=
  serveStore sys bridge port store.call config runtimeConfig onOutput arrive

end Lanes.Postgres.Typed
