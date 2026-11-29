/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.IO.Core
public import Lanes.Web.IO.Store

/-! An application whose logic is a handler, served over HTTP with its transactions on
PostgreSQL.

`serve` serves it on loops, a core each (`Http.serveCores` with `Store.backend`), when a loop
can do all it asks: connections in the clear from clients and to PostgreSQL, PostgreSQL at one
address, and no `arrive` and no streams. Anything else it serves on tasks, the relay behind the
gate on a runtime (`Http.serveHandler` with `Store.call`), as a system that is more than the
relay is served by `Http.serveStore`. Which of the two is `Store.loopAddress?`'s to say, with
the server's configuration. -/

public section

namespace Lanes.Postgres.Typed

open Std.Async Lanes.Http

/-- The address a core's loop connects to, if a loop can make the store's connections: one host
given as an address, in the clear, whatever kind of server it is. -/
def Store.loopAddress? {Q A : Type} (st : Store Q A) : Option ByteArray :=
  let cfg := st.pool.cfg
  if cfg.sslmode != .disable || !cfg.moreHosts.isEmpty || cfg.targetSessionAttrs != .any then none
  else
    match Address.of cfg.host with
    | .ip (.v4 n) => some ⟨((Digits.split 256 4 n.val).map Nat.toUInt8).toArray⟩
    | .ip (.v6 n) => some ⟨((Digits.split 256 16 n.val).map Nat.toUInt8).toArray⟩
    | .name _ => none

/-- Whether the server's configuration asks only what a loop does. -/
def onLoops (config : ServerConfig) (arrives : Bool) : Bool :=
  config.tls.isNone && config.streams.isNone && !arrives

/-- Serve the application whose handler is `store`'s behind the gate, each request's transaction
run on PostgreSQL: on loops where they can serve it, each core with an equal share of the
store's pool, and so on at most as many cores as the pool has connections. It throws, and
serves nothing, when the sequence the store draws ids from is not in the database as the store
has it (`checkSequences`): blocks of another size would overlap. -/
def serve {Q A : Type} [DecidableEq Q] [DecidableEq A] (bridge : Bridge (Db.Relay.sig Q A))
    (store : Store Q A) (config : ServerConfig := {})
    (arrive : Option (Http.Request → IO (Except Http.Response Http.Request)) := none) :
    Async Running := do
  if let some q := store.ids.sequence? then
    let problems ← match ← connect store.pool.cfg with
      | .ok s =>
        let problems ← checkSequences s [q]
        s.close
        pure problems
      | .error _ => pure [s!"cannot connect to PostgreSQL at {store.pool.cfg.host}:{store.pool.cfg.port}"]
    unless problems.isEmpty do
      throw (IO.userError s!"lanes: the sequence the store draws ids from: {problems}")
  match store.loopAddress?, onLoops config arrive.isSome with
  | some address, true =>
    let cpus ← Loop.cpus
    let cores := min (if config.cores == 0 then cpus.toNat else config.cores)
      (max 1 store.pool.policy.max)
    serveCores bridge (store.backend address) { config with cores }
  | _, _ => return .ofServer (← serveHandler bridge store.call config arrive)

end Lanes.Postgres.Typed
