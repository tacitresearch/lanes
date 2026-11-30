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
relay is served by `Http.serveStore`. Which of the two, and why, is `path`'s to say. -/

public section

namespace Lanes.Postgres.Typed

open Std.Async Lanes.Http

/-- Where a core's loop connects to, of 4 bytes or 16, when loops can serve all that is asked;
else why they cannot, in the order asked: the server in the clear with no streams and no
`arrive`, and PostgreSQL in the clear at one host given as an address, whatever kind of server
it is. -/
def path (postgres : Client.Config) (config : ServerConfig) (arrives : Bool) :
    Except String ByteArray :=
  if config.tls.isSome then .error "the server has TLS"
  else if config.streams.isSome then .error "requests may stream"
  else if arrives then .error "requests have work in IO before they enter (arrive)"
  else if postgres.sslmode != .disable then .error "PostgreSQL is reached with TLS"
  else if !postgres.moreHosts.isEmpty then .error "PostgreSQL has more than one host"
  else if postgres.targetSessionAttrs != .any then .error "a kind of PostgreSQL server is asked for"
  else
    match Address.of postgres.host with
    | .ip (.v4 n) => .ok ⟨((Digits.split 256 4 n.val).map Nat.toUInt8).toArray⟩
    | .ip (.v6 n) => .ok ⟨((Digits.split 256 16 n.val).map Nat.toUInt8).toArray⟩
    | .name _ => .error "PostgreSQL's host is a name"

/-- Serve the application whose handler is `store`'s behind the gate, each request's transaction
run on PostgreSQL: on loops where they can serve it, each core with an equal share of the
store's pool, and so on at most as many cores as the pool has connections. It throws, and
serves nothing, when the sequence the store draws ids from is not in the database as the store
has it (`checkSequences`): blocks of another size would overlap. It says on standard error
which way it serves and, on tasks, why; `Running.served` holds the same. -/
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
  match path store.pool.cfg config arrive.isSome with
  | .ok address =>
    let cores := min (← Cores.count config) (max 1 store.pool.policy.max)
    let running ← serveCores bridge (store.backend address) { config with cores }
    IO.eprintln s!"lanes: serving on {cores} loops"
    return running
  | .error why =>
    let server ← serveHandler bridge store.call config arrive
    IO.eprintln s!"lanes: serving on tasks, the relay on a runtime: {why}"
    return .ofServer server why

end Lanes.Postgres.Typed
