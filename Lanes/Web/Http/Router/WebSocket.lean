/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Policy

/-!
Fail-closed Cross-Site WebSocket Hijacking (CSWSH) origin check (`checkWsOrigin`) for stateless,
actor-free `Endpoint.ws` routes.

`WsConnect`, `WsStep`, `WsProgram`, and `RouteResult.ws` live in `Lanes.Web.Http.Router.RouteM`
so `Endpoint.ws` dispatches through the single `Router.decide` / `Policy.guard` / `Serving.enter`
pipeline (sharing rate limits, CORS, trailing-slash rules, `routesDisjoint`, auth, `AuthResolver.db`,
`authz`, and `Router.commands_allowed`).
-/

@[expose] public section

namespace Lanes.Http

open Lanes.Db

/-- Fail-closed Cross-Site WebSocket Hijacking (CSWSH) origin check for `Endpoint.ws` upgrades:
when `policy.csrf = true`, any browser upgrade (carrying an `Origin` header) or cookie-authenticated
upgrade requires `scheme.origin = some orig` and `req.sameOrigin orig = true`. Non-browser clients
without `Origin` using non-cookie credentials (or `.anon`) are allowed, matching `defaultCheckCsrf`. -/
def checkWsOrigin {S U E Cred : Type} [DbState S] (scheme : AuthScheme S U E Cred)
    (policy : RoutePolicy) (req : Request) (auth : Option (AuthenticatedAs U)) : Bool :=
  if !policy.csrf then true
  else
    let isCookie := auth.any fun a => match a.source with | .cookie _ => true | _ => false
    let hasOrigin := (req.header? "origin").isSome
    if isCookie || hasOrigin then
      match scheme.origin with
      | some orig => req.sameOrigin orig
      | none => false
    else
      true

/-- Initial topic subscription returned by `WsWatch.topic`'s `subscribe` callback. -/
structure WsSubscription where
  topic : String
  initCursor : Int64
  deriving DecidableEq, Repr

/-- How an `Endpoint.ws` route watches for database updates:
- `.none`: no server-initiated watch polling;
- `.perSocket`: runs a per-socket read-only query on each announcement round (`O(sockets)` DB queries);
- `.topic`: coalesces one read-only `poll` query per `(endpoint, topic)` per core (`O(topics)` DB
  queries) and fans out cursor-stamped `WsTopicBatch` frames in memory. `poll` receives only
  `(env, topic, cursor)` and never `r.me` or `r.request` (for a fixed `(env, topic, cursor)`, the
  shared poll is caller-independent). `cursorOf`, when provided, must return a **contiguous
  delivered prefix** — i.e., only advance `cursorOf` when every row up to that cursor has been
  delivered to the socket (such as a post-commit query returning all rows `> prevCursor`); if
  `onMessage` only echoes its own inserted row without reading concurrent writers' rows, leave
  `cursorOf := fun _ => none` so the topic poll delivers every row in order.
  **Note:** cursor-based polling (`WHERE id > cursor`) is only safe on tables with a true
  serialized per-topic monotonic cursor. `DbM.freshId` is unique, **not** monotonic (striped
  across `pool.max` 1,024-ID lanes), and PostgreSQL MVCC commits concurrent sequences out of
  order. For concurrent `live table` event streams keyed by `DbM.freshId`, use `.changes` instead;
- `.changes`: snapshot-safe announcement-driven topic watch coalesced once per `(endpoint, topic)`
  per core (`O(topics)` DB queries). Receives committed `List Db.Change` entries directly from
  `lanes_announced` (immune to striped `DbM.freshId` lanes and MVCC commit reordering) and uses
  `TableRef.keysFromChanges` + `TableRef.getMany` / `TableRef.getManyChunked` to fetch committed
  rows. `onChanges` and `onLost` depend only on `(env, topic)` and never `r.me` or `r.request`
  (`Endpoint.ws_changes_independent`). Returning `none` from `onChanges` (e.g., on table-level
  coarsening), encountering `Db.Heard.lost`, overflowing `WsTopic.Config.changes_max`, or hitting a
  query failure/abort fails closed by delivering `onLost` frames (if non-empty) or closing
  subscribers with `1012 "lagged"`. -/
inductive WsWatch (S : Type) [DbState S] (E U Env α β : Type) (access : Access U) (σ : Type) where
  | none
  | perSocket (watch : In U Env α β access → σ → QueryM S E (σ × List WebSocket.Message))
  | topic
      (subscribe : In U Env α β access → σ → WsSubscription)
      (poll : Env → String → Int64 → QueryM S E (List WsTopicBatch))
      (advance : σ → Int64 → σ := fun s _ => s)
      (cursorOf : σ → Option Int64 := fun _ => none)
  | changes
      (topic : In U Env α β access → σ → String)
      (onChanges : Env → String → List Db.Change → QueryM S E (Option (List WebSocket.Message)))
      (onLost : Env → String → List WebSocket.Message := fun _ _ => [])

namespace WsWatch

/-- Per-socket watch driven by a total query (`QueryM S Empty`, cannot abort). -/
def perSocketTotal {S E U Env α β : Type} [DbState S] {access : Access U} {σ : Type}
    (watch : In U Env α β access → σ → QueryM S Empty (σ × List WebSocket.Message)) :
    WsWatch S E U Env α β access σ :=
  .perSocket fun r s => (watch r s).ofTotal

/-- Topic-coalesced watch driven by a total poll query (`QueryM S Empty`, cannot abort). -/
def topicTotal {S E U Env α β : Type} [DbState S] {access : Access U} {σ : Type}
    (subscribe : In U Env α β access → σ → WsSubscription)
    (poll : Env → String → Int64 → QueryM S Empty (List WsTopicBatch))
    (advance : σ → Int64 → σ := fun s _ => s)
    (cursorOf : σ → Option Int64 := fun _ => Option.none) :
    WsWatch S E U Env α β access σ :=
  .topic subscribe (fun env t c => (poll env t c).ofTotal) advance cursorOf

/-- Announcement-driven topic watch driven by a total query (`QueryM S Empty`, cannot abort). -/
def changesTotal {S E U Env α β : Type} [DbState S] {access : Access U} {σ : Type}
    (topic : In U Env α β access → σ → String)
    (onChanges : Env → String → List Db.Change → QueryM S Empty (Option (List WebSocket.Message)))
    (onLost : Env → String → List WebSocket.Message := fun _ _ => []) :
    WsWatch S E U Env α β access σ :=
  .changes topic (fun env t cs => (onChanges env t cs).ofTotal) onLost

end WsWatch

end Lanes.Http
