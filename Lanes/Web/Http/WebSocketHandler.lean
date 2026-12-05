/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Store
public import Lanes.Lib.Encoding.Base64
public import Lanes.Lib.Encoding.Json
public import Lanes.Web.Http.WebSocketSession

/-!
Pure actor-free WebSocket handler interface: per-connection typed state `S`, typed actions
(send, close, pub/sub topic operations, optional typed store calls), and wire encoding for
cross-instance pub/sub hub bridges.
-/

@[expose] public section

namespace Lanes.WebSocket

open Http

/-- An effect a WebSocket handler returns for the connection it stepped. -/
inductive Action (Q : Type) where
  /-- Send a message to this socket. -/
  | send (m : Message)
  /-- Close this socket with `code` and `reason`. -/
  | close (code : Nat := 1000) (reason : String := "")
  /-- Subscribe this socket to `topic` in the server's hub. -/
  | subscribe (topic : String)
  /-- Unsubscribe this socket from `topic` in the server's hub. -/
  | unsubscribe (topic : String)
  /-- Publish `m` to every subscriber of `topic` (this socket included if subscribed). -/
  | publish (topic : String) (m : Message)
  /-- Publish `m` to every subscriber of `topic` except this socket. -/
  | publishOthers (topic : String) (m : Message)
  /-- Run a store call `q` on this core's driver; its reply returns to `Handler.onResult`. -/
  | call (q : Q)
  deriving Repr

/-- What `Handler.onOpen` returns when accepting a WebSocket handshake. -/
structure Opened (S Q : Type) where
  state : S
  protocol : Option String := none
  actions : List (Action Q) := []

/-- Origin policy for browser WebSocket upgrades (CSWSH protection). Defaults to `inherit`:
under `App.routerWebsocket` this uses `router.auth.origin` (failing closed with `403` when unset);
under standalone `App.websocket` it fails closed unless `exact` or `allowAny` is configured. -/
inductive OriginPolicy where
  | inherit
  | exact (origin : String)
  | allowAny
  deriving DecidableEq, Repr

/-- Resolve `.inherit` against an optional router origin. -/
def OriginPolicy.resolve (p : OriginPolicy) (routerOrigin : Option String) : OriginPolicy :=
  match p, routerOrigin with
  | .inherit, some orig => .exact orig
  | _, _ => p

/-- An actor-free WebSocket handler whose per-connection state `S` stays thread-local on the
socket's owning core. Set `Q := Empty` and `A := Empty` when no store calls are needed. -/
structure Handler (S Q A : Type) where
  /-- Which HTTP requests open a WebSocket handled here. -/
  wants : Request → Bool
  /-- Per-socket session limits (frame size, outbox bound, pings, timeouts). -/
  config : Session.Config := {}
  /-- Origin check for WebSocket upgrades; defaults to `.inherit` (fail-closed unless matched). -/
  origin : OriginPolicy := .inherit
  /-- Called once per valid upgrade handshake; `.error r` refuses the upgrade with `r`. -/
  onOpen : ReqId → Request → Except Response (Opened S Q)
  /-- Called in order for each decoded message; `.error r` closes the socket (`1008`/`1011`). -/
  onMessage : ReqId → S → Message → Except Response (S × List (Action Q))
  /-- Called when a store `.call` finishes for this socket. -/
  onResult : ReqId → S → Db.Result A → S × List (Action Q) := fun _ s _ => (s, [])
  /-- Called once before the socket leaves all hub topics and drops its state. -/
  onClose : ReqId → S → Nat → List (Action Q) := fun _ _ _ => []

/-- The `Server` view of a handler, for `Server.upgrade` and handshake checking. -/
def Handler.server {S Q A : Type} (h : Handler S Q A) : Server :=
  { wants := h.wants, config := h.config }

/-- Encode a `Message` into the `Response` shape `Session.pushed` expects. -/
def Message.toResponse : Message → Response
  | .text s => WebSocket.text s
  | .binary b => WebSocket.binary b

/-- Wire envelope for cross-instance hub bridges (PostgreSQL `NOTIFY`, Redis `PUBLISH`):
carries an instance `origin` so a node ignores echoes of its own publishes. -/
structure HubFrame where
  origin : String
  topic : String
  message : Message

namespace HubFrame

def encode (f : HubFrame) : String :=
  let (kind, body) := match f.message with
    | .text s => ("text", s)
    | .binary b => ("binary", Base64.encode .std b)
  Json.compress (.obj #[
    ("o", .str f.origin),
    ("t", .str f.topic),
    ("k", .str kind),
    ("b", .str body)
  ])

def decode (raw : String) : Option HubFrame := do
  let .ok (.obj fields) := Json.parse raw | none
  let pairs := fields.toList
  let some (.str origin) := pairs.lookup "o" | none
  let some (.str topic) := pairs.lookup "t" | none
  let some (.str kind) := pairs.lookup "k" | none
  let some (.str body) := pairs.lookup "b" | none
  let message ← match kind with
    | "text" => some (.text body)
    | "binary" => (Base64.decode .std body).map .binary
    | _ => none
  return { origin, topic, message }

end HubFrame

end Lanes.WebSocket
