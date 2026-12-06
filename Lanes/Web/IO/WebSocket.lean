/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.WebSocketHandler
public import Lanes.Web.IO.Hub
public import Lanes.Web.IO.Router
public import Lanes.Web.IO.Store

/-!
WebSockets directly on `Cores.serveDispatch`:
- Per-connection state `S` stays thread-local on the socket's owning core.
- Zero `:websocket` colon-header smuggling: upstream messages flow via typed `Behind.onUpgrade`
  (`Upgrade.Incoming`), and outbound pushes flow via typed `Place.push` (`Upgrade.Push`).
- Per-core bounded per-socket mailboxes (`Hub.Mailboxes`) isolate slow consumers so overflowing
  one socket never blocks or drops messages for innocent neighbors on the same topic.
- `App.websocket` serves standalone WebSockets + HTTP; `App.routerWebsocket` serves a typed
  `Http.Router`, `EdgeRoute`s, push-on-notify Live Routes, and WebSockets together on one port.
-/

public section

namespace Lanes.WebSocket

open Http

/-- Options for `Http.App.websocket` and `Http.App.routerWebsocket`. -/
structure Options where
  /-- Optional pre-built hub shared with outside callers; one is created from `hubConfig` if `none`. -/
  hub : Option Hub := none
  /-- Bounds for the hub created when `hub` is `none`. -/
  hubConfig : Hub.Config := {}
  /-- Maximum total queued cross-core/hub pushes per core (each socket is independently bounded
  by `hubConfig.mailbox_max` so slow consumers cannot starve neighbors). -/
  answers_max : Nat := 65536
  /-- Handler for non-WebSocket HTTP requests (used by `App.websocket`). -/
  http : Request → Response := fun _ => .text "not found\n" 404
  /-- Called once before the cores start with the live `Hub`. -/
  onStart : Hub → BaseIO Unit := fun _ => pure ()

private def messageToPush : Message → Upgrade.Push
  | .text s => .text s
  | .binary b => .binary b

private def postTo (mailboxes : Array (IO.Ref (Hub.Mailboxes ReqId Upgrade.Push)))
    (counts : Array (IO.Ref Nat)) (wakes : Array (BaseIO Unit))
    (mailbox_max answers_max : Nat) (id : ReqId) (payload : Upgrade.Push) :
    BaseIO Hub.EnqueueResult := do
  let c := Cores.coreOf id
  let (some mb, some cnt, some wake) := (mailboxes[c]?, counts[c]?, wakes[c]?) | return .full
  let total ← cnt.get
  let res ← mb.modifyGet fun m =>
    if total < answers_max then m.push mailbox_max id payload
    else (.full, { m with overflowed := m.overflowed.insert id })
  match res with
  | .enqueued => cnt.modify (· + 1)
  | .full => pure ()
  wake
  return res

private def runActions {Q : Type} (hub : Hub) (post : ReqId → Upgrade.Push → BaseIO Hub.EnqueueResult)
    (runCall : ReqId → Q → BaseIO Unit) (socket : ReqId) (actions : List (Action Q)) :
    BaseIO Unit := do
  for a in actions do
    match a with
    | .send m => discard <| post socket (messageToPush m)
    | .close code reason => discard <| post socket (.close code reason)
    | .subscribe topic => discard <| hub.subscribe topic socket
    | .unsubscribe topic => hub.unsubscribe topic socket
    | .publish topic m => discard <| hub.publish topic m
    | .publishOthers topic m => discard <| hub.publishOthers topic socket m
    | .call q => runCall socket q

private def handleOpen {S Q A : Type} (handler : Handler S Q A) (hub : Hub)
    (place : Cores.Place) (states : IO.Ref (Std.HashMap ReqId S))
    (post : ReqId → Upgrade.Push → BaseIO Hub.EnqueueResult) (runCall : ReqId → Q → BaseIO Unit)
    (id : ReqId) (request : Request) : BaseIO Unit := do
  match handler.onOpen id request with
  | .ok opened =>
    states.modify (·.insert id opened.state)
    place.answer (id, accept opened.protocol)
    runActions hub post runCall id opened.actions
  | .error response =>
    place.answer (id, response)

private def handleUpgrade {S Q A : Type} (handler : Handler S Q A) (hub : Hub)
    (states : IO.Ref (Std.HashMap ReqId S))
    (mine : Option (IO.Ref (Hub.Mailboxes ReqId Upgrade.Push)))
    (post : ReqId → Upgrade.Push → BaseIO Hub.EnqueueResult) (runCall : ReqId → Q → BaseIO Unit)
    (socket : ReqId) (msg : Upgrade.Incoming) (reply : Response → BaseIO Unit) : BaseIO Unit := do
  match msg with
  | .text s =>
    match (← states.get)[socket]? with
    | none => reply (.text "no such socket\n" 400)
    | some st =>
      match handler.onMessage socket st (.text s) with
      | .ok (s', actions) =>
        states.modify (·.insert socket s')
        reply .taken
        runActions hub post runCall socket actions
      | .error response =>
        -- 503 tells Session.answered to retry after poll_ms (reserved for backpressure); a handler
        -- refusal must close the socket rather than spinning forever.
        let resp := if response.status == 503 then { response with status := 500 } else response
        reply resp
  | .binary b =>
    match (← states.get)[socket]? with
    | none => reply (.text "no such socket\n" 400)
    | some st =>
      match handler.onMessage socket st (.binary b) with
      | .ok (s', actions) =>
        states.modify (·.insert socket s')
        reply .taken
        runActions hub post runCall socket actions
      | .error response =>
        let resp := if response.status == 503 then { response with status := 500 } else response
        reply resp
  | .closed code =>
    if let some s := (← states.get)[socket]? then
      runActions hub post runCall socket (handler.onClose socket s code)
    states.modify (·.erase socket)
    hub.leave socket
    if let some mb := mine then mb.modify (·.remove socket)
    reply .taken

private def drainMailboxes (place : Cores.Place)
    (mine : Option (IO.Ref (Hub.Mailboxes ReqId Upgrade.Push)))
    (mineCount : Option (IO.Ref Nat)) : BaseIO Bool := do
  if let some mb := mine then
    let (batches, overflowed) ← mb.modifyGet fun m =>
      let (bs, ov, m') := m.drain
      ((bs, ov), m')
    if let some cnt := mineCount then cnt.set 0
    for (sockId, msgs) in batches do
      for payload in msgs do
        place.push sockId payload
    for sockId in overflowed do
      place.lost sockId
  return false

private def checkUpgrade (policy : OriginPolicy) (r : Request) :
    Except Response Unit := do
  match check r with
  | .error e => throw e.response
  | .ok _ =>
    match policy with
    | .allowAny => pure ()
    | .exact orig =>
      unless r.singleHeader? "origin" == some orig do
        throw (.text "forbidden\n" 403)
    | .inherit =>
      throw (.text "forbidden\n" 403)

private def wsDispatch {S Q A : Type} (handler : Handler S Q A)
    (http : Request → Response) : Cores.Dispatch (ReqId × Request) where
  decode id r :=
    if handler.wants r then
      match checkUpgrade handler.origin r with
      | .error resp => .error resp
      | .ok () => .ok (id, r)
    else
      .error (http r)

private def serveStandalone {S : Type} (handler : Handler S Empty Empty)
    (opts : Options) (config : ServerConfig) : IO Running := do
  let hub ← match opts.hub with
    | some h => pure h
    | none => Hub.new opts.hubConfig
  let running ← try
    serveDispatch (wsDispatch handler opts.http) (config := config)
        (upgrade := some handler.server.upgrade) fun wakes => do
      let mailboxes ← wakes.mapM fun _ =>
        IO.mkRef (Hub.Mailboxes.empty : Hub.Mailboxes ReqId Upgrade.Push)
      let counts ← wakes.mapM fun _ => IO.mkRef (0 : Nat)
      let post := postTo mailboxes counts wakes hub.config.mailbox_max opts.answers_max
      hub.attach wakes.size post
      opts.onStart hub
      return fun place => do
        let states ← IO.mkRef ({} : Std.HashMap ReqId S)
        let mine := mailboxes[place.index]?
        let mineCount := counts[place.index]?
        return {
          forward := fun (id, req) => do
            handleOpen handler hub place states post (fun _ e => Empty.elim e) id req
            return true
          onUpgrade := handleUpgrade handler hub states mine post (fun _ e => Empty.elim e)
          ready := fun _ _ => pure ()
          turn := drainMailboxes place mine mineCount
          tick := pure ()
          wakeAt := pure none
          stop := pure ()
        }
  catch e =>
    hub.stop
    throw e
  return running.alsoStop hub.stop

end Lanes.WebSocket

namespace Lanes.Http

/-- Serve standalone WebSockets (and optional plain HTTP routes via `opts.http`) directly on
`Cores.serveDispatch`. -/
def App.websocket {S : Type} (handler : WebSocket.Handler S Empty Empty)
    (opts : WebSocket.Options := {}) : App where
  run config := WebSocket.serveStandalone handler opts config

end Lanes.Http
