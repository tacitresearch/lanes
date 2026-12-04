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
Actor-free WebSockets directly on `Cores.serveWith`: per-connection state `S` stays thread-local
on the socket's owning core, cross-core and external pushes go through bounded per-core inboxes
woken by `serveWith`'s pipes (`answers_max`), and pub/sub routing goes through `Http.Hub`.
`App.websocket` serves standalone WebSockets + HTTP; `App.routerWebsocket` serves a typed
`Http.Router`, `EdgeRoute`s, Live Routes, and WebSockets together over one `Started` store on one
port; `App.websocketStore` serves the lower-level `Bridge` form.
-/

public section

namespace Lanes.WebSocket

open Http

/-- Options for `Http.App.websocket` and `Http.App.websocketStore`. -/
structure Options where
  /-- Optional pre-built hub shared with outside callers; one is created from `hubConfig` if `none`. -/
  hub : Option Hub := none
  /-- Bounds for the hub created when `hub` is `none`. -/
  hubConfig : Hub.Config := {}
  /-- Maximum queued cross-core/hub pushes per core before overflowing sockets are broken. -/
  answers_max : Nat := 65536
  /-- Handler for non-WebSocket HTTP requests (used by `App.websocket`). -/
  http : Request → Response := fun _ => .text "not found\n" 404
  /-- Called once before the cores start with the live `Hub`. -/
  onStart : Hub → BaseIO Unit := fun _ => pure ()

/-- Minimal signature for standalone WebSocket cores (no actors). -/
abbrev sig : Signature where
  Id := Unit
  Msg _ := Empty
  In := ReqId × Request
  Out := ReqId × Response

/-- Minimal signature for combined Store + WebSocket cores (no actors). -/
abbrev storeSig (Q A : Type) [DecidableEq Q] [DecidableEq A] : Signature where
  Id := Unit
  Msg _ := Empty
  In := (Db.Relay.sig Q A).In ⊕ (ReqId × Request)
  Out := (Db.Relay.sig Q A).Out ⊕ (ReqId × Response)

private def postTo (inboxes : Array (IO.Ref (Array (ReqId × Response))))
    (lost : Array (IO.Ref (Std.HashSet ReqId))) (wakes : Array (BaseIO Unit))
    (answers_max : Nat) (id : ReqId) (response : Response) : BaseIO Unit := do
  let c := Cores.coreOf id
  let (some box, some ids, some wake) := (inboxes[c]?, lost[c]?, wakes[c]?) | return
  let ok ← box.modifyGet fun q =>
    if q.size < answers_max then (true, q.push (id, response)) else (false, q)
  if ok then
    wake
  else
    discard <| ids.modifyGet fun l =>
      if l.size < answers_max then (true, l.insert id) else (false, l)
    wake

private def runActions {Q : Type} (hub : Hub) (post : ReqId → Response → BaseIO Unit)
    (runCall : ReqId → Q → BaseIO Unit) (socket : ReqId) (actions : List (Action Q)) :
    BaseIO Unit := do
  for a in actions do
    match a with
    | .send m => post socket m.toResponse
    | .close code reason => post socket (WebSocket.close code reason)
    | .subscribe topic => discard <| hub.subscribe topic socket
    | .unsubscribe topic => hub.unsubscribe topic socket
    | .publish topic m => discard <| hub.publish topic m
    | .publishOthers topic m => discard <| hub.publishOthers topic socket m
    | .call q => runCall socket q

private def handleInput {S Q A : Type} (handler : Handler S Q A) (hub : Hub)
    (place : Cores.Place) (states : IO.Ref (Std.HashMap ReqId S))
    (post : ReqId → Response → BaseIO Unit) (runCall : ReqId → Q → BaseIO Unit)
    (id : ReqId) (request : Request) : BaseIO Unit := do
  match msg? request with
  | some (.message socket _ m) =>
    match (← states.get)[socket]? with
    | none => place.answer (id, .text "no such socket\n" 400)
    | some s =>
      match handler.onMessage socket s m with
      | .ok (s', actions) =>
        states.modify (·.insert socket s')
        place.answer (id, .taken)
        runActions hub post runCall socket actions
      | .error response =>
        -- 503 tells Session.answered to retry after poll_ms (reserved for backpressure); a handler
        -- refusal must close the socket rather than spinning forever.
        let resp := if response.status == 503 then { response with status := 500 } else response
        place.answer (id, resp)
  | some (.closed socket code) =>
    if let some s := (← states.get)[socket]? then
      runActions hub post runCall socket (handler.onClose socket s code)
    states.modify (·.erase socket)
    hub.leave socket
    place.answer (id, .taken)
  | none =>
    match handler.onOpen id request with
    | .ok opened =>
      states.modify (·.insert id opened.state)
      place.answer (id, accept opened.protocol)
      runActions hub post runCall id opened.actions
    | .error response =>
      place.answer (id, response)

private def drainInbox (place : Cores.Place)
    (mine : Option (IO.Ref (Array (ReqId × Response))))
    (mineLost : Option (IO.Ref (Std.HashSet ReqId))) : BaseIO Bool := do
  let lostIds ← match mineLost with
    | some ids => ids.modifyGet fun l => (l.toList, ∅)
    | none => pure []
  if let some box := mine then
    let items ← box.modifyGet fun q => (q, #[])
    for a in items do place.answer a
  for id in lostIds do place.lost id
  return false

private def checkUpgrade {S Q A : Type} (handler : Handler S Q A) (r : Request) :
    Except Response Unit := do
  match check r with
  | .error e => throw e.response
  | .ok _ =>
    if let some orig := handler.origin then
      unless r.header? "origin" == some orig do
        throw (.text "forbidden\n" 403)

private def makeBridge {S Q A : Type} (handler : Handler S Q A)
    (http : Request → Response) : Bridge sig where
  decode id r :=
    if handler.wants r && (msg? r).isNone then
      match checkUpgrade handler r with
      | .error resp => .error resp
      | .ok () => .ok (id, r)
    else if (msg? r).isSome then
      .ok (id, r)
    else
      .error (http r)
  encode out := some out

private def makeStoreBridge {S Q A : Type} [DecidableEq Q] [DecidableEq A]
    (handler : Handler S Q A) (bridge : Bridge (Db.Relay.sig Q A)) :
    Bridge (storeSig Q A) where
  prepare := bridge.prepare
  decode id r :=
    if handler.wants r && (msg? r).isNone then
      match checkUpgrade handler r with
      | .error resp => .error resp
      | .ok () => .ok (.inr (id, r))
    else if (msg? r).isSome then
      .ok (.inr (id, r))
    else
      match bridge.decode id r with
      | .ok x => .ok (.inl x)
      | .error resp => .error resp
  encode
    | .inl out => bridge.encode out
    | .inr out => some out

private def serveStandalone {S : Type} (handler : Handler S Empty Empty)
    (opts : Options) (config : ServerConfig) : IO Running := do
  let hub ← match opts.hub with
    | some h => pure h
    | none => Hub.new opts.hubConfig
  let running ← try
    serveWith (makeBridge handler opts.http) (config := config)
        (upgrade := some handler.server.upgrade) fun wakes => do
      let inboxes ← wakes.mapM fun _ => IO.mkRef (#[] : Array (ReqId × Response))
      let lost ← wakes.mapM fun _ => IO.mkRef (∅ : Std.HashSet ReqId)
      let post := postTo inboxes lost wakes opts.answers_max
      hub.attach post
      opts.onStart hub
      return fun place => do
        let states ← IO.mkRef ({} : Std.HashMap ReqId S)
        let mine := inboxes[place.index]?
        let mineLost := lost[place.index]?
        return {
          forward := fun (id, req) => do
            handleInput handler hub place states post (fun _ e => Empty.elim e) id req
            return true
          ready := fun _ _ => pure ()
          turn := drainInbox place mine mineLost
          tick := pure ()
          wakeAt := pure none
          stop := pure ()
        }
  catch e =>
    hub.stop
    throw e
  return running.alsoStop hub.stop

private def serveWithStore {S Q A : Type} [DecidableEq Q] [DecidableEq A]
    (bridge : Bridge (Db.Relay.sig Q A)) (backend : Cores.Backend Q A)
    (handler : Handler S Q A) (opts : Options) (config : ServerConfig)
    (watching : Option (Cores.Watching Q A) := none) : IO Running := do
  let hub ← match opts.hub with
    | some h => pure h
    | none => Hub.new opts.hubConfig
  let running ← try
    serveWith (makeStoreBridge handler bridge) (config := config)
        (upgrade := some handler.server.upgrade) fun wakes => do
      let inboxes ← wakes.mapM fun _ => IO.mkRef (#[] : Array (ReqId × Response))
      let lost ← wakes.mapM fun _ => IO.mkRef (∅ : Std.HashSet ReqId)
      let post := postTo inboxes lost wakes opts.answers_max
      hub.attach post
      opts.onStart hub
      return fun place => do
        let states ← IO.mkRef ({} : Std.HashMap ReqId S)
        let wsCalls ← IO.mkRef ({} : Std.HashMap Nat ReqId)
        let nextCall ← IO.mkRef ((1 <<< 60) + place.index * Cores.idSpan)
        let waits ← IO.mkRef ({} : Std.HashMap Nat (Db.Result (A × Db.Version × List Db.Span) → BaseIO Unit))
        let driverRef ← IO.mkRef (none : Option (Cores.Driver Q))
        let runCall (socket : ReqId) (q : Q) : BaseIO Unit := do
          let some drv ← driverRef.get | return
          let callId ← nextCall.modifyGet fun n => (n, n + 1)
          wsCalls.modify (·.insert callId socket)
          drv.call { id := callId, request := q }
        let seat : Cores.Seat A := {
          index := place.index
          cores := place.cores
          watch := place.watch
          close := place.close
          reply := fun r => do
            match ← wsCalls.modifyGet fun m => (m[r.id]?, m.erase r.id) with
            | some socket =>
              if let some s := (← states.get)[socket]? then
                let (s', actions) := handler.onResult socket s r.result
                states.modify (·.insert socket s')
                runActions hub post runCall socket actions
            | none =>
              if let some a := Direct.replied bridge r then place.answer a
          watched := fun r => do
            if let some k ← waits.modifyGet fun m => (m[r.id]?, m.erase r.id) then k r.result
          now_ms := place.now_ms
          wall_ms := place.wall_ms
          offload := place.offload
        }
        let driver ← backend seat
        driverRef.set (some driver)
        if watching.isSome && driver.watch.isNone then
          throw (.userError "live routes need a store whose driver on a loop watches (`Cores.Driver.watch`)")
        let mine := inboxes[place.index]?
        let mineLost := lost[place.index]?
        return {
          forward := fun input => do
            match input with
            | .inl x =>
              match Direct.admitted bridge x with
              | .answer a => place.answer a
              | .call c => driver.call c
              | .nothing => pure ()
            | .inr (id, req) =>
              handleInput handler hub place states post runCall id req
            return true
          ready := driver.ready
          turn := drainInbox place mine mineLost
          tick := driver.tick
          wakeAt := driver.wakeAt
          stop := driver.stop
          read := fun request => watching.bind fun w => (w.query request).bind fun
            | .inr response => some fun id => do place.answer (id, response); return true
            | .inl q => driver.watch.map fun start id => do
              waits.modify (·.insert id fun result => do place.answer (id, ← w.respond request result))
              start { id, request := q }
              return true
        }
  catch e =>
    hub.stop
    throw e
  return running.alsoStop hub.stop

end Lanes.WebSocket

namespace Lanes.Http

/-- Serve standalone actor-free WebSockets (and optional plain HTTP routes via `opts.http`)
directly on `Cores.serveWith`. -/
def App.websocket {S : Type} (handler : WebSocket.Handler S Empty Empty)
    (opts : WebSocket.Options := {}) : App where
  run config := WebSocket.serveStandalone handler opts config

/-- Serve a `Started` store application together with Live Routes and actor-free WebSockets on
one port, sharing each core's store driver. -/
def App.websocketStore {S Q A : Type} [DecidableEq Q] [DecidableEq A] {p : Db.Program Q A}
    (started : Started p) (bridge : Bridge (Db.Relay.sig Q A))
    (handler : WebSocket.Handler S Q A) (opts : App.Store := {})
    (wsOpts : WebSocket.Options := {}) : App where
  run config := do
    let given := config.ops.metrics
    let config := { config with
      ops := { config.ops with metrics := return (← given) ++ (← started.metrics) ++ (← opts.metrics) } }
    let runOn (bridge : Bridge (Db.Relay.sig Q A)) (config : ServerConfig)
        (watching : Option (Cores.Watching Q A)) : IO Running := do
      let count ← Cores.count config
      match started.loops with
      | .ok l =>
        let cores := match l.cores_max with
          | some most => min count most
          | none => count
        WebSocket.serveWithStore bridge l.backend handler wsOpts { config with cores } watching
      | .error why =>
        let running ← WebSocket.serveWithStore bridge (Cores.offloaded started.calls.call started.calls.watch)
          handler wsOpts (Cores.offloadedConfig { config with cores := count }) watching
        return running.offloadedFor why
    match ← Live.serve started bridge opts.live config with
    | none => runOn bridge config none
    | some (runner, bridge, config, watching) =>
      try return (← runOn bridge config (some watching)).alsoStop runner.stop
      catch e =>
        runner.stop
        throw e

end Lanes.Http

namespace Lanes.WebSocket

open Http

/-- Minimal signature for combined `Http.Router` + WebSocket cores. -/
abbrev routerStoreSig : Signature where
  Id := Unit
  Msg _ := Empty
  In := (ReqId × Request) ⊕ (ReqId × Request)
  Out := ReqId × Response

private def makeRouterBridge {U S Q A : Type} (handler : Handler S Q A) (router : Router U Q A)
    (hasLive : Bool) : Bridge routerStoreSig where
  decode id r :=
    if handler.wants r && (msg? r).isNone then
      match checkUpgrade handler r with
      | .error resp => .error resp
      | .ok () => .ok (.inr (id, r))
    else if (msg? r).isSome then
      .ok (.inr (id, r))
    else
      match (routerBridge router hasLive).decode id r with
      | .ok x => .ok (.inl x)
      | .error resp => .error resp
  encode out := some out

private def stopLive (liveRunner : Option Live.Runner) : BaseIO Unit :=
  match liveRunner with
  | some r => r.stop
  | none => pure ()

private def serveWithRouter {U S Q A : Type} [DecidableEq Q] [DecidableEq A] {p : Db.Program Q A}
    (started : Started p) (router : Router U Q A) (handler : Handler S Q A)
    (edges : List (EdgeRoute U Q A)) (opts : App.Store) (wsOpts : Options)
    (config : ServerConfig) : IO Running := do
  let (liveRunner, config) ← prepareRouterConfig started router edges opts config
  let hub ← try
      match wsOpts.hub with
      | some h => pure h
      | none => Hub.new wsOpts.hubConfig
    catch e =>
      stopLive liveRunner
      throw e
  let launch (backend : Cores.Backend Q A) (cfg : ServerConfig) : IO Running :=
    serveWith (makeRouterBridge handler router liveRunner.isSome) (config := cfg)
        (upgrade := some handler.server.upgrade) fun wakes => do
      let inboxes ← wakes.mapM fun _ => IO.mkRef (#[] : Array (ReqId × Response))
      let lost ← wakes.mapM fun _ => IO.mkRef (∅ : Std.HashSet ReqId)
      let post := postTo inboxes lost wakes wsOpts.answers_max
      hub.attach post
      wsOpts.onStart hub
      return fun place => do
        let states ← IO.mkRef ({} : Std.HashMap ReqId S)
        let wsCalls ← IO.mkRef ({} : Std.HashMap Nat ReqId)
        let nextCall ← IO.mkRef ((1 <<< 60) + place.index * Cores.idSpan)
        let pending ← IO.mkRef ({} : Std.HashMap ReqId (Db.Result A → Response))
        let waits ← IO.mkRef ({} : Std.HashMap ReqId (Db.Result (A × Db.Version × List Db.Span) → BaseIO Unit))
        let driverRef ← IO.mkRef (none : Option (Cores.Driver Q))
        let runCall (socket : ReqId) (q : Q) : BaseIO Unit := do
          let some drv ← driverRef.get | return
          let callId ← nextCall.modifyGet fun n => (n, n + 1)
          wsCalls.modify (·.insert callId socket)
          drv.call { id := callId, request := q }
        let seat : Cores.Seat A := {
          index := place.index
          cores := place.cores
          watch := place.watch
          close := place.close
          reply := fun r => do
            match ← wsCalls.modifyGet fun m => (m[r.id]?, m.erase r.id) with
            | some socket =>
              if let some s := (← states.get)[socket]? then
                let (s', actions) := handler.onResult socket s r.result
                states.modify (·.insert socket s')
                runActions hub post runCall socket actions
            | none =>
              if let some render ← pending.modifyGet fun m => (m[r.id]?, m.erase r.id) then
                place.answer (r.id, render r.result)
          watched := fun r => do
            if let some k ← waits.modifyGet fun m => (m[r.id]?, m.erase r.id) then k r.result
          now_ms := place.now_ms
          wall_ms := place.wall_ms
          offload := place.offload
        }
        let driver ← backend seat
        driverRef.set (some driver)
        if liveRunner.isSome && driver.watch.isNone then
          throw (.userError "live routes need a store whose driver on a loop watches (`Cores.Driver.watch`)")
        let mine := inboxes[place.index]?
        let mineLost := lost[place.index]?
        return {
          forward := fun input => do
            match input with
            | .inl (id, req) => forwardRouterRequest router place driver pending id req
            | .inr (id, req) => handleInput handler hub place states post runCall id req
            return true
          ready := driver.ready
          turn := drainInbox place mine mineLost
          tick := driver.tick
          wakeAt := driver.wakeAt
          stop := driver.stop
          read := fun request =>
            if handler.wants request || (msg? request).isSome then none
            else readRouterLive p.live router place driver pending waits liveRunner request
        }
  let startCores : IO Running := do
    let count ← Cores.count config
    match started.loops with
    | .ok l =>
      let cores := match l.cores_max with
        | some most => min count most
        | none => count
      launch l.backend { config with cores }
    | .error why =>
      let running ← launch (Cores.offloaded started.calls.call started.calls.watch)
        (Cores.offloadedConfig { config with cores := count })
      return running.offloadedFor why
  let running ← try startCores
    catch e =>
      hub.stop
      stopLive liveRunner
      throw e
  let running := running.alsoStop hub.stop
  return match liveRunner with
    | none => running
    | some r => running.alsoStop r.stop

end Lanes.WebSocket

namespace Lanes.Http

/-- Serve a typed `Router` (and optional `EdgeRoute`s and Live Routes) together with a
`WebSocket.Handler` on one port, sharing each core's store driver. -/
def App.routerWebsocket {U S Q A : Type} [DecidableEq Q] [DecidableEq A] {p : Db.Program Q A}
    (started : Started p) (router : Router U Q A) (handler : WebSocket.Handler S Q A)
    (edges : List (EdgeRoute U Q A) := []) (opts : App.Store := {})
    (wsOpts : WebSocket.Options := {}) : App where
  run := WebSocket.serveWithRouter started router handler edges opts wsOpts

end Lanes.Http
