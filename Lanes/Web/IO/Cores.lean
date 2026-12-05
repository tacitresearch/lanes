/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Shutdown
public import Lanes.Web.IO.Cores.LogRing
public import Lanes.Web.IO.Cores.Offload
public import Lanes.Web.IO.Cores.Types
public import Lanes.Web.IO.Cores.Acceptor
public import Lanes.Web.IO.Cores.Loop

/-!
Facade for the per-core HTTP/TLS/WebSocket/SSE server (`serveDispatch`, `serve`, `App`,
`App.respond`). Composes the auditable shells under `Lanes/Web/IO/Cores/`:
- `Cores/LogRing.lean` — non-blocking bounded access-log ring flushed on a background thread
- `Cores/Offload.lean` — bounded FIFO offload pool with lazy workers & per-call cancellation
- `Cores/Types.lean` — `Running`, `ConnHandle`, unified `Place`/`Seat`, `Driver`, `Behind`, `Shared`
- `Cores/Acceptor.lean` — `Acceptor` and optional `SO_REUSEPORT` listener setup (Windows-safe)
- `Cores/Loop.lean` — per-core epoll/kqueue/wepoll loop, single gate + `TimerQueue`, push-SSE wakes
-/

public section

namespace Lanes.Http

/-- Serve on loops, a core each, what `setup` puts behind each core's gate. `setup` is given
each core's wake function and a `wakeStream : ReqId → BaseIO Unit` notifier before any core starts,
and makes what stands behind each core's gate on that core's thread. Cleans up every socket, pipe,
and background thread on startup failure with zero leaks. -/
def serveDispatchWith {α : Type} [DecidableEq α] (dispatch : Cores.Dispatch α)
    (setup : Array (BaseIO Unit) → (ReqId → BaseIO Unit) → IO (Cores.Place → IO (Cores.Behind α)))
    (config : ServerConfig := {}) (upgrade : Option Upgrade := none) : IO Running := do
  let some (.v4 address) := Ip.parse config.host
    | throw (IO.userError s!"lanes: {config.host} is not an IPv4 address")
  let identity ← config.tls.mapM fun tls => do IO.mkRef (← Tls.Identity.load tls.cert tls.key)
  Loop.files
  let cores ← Cores.count config
  let pipes ← (Vector.range (2 * cores)).mapM fun _ => Loop.pipe
  let closePipes : BaseIO Unit := do
    for pipe in pipes do
      unless pipe == Loop.broken do
        Loop.close pipe.toUInt32
        Loop.close (pipe >>> 32).toUInt32
  if pipes.any (· == Loop.broken) then
    closePipes
    throw (IO.userError "lanes: no pipe for a core")
  let wakes := (Array.range cores).map fun c =>
    let pipe : UInt64 := pipes.toArray[cores + c]!
    (pipe.toUInt32, (pipe >>> 32).toUInt32)
  let streamWakes ← (Array.range cores).mapM fun _ => IO.mkRef (#[] : Array ReqId)
  -- Each wake pipe is held by its core and by the server, and temporarily acquired during any
  -- external wake call so a concurrent close on startup failure or shutdown cannot reuse its FD.
  let holders ← wakes.mapM fun _ => IO.mkRef 2
  let wakeFns := (wakes.zip holders).map fun ((wake, waker), held) => do
    if ← held.modifyGet fun n => if n > 0 then (true, n + 1) else (false, 0) then
      discard <| Loop.give waker 0
      Cores.releaseWake held wake waker
  let wakeStreamFn : ReqId → BaseIO Unit := fun headId => do
    let c := Cores.coreOf headId
    if let (some q, some wake) := (streamWakes[c]?, wakeFns[c]?) then
      q.modify (·.push headId)
      wake
  let logRing ← Cores.LogRing.start config.ops.accessLog config.logRing_max
  let opsConfig := { config.ops with accessLog := logRing.sink }
  let releaseOnSetupError : BaseIO Unit := do
    for c in [0:cores] do
      let pipe : UInt64 := pipes.toArray[c]!
      Loop.close pipe.toUInt32
      Loop.close (pipe >>> 32).toUInt32
    for (wake, waker) in wakes, held in holders do
      Cores.releaseWake held wake waker
      Cores.releaseWake held wake waker
    logRing.stop
  let (make, root, acceptorOps) ← try
      let make ← setup wakeFns wakeStreamFn
      let root ← Ops.new opsConfig
      let acceptorOps ← root.part
      pure (make, root, acceptorOps)
    catch e =>
      releaseOnSetupError
      throw e
  let reuseListeners ←
    if config.reusePort then
      Acceptor.openReusePortListeners address.val.toUInt32 config.port cores 1024
    else pure none
  let ends : Vector (Cores.Feed × UInt32) cores ← (Vector.range cores).mapM fun c =>
    let pipe : UInt64 := pipes.toArray[c]!
    return ({ pipe := (pipe >>> 32).toUInt32, dealt := ← IO.mkRef 0, left := ← IO.mkRef 0 },
      pipe.toUInt32)
  let feeds := ends.map (·.1)
  let maxWorkers := if config.offloadThreads == 0 then max 4 cores else config.offloadThreads
  let shared : Cores.Shared := {
    phase := ← IO.mkRef 0
    feeds := feeds.toArray, identity
    inflight := ← (Array.range cores).mapM fun _ => IO.mkRef 0
    offloaded := ← IO.mkRef 0
    jobs := ← Cores.JobQueue.new config.offload_max maxWorkers
    streamWakes, wakes := wakeFns
    reuseConns := ← IO.mkRef 0 }
  let mut threads := #[]
  let mut failure := none
  let mut starts := #[]
  let letGo ← IO.mkRef false
  let release : BaseIO Unit := do
    if ← letGo.modifyGet fun done => (!done, true) then
      for (wake, waker) in wakes, held in holders do Cores.releaseWake held wake waker
  for (counts, feed) in ends, index in [0:cores], held in holders do
    let started ← IO.Promise.new
    starts := starts.push started
    let coreListener := reuseListeners.bind fun (_, ls) => ls[index]?
    threads := threads.push
      (← BaseIO.asTask (prio := .dedicated)
        (Cores.thread index cores config dispatch upgrade make shared root feed coreListener
          counts.dealt counts.left config.arrive (wakes[index]!).1 (wakes[index]!).2 held started))
  for started in starts do
    if let some (some e) ← IO.wait started.result? then failure := failure <|> some e
  match reuseListeners with
  | some (port, _) =>
    -- Close unused acceptor write ends immediately in SO_REUSEPORT mode.
    for feed in feeds do Loop.close feed.pipe
    if let some e := failure then
      shared.phase.set 1
      for wake in wakeFns do wake
      for thread in threads do IO.wait thread
      release
      Cores.close shared
      logRing.stop
      throw e
    let wait : Std.Async.Async Unit := do
      for thread in threads do Std.Async.await thread
      release
      Cores.close shared
      logRing.stop
    let stop : Std.Async.Async Unit := do
      shared.phase.set 1
      for wake in wakeFns do wake
      wait
    let reloadTls : IO Unit := do
      if let (some tls, some identity) := (config.tls, identity) then
        identity.set (← Tls.Identity.load tls.cert tls.key)
    return Running.mkRunning port cores root.drain shared.inFlight shared.held
      shared.offloaded.get stop wait reloadTls fun drain_ms listening =>
        onHangup (identity.map fun _ => reloadTls) do
          if (← awaitStopSignal wait listening).isSome then return
          let mut phase := Shutdown.Phase.serving
          let mut event := Shutdown.Event.signal (← IO.monoMsNow)
          repeat
            let (next, actions) := Shutdown.step drain_ms phase event
            phase := next
            for a in actions do
              match a with
              | .drain => root.drain
              | .stop => stop
            if phase == .stopping then break
            Std.Async.sleep 10
            event := .tick (← IO.monoMsNow) (← shared.inFlight)
  | none =>
    if let some e := failure then
      shared.phase.set 1
      for feed in feeds do Loop.close feed.pipe
      for wake in wakeFns do wake
      for thread in threads do IO.wait thread
      release
      Cores.close shared
      logRing.stop
      throw e
    let loop ← Loop.new
    let listener ← Loop.listen address.val.toUInt32 config.port 1024
    if listener == Loop.failed || loop == Loop.failed || !(← Loop.add loop listener) then
      let err := if listener == Loop.failed then
          IO.userError s!"lanes: cannot listen on {config.host}:{config.port}"
        else IO.userError "lanes: the acceptor has no loop"
      if listener != Loop.failed then Loop.close listener
      if loop != Loop.failed then Loop.close loop
      shared.phase.set 1
      for feed in feeds do Loop.close feed.pipe
      for wake in wakeFns do wake
      for thread in threads do IO.wait thread
      release
      Cores.close shared
      logRing.stop
      throw err
    let acceptor : Acceptor cores := {
      loop, listener, feeds, phase := shared.phase, connections_max := config.connections_max
      tick_ms := config.tick_ms, ops := acceptorOps, logged_ms := ← IO.mkRef none }
    let port ← Loop.port listener
    let accepting ← BaseIO.asTask (prio := .dedicated) acceptor.run
    let wait : Std.Async.Async Unit := do
      for thread in threads.push accepting do Std.Async.await thread
      release
      Cores.close shared
      logRing.stop
    let stop : Std.Async.Async Unit := do
      shared.phase.set 1
      for wake in wakeFns do wake
      wait
    let reloadTls : IO Unit := do
      if let (some tls, some identity) := (config.tls, identity) then
        identity.set (← Tls.Identity.load tls.cert tls.key)
    return Running.mkRunning port cores root.drain shared.inFlight shared.held
      shared.offloaded.get stop wait reloadTls fun drain_ms listening =>
        onHangup (identity.map fun _ => reloadTls) do
          if (← awaitStopSignal wait listening).isSome then return
          let mut phase := Shutdown.Phase.serving
          let mut event := Shutdown.Event.signal (← IO.monoMsNow)
          repeat
            let (next, actions) := Shutdown.step drain_ms phase event
            phase := next
            for a in actions do
              match a with
              | .drain => root.drain
              | .stop => stop
            if phase == .stopping then break
            Std.Async.sleep 10
            event := .tick (← IO.monoMsNow) (← shared.inFlight)

/-- Serve on loops, a core each, what `setup` puts behind each core's gate. -/
def serveDispatch {α : Type} [DecidableEq α] (dispatch : Cores.Dispatch α)
    (setup : Array (BaseIO Unit) → IO (Cores.Place → IO (Cores.Behind α)))
    (config : ServerConfig := {}) (upgrade : Option Upgrade := none) : IO Running :=
  serveDispatchWith dispatch (fun wakes _ => setup wakes) config upgrade

/-- An application, as `serve` serves it: what stands behind each core's gate, such as a typed
router (`App.router`, `App.effectRouter`, `App.routerWebsocket`), a WebSocket handler
(`App.websocket`), or a pure request handler (`App.respond`). -/
structure App where
  /-- Serve on loops. -/
  run : ServerConfig → IO Running

/-- Serve `app` on loops, a core each, and say on standard error where (`Ops.startNotice`).
Returns once every core has started and the port is listened on, and throws if a core could not
start. -/
def serve (app : App) (config : ServerConfig := {}) : IO Running := do
  let running ← app.run config
  IO.eprintln (Ops.startNotice running.cores running.offloaded)
  return running

/-- A pure request handler served directly on loops, with no store. -/
def App.respond (handle : Request → Response) (prepare : Request → Request := id) : App where
  run config :=
    serveDispatch (α := Empty) { prepare, decode := fun _ r => .error (handle r) }
      (fun _ => return fun _ => return {
        forward := fun e => Empty.elim e
        ready := fun _ _ => pure ()
        turn := pure false
        tick := pure ()
        wakeAt := pure none
        stop := pure () })
      config

end Lanes.Http
