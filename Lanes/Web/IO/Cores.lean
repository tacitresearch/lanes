/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Runtime.IO.Resources
public import Lanes.Runtime.IO.Signal
public import Lanes.Web.Http.Shutdown
public import Lanes.Web.IO.Cores.LogRing
public import Lanes.Web.IO.Cores.Offload
public import Lanes.Web.IO.Cores.Types
public import Lanes.Web.IO.Cores.Acceptor
public import Lanes.Web.IO.Cores.Loop

/-!
Facade for the per-core HTTP/TLS/SSE server (`serve`, `Site`, `Site.respond`). Composes the auditable shells under `Lanes/Web/IO/Cores/`:
- `Cores/LogRing.lean` — non-blocking bounded access-log ring flushed on a background thread
- `Cores/Offload.lean` — bounded FIFO offload pool with lazy workers & per-call cancellation
- `Cores/Types.lean` — mutable shared core runtime state (`Feed`, `Shared`, `count`)
- `Cores/Acceptor.lean` — `Acceptor` and optional `SO_REUSEPORT` listener setup
- `Cores/Loop.lean` — per-core epoll/kqueue loop, single gate + `TimerQueue`, push-SSE wakes
-/

public section

namespace Lanes.Http

open Std Std.Async
open Lanes.Runtime (ReqId)

/-- Wait for SIGHUP, from `next` on, and `reload` at each, until `hup` is stopped. A reload that
fails is said on stderr, with OpenSSL's reason, and changes nothing. -/
private def reloadOnHangup (reload : IO Unit) (hup : Signal.Waiter) (next : AsyncTask Int) :
    Async Unit := do
  let mut next := next
  repeat
    let waited : Except IO.Error Int ← await (next : Task (Except IO.Error Int))
    match waited with
    | .error _ => break
    | .ok _ =>
      match ← reload.toBaseIO with
      | .ok () => pure ()
      | .error e => IO.eprintln s!"lanes: the TLS certificate and key were not reloaded: {e}"
      next ← hup.wait

/-- `act`, with `reload`, if there is one, run at each SIGHUP meanwhile. -/
def onHangup (reload : Option (IO Unit)) (act : Async Unit) : Async Unit := do
  let some reload := reload | act
  let hup ← Signal.Waiter.mk .sighup true
  let first ← hup.wait
  background (reloadOnHangup reload hup first)
  try act
  finally hup.stop

/-- What an application started: what each core serves, made on the core's thread. -/
structure Site.Started where
  /-- Applied once to every request admitted by a core's gate. -/
  prepare : Request → Request := id
  core : Cores.Place → IO Cores.Served
  /-- What the metrics page shows of the application, after the server's own. -/
  metrics : BaseIO (List Metrics.Family) := pure []
  /-- Stop what the cores shared, once they have stopped. -/
  stop : BaseIO Unit := pure ()

/-- An application, as `serve` serves it: what the cores share, started once before any core
starts and given how to wake the stream of an id on its core (`Shared.wakeStream`), such as a
router over a store (`Site.serve`) or a pure request handler (`Site.respond`). -/
structure Site where
  start : ServerConfig → (ReqId → BaseIO Unit) → IO Site.Started

/-- Serve `site` on loops, a core each, and say on standard error where (`Ops.startNotice`).
Returns once every core has started and the port is listened on, and throws if a core could not
start. Cleans up every socket, pipe, and background thread on startup failure with zero leaks. -/
def serve (site : Site) (config : ServerConfig := {}) : IO Running := do
  let some bindIp := Ip.parse config.host
    | throw (IO.userError s!"lanes: {config.host} is not an IP address")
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
  let streamWakes ← (Array.range cores).mapM fun _ => IO.mkRef (∅ : Std.HashSet ReqId)
  -- Each wake pipe is held by its core and by the server, and temporarily acquired during any
  -- external wake call so a concurrent close on startup failure or shutdown cannot reuse its FD.
  let holders ← wakes.mapM fun _ => IO.mkRef 2
  let wakeFns := (wakes.zip holders).map fun ((wake, waker), held) => do
    if ← held.modifyGet fun n => if n > 0 then (true, n + 1) else (false, 0) then
      discard <| Loop.give waker 0
      Cores.releaseWake held wake waker
  let logRing ← Cores.LogRing.start config.ops.accessLog config.logRing_max
  let ends : Vector (Cores.Feed × UInt32) cores ← (Vector.range cores).mapM fun c =>
    let pipe : UInt64 := pipes.toArray[c]!
    return ({ pipe := (pipe >>> 32).toUInt32, dealt := ← IO.mkRef 0, left := ← IO.mkRef 0 },
      pipe.toUInt32)
  let feeds := ends.map (·.1)
  let maxWorkers := if config.offloadThreads == 0 then max 4 cores else config.offloadThreads
  let shared : Cores.Shared := {
    phase := ← IO.mkRef .serving
    feeds := feeds.toArray, identity
    inflight := ← (Array.range cores).mapM fun _ => IO.mkRef 0
    offloaded := ← IO.mkRef 0
    jobs := ← Cores.JobQueue.new config.offload_max maxWorkers
    streamWakes, streamWakesLimit := max 64 config.connections_max, wakes := wakeFns
    reuseConns := ← IO.mkRef {} }
  let releaseOnSetupError : BaseIO Unit := do
    for c in [0:cores] do
      let pipe : UInt64 := pipes.toArray[c]!
      Loop.close pipe.toUInt32
      Loop.close (pipe >>> 32).toUInt32
    for (wake, waker) in wakes, held in holders do
      Cores.releaseWake held wake waker
      Cores.releaseWake held wake waker
    logRing.stop
    Cores.close shared
  let started ← try site.start config shared.wakeStream
    catch e =>
      releaseOnSetupError
      throw e
  let (root, acceptorOps) ← try
      let peak ← IO.mkRef 0
      let metrics := config.ops.metrics
      let dropFamily : BaseIO Metrics.Family := return {
        name := "lanes_http_access_log_dropped_total"
        help := "Access log lines dropped because logRing_max was full."
        series := .counter [([], ← logRing.dropped)] }
      let root ← Ops.new { config.ops with
        accessLog := logRing.sink
        metrics := do
          let resources ← Runtime.Resources.metrics peak
          let workers ← shared.jobs.metrics
          return (← dropFamily) :: (resources ++ workers ++ (← metrics) ++ (← started.metrics)) }
      pure (root, ← root.part)
    catch e =>
      started.stop
      releaseOnSetupError
      throw e
  let reuseListeners ←
    if config.reusePort then
      match bindIp with
      | .v4 address => Acceptor.openReusePortListeners address.val.toUInt32 config.port cores 1024
      | .v6 _ => pure none
    else pure none
  let mut threads := #[]
  let mut failure := none
  let mut starts := #[]
  let letGo ← IO.mkRef false
  let release : BaseIO Unit := do
    if ← letGo.modifyGet fun done => (!done, true) then
      for (wake, waker) in wakes, held in holders do Cores.releaseWake held wake waker
  for (counts, feed) in ends, index in [0:cores], held in holders do
    let begun ← IO.Promise.new
    starts := starts.push begun
    let coreListener := reuseListeners.bind fun (_, ls) => ls[index]?
    threads := threads.push
      (← BaseIO.asTask (prio := .dedicated)
        (Cores.thread index cores config started.prepare started.core shared root feed coreListener
          counts.dealt counts.left (wakes[index]!).1 (wakes[index]!).2 held begun))
  for begun in starts do
    if let some (some e) ← IO.wait begun.result? then failure := failure <|> some e
  let abortThreads (closeFeeds : Bool) : BaseIO Unit := do
    shared.phase.set .stopping
    if closeFeeds then for feed in feeds do Loop.close feed.pipe
    for wake in wakeFns do wake
    for thread in threads do IO.wait thread
    release
    Cores.close shared
    started.stop
    logRing.stop
  let buildRunning (port : UInt16) (allThreads : Array (Task Unit)) : Running :=
    let wait : Std.Async.Async Unit := do
      for thread in allThreads do Std.Async.await thread
      release
      Cores.close shared
      started.stop
      logRing.stop
    let stop : Std.Async.Async Unit := do
      shared.phase.set .stopping
      for wake in wakeFns do wake
      wait
    let reloadTls : IO Unit := do
      if let (some tls, some identity) := (config.tls, identity) then
        identity.set (← Tls.Identity.load tls.cert tls.key)
    Running.mkRunning port cores root.drain shared.inFlight shared.held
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
  match reuseListeners with
  | some (port, _) =>
    -- Close unused acceptor write ends immediately in SO_REUSEPORT mode.
    for feed in feeds do Loop.close feed.pipe
    if let some e := failure then abortThreads false; throw e
    IO.eprintln (Ops.startNotice cores)
    return buildRunning port threads
  | none =>
    if let some e := failure then abortThreads true; throw e
    let loop ← Loop.new
    let listener ← match bindIp with
      | .v4 address => Loop.listen address.val.toUInt32 config.port 1024
      | .v6 _ => Loop.listenAddr bindIp.toBytes config.port 1024
    let added ← if listener == Loop.failed || loop == Loop.failed then pure false
      else Loop.add loop listener
    if !added then
      let err := if listener == Loop.failed then
          IO.userError s!"lanes: cannot listen on {config.host}:{config.port}"
        else IO.userError "lanes: the acceptor has no loop"
      if listener != Loop.failed then Loop.close listener
      if loop != Loop.failed then Loop.close loop
      abortThreads true
      throw err
    let acceptor : Acceptor cores := {
      loop, listener, feeds, phase := shared.phase, connections_max := config.connections_max
      tick_ms := config.tick_ms, ops := acceptorOps, logged_ms := ← IO.mkRef none
      accepts_max := config.accepts_max }
    let port ← Loop.port listener
    let accepting ← BaseIO.asTask (prio := .dedicated) acceptor.run
    IO.eprintln (Ops.startNotice cores)
    return buildRunning port (threads.push accepting)

/-- A pure request handler served directly on loops, with no store: `pull` answers the pulls of
the streams its answers open. -/
def Site.respond (handle : Request → Response)
    (pull : (head : Request) → (index : Nat) → (after : Option String) → BaseIO Stream.Part :=
      fun _ _ _ => pure .cut)
    (prepare : Request → Request := id) : Site where
  start _ _ := return {
    prepare
    core := fun place => return {
      enter := fun id request => place.answer (id, handle request)
      pull := fun _ head index after => pull head index after
      closed := fun _ => pure ()
      cancel := fun _ => pure ()
      ready := fun _ _ => pure ()
      tick := pure ()
      wakeAt := pure none
      stop := pure () } }

end Lanes.Http
