/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing
import LanesTests.Ops

/-!
`Http.Cores.serveDispatch` over sockets, with a store made on each core's thread that holds no socket:
a call that ends at a later tick, a request the gate refuses meanwhile, a call that ends at
once, the operators' endpoints with the counts of every core, readiness while draining, a
stop with a request in flight, where the acceptor puts connections that stay, close and come
and go at once, a core that cannot start, and the time a request carries.
-/

namespace LanesTests.CoresLive

open Lanes Lanes.Http

abbrev Q := Bool
abbrev A := Nat

abbrev CoreQ : Type → Type := fun _ => Empty

inductive CoreCmd : Type → Type where
  | call (commit : Q) : CoreCmd A

def renderResult : Db.Outcome String A → Response
  | .ok a => .text s!"{a}\n"
  | .aborted _ | .failed _ => .text "failed\n" 503
  | .unknown _ => .text "unknown\n" 504

def router : Effect.Router CoreQ CoreCmd :=
  Effect.Router.empty.mount (U := Unit) {
    endpoints := [
      Effect.Endpoint.eff "commit" (Route.get (.seg "commit")).toTyped
        (policy := { csrf := false, securityHeaders := false })
        (fun _ _ _ => .txn (.call true) fun o => .pure (renderResult o)),
      Effect.Endpoint.eff "abort" (Route.get (.seg "abort")).toTyped
        (policy := { csrf := false, securityHeaders := false })
        (fun _ _ _ => .txn (.call false) fun o => .pure (renderResult o))] }

def answer (r : Except IO.Error Response) : Option (Nat × String) :=
  r.toOption.map fun resp => (resp.status, (String.fromUTF8? resp.body).getD "")

/-- A call for `true` ends committed at the first tick after `held` is resolved, and a call for
`false` ends at once, unknown. `calls` notes the calls made. -/
def backend (calls : IO.Ref (List Q)) (held : IO.Promise Unit) :
    Cores.EffectBackend CoreQ CoreCmd String := {
  State := IO.Ref (List (Db.Outcome String A → BaseIO Unit))
  openCore := fun _ => IO.mkRef []
  driver := fun waiting => {
    query := fun _ _ q _ => nomatch q
    txn := fun _ _ c onDone =>
      match c with
      | .call commit => do
        calls.modify (· ++ [commit])
        if commit then waiting.modify (onDone :: ·)
        else onDone (.unknown "unknown")
    tick := do
      if ← held.isResolved then
        for reply in ← waiting.modifyGet fun w => (w, []) do
          reply (.ok 7)
  }
}

def get (port : UInt16) (path : String) : IO Response :=
  Client.fetch port { method := .get, path := [path] }

/-- The sum of the samples of `name`, whatever their labels. -/
def total (page name : String) : Nat :=
  ((page.splitOn "\n").filterMap fun line =>
    if line.startsWith (name ++ "{") || line.startsWith (name ++ " ") then
      (line.splitOn " ").getLast?.bind String.toNat?
    else none).sum

def untilCalled (calls : IO.Ref (List Q)) : IO Unit := do
  for _ in [0:3000] do
    unless (← calls.get).isEmpty do return
    IO.sleep 10

open Std Std.Async in
/-- A second request on a kept connection, with the client's end sent at once behind it: whether
the server answered it and closed within two seconds. -/
def halfClose (port : UInt16) : Async Bool := do
  let socket ← TCP.Socket.Client.mk
  socket.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  let request := "GET /abort HTTP/1.1\r\nHost: localhost\r\n\r\n".toUTF8
  socket.send request
  let some _ ← socket.recv? 4096 | return false
  socket.send request
  socket.shutdown
  let rest : Async (Option ByteArray) := do
    let mut received := ByteArray.empty
    repeat
      match ← socket.recv? 4096 with
      | some bytes => received := received ++ bytes
      | none => break
    return some received
  let got ← Async.race rest (do Async.sleep 2000; return none)
  socket.close
  return got.any fun bytes => ((String.fromUTF8? bytes).getD "").endsWith "unknown\n"

def untilHolds (server : Running) (holds : Array Nat → Bool) : IO Bool := do
  for _ in [0:3000] do
    if holds (← server.connections) then return true
    IO.sleep 10
  return false

def untilHeld (server : Running) (want : Array Nat) : IO Bool := untilHolds server (· == want)

-- The runtime waits at exit for a running server's threads and for work blocked on a promise, so
-- a test that threw would hang.
def stopOnThrow {α : Type} (server : Running) (body : IO α) (release : BaseIO Unit := pure ()) :
    IO α :=
  try body catch e => do release; server.stop.block; throw e

def gated : IO (List (String × Bool)) := do
  let calls ← IO.mkRef ([] : List Q)
  let held : IO.Promise Unit ← IO.Promise.new
  let lines ← IO.mkRef #[]
  let server ← Http.serve (App.serveBackend router (backend calls held))
      { port := 0, cores := 1, gate := { maxPending := 1, requestTimeout_ms := 5000 }
        ops := LanesTests.Ops.opsConfig lines }
  let port := server.port
  stopOnThrow server do
    let waiting ← IO.asTask (prio := .dedicated) (get port "commit")
    untilCalled calls
    let refused ← get port "commit"
    let inFlight ← server.inFlight
    held.resolve ()
    let first ← IO.ofExcept (← IO.wait waiting)
    let atOnce ← get port "abort"
    let missing ← get port "nowhere"
    let alive ← (LanesTests.Web.fetch port "/healthz").block
    let ready ← (LanesTests.Web.fetch port "/readyz").block
    let left ← untilHeld server #[0]
    let page ← (LanesTests.Web.fetch port "/metrics").block
    let mut closed := 0
    for _ in [0:40] do
      if ← (halfClose port).block then closed := closed + 1
    server.drain
    let draining ← (LanesTests.Web.fetch port "/readyz").block
    let served ← get port "abort"
    server.stop.block
    let after ← (get port "abort").toBaseIO
    return [
      ("cores: a call that ends at a later tick is answered with its result",
        answer (.ok first) == some (200, "7\n")),
      ("cores: a request the gate refuses is answered 503, and no call is made for it",
        refused.status == 503 && inFlight == 1 && (← calls.get).take 2 == [true, false]),
      ("cores: a call that ends at once is answered with its result",
        answer (.ok atOnce) == some (504, "unknown\n")),
      ("cores: a request the router does not match is answered 404", missing.status == 404),
      ("cores: liveness and readiness answer 200",
        LanesTests.Ops.status alive == "200" && LanesTests.Ops.status ready == "200"),
      ("cores: the metrics page has the server's counts and the application's",
        total page "lanes_http_requests_total" == 6 && total page "app_orders_total" == 7
          && left && LanesTests.Ops.valueOf page "lanes_http_connections" == some 1),
      ("cores: every request is in the access log", (← lines.get).size == 89),
      ("cores: a request sent with the client's end behind it is answered, and the connection closes, 40 times of 40",
        closed == 40),
      ("cores: readiness answers 503 while draining, and requests are still served",
        LanesTests.Ops.status draining == "503" && served.status == 504),
      ("cores: a server that has stopped takes no connection", !after.toBool) ]

/-- Two cores, each with its own gate, store and counts: every request is answered, and the
metrics page of whichever core answers it has the requests of both. Then a stop with a request
in flight. -/
def spread : IO (List (String × Bool)) := do
  let calls ← IO.mkRef ([] : List Q)
  let held : IO.Promise Unit ← IO.Promise.new
  let lines ← IO.mkRef #[]
  let server ← Http.serve (App.serveBackend router (backend calls held))
      { port := 0, cores := 2, ops := LanesTests.Ops.opsConfig lines }
  let port := server.port
  stopOnThrow server do
    let mut statuses := []
    for _ in [0:12] do statuses := (← get port "abort").status :: statuses
    let page ← (LanesTests.Web.fetch port "/metrics").block
    calls.set []
    let waiting ← IO.asTask (prio := .dedicated) (get port "commit")
    untilCalled calls
    server.stop.block
    let stopped ← IO.wait waiting
    return [
      ("cores: two cores answer every request", statuses.all (· == 504) && statuses.length == 12),
      ("cores: the metrics page adds the counts of every core",
        total page "lanes_http_requests_total" == 12),
      ("cores: a request in flight when the server stops is answered 503",
        (stopped.toOption.map (·.status)) == some 503) ]

open Std Std.Async in
def connect (port : UInt16) : Async TCP.Socket.Client := do
  let socket ← TCP.Socket.Client.mk
  socket.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  return socket

open Std Std.Async in
/-- Whether a new connection is closed with nothing sent, within two seconds. -/
def refusedAt (port : UInt16) : Async Bool := do
  let socket ← connect port
  Async.race (do return (← socket.recv? 16).isNone) (do Async.sleep 2000; return false)

open Std Std.Async in
def endsWithin (socket : TCP.Socket.Client) (patience_ms : Nat) : Async Bool :=
  Async.race (do return (← socket.recv? 16).isNone) (do Async.sleep (.ofNat patience_ms); return false)

/-- Four cores with room for six connections between them. -/
def placed : IO (List (String × Bool)) := do
  let calls ← IO.mkRef ([] : List Q)
  let held : IO.Promise Unit ← IO.Promise.new
  let lines ← IO.mkRef #[]
  let server ← Http.serve (App.serveBackend router (backend calls held))
      { port := 0, cores := 4, connections_max := 6, ops := LanesTests.Ops.opsConfig lines }
  let port := server.port
  stopOnThrow server do
    let mut sockets := #[]
    for _ in [0:6] do sockets := sockets.push (← (connect port).block)
    let even ← untilHeld server #[2, 2, 1, 1]
    let refused ← (refusedAt port).block
    for socket in [sockets[0]?, sockets[4]?].filterMap id do socket.close
    let emptied ← untilHeld server #[0, 2, 1, 1]
    for _ in [0:2] do sockets := sockets.push (← (connect port).block)
    let refilled ← untilHeld server #[2, 2, 1, 1]
    for socket in sockets do (try socket.close catch _ => pure ())
    let closed ← untilHeld server #[0, 0, 0, 0]
    let page ← (LanesTests.Web.fetch port "/metrics").block
    -- A connection still in the listener's backlog is in no core's count: each waits for its close.
    let mut churning := #[]
    for _ in [0:300] do
      let socket ← (connect port).block
      socket.shutdown.block
      churning := churning.push socket
    let mut answered := true
    for socket in churning do
      if answered then answered ← (endsWithin socket 30000).block
      socket.close
    let churned ← untilHeld server #[0, 0, 0, 0]
    let mut statuses := []
    let mut quiet := true
    -- Past connections_max a connection is closed with its request unread, which resets it.
    for _ in [0:8] do
      statuses := (← get port "abort").status :: statuses
      if quiet then quiet ← untilHeld server #[0, 0, 0, 0]
    let idle ← (connect port).block
    -- A connection still in the listener's backlog is reset by the kernel when the listener closes.
    let taken ← untilHolds server (·.foldl (· + ·) 0 == 1)
    server.stop.block
    let ended ← (endsWithin idle 30000).block
    return [
      ("cores: six connections over four cores are held two, two, one and one", even),
      ("cores: a connection past connections_max is closed, and counted",
        refused && LanesTests.Ops.valueOf page "lanes_http_connections_refused_total" == some 1),
      ("cores: connections that close leave room on their core, which the next two fill",
        emptied && refilled && closed),
      ("cores: 300 connections that send their end at once are each closed, then no core holds one, and requests are answered",
        answered && churned && quiet && statuses.all (· == 504) && statuses.length == 8),
      ("cores: a stop closes a connection that sent nothing", taken && ended) ]

/-- A server one of whose cores cannot start does not start, and says why. -/
def unstarted : IO (List (String × Bool)) := do
  let failing : Cores.EffectBackend CoreQ CoreCmd String := {
    State := Unit
    openCore := fun place => do
      if place.index == 1 then throw (IO.userError "no store on core 1")
      return ()
    driver := fun () => { query := fun _ _ q _ => (nomatch q), txn := fun _ _ _ _ => pure () }
  }
  let started ← (Http.serve (App.serveBackend router failing) { port := 0, cores := 3 }).toBaseIO
  return [
    ("cores: a server with a core that cannot start throws what the core threw",
      match started with
      | .error e => toString e == "no store on core 1"
      | .ok _ => false) ]

/-- A request on a loop carries the time its core read it. -/
def arrival : IO (List (String × Bool)) := do
  let server ← Http.serve (.respond fun r => .text (toString r.arrived_ms))
      { port := 0, cores := 1 }
  let port := server.port
  stopOnThrow server do
    let before ← Clock.wallMs
    let plain ← get port "when"
    let after ← Clock.wallMs
    server.stop.block
    return [
      ("cores: a request carries the time its core read it",
        ((String.fromUTF8? plain.body).getD "").toNat?.any fun t => before ≤ t + 25 && t ≤ after) ]

/-- An acceptor of one core, on a port of its own, whose pipe nobody reads. -/
def alone (connections_max accepts_max : Nat) :
    IO (Acceptor 1 × UInt32 × UInt16) := do
  let pipe ← Loop.pipe
  let feed : Cores.Feed :=
    { pipe := (pipe >>> 32).toUInt32, dealt := ← IO.mkRef 0, left := ← IO.mkRef 0 }
  let loop ← Loop.new
  let listener ← Loop.listen 0x7f000001 0 16
  discard <| Loop.add loop listener
  return ({
    loop, listener, connections_max, accepts_max, tick_ms := 25, feeds := #v[feed]
    phase := ← IO.mkRef 0, ops := ← Ops.new { accessLog := .off, metricsPath := some "/metrics" }
    logged_ms := ← IO.mkRef none, log := { sink := .off } }, pipe.toUInt32, ← Loop.port listener)

def shut (a : Acceptor 1) (reading : UInt32) : IO Unit := do
  for socket in [a.listener, a.loop, reading, a.feeds[0].pipe] do Loop.close socket

def refusedCount (a : Acceptor 1) : IO Nat := do
  let page ← a.ops.page { stopping := false, connections := 0, inflight := 0 }
  return (LanesTests.Ops.valueOf page "lanes_http_connections_refused_total").getD 0

-- On loopback (notably macOS), connect() can return before the accept queue holds the socket.
def wakeUntil (a : Acceptor 1) (done : IO Bool) (patience_ms : Nat := 2000) : IO Bool := do
  let deadline := (← IO.monoMsNow) + patience_ms
  let mut events := ByteArray.emptyWithCapacity 2048
  repeat
    let more ← a.wake
    if ← done then return true
    let now ← IO.monoMsNow
    if now ≥ deadline then return false
    if !more then
      events ← Loop.wait a.loop events (min 25 (deadline - now)).toUInt32
  return false

/-- The shell of the acceptor against a pipe that is full and then is not: what the pipe did not
take is closed and leaves room for the next. Then a wake with more waiting than it accepts. -/
def fullPipe : IO (List (String × Bool)) := do
  let (a, reading, port) ← alone 1 2
  let mut filled := 0
  while (← Loop.give a.feeds[0].pipe 0) do filled := filled + 1
  let mut refused := true
  for i in [0:3] do
    let socket ← (connect port).block
    let woke ← wakeUntil a (return (← refusedCount a) == i + 1)
    let closed ← (endsWithin socket 2000).block
    socket.close
    refused := refused && woke && (← a.feeds[0].held) == 0 && closed
  for _ in [0:filled] do discard <| Loop.receive reading
  let kept ← (connect port).block
  let taken ← wakeUntil a (return (← a.feeds[0].held) == 1)
  let given ← Loop.receive reading
  if given != Loop.failed then Loop.close given
  kept.close
  shut a reading
  let (b, reading, port) ← alone 9 2
  let mut sockets := #[]
  for _ in [0:5] do sockets := sockets.push (← (connect port).block)
  let mut wakes := []
  let mut events := ByteArray.emptyWithCapacity 2048
  let deadline := (← IO.monoMsNow) + 2000
  repeat
    let before ← b.feeds[0].held
    let more ← b.wake
    let after ← b.feeds[0].held
    let took := after - before
    if took > 0 || more || after == 5 then
      wakes := wakes ++ [(more, took, after)]
    if after == 5 && !more then break
    let now ← IO.monoMsNow
    if now ≥ deadline then break
    if !more then
      events ← Loop.wait b.loop events (min 25 (deadline - now)).toUInt32
  let bounded :=
    (← b.feeds[0].held) == 5
      && wakes.all (fun (more, took, _) => took ≤ 2 && more == (took == 2))
      && wakes.any (fun (more, _, _) => more)
      && wakes.getLast?.any (fun (more, _, after) => !more && after == 5)
  repeat
    let fd ← Loop.receive reading
    if fd == Loop.failed || fd == Loop.ended then break
    Loop.close fd
  for socket in sockets do socket.close
  shut b reading
  return [
    ("cores: a connection a full pipe does not take is closed, and its room is the next one's",
      0 < filled && refused && taken && given != Loop.failed),
    ("cores: a wake accepts no more than its bound, so the stop is looked at between them",
      bounded) ]

/-- An acceptor whose listener is a pipe's end, so that every accept fails: a wake ends, each
failure is counted, and two within ten seconds are logged once. -/
def unaccepted : IO (List (String × Bool)) := do
  let (a, reading, _) ← alone 9 9
  let pipe ← Loop.pipe
  let b := { a with listener := pipe.toUInt32 }
  let first ← b.wake
  let logged ← b.logged_ms.get
  let second ← b.wake
  let page ← b.ops.page
    { stopping := false, connections := 0, inflight := 0 }
  let once := logged.isSome && (← b.logged_ms.get) == logged
  Loop.close (pipe >>> 32).toUInt32
  shut b reading
  Loop.close a.listener
  return [
    ("cores: a failed accept ends the wake, is counted each time, and is logged once in ten seconds",
      !first && !second && once
        && (page.splitOn "lanes_http_accepts_failed_total 2\n").length == 2) ]

/-- A stop while the one core is busy and connections wait in its pipe. -/
def stopPiped : IO (List (String × Bool)) := do
  let calls ← IO.mkRef ([] : List Q)
  let held : IO.Promise Unit ← IO.Promise.new
  let busy : Cores.EffectBackend CoreQ CoreCmd String := {
    State := (backend calls held).State
    openCore := (backend calls held).openCore
    driver := fun st =>
      let d := (backend calls held).driver st
      { d with txn := fun id m c onDone => do
          d.txn id m c onDone
          discard <| IO.wait held.result? }
  }
  let server ← Http.serve (App.serveBackend router busy) { port := 0, cores := 1 }
  let port := server.port
  stopOnThrow server (release := held.resolve ()) do
    let waiting ← IO.asTask (prio := .dedicated) (get port "commit")
    untilCalled calls
    let mut sockets := #[]
    for _ in [0:3] do sockets := sockets.push (← (connect port).block)
    let piped ← untilHeld server #[4]
    let stopping ← IO.asTask (prio := .dedicated) server.stop.block
    IO.sleep 100
    let waits := !(← IO.hasFinished stopping)
    held.resolve ()
    let ended ← IO.wait stopping
    discard <| IO.wait waiting
    let mut closed := true
    for socket in sockets do
      closed := closed && (← (Std.Async.Async.race
        (do try return (← socket.recv? 16).isNone catch _ => return true)
        (do Std.Async.sleep 2000; return false)).block)
    return [
      ("cores: connections in a core's pipe when the server stops are closed, and the stop ends",
        piped && waits && ended.toBool && closed && (← server.connections) == #[0]) ]

/-- A core that has seen the stop, then finds a connection in its pipe. On a thread of its own,
which `Cores.start` pins. -/
def haltedCore : IO (List (String × Bool)) := do
  let calls ← IO.mkRef ([] : List Q)
  let held : IO.Promise Unit ← IO.Promise.new
  let (a, reading, port) ← alone 9 9
  let shared : Cores.Shared :=
    { phase := a.phase, feeds := a.feeds.toArray, inflight := #[← IO.mkRef 0]
      offloaded := ← IO.mkRef 0, jobs := ← Cores.JobQueue.new 1 1
      reuseConns := ← IO.mkRef {} }
  let root ← Ops.new {}
  let wake ← Loop.pipe
  let make : Cores.Place → IO (Cores.Behind Empty) := fun _ =>
    return {
      forward := fun e => Empty.elim e
      ready := fun _ _ => pure ()
      turn := pure false
      tick := pure ()
      wakeAt := pure none
      stop := pure () }
  let work ← IO.asTask (prio := .dedicated) do
    let core ← Cores.start 0 1 { port := 0 } { decode := fun _ _ => .error (.text "ok") } none make shared root reading none a.feeds[0].dealt a.feeds[0].left none
      wake.toUInt32 (wake >>> 32).toUInt32 (← IO.mkRef 1)
    let socket ← (connect port).block
    discard <| wakeUntil a (return (← a.feeds[0].dealt.get) == 1)
    core.fed
    let serves := (← core.held.get) == 1
    core.shared.phase.set 1
    core.tick
    let late ← (connect port).block
    discard <| wakeUntil a (return (← a.feeds[0].dealt.get) == 2)
    let before ← core.left.get
    core.fed
    let closes := (← core.left.get) == before + 1
    socket.close
    late.close
    Loop.close core.loop
    Cores.releaseWake core.holders core.wake core.waker
    return (serves, closes)
  let result ← IO.wait work
  shut a reading
  return [
    ("cores: a core that has seen the stop closes a connection it finds in its pipe",
      result.toOption == some (true, true)) ]

/-- A core that sees the stop with a request behind its gate. On a thread of its own, which
`Cores.start` pins. -/
def haltedGate : IO (List (String × Bool)) := do
  let (a, reading, _) ← alone 9 9
  let shared : Cores.Shared :=
    { phase := a.phase, feeds := a.feeds.toArray, inflight := #[← IO.mkRef 0]
      offloaded := ← IO.mkRef 0, jobs := ← Cores.JobQueue.new 1 1
      reuseConns := ← IO.mkRef {} }
  let root ← Ops.new {}
  let wake ← Loop.pipe
  let cancelled ← IO.mkRef ([] : List ReqId)
  let answers ← IO.mkRef ([] : List (ReqId × Nat))
  let make : Cores.Place → IO (Cores.Behind ReqId) := fun _ =>
    return {
      forward := fun _ => pure true
      ready := fun _ _ => pure ()
      turn := pure false
      tick := pure ()
      wakeAt := pure none
      stop := pure ()
      cancel := fun id => cancelled.modify (id :: ·) }
  let work ← IO.asTask (prio := .dedicated) do
    let core ← Cores.start 0 1 { port := 0 } { decode := fun id _ => .ok id } none make shared root reading none a.feeds[0].dealt a.feeds[0].left none
      wake.toUInt32 (wake >>> 32).toUInt32 (← IO.mkRef 1)
    let id ← core.enterPrepared { method := .get, path := ["held"] }
      fun id response => answers.modify ((id, response.status) :: ·)
    let waits := (← core.pending.get).contains id && (← core.deadlineAt.get).contains id
    core.shared.phase.set 1
    core.tick
    let forgot := (← core.pending.get).isEmpty && (← core.deadlineAt.get).isEmpty
      && (← core.deadlines.get).nextDue?.isNone
    Loop.close core.loop
    Cores.releaseWake core.holders core.wake core.waker
    return (waits, forgot, (← answers.get) == [(id, 503)], (← cancelled.get) == [id])
  let result ← IO.wait work
  shut a reading
  return [
    ("cores: a core that stops answers the request behind its gate 503, cancels it, and its gate "
      ++ "waits on nothing and holds no deadline",
      result.toOption == some (true, true, true, true)) ]

/-- When a request times out at the gate (`504`), `Behind.cancel` is invoked immediately so
in-flight backend work and per-request closures are cancelled/released without waiting for a late
backend reply. -/
def expiredCleanup : IO (List (String × Bool)) := do
  let expiredIds ← IO.mkRef (#[] : Array ReqId)
  let forwardedIds ← IO.mkRef (#[] : Array ReqId)
  let server ← Http.serveDispatch (α := ReqId) { decode := fun id _ => .ok id }
      (fun _ _ => return fun _ => return {
        forward := fun id => do forwardedIds.modify (·.push id); return true
        ready := fun _ _ => pure ()
        turn := pure false
        tick := pure ()
        wakeAt := pure none
        stop := pure ()
        cancel := fun id => expiredIds.modify (·.push id) })
      { port := 0, cores := 1, tick_ms := 20, gate := { requestTimeout_ms := 120 } }
  let port := server.port
  stopOnThrow server do
    let resp ← get port "slow"
    server.stop.block
    let fwd ← forwardedIds.get
    let exp ← expiredIds.get
    return [
      ("cores: gate expiry answers 504 and invokes Behind.cancel with the expired ReqId",
        resp.status == 504 && fwd.size == 1 && exp == fwd) ]

def loopEventBounds : List (String × Bool) :=
  [ ("loop: Loop.event returns 0 when index is out of bounds and reads valid 8-byte slots",
      Loop.event ByteArray.empty 0 == 0
        && Loop.event (ByteArray.mk (Array.replicate 7 0xff)) 0 == 0
        && Loop.event (ByteArray.mk (Array.replicate 8 0xff)) 1 == 0
        && Loop.event (ByteArray.mk (Array.replicate 8 0xff)) 0 != 0) ]

def loopEdgeCases : IO (List (String × Bool)) := do
  -- Writing to a pipe whose read end is closed must return false without raising SIGPIPE.
  let p ← Loop.pipe
  let reading := p.toUInt32
  let writing := (p >>> 32).toUInt32
  Loop.close reading
  let gaveClosed ← Loop.give writing 1
  Loop.close writing
  -- Reading 0 bytes from a connected socket returns empty bytes, not false EOF, and preserves data.
  let listener ← Loop.listen 0x7F000001 0 8
  let port ← Loop.port listener
  let client ← (connect port).block
  let mut accepted := Loop.failed
  for _ in [0:100] do
    accepted ← Loop.accept listener
    if accepted != Loop.failed then break
    IO.sleep 10
  let zeroOk ← if accepted == Loop.failed then pure false else do
    client.send "hi".toUTF8 |>.block
    let zero ← Loop.read accepted 0
    let zeroIsEmpty := match zero with
      | .bytes b => b.isEmpty
      | _ => false
    let mut got := ByteArray.empty
    for _ in [0:100] do
      match ← Loop.read accepted 16 with
      | .bytes b =>
        got := got ++ b
        if got.size >= 2 then break
      | .again => IO.sleep 10
      | .ended | .broken => break
    Loop.close accepted
    pure (zeroIsEmpty && got == "hi".toUTF8)
  client.close
  Loop.close listener
  let v6Loopback : ByteArray := ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩
  let v6Listener ← Loop.listenAddr v6Loopback 0 8
  let v6Ok ← if v6Listener == Loop.failed then
    pure true
  else do
    let v6Port ← Loop.port v6Listener
    let c ← Loop.connect v6Loopback v6Port
    let mut v6Accepted := Loop.failed
    if c != Loop.failed && v6Port != 0 then
      for _ in [0:100] do
        v6Accepted ← Loop.accept v6Listener
        if v6Accepted != Loop.failed then break
        IO.sleep 10
    let peerBytes ← if v6Accepted != Loop.failed && v6Accepted != Loop.unaccepted then
      Loop.peer v6Accepted
    else pure ByteArray.empty
    if v6Accepted != Loop.failed && v6Accepted != Loop.unaccepted then Loop.close v6Accepted
    if c != Loop.failed then Loop.close c
    Loop.close v6Listener
    pure (v6Port != 0 && peerBytes == v6Loopback)
  return [
    ("loop: Loop.give on a pipe with closed read end returns false without SIGPIPE", !gaveClosed),
    ("loop: Loop.read with max = 0 returns empty bytes without false EOF", zeroOk),
    ("loop: Loop.listenAddr supports IPv6 and Loop.port reads sockaddr_in6", v6Ok) ]

/-- `EffectDriver.cancel` fires immediately when `Gate` expires a request with `504` (#323). -/
def driverCancelOn504 : IO (List (String × Bool)) := do
  let cancelled ← IO.mkRef (#[] : Array ReqId)
  let called ← IO.mkRef (#[] : Array ReqId)
  let drvBackend : Cores.EffectBackend CoreQ CoreCmd String := {
    State := Unit
    openCore := fun _ => pure ()
    driver := fun () => {
      query := fun _ _ q _ => nomatch q
      txn := fun id _ _ _ => called.modify (·.push id)
      cancel := fun id => cancelled.modify (·.push id)
    }
  }
  let server ← Http.serve (App.serveBackend router drvBackend)
    { port := 0, cores := 1, tick_ms := 20, gate := { requestTimeout_ms := 120 } }
  let port := server.port
  let directOk ← stopOnThrow server do
    let resp ← get port "commit"
    server.stop.block
    let cs ← called.get
    let ks ← cancelled.get
    pure (resp.status == 504 && cs.size == 1 && ks == cs)
  return [
    ("cores: Gate 504 timeout invokes Driver.cancel with the expired call id (#323)", directOk) ]

/-- `Running.inFlight` counts offloaded `arrive` work and open SSE streams, and `Core.halt`
invokes `onStreamClose` before `Behind.stop`. -/
def shutdownAndHaltOrder : IO (List (String × Bool)) := do
  let held ← IO.Promise.new
  let started ← IO.mkRef false
  let srvOff ← Http.serve (.respond fun _ => .text "ok\n")
    { port := 0, cores := 1, tick_ms := 20, offload_max := 2
      arrive := some fun req => do
        started.set true
        discard <| IO.wait held.result?
        return .ok req }
  let offInFlightOk ← stopOnThrow srvOff (release := held.resolve ()) do
    let reqTask ← IO.asTask (prio := .dedicated) (get srvOff.port "a")
    let mut began := false
    for _ in [0:200] do
      if ← started.get then began := true; break
      IO.sleep 10
    let inf ← srvOff.inFlight
    held.resolve ()
    let _ ← IO.wait reqTask
    srvOff.stop.block
    pure (began && inf ≥ 1)
  -- Core.halt closes open SSE streams (invoking onStreamClose) BEFORE behind.stop.
  let events ← IO.mkRef (#[] : Array String)
  let streamOpened ← IO.Promise.new
  let srvOrder ← Http.serveDispatch (α := ReqId) { decode := fun id _ => .ok id }
    (fun _ _ => return fun place => return {
      forward := fun id => do
        place.answer (id, Response.stream 200 [("content-type", "text/event-stream")])
        streamOpened.resolve ()
        return true
      ready := fun _ _ => pure ()
      turn := pure false
      tick := pure ()
      wakeAt := pure none
      stop := events.modify (·.push "behind.stop") })
    { port := 0, cores := 1, tick_ms := 20
      streams := some fun _ => true
      onPull := some fun _ _ _ _ => return some (Response.part .empty)
      onStreamClose := some fun _ => events.modify (·.push "stream.close") }
  let orderOk ← stopOnThrow srvOrder do
    let sock ← (connect srvOrder.port).block
    (sock.send "GET /sse HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n".toUTF8).block
    let _ ← IO.wait streamOpened.result?
    IO.sleep 30
    let inf ← srvOrder.inFlight
    srvOrder.stop.block
    sock.close
    let evs ← events.get
    let closeIdx := evs.findIdx? (· == "stream.close")
    let stopIdx := evs.findIdx? (· == "behind.stop")
    pure (inf ≥ 1 && match closeIdx, stopIdx with
      | some c, some s => c < s
      | _, _ => false)
  return [
    ("cores: Running.inFlight includes active offloaded arrive jobs", offInFlightOk),
    ("cores: Running.inFlight includes open SSE streams and Core.halt closes streams before behind.stop",
      orderOk) ]

/-- `ServerConfig.perCoreMaxPending`, `SO_REUSEPORT` multi-core serving, non-blocking `LogRing`
with `ServerConfig.logRing_max`, and offloaded `/metrics`. -/
def scalingReuseAndLogRing : IO (List (String × Bool)) := do
  let cfg64 : ServerConfig := { cores := 64 }
  let perCore64 := cfg64.perCoreMaxPending 64
  let perCoreSmall := ({ gate := { maxPending := 8 } } : ServerConfig).perCoreMaxPending 4
  let scalingOk := perCore64 ≥ cfg64.gateMinPerCore && perCore64 == 64 && perCoreSmall == 8
  -- SO_REUSEPORT multi-core serving (gracefully falls back to Acceptor on Windows).
  let reuseSrv ← Http.serve (.respond fun _ => .text "reused\n")
    { port := 0, cores := 2, reusePort := true }
  let reuseOk ← stopOnThrow reuseSrv do
    let mut allOk := true
    for _ in [0:8] do
      let r ← get reuseSrv.port "ping"
      allOk := allOk && r.status == 200 && String.fromUTF8? r.body == some "reused\n"
    reuseSrv.stop.block
    pure allOk
  -- Non-blocking LogRing with explicit logRing_max and offloaded /metrics.
  let logged ← IO.mkRef (#[] : Array String)
  let logCfg : ServerConfig := {
    port := 0, cores := 1, logRing_max := 64
    ops := {
      metricsPath := some "/metrics"
      accessLog := .call fun line => logged.modify (·.push line)
      metrics := do
        IO.sleep 15
        return [{ name := "p3b_custom", help := "offloaded metric",
                  series := .gauge [([], 42)] }] } }
  let opsSrv ← Http.serve (.respond fun _ => .text "logged\n") logCfg
  let (metricsOk, logsOk) ← stopOnThrow opsSrv do
    let r1 ← get opsSrv.port "hello"
    let m ← get opsSrv.port "metrics"
    opsSrv.stop.block
    let ls ← logged.get
    let mBody := (String.fromUTF8? m.body).getD ""
    pure (r1.status == 200 && m.status == 200 && (mBody.splitOn "p3b_custom 42").length > 1,
      ls.size ≥ 2 && ls.any fun l => (l.splitOn "/hello").length > 1)
  return [
    ("cores: ServerConfig.perCoreMaxPending applies gateMinPerCore floor on 64-core boxes", scalingOk),
    ("cores: reusePort serves requests cleanly across multiple cores", reuseOk),
    ("cores: /metrics renders off the core loop and LogRing drains access logs bounded by ServerConfig.logRing_max",
      metricsOk && logsOk) ]

/-- A core's own listener (`reusePort`) says once that connections wait. More of them than one
wake accepts, come while the core was busy, are all accepted at its ticks, with no later
connection to say so. -/
def acceptBurst : IO (List (String × Bool)) := do
  let name := "cores: a burst past accepts_max on a core's own listener is all accepted with no later arrival"
  let slow : Cores.EffectBackend CoreQ CoreCmd String := {
    State := Unit
    openCore := fun _ => pure ()
    driver := fun () => {
      query := fun _ _ q _ => nomatch q
      txn := fun _ _ c onDone =>
        match c with
        | .call _ => do
          IO.sleep 500
          onDone (.ok 7) } }
  let server ← Http.serve (.serveBackend router slow)
    { port := 0, cores := 1, reusePort := true, accepts_max := 4 }
  let port := server.port
  stopOnThrow server do
    let busy ← IO.asTask (Client.fetch port { method := .get, path := ["commit"] })
    IO.sleep 150
    let sockets ← (List.range 12).mapM fun _ => Loop.connect ⟨#[127, 0, 0, 1]⟩ port
    let request := "GET /none HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n".toUTF8
    let mut unwritten := sockets
    for _ in [0:100] do
      if unwritten.isEmpty then break
      unwritten ← unwritten.filterM fun s => return (← Loop.write s request 0).toNat != request.size
      unless unwritten.isEmpty do IO.sleep 5
    discard <| IO.wait busy
    let mut waiting := sockets
    for _ in [0:200] do
      if waiting.isEmpty then break
      waiting ← waiting.filterM fun s => do
        match ← Loop.read s 4096 with
        | .bytes b => return b.isEmpty
        | .again => return true
        | .ended | .broken => return false
      unless waiting.isEmpty do IO.sleep 10
    for s in sockets do Loop.close s
    server.stop.block
    return [(name, unwritten.isEmpty && waiting.isEmpty)]

/-- Cores with their own listeners (`reusePort`) have room for two connections between them. -/
def ownListenersBound : IO (List (String × Bool)) := do
  let calls ← IO.mkRef ([] : List Q)
  let held : IO.Promise Unit ← IO.Promise.new
  let lines ← IO.mkRef #[]
  let server ← Http.serve (App.serveBackend router (backend calls held))
      { port := 0, cores := 2, reusePort := true, connections_max := 2
        ops := LanesTests.Ops.opsConfig lines }
  let port := server.port
  let total (n : Nat) := untilHolds server (·.foldl (· + ·) 0 == n)
  stopOnThrow server do
    let first ← (connect port).block
    let second ← (connect port).block
    let full ← total 2
    let refused ← (refusedAt port).block
    first.close
    let left ← total 1
    let third ← (connect port).block
    let refilled ← total 2
    for socket in [second, third] do (try socket.close catch _ => pure ())
    let closed ← total 0
    let page ← (LanesTests.Web.fetch port "/metrics").block
    server.stop.block
    return [
      ("cores: a connection past connections_max on the cores' own listeners is closed, and counted",
        full && refused
          && LanesTests.Ops.valueOf page "lanes_http_connections_refused_total" == some 1),
      ("cores: a connection that closes leaves room on the cores' own listeners, which the next fills",
        left && refilled && closed) ]

/-- `App.serve` serves pure, `.query`, `.hashPassword`/`.verifyPassword`, custom `Ext`,
chunked `.stream`, pull-based `O(1)`-RAM `.streamPull`, and stateful `.ws` routes (with typed
state `S` and `onDisconnect`), applying CORS/security headers uniformly and recording real `Ops`
access logs and metrics for HTTP, streams, and WebSockets. -/
def effectRouterLive : IO (List (String × Bool)) := do
  let logged ← IO.mkRef (#[] : Array String)
  let disconnected ← IO.mkRef (none : Option String)
  let sub : Effect.SubRouter (fun α => Unit → α) (fun α => Unit → α) Unit (fun α => IO α) := {
    prefixSegs := []
    auth := { origin := some "https://eff.example" }
    cors := some { origins := .allowList ["https://eff.example"] }
    endpoints := [
      Effect.Endpoint.eff "ping" (.get (.seg "ping")) { csrf := false, securityHeaders := false }
        fun () () _ => .pure (.text "pong\n"),
      Effect.Endpoint.eff "item" (.get (.seg "item")) { csrf := false, securityHeaders := false }
        fun () () _ => do
          let r ← Effect.RouteEff.runQuery (fun () => "from-query")
          return r.toResponse (fun s => .text (s ++ "\n")) (fun e => .text e 400),
      Effect.Endpoint.eff "ext" (.get (.seg "ext")) { csrf := false, securityHeaders := false }
        fun () () _ => do
          let v ← Effect.RouteEff.runExt (pure "from-ext\n")
          return .text v,
      Effect.Endpoint.eff "pw" (.post (.seg "pw")) { csrf := false, securityHeaders := false }
        fun () () _ => do
          let h ← Effect.RouteEff.hashPw "secret"
          let ok ← Effect.RouteEff.verifyPw "secret" h
          let bad ← Effect.RouteEff.verifyPw "wrong" h
          return .text (if ok && !bad then "pw-ok\n" else "pw-bad\n"),
      Effect.Endpoint.eff "stream" (.get (.seg "stream")) { csrf := false, securityHeaders := true }
        fun () () _ =>
          Effect.RouteEff.streamResp 200 [("content-type", "text/html; charset=utf-8")]
            ["part1-".toUTF8, "part2".toUTF8],
      Effect.Endpoint.eff "pull" (.get (.seg "pull")) { csrf := false, securityHeaders := true }
        fun () () _ =>
          Effect.RouteEff.streamPullResp 200 [("content-type", "text/html; charset=utf-8")] {
            State := Nat
            init := 0
            step := fun n =>
              if n < 3 then
                .ext (pure s!"c{n}-") fun s => .yield s.toUTF8 (n + 1)
              else .done },
      Effect.Endpoint.eff "ws" (.get (.seg "ws")) { csrf := false, securityHeaders := false }
        fun () () _ =>
          Effect.RouteEff.wsUpgrade (S := String × Nat) {
            origin := .allowAny
            onConnect := fun () => some ("user-1", 0)
            onMessage := fun (tag, n) msg =>
              let n' := n + 1
              match msg with
              | .text s => ((tag, n'), [.send (.text s!"{tag}#{n'}:{s}")])
              | .binary b => ((tag, n'), [.send (.binary b)])
            onDisconnect := fun (tag, n) =>
              [.query 1 (fun () => s!"{tag}:{n}") fun _ => []] }
    ]
  }
  let effRouter : Effect.Router (fun α => Unit → α) (fun α => Unit → α) (fun α => IO α) :=
    { endpoints := sub.mount }
  let backend : Cores.EffectBackend (fun α => Unit → α) (fun α => Unit → α) String := {
    State := Unit
    openCore := fun _ => pure ()
    driver := fun () => {
      query := fun _ _ q onDone => onDone (.ok (q ()))
      txn := fun _ _ c onDone => onDone (.ok (c ())) } }
  -- Also verify onDisconnect fires cleanly using a hub topic publish.
  let discSub : Effect.SubRouter (fun α => Unit → α) (fun α => Unit → α) Unit (fun α => IO α) := {
    prefixSegs := ["disc"]
    endpoints := [
      Effect.Endpoint.eff "ws-disc" (.get (.seg "ws")) { csrf := false, securityHeaders := false }
        fun () () _ =>
          Effect.RouteEff.wsUpgrade (S := Nat) {
            origin := .allowAny
            onConnect := fun () => some 7
            onMessage := fun n _ => (n + 1, [.send (.text s!"count={n + 1}")])
            onDisconnect := fun n => [.publish "disc-topic" (.text s!"final={n}")] }
    ]
  }
  let fullRouter : Effect.Router (fun α => Unit → α) (fun α => Unit → α) (fun α => IO α) :=
    { endpoints := effRouter.endpoints ++ discSub.mount }
  let discBridge : Hub.Bridge := {
    publish := fun topic m => do
      if topic == "disc-topic" then
        match m with
        | .text s => disconnected.set (some s)
        | .binary _ => pure ()
      return true
    listen := fun _ _ => return pure () }
  let hub ← Hub.new {} (some discBridge)
  let server ← Http.serve (.serveBackend fullRouter backend
      { runExt := fun op => op, password := { cost := { ops := 1, mem_kib := 64 } }, hub := some hub }) {
    port := 0, cores := 1
    ops := { metricsPath := some "/metrics"
             accessLog := .call fun line => logged.modify (·.push line) } }
  let port := server.port
  stopOnThrow server do
    let rPing ← get port "ping"
    let rItem ← get port "item"
    let rExt ← get port "ext"
    let rPw ← Client.fetch port { method := .post, path := ["pw"] }
    let rStream ← Client.fetch port { method := .get, path := ["stream"], headers := [("origin", "https://eff.example")] }
    let rPull ← Client.fetch port { method := .get, path := ["pull"], headers := [("origin", "https://eff.example")] }
    -- Exercise stateful WS endpoint: send 2 masked text frames and decode server frames.
    let sock ← (connect port).block
    let hs :=
      "GET /ws HTTP/1.1\r\nHost: 127.0.0.1\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
        ++ "Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n"
    (sock.send hs.toUTF8).block
    let mut headBuf := ByteArray.empty
    for _ in [0:100] do
      if let some chunk ← (sock.recv? 4096).block then
        headBuf := headBuf ++ chunk
        if (((String.fromUTF8? headBuf).getD "").splitOn "\r\n\r\n").length > 1 then break
      else break
    let headStr := (String.fromUTF8? headBuf).getD ""
    let ws101 := headStr.startsWith "HTTP/1.1 101"
    let f1 := WebSocket.encode { opcode := .text, mask := some #v[1, 2, 3, 4], payload := "hi".toUTF8 }
    let f2 := WebSocket.encode { opcode := .text, mask := some #v[5, 6, 7, 8], payload := "yo".toUTF8 }
    (sock.send (f1 ++ f2)).block
    let mut wsBuf := ByteArray.empty
    let mut gotMsgs : Array String := #[]
    for _ in [0:100] do
      if let some chunk ← (sock.recv? 4096).block then
        wsBuf := wsBuf ++ chunk
        let mut pos := 0
        let mut decoded : Array String := #[]
        for _ in [0:10] do
          match WebSocket.decodeAt {} wsBuf pos (some false) with
          | .frame f taken =>
            pos := pos + taken
            if let some s := String.fromUTF8? f.payload then decoded := decoded.push s
          | .more | .fail _ => break
        gotMsgs := decoded
        if gotMsgs.size ≥ 2 then break
      else break
    let wsEcho := gotMsgs == #["user-1#1:hi", "user-1#2:yo"]
    sock.close
    -- Exercise onDisconnect on /disc/ws: connect (init=7), send 1 msg (state=8), close -> bridge sees "final=8".
    let dsock ← (connect port).block
    let dhs :=
      "GET /disc/ws HTTP/1.1\r\nHost: 127.0.0.1\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
        ++ "Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n"
    (dsock.send dhs.toUTF8).block
    let mut dHead := ByteArray.empty
    for _ in [0:100] do
      if let some chunk ← (dsock.recv? 4096).block then
        dHead := dHead ++ chunk
        if (((String.fromUTF8? dHead).getD "").splitOn "\r\n\r\n").length > 1 then break
      else break
    (dsock.send f1).block
    let mut dBuf := ByteArray.empty
    for _ in [0:100] do
      if let some chunk ← (dsock.recv? 4096).block then
        dBuf := dBuf ++ chunk
        match WebSocket.decodeAt {} dBuf 0 (some false) with
        | .frame _ _ => break
        | .more | .fail _ => pure ()
      else break
    let closeFrame := WebSocket.encode { opcode := .close, mask := some #v[9, 9, 9, 9], payload := ByteArray.empty }
    (dsock.send closeFrame).block
    dsock.close
    for _ in [0:100] do
      if (← disconnected.get).isSome then break
      IO.sleep 10
    let m ← get port "metrics"
    server.stop.block
    let ls ← logged.get
    let hasWsLog := ls.any fun l => (l.splitOn "/ws").length > 1 && (l.splitOn "101").length > 1
    let hasStreamLog := ls.any fun l => (l.splitOn "/stream").length > 1
    let mBody := (String.fromUTF8? m.body).getD ""
    let discVal ← disconnected.get
    return [
      ("effectRouter: serves pure, query, Ext, password, chunked & O(1)-RAM pull stream, and stateful WS with onDisconnect",
        rPing.status == 200 && String.fromUTF8? rPing.body == some "pong\n"
          && rItem.status == 200 && String.fromUTF8? rItem.body == some "from-query\n"
          && rExt.status == 200 && String.fromUTF8? rExt.body == some "from-ext\n"
          && rPw.status == 200 && String.fromUTF8? rPw.body == some "pw-ok\n"
          && rStream.status == 200 && String.fromUTF8? rStream.body == some "part1-part2"
          && rPull.status == 200 && String.fromUTF8? rPull.body == some "c0-c1-c2-"
          && ws101 && wsEcho && discVal == some "final=8"),
      ("effectRouter: production .stream and .streamPull apply CORS and security headers matching Loopback",
        rStream.header? "access-control-allow-origin" == some "https://eff.example"
          && (rStream.header? "x-content-type-options").isSome
          && rPull.header? "access-control-allow-origin" == some "https://eff.example"
          && (rPull.header? "x-content-type-options").isSome),
      ("effectRouter: Ops.front records access logs and metrics for HTTP, streams, and WebSockets",
        hasWsLog && hasStreamLog && (mBody.splitOn "lanes_http_requests_total").length > 1) ]

/-- Live regressions for Track F2:
1. `Request.peerAddr` is populated on real TCP (`127.0.0.1`) and IP `RateLimit` fires on `.pure`
   routes mounted under a `SubRouter`.
2. `lanes_loop_close(0)` never closes stdin.
3. On-loop `App.serve` with `Memory.Database.store` runs DB `.query` and `.txn`
   routes directly on the core loop with `offload_max := 0` (zero offload threads). -/
def f2LiveRegressions : IO (List (String × Bool)) := do
  -- 1. lanes_loop_close(0) guard: calling Loop.close 0 must be a no-op (not close stdin).
  Loop.close 0
  let stdinAlive ← do
    let l ← Loop.new
    let ok := l != 0 && l != Loop.failed
    if l != Loop.failed then Loop.close l
    pure ok
  -- 2. Request.peerAddr populated on real TCP + SubRouter.rateLimit enforced on .pure routes
  let rlSub : Effect.SubRouter (Db.QueryM Db.Schema String) (Db.TxnM Db.Schema String) Unit := {
    prefixSegs := ["rl"]
    rateLimit := some {
      config := { bucket := { count := 2, period_ms := 60000, burst := 2 }, maxKeys := 16, sweep_ms := 60000 }
      keyOf := fun info _ => info.clientIp.map Ip.print }
    endpoints := [
      Effect.Endpoint.eff "peer" (.get (.seg "peer")) { csrf := false, securityHeaders := false }
        fun () () ctx =>
          .pure (.text (ctx.request.peerAddr.map Ip.print |>.getD "none"))
    ]
  }
  -- 3. On-loop Memory.Database.store with offload_max := 0
  let kvTbl : Db.TableOf (Int64 × String) := {
    table := { name := "f2_kv", key := 1
               columns := [{ name := "id", ty := .int }, { name := "val", ty := .text }] }
    toRow := fun (k, v) => [.int k, .text v]
    ofRow := fun | [.int k, .text v] => some (k, v) | _ => none
    ofRow_toRow := fun _ => rfl }
  let mem ← Db.Memory.Database.new (begin := some ⟨0, by decide⟩)
  discard <| mem.declareSchema [kvTbl.table]
  let putKv (k : Int64) (v : String) : Db.TxnM Db.Schema String Bool :=
    Db.DbM.write rfl (.unstored {
      sql := .upsert kvTbl.table (kvTbl.toRow (k, v))
      decode := fun | .bool b => .ok b | _ => .error "expected bool"
      eval := fun s => (true, s) }) .pure
  let getKv (k : Int64) : Db.QueryM Db.Schema String (Option (Int64 × String)) :=
    Db.DbM.read (.unstored {
      sql := .get kvTbl.table [.int k]
      decode := fun
        | .row (some r) => .ok (kvTbl.ofRow r)
        | .row none => .ok none
        | _ => .error "expected row"
      eval := fun _ => none }) .pure
  let dbSub : Effect.SubRouter (Db.QueryM Db.Schema String) (Db.TxnM Db.Schema String) Unit := {
    endpoints := [
      Effect.Endpoint.eff "put" (.post ("kv" /> .int64)) { csrf := false, securityHeaders := false }
        fun k () ctx => do
          let body := ctx.request.text?.getD ""
          let res ← Effect.RouteEff.runTxn (putKv k body)
          return res.toResponse (fun _ => .text "stored" 201) (fun e => .text e 400),
      Effect.Endpoint.eff "get" (.get ("kv" /> .int64)) { csrf := false, securityHeaders := false }
        fun k () _ => do
          let res ← Effect.RouteEff.runQuery (getKv k)
          return res.toResponse (fun v => .text (v.map (·.2) |>.getD "missing")) (fun e => .text e 400)
    ]
  }
  let router : Effect.Router (Db.QueryM Db.Schema String) (Db.TxnM Db.Schema String) :=
    { endpoints := rlSub.mount ++ dbSub.mount }
  let server ← Http.serve (App.serve router (mem.store Db.Schema String) id)
    { port := 0, cores := 1, offload_max := 0 }
  let port := server.port
  stopOnThrow server do
    let p1 ← Client.fetch port { method := .get, path := ["rl", "peer"] }
    let p2 ← Client.fetch port { method := .get, path := ["rl", "peer"] }
    let p3 ← Client.fetch port { method := .get, path := ["rl", "peer"] }
    let wRes ← Client.fetch port { method := .post, path := ["kv", "7"], body := "on-loop".toUTF8 }
    let rRes ← Client.fetch port { method := .get, path := ["kv", "7"] }
    server.stop.block
    return [
      ("loop: lanes_loop_close(0) guards stdin from accidental closure", stdinAlive),
      ("cores: Request.peerAddr is populated on real TCP and SubRouter.rateLimit triggers 429 on .pure routes",
        p1.status == 200 && String.fromUTF8? p1.body == some "127.0.0.1"
          && p2.status == 200
          && p3.status == 429),
      ("effectRouter: on-loop App.serveBackend runs DB .query/.txn with Memory.Database.store and offload_max := 0",
        wRes.status == 201 && rRes.status == 200 && String.fromUTF8? rRes.body == some "on-loop") ]

/-- `Conn.receive` compacts lazily (`pos * 2 ≥ size`), and `WebSocket.Session.fragments` chunks
large payloads linearly without quadratic re-copying. -/
def linearCopiesChecks : List (String × Bool) :=
  let req1 := "GET /a HTTP/1.1\r\nHost: x\r\n\r\n"
  let pad := String.ofList (List.replicate 200 'x')
  let partialReq2 := s!"GET /{pad} HTTP/1.1\r\nHost: x\r\n"
  let cfg : Conn.Config := { limits := { head_max := 4096 } }
  let c0 : Conn := {}
  let (c1, evs1) := Conn.step cfg 0 c0 (.received (req1 ++ partialReq2).toUTF8)
  -- After consuming req1 (short) while partialReq2 remains buffered, pos > 0 and pos * 2 < buffer.size.
  let (c2, _) := Conn.step cfg 0 c1 (.received "X-A: 1\r\n".toUTF8)
  let lazyOk := c1.pos > 0 && c1.pos * 2 < c1.buffer.size && c2.pos == c1.pos
    && evs1.any fun e => match e with | .submit _ r => r.path == ["a"] | _ => false
  -- Linear WebSocket.Session.fragments on 32 KiB payload with 1 KiB cap.
  let big := ByteArray.mk (Array.replicate 32768 0x61)
  let wire := WebSocket.Session.fragments 1024 .binary big
  -- Decode all frames sequentially and verify 32 frames reassemble to `big`.
  let rec countFrames (pos count : Nat) (acc : ByteArray) (fuel : Nat) : Nat × ByteArray :=
    match fuel with
    | 0 => (count, acc)
    | fuel + 1 =>
      if pos ≥ wire.size then (count, acc)
      else
        match WebSocket.decodeAt {} wire pos (some false) with
        | .frame f taken => countFrames (pos + taken) (count + 1) (acc ++ f.payload) fuel
        | .more | .fail _ => (count, acc)
  let (nFrags, reassembled) := countFrames 0 0 ByteArray.empty 64
  let fragsOk := nFrags == 32 && reassembled == big
  [ ("conn: Conn.receive avoids eager compaction while pos * 2 < buffer.size", lazyOk),
    ("websocket: Session.fragments linearly chunks 32 KiB into 32 frames preserving payload", fragsOk) ]

def live : IO (List (String × Bool)) :=
  return loopEventBounds ++ linearCopiesChecks ++ (← loopEdgeCases) ++ (← gated) ++ (← spread)
    ++ (← arrival) ++ (← fullPipe) ++ (← stopPiped) ++ (← unaccepted) ++ (← haltedCore) ++ (← haltedGate)
    ++ (← expiredCleanup) ++ (← placed) ++ (← unstarted)
    ++ (← driverCancelOn504) ++ (← shutdownAndHaltOrder) ++ (← scalingReuseAndLogRing)
    ++ (← acceptBurst) ++ (← ownListenersBound) ++ (← effectRouterLive) ++ (← f2LiveRegressions)

end LanesTests.CoresLive
