/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Web.Http.WebSocketSession
import Lanes.Testing
import LanesTests.Ops

/-!
`Http.serve` over sockets, with a store made on each core's thread that holds no socket:
a call that ends at a later tick, a request the gate refuses meanwhile, a call that ends at
once, the operators' endpoints with the counts of every core, readiness while draining, a
stop with a request in flight, where the acceptor puts connections that stay, close and come
and go at once, a core that cannot start, and the time a request carries.
-/

namespace LanesTests.CoresLive

open scoped Lanes.Testing.VacuousDb

open Lanes Lanes.Http
open Lanes.Runtime (ReqId)

abbrev Q := Bool
abbrev A := Nat

local instance {S E : Type} [Db.DbState S] : Lanes.CmdKind (Db.TxnM S E) where
  cmdKind _ := "txn"

inductive CoreCmd : Type → Type where
  | call (commit : Q) : CoreCmd A

def renderResult : Db.Outcome String A → Response
  | .ok a => .text s!"{a}\n"
  | .aborted _ | .failed _ => .text "failed\n" 503
  | .unknown _ => .text "unknown\n" 504

/-- The call for `commit`, its raw outcome rendered by the test's own convention (`renderResult`):
what the core does with a call whose outcome is unknown is the subject here. -/
def committed {C' A' : Type} (commit : Q) : RouteM.Of Unit String CoreCmd C' A' Mem.None Response :=
  .txn (.call commit) fun o => .done (renderResult o)

def router : Router Unit String CoreCmd :=
  Router.of [SubRouter.mount (U := Unit) {
    name := "main"
    endpoints := [
      Endpoint.writeGet "commit" (Route.get (.seg "commit")) .anon
        (fun _ => monadLift (committed true : RouteM.Of Unit String CoreCmd Empty Empty Mem.None Response))
        (policy := some { csrf := false, securityHeaders := false }),
      Endpoint.writeGet "abort" (Route.get (.seg "abort")) .anon
        (fun _ => monadLift (committed false : RouteM.Of Unit String CoreCmd Empty Empty Mem.None Response))
        (policy := some { csrf := false, securityHeaders := false })] }]

/-- What a core serves that answers nothing itself: `enter` takes each request, and a pull is
given an empty part. -/
def served (enter : ReqId → Request → BaseIO Unit) (cancel : ReqId → BaseIO Unit := fun _ => pure ())
    (closed : ReqId → BaseIO Unit := fun _ => pure ()) (stop : BaseIO Unit := pure ()) :
    Cores.Served where
  enter
  pull _ _ _ _ := pure (.data .empty)
  closed
  cancel
  ready _ _ := pure ()
  tick := pure ()
  wakeAt := pure none
  stop

/-- The application whose every core serves what `make` makes. -/
def appOf (make : Cores.Place → IO Cores.Served) : Site where
  start _ _ := return { core := make }

/-- Every request's route waits off the core (`.call`), then answers `ok`. -/
def holdRouter : Router Unit String CoreCmd Unit Unit :=
  Router.of [SubRouter.mount (U := Unit) {
    name := "main"
    endpoints := [
      Endpoint.read "hold" (.catchAllGet .root) .anon
        (fun _ => do
          let _ ← HandlerM.call () 5000
          return Response.text "ok\n")
        (policy := some { csrf := false, securityHeaders := false }) ] }]

def answer (r : Except IO.Error Response) : Option (Nat × String) :=
  r.toOption.map fun resp => (resp.status, (String.fromUTF8? resp.body).getD "")

/-- A call for `true` ends committed at the first tick after `held` is resolved, and a call for
`false` ends at once, unknown. `calls` notes the calls made. -/
def backend (calls : IO.Ref (List Q)) (held : IO.Promise Unit) :
    Cores.Backend Unit String CoreCmd := {
  State := IO.Ref (List (Db.Outcome String A → BaseIO Unit))
  openCore := fun _ => IO.mkRef []
  driver := fun waiting => {
    query := fun _ _ _ _ _ => pure ()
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
  let server ← Http.serve (Site.serveBackend router (backend calls held))
      { port := 0, cores := 1, gate := { pending_max := 1, requestTimeout_ms := 5000 }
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
    let made ← calls.get
    return [
      ("cores: a call that ends at a later tick is answered with its result",
        answer (.ok first) == some (200, "7\n")),
      ("cores: a request the gate refuses is answered 503, and no call is made for it",
        refused.status == 503 && inFlight == 1 && made.take 2 == [true, false]),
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
  let server ← Http.serve (Site.serveBackend router (backend calls held))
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
  let server ← Http.serve (Site.serveBackend router (backend calls held))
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
  let failing : Cores.Backend Unit String CoreCmd := {
    State := Unit
    openCore := fun place => do
      if place.index == 1 then throw (IO.userError "no store on core 1")
      return ()
    driver := fun () => { query := fun _ _ _ _ _ => pure (), txn := fun _ _ _ _ => pure () }
  }
  let started ← (Http.serve (Site.serveBackend router failing) { port := 0, cores := 3 }).toBaseIO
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
    phase := ← IO.mkRef .serving, ops := ← Ops.new { accessLog := .off, metricsPath := some "/metrics" }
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
    let held ← a.feeds[0].held
    refused := refused && woke && held == 0 && closed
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
  let loggedAgain ← b.logged_ms.get
  let once := logged.isSome && loggedAgain == logged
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
  let busy : Cores.Backend Unit String CoreCmd := {
    State := (backend calls held).State
    openCore := (backend calls held).openCore
    driver := fun st =>
      let d := (backend calls held).driver st
      { d with txn := fun id m c onDone => do
          d.txn id m c onDone
          discard <| IO.wait held.result? }
  }
  let server ← Http.serve (Site.serveBackend router busy) { port := 0, cores := 1 }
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
      let shut ← (Std.Async.Async.race
        (do try return (← socket.recv? 16).isNone catch _ => return true)
        (do Std.Async.sleep 2000; return false)).block
      closed := closed && shut
    let connections ← server.connections
    return [
      ("cores: connections in a core's pipe when the server stops are closed, and the stop ends",
        piped && waits && ended.toBool && closed && connections == #[0]) ]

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
  let make : Cores.Place → IO Cores.Served := fun place =>
    return served fun id _ => place.answer (id, .text "ok")
  let work ← IO.asTask (prio := .dedicated) do
    let core ← Cores.start 0 1 { port := 0 } id make shared root reading none a.feeds[0].dealt a.feeds[0].left
      wake.toUInt32 (wake >>> 32).toUInt32 (← IO.mkRef 1)
    let socket ← (connect port).block
    discard <| wakeUntil a (return (← a.feeds[0].dealt.get) == 1)
    core.fed
    let serves := (← core.held.get) == 1
    core.shared.phase.set .stopping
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
  let make : Cores.Place → IO Cores.Served := fun _ =>
    return served (fun _ _ => pure ()) (cancel := fun id => cancelled.modify (id :: ·))
  let work ← IO.asTask (prio := .dedicated) do
    let core ← Cores.start 0 1 { port := 0 } id make shared root reading none a.feeds[0].dealt a.feeds[0].left
      wake.toUInt32 (wake >>> 32).toUInt32 (← IO.mkRef 1)
    let id ← core.enterPrepared { method := .get, path := ["held"] }
      fun id response => answers.modify ((id, response.status) :: ·)
    let pending ← core.pending.get
    let deadlineAt ← core.deadlineAt.get
    let waits := pending.contains id && deadlineAt.contains id
    core.shared.phase.set .stopping
    core.tick
    let pending ← core.pending.get
    let deadlineAt ← core.deadlineAt.get
    let deadlines ← core.deadlines.get
    let forgot := pending.isEmpty && deadlineAt.isEmpty && deadlines.nextDue?.isNone
    Loop.close core.loop
    Cores.releaseWake core.holders core.wake core.waker
    return (waits, forgot, (← answers.get) == [(id, 503)], (← cancelled.get) == [id])
  let result ← IO.wait work
  shut a reading
  return [
    ("cores: a core that stops answers the request behind its gate 503, cancels it, and its gate "
      ++ "waits on nothing and holds no deadline",
      result.toOption == some (true, true, true, true)) ]

/-- When a request times out at the gate (`504`), `Served.cancel` is invoked immediately so
in-flight backend work and per-request closures are cancelled/released without waiting for a late
backend reply. -/
def expiredCleanup : IO (List (String × Bool)) := do
  let expiredIds ← IO.mkRef (#[] : Array ReqId)
  let forwardedIds ← IO.mkRef (#[] : Array ReqId)
  let server ← Http.serve
      (appOf fun _ => return (served (fun id _ => forwardedIds.modify (·.push id))
        (cancel := fun id => expiredIds.modify (·.push id))))
      { port := 0, cores := 1, tick_ms := 20, gate := { requestTimeout_ms := 120 } }
  let port := server.port
  stopOnThrow server do
    let resp ← get port "slow"
    server.stop.block
    let fwd ← forwardedIds.get
    let exp ← expiredIds.get
    return [
      ("cores: gate expiry answers 504 and invokes Served.cancel with the expired ReqId",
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

/-- `Driver.cancel` fires immediately when `Gate` expires a request with `504` (#323). -/
def driverCancelOn504 : IO (List (String × Bool)) := do
  let cancelled ← IO.mkRef (#[] : Array ReqId)
  let called ← IO.mkRef (#[] : Array ReqId)
  let drvBackend : Cores.Backend Unit String CoreCmd := {
    State := Unit
    openCore := fun _ => pure ()
    driver := fun () => {
      query := fun _ _ _ _ _ => pure ()
      txn := fun id _ _ _ => called.modify (·.push id)
      cancel := fun id => cancelled.modify (·.push id)
    }
  }
  let server ← Http.serve (Site.serveBackend router drvBackend)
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

/-- `Running.inFlight` counts a route's work off the core and open SSE streams, and `Core.halt`
tells `Served.closed` before `Served.stop`. -/
def shutdownAndHaltOrder : IO (List (String × Bool)) := do
  let held ← IO.Promise.new
  let started ← IO.mkRef false
  let opts : RouterOptions Unit Unit := { call := fun () _ => do
    started.set true
    discard <| IO.wait held.result?
    return .answer () }
  let srvOff ← Http.serve (Site.serveBackend holdRouter (backend (← IO.mkRef []) held) opts)
    { port := 0, cores := 1, tick_ms := 20, offload_max := 2 }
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
  -- Core.halt closes open SSE streams (telling Served.closed) BEFORE Served.stop.
  let events ← IO.mkRef (#[] : Array String)
  let streamOpened ← IO.Promise.new
  let srvOrder ← Http.serve
    (appOf fun place => return (served
      (fun id _ => do
        place.answer (id, Response.stream 200 [("content-type", "text/event-stream")])
        streamOpened.resolve ())
      (closed := fun _ => events.modify (·.push "stream.close"))
      (stop := events.modify (·.push "served.stop"))))
    { port := 0, cores := 1, tick_ms := 20 }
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
    let stopIdx := evs.findIdx? (· == "served.stop")
    pure (inf ≥ 1 && match closeIdx, stopIdx with
      | some c, some s => c < s
      | _, _ => false)
  return [
    ("cores: Running.inFlight includes a route's work off the core", offInFlightOk),
    ("cores: Running.inFlight includes open SSE streams and Core.halt closes streams before Served.stop",
      orderOk) ]

/-- `ServerConfig.perCorePending_max`, `SO_REUSEPORT` multi-core serving, non-blocking `LogRing`
with `ServerConfig.logRing_max`, and offloaded `/metrics`. -/
def scalingReuseAndLogRing : IO (List (String × Bool)) := do
  let cfg64 : ServerConfig := { cores := 64 }
  let perCore64 := cfg64.perCorePending_max 64
  let perCoreSmall := ({ gate := { pending_max := 8 } } : ServerConfig).perCorePending_max 4
  let scalingOk := perCore64 ≥ cfg64.gateMinPerCore && perCore64 == 64 && perCoreSmall == 8
  -- SO_REUSEPORT multi-core serving (falls back to Acceptor if unsupported).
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
    ("cores: ServerConfig.perCorePending_max applies gateMinPerCore floor on 64-core boxes", scalingOk),
    ("cores: reusePort serves requests cleanly across multiple cores", reuseOk),
    ("cores: /metrics renders off the core loop and LogRing drains access logs bounded by ServerConfig.logRing_max",
      metricsOk && logsOk) ]

/-- A core's own listener (`reusePort`) says once that connections wait. More of them than one
wake accepts, come while the core was busy, are all accepted at its ticks, with no later
connection to say so. -/
def acceptBurst : IO (List (String × Bool)) := do
  let name := "cores: a burst past accepts_max on a core's own listener is all accepted with no later arrival"
  let slow : Cores.Backend Unit String CoreCmd := {
    State := Unit
    openCore := fun _ => pure ()
    driver := fun () => {
      query := fun _ _ _ _ _ => pure ()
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
  let server ← Http.serve (Site.serveBackend router (backend calls held))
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
    -- A leaked slot can make the listener refuse the metrics request itself.
    let metrics := answer (← (get port "metrics").toBaseIO)
    server.stop.block
    return [
      ("cores: a connection past connections_max on the cores' own listeners is closed, and counted",
        full && refused && metrics.any fun (status, page) =>
          status == 200 && LanesTests.Ops.valueOf page "lanes_http_connections_refused_total" == some 1),
      ("cores: a connection that closes leaves room on the cores' own listeners, which the next fills",
        left && refilled && closed) ]

/-- `Site.serve` serves pure, `.query`, modelled `.call`,
chunked `.stream`, and pull-based `O(1)`-RAM `.streamPull` routes, applying CORS/security headers
uniformly and recording real `Ops` access logs and metrics for HTTP and streams. -/
def appServeLive : IO (List (String × Bool)) := do
  let logged ← IO.mkRef (#[] : Array String)
  let sub : SubRouter Unit String (fun α => Unit → α) Unit Unit String String := {
    name := "sub"
    prefixSegs := []
    auth := { origin := some "https://eff.example" }
    cors := some { origins := .allowList ["https://eff.example"] }
    endpoints := [
      Endpoint.read "ping" (.get (.seg "ping")) .anon (fun _ => return Response.text "pong\n")
        (policy := some { csrf := false, securityHeaders := false }),
      Endpoint.read "item" (.get (.seg "item")) .anon (fun _ => do
          match ← HandlerM.query (pure "from-query") with
          | .ok s => return Response.text (s ++ "\n")
          | .error e => return Response.text e 400)
        (policy := some { csrf := false, securityHeaders := false }),
      Endpoint.read "ext" (.get (.seg "ext")) .anon (fun _ => do
          let v ← match ← HandlerM.call "from-ext\n" 5000 with
            | .answer s => pure s
            | .unknown => pure "err\n"
          return Response.text v)
        (policy := some { csrf := false, securityHeaders := false }),
      Endpoint.read "stream" (.get (.seg "stream")) .anon (fun _ =>
          return (RouteResult.stream 200 [("content-type", "text/html; charset=utf-8")]
            ["part1-".toUTF8, "part2".toUTF8] : RouteResult Unit String Db.NoCmd String String))
        (policy := some { csrf := false, securityHeaders := true }),
      Endpoint.read "pull" (.get (.seg "pull")) .anon (policy := some { csrf := false, securityHeaders := true })
        fun _ =>
          return (RouteResult.streamPull 200 [("content-type", "text/html; charset=utf-8")] {
            State := Nat
            init := 0
            step := fun n =>
              if n < 3 then
                .call s!"c{n}-" 5000 fun
                  | .answer s => .yield s.toUTF8 (n + 1)
                  | .unknown => .done
              else .done } : RouteResult Unit String Db.NoCmd String String) ]
  }
  let effRouter : Router Unit String (fun α => Unit → α) String String :=
    Router.of [sub.mount]
  let backend : Cores.Backend Unit String (fun α => Unit → α) := {
    State := Unit
    openCore := fun _ => pure ()
    driver := fun () => {
      query := fun _ _ m q onDone =>
        match q.runQuery m () with
        | .ok a => onDone (.ok a)
        | .error e => onDone (.aborted e)
      txn := fun _ _ c onDone => onDone (.ok (c ())) } }
  let server ← Http.serve (.serveBackend effRouter backend
      { call := fun s _ => pure (.answer s) }) {
    port := 0, cores := 1
    ops := { metricsPath := some "/metrics"
             accessLog := .call fun line => logged.modify (·.push line) } }
  let port := server.port
  stopOnThrow server do
    let rPing ← get port "ping"
    let rItem ← get port "item"
    let rExt ← get port "ext"
    let rStream ← Client.fetch port { method := .get, path := ["stream"], headers := [("origin", "https://eff.example")] }
    let rPull ← Client.fetch port { method := .get, path := ["pull"], headers := [("origin", "https://eff.example")] }
    let m ← get port "metrics"
    server.stop.block
    let ls ← logged.get
    let hasStreamLog := ls.any fun l => (l.splitOn "/stream").length > 1
    let mBody := (String.fromUTF8? m.body).getD ""
    return [
      ("Site.serve: serves pure, query, call, chunked & O(1)-RAM pull stream",
        rPing.status == 200 && String.fromUTF8? rPing.body == some "pong\n"
          && rItem.status == 200 && String.fromUTF8? rItem.body == some "from-query\n"
          && rExt.status == 200 && String.fromUTF8? rExt.body == some "from-ext\n"
          && rStream.status == 200 && String.fromUTF8? rStream.body == some "part1-part2"
          && rPull.status == 200 && String.fromUTF8? rPull.body == some "c0-c1-c2-"),
      ("Site.serve: production .stream and .streamPull apply CORS and security headers matching Loopback",
        rStream.header? "access-control-allow-origin" == some "https://eff.example"
          && (rStream.header? "x-content-type-options").isSome
          && rPull.header? "access-control-allow-origin" == some "https://eff.example"
          && (rPull.header? "x-content-type-options").isSome),
      ("Site.serve: Ops.front records access logs and metrics for HTTP and streams",
        hasStreamLog && (mBody.splitOn "lanes_http_requests_total").length > 1) ]

open PublicSnapshot in
private def snapshotWindow (windowMs expected : Nat) : IO Bool := do
  let cache ← Std.Mutex.new ({} : Cache)
  let key : Key := ("sample", ["sample"])
  let claim := fun now => acquire cache key (pure now) windowMs
  let .refresh generation ← claim 42 | return false
  let .wait ticket ← claim (41 + expected) | return false
  complete cache key generation (some (.text "ok" 200))
  let .hit _ ← claim (41 + expected) | return false
  let .ready _ ← poll cache key ticket (pure (41 + expected)) | return false
  let .lost ← poll cache key ticket (pure (42 + expected)) | return false
  let .refresh _ ← claim (42 + expected) | return false
  return true

open PublicSnapshot in
private def snapshotGenerations : IO Bool := do
  let cache ← Std.Mutex.new ({} : Cache)
  let key : Key := ("sample", ["sample"])
  let claim := acquire cache key (pure 42)
  let .refresh first ← claim | return false
  let waiter ← BaseIO.asTask claim (prio := .dedicated)
  let .wait ticket := waiter.get | return false
  let .pending ← poll cache key ticket (pure 42) | return false
  complete cache key first none
  let .refresh second ← claim | return false
  let .wait fresh ← claim | return false
  complete cache key first (some (.text "old" 200))
  complete cache key second (some (.text "new" 200))
  let .lost ← poll cache key ticket (pure 42) | return false
  let .ready hit ← poll cache key fresh (pure 1041) | return false
  let .lost ← poll cache key fresh (pure 1042) | return false
  let .refresh _ ← acquire cache key (pure 1042) | return false
  return first != second && hit.body == "new".toUTF8

/-- Hold the actual query until requests have entered both cores. Exactly the
leader reaches the store. The other clients receive the sampled response. -/
private def snapshotAcrossCores : IO Bool := do
  let total := 8
  let entered ← Std.Mutex.new (#[] : Array Nat)
  let queries ← Std.Mutex.new 0
  let release : IO.Promise Unit ← IO.Promise.new
  let db : Cores.Backend Unit String Db.NoCmd := {
    State := IO.Ref (Option (BaseIO Unit))
    openCore := fun _ => IO.mkRef none
    driver := fun pending => {
      query := fun _ _ m q done => do
        queries.atomically (modify (· + 1))
        if (← pending.get).isSome then done (.failed .unavailable)
        else pending.set (some (match q.runQuery m () with
          | .ok a => done (.ok a)
          | .error e => done (.aborted e)))
      txn := fun _ _ c _ => nomatch c
      tick := do
        if ← release.isResolved then
          if let some finish ← pending.swap none then finish } }
  let routes : Router Unit String Db.NoCmd := Router.of [SubRouter.mount (U := Unit) {
    name := "group", prefixSegs := ["v1"]
    endpoints := [.read "sample" (.get (.seg "sample")) .anon
      (policy := some { cache := some (.publicFor 1) }) fun _ => do
        let text ← HandlerM.total (pure "shared" : Db.QueryM Unit Empty String)
        return Response.text text] }]
  let site := Site.serveBackend routes db
    { publicSnapshots := [{ endpoint := "sample", windowMs := 5000 }] }
  let counted : Site := { start := fun cfg wake => do
    let app ← site.start cfg wake
    return { app with core := fun place => do
      let core ← app.core place
      return { core with enter := fun id req => do
        core.enter id req
        let received ← entered.atomically (modifyGet fun xs => (xs.size + 1, xs.push place.index))
        if received == total then release.resolve () } } }
  let server ← Http.serve counted
    { port := 0, cores := 2, reusePort := false, gate := { requestTimeout_ms := 8000 } }
  try
    let clients ← (List.range total).mapM fun _ => IO.asTask (prio := .dedicated)
      (Client.fetch server.port { method := .get, path := ["v1", "sample"] })
    let replies := clients.filterMap fun task => task.get.toOption
    let cores ← entered.atomically (getThe (Array Nat))
    let calls ← queries.atomically (getThe Nat)
    return calls == 1 && cores.contains 0 && cores.contains 1 && replies.length == total &&
      replies.all (fun r => r.status == 200 && r.body == "shared".toUTF8) &&
      (replies.filter fun r => r.header? "cache-control" == some "no-store").length == total - 1
  finally
    unless ← release.isResolved do release.resolve ()
    server.stop.block

/-- Live regressions for Track F2:
1. `Request.peerAddr` is populated on real TCP (`127.0.0.1`) and IP `RateLimit` fires on `.pure`
   routes mounted under a `SubRouter`.
2. `lanes_loop_close(0)` never closes stdin.
3. On-loop `Site.serve` with `Memory.Database.store` runs DB `.query` and `.txn`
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
  let rlSub : SubRouter Db.Sql.Schema String (Db.TxnM Db.Sql.Schema String) Unit := {
    name := "rl"
    prefixSegs := ["rl"]
    rateLimit := some {
      config := { bucket := { count := 2, period_ms := 60000, burst := 2 }, keys_max := 16, sweep_ms := 60000 }
      keyOf := fun info _ => info.clientIp.map Ip.print }
    endpoints := [
      Endpoint.read "peer" (.get (.seg "peer")) .anon
        (fun r => return Response.text (r.request.peerAddr.map Ip.print |>.getD "none"))
        (policy := some { csrf := false, securityHeaders := false })
    ]
  }
  -- 3. On-loop Memory.Database.store with offload_max := 0
  let kvTbl : Db.Sql.Table :=
    { name := "f2_kv", key := 1
      columns := [{ name := "id", ty := .int }, { name := "val", ty := .text }] }
  let mem ← Db.Memory.Database.new (begin := some ⟨0, by decide⟩)
  discard <| mem.declareSchema [kvTbl]
  let putKv (k : Int64) (v : String) : Db.TxnM Db.Sql.Schema String Bool :=
    Db.DbM.write rfl (.vacuous {
      sql := .upsert kvTbl [.int k, .text v]
      decode := fun | .bool b => .ok b | _ => .error "expected bool"
      eval := fun s => (true, s) }) .pure
  let getKv (k : Int64) : Db.QueryM Db.Sql.Schema String (Option (Int64 × String)) :=
    Db.DbM.read (.vacuous {
      sql := .get kvTbl [.int k]
      decode := fun
        | .row (some [.int k, .text v]) => .ok (some (k, v))
        | .row _ => .ok none
        | _ => .error "expected row"
      eval := fun _ => none }) .pure
  let dbSub : SubRouter Db.Sql.Schema String (Db.TxnM Db.Sql.Schema String) Unit := {
    name := "db"
    endpoints := [
      Endpoint.read "sample" (.get (.seg "sample")) .anon
        (policy := some { securityHeaders := false, cache := some (.publicFor 1) }) fun _ => do
          match ← HandlerM.query (getKv 7) with
          | .ok v => return Response.text (v.map (·.2) |>.getD "missing")
          | .error e => return Response.text e 400,
      Endpoint.write "put" (.post ("kv" /> .int64)) .anon (policy := some { csrf := false, securityHeaders := false })
        fun r => do
          let body := r.request.text?.getD ""
          match ← HandlerM.cmd (putKv r.captures body) with
          | .ok _ => return Response.text "stored" 201
          | .error e => return Response.text e 400,
      Endpoint.read "get" (.get ("kv" /> .int64)) .anon (policy := some { csrf := false, securityHeaders := false })
        fun r => do
          match ← HandlerM.query (getKv r.captures) with
          | .ok v => return Response.text (v.map (·.2) |>.getD "missing")
          | .error e => return Response.text e 400
    ]
  }
  let router : Router Db.Sql.Schema String (Db.TxnM Db.Sql.Schema String) :=
    Router.of [rlSub.mount, dbSub.mount]
  let server ← Http.serve (Site.serve router (mem.store Db.Sql.Schema String) id
    (opts := { publicSnapshots := [{ endpoint := "sample", windowMs := 500 }] }))
    { port := 0, cores := 1, offload_max := 0 }
  let port := server.port
  stopOnThrow server do
    let p1 ← Client.fetch port { method := .get, path := ["rl", "peer"] }
    let p2 ← Client.fetch port { method := .get, path := ["rl", "peer"] }
    let p3 ← Client.fetch port { method := .get, path := ["rl", "peer"] }
    let wRes ← Client.fetch port { method := .post, path := ["kv", "7"], body := "on-loop".toUTF8 }
    let rRes ← Client.fetch port { method := .get, path := ["kv", "7"] }
    let initial ← get port "sample"
    let update ← Client.fetch port { method := .post, path := ["kv", "7"], body := "new".toUTF8 }
    let hit ← get port "sample"
    let bypass ← Client.fetch port { method := .get, path := ["sample"], headers := [("cache-control", "no-cache")] }
    let cookie ← Client.fetch port { method := .get, path := ["sample"], headers := [("cookie", "x=y")] }
    let conditional ← Client.fetch port
      { method := .get, path := ["sample"], headers := [("if-none-match", (initial.header? "etag").getD "")] }
    IO.sleep 650
    let expired ← get port "sample"
    server.stop.block
    return [
      ("Site.serve: eight simultaneous requests on two cores share one query", ← snapshotAcrossCores),
      ("Site.serve: snapshot windows bound both hits and waiters from query start",
        ← [(0, 1), (1, 1), (2500, 2500), (5000, 5000), (5001, 5000)].allM
          fun (windowMs, expected) => snapshotWindow windowMs expected),
      ("Site.serve: concurrent waiters cannot cross failed refreshes in one clock tick", ← snapshotGenerations),
      ("Site.serve: public snapshot expires, credentials and explicit reloads bypass it",
        update.status == 201 && initial.body == "on-loop".toUTF8 && hit.body == initial.body
        && hit.header? "cache-control" == some "no-store" && bypass.body == "new".toUTF8
        && cookie.body == bypass.body && expired.body == bypass.body),
      ("Site.serve: a conditional request bypasses the public snapshot and is revalidated on its own",
        conditional.status == 200 && conditional.body == bypass.body
          && conditional.header? "etag" == some (Static.etagOf bypass.body)),
      ("loop: lanes_loop_close(0) guards stdin from accidental closure", stdinAlive),
      ("cores: Request.peerAddr is populated on real TCP and SubRouter.rateLimit triggers 429 on .pure routes",
        p1.status == 200 && String.fromUTF8? p1.body == some "127.0.0.1"
          && p2.status == 200
          && p3.status == 429),
      ("Site.serve: on-loop Site.serveBackend runs DB .query/.txn with Memory.Database.store and offload_max := 0",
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

/-- Live 4-core regression test for cross-core 64-shard rate limiting (#1316): a per-IP limit of
`burst := 3, count := 1, period_ms := 200` on `cores := 4` allows all 3 rapid requests (not 1),
refuses the 4th immediately with 429 across cores, and refills after ~250ms (not 800ms). -/
def shardedRateLimitMultiCore : IO (List (String × Bool)) := do
  let rl : RateLimitPolicy := {
    config := { bucket := { burst := 3, count := 1, period_ms := 200 }, keys_max := 256, sweep_ms := 60000 }
    keyOf := fun info _ => info.clientIp.map Ip.print }
  let sub : SubRouter Db.Sql.Schema String (Db.TxnM Db.Sql.Schema String) Unit := {
    name := "sharded"
    endpoints := [
      Endpoint.read "ping" (.get (.seg "ping")) .anon
        (fun _ => return Response.text "ok")
        (policy := some { csrf := false, securityHeaders := false })
    ]
  }
  let mem ← Db.Memory.Database.new (begin := some ⟨0, by decide⟩)
  let router : Router Db.Sql.Schema String (Db.TxnM Db.Sql.Schema String) :=
    Router.of [sub.mount] (rateLimit := some rl)
  let server ← Http.serve (Site.serve router (mem.store Db.Sql.Schema String) id)
    { port := 0, cores := 4, offload_max := 0 }
  let port := server.port
  stopOnThrow server do
    let r1 ← Client.fetch port { method := .get, path := ["ping"] }
    let r2 ← Client.fetch port { method := .get, path := ["ping"] }
    let r3 ← Client.fetch port { method := .get, path := ["ping"] }
    let r4 ← Client.fetch port { method := .get, path := ["ping"] }
    IO.sleep 250
    let r5 ← Client.fetch port { method := .get, path := ["ping"] }
    server.stop.block
    return [
      ("cores: 4-core sharded rate limit preserves exact burst=3, enforces shared 429 on 4th, and refills at period_ms=200 (#1316)",
        r1.status == 200 && r2.status == 200 && r3.status == 200
          && r4.status == 429
          && r5.status == 200) ]

def live : IO (List (String × Bool)) :=
  return loopEventBounds ++ linearCopiesChecks ++ (← loopEdgeCases) ++ (← gated) ++ (← spread)
    ++ (← arrival) ++ (← fullPipe) ++ (← stopPiped) ++ (← unaccepted) ++ (← haltedCore) ++ (← haltedGate)
    ++ (← expiredCleanup) ++ (← placed) ++ (← unstarted)
    ++ (← driverCancelOn504) ++ (← shutdownAndHaltOrder) ++ (← scalingReuseAndLogRing)
    ++ (← acceptBurst) ++ (← ownListenersBound) ++ (← appServeLive) ++ (← f2LiveRegressions)
    ++ (← shardedRateLimitMultiCore)

end LanesTests.CoresLive
