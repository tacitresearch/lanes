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

def renderResult : Db.Result A → Response
  | .committed a => .text s!"{a}\n"
  | .failed _ => .text "failed\n" 503
  | .unknown => .text "unknown\n" 504

def router : Router Unit Q A :=
  { endpoints := [
      Endpoint.txnRaw (.get (.seg "commit")) (fun () _ => .ok (true, renderResult))
        (policy := { csrf := false, securityHeaders := false }),
      Endpoint.txnRaw (.get (.seg "abort")) (fun () _ => .ok (false, renderResult))
        (policy := { csrf := false, securityHeaders := false })] }

def answer (r : Except IO.Error Response) : Option (Nat × String) :=
  r.toOption.map fun resp => (resp.status, (String.fromUTF8? resp.body).getD "")

/-- A call for `true` ends committed at the first tick after `held` is resolved, and a call for
`false` ends at once, unknown. `calls` notes the calls made. -/
def backend (calls : IO.Ref (List Q)) (held : IO.Promise Unit) : Cores.Backend Q A := fun seat => do
  let waiting ← IO.mkRef ([] : List (Db.Call Q))
  return {
    call := fun c => do
      calls.modify (· ++ [c.request])
      if c.request then waiting.modify (c :: ·)
      else seat.reply { id := c.id, result := .unknown }
    ready := fun _ _ => pure ()
    tick := do
      if ← held.isResolved then
        for c in ← waiting.modifyGet fun w => (w, []) do
          seat.reply { id := c.id, result := .committed 7 }
    wakeAt := pure none
    stop := pure () }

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
  let server ← Http.serve (.routerBackend router (backend calls held))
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
  let server ← Http.serve (.routerBackend router (backend calls held))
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
  let server ← Http.serve (.routerBackend router (backend calls held))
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
  let failing : Cores.Backend Q A := fun seat => do
    if seat.index == 1 then throw (IO.userError "no store on core 1")
    return { call := fun _ => pure (), ready := fun _ _ => pure (), tick := pure ()
             wakeAt := pure none, stop := pure () }
  let started ← (Http.serve (.routerBackend router failing) { port := 0, cores := 3 }).toBaseIO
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
  let busy : Cores.Backend Q A := fun seat => do
    let store ← backend calls held seat
    return { store with call := fun c => do
      store.call c
      discard <| IO.wait held.result? }
  let server ← Http.serve (.routerBackend router busy) { port := 0, cores := 1 }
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
      offloaded := ← IO.mkRef 0, jobs := ← Cores.JobQueue.new 1 1 }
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
    let core ← Cores.start 0 1 { port := 0 } { decode := fun _ _ => .error (.text "ok") } none make shared root reading a.feeds[0].left none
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
    Cores.Core.release core.holders core.wake core.waker
    return (serves, closes)
  let result ← IO.wait work
  shut a reading
  return [
    ("cores: a core that has seen the stop closes a connection it finds in its pipe",
      result.toOption == some (true, true)) ]

/-- When a request times out at the gate (`504`), `Behind.onExpire` is invoked immediately so
per-request closures are released without waiting for a late backend reply. -/
def expiredCleanup : IO (List (String × Bool)) := do
  let expiredIds ← IO.mkRef (#[] : Array ReqId)
  let forwardedIds ← IO.mkRef (#[] : Array ReqId)
  let server ← Http.serveDispatch (α := ReqId) { decode := fun id _ => .ok id }
      (fun _ => return fun _ => return {
        forward := fun id => do forwardedIds.modify (·.push id); return true
        ready := fun _ _ => pure ()
        turn := pure false
        tick := pure ()
        wakeAt := pure none
        stop := pure ()
        onExpire := fun id => expiredIds.modify (·.push id) })
      { port := 0, cores := 1, tick_ms := 20, gate := { requestTimeout_ms := 120 } }
  let port := server.port
  stopOnThrow server do
    let resp ← get port "slow"
    server.stop.block
    let fwd ← forwardedIds.get
    let exp ← expiredIds.get
    return [
      ("cores: gate expiry answers 504 and invokes Behind.onExpire with the expired ReqId",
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

def live : IO (List (String × Bool)) :=
  return loopEventBounds ++ (← loopEdgeCases) ++ (← gated) ++ (← spread) ++ (← arrival) ++ (← fullPipe) ++ (← stopPiped) ++ (← unaccepted) ++ (← haltedCore) ++ (← expiredCleanup) ++ (← placed) ++ (← unstarted)

end LanesTests.CoresLive
