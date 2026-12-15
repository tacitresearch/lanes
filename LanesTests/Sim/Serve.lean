/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.IO.Cores
public import LanesTests.Sim.Loop

/-!
Deterministic serving-path simulation tests (`LanesTests.Sim.Serve`):
Drives the real `Acceptor` and `Cores.Core` event-loop code (`stepOnce`) over `SimWorld` on a
single thread with a seeded PRNG, virtual clock, POSIX-faithful bounded FD recycling, edge-triggered
readiness, and manual offload stepping.

Covers all 6 serving-path items previously untested in `TRUST.md`:
1. `write_ms` timeout on a stalled client (and immediate close without extra linger, verifying `Core.broke`
   and `waiting_ms : Option Nat` at `now = 0`).
2. `linger_ms` half-close: (a) trailing bytes + FIN before `linger_ms`, (b) silent client past `linger_ms`.
3. Socket still readable after 16 reads in a turn (`rounds == 16` → `core.again` → `replayAgain`).
4. Delayed answer for an earlier generation of a recycled FD (`ConnHandle` generation mismatch).
5. `EMFILE` (`maxFds` exhaustion → `Loop.unaccepted` → recovery) and full feed pipe refusal.
6. Multi-core seeded swarm chaos across 30 deterministic seeds verifying global invariants every step
   and zero FD leaks on clean stop.
-/

public section

namespace LanesTests.Sim.Serve

open Lanes Lanes.Http Lanes.Runtime

/-- Parse all complete HTTP/1.1 responses (with `Content-Length`) from a raw client byte stream,
returning `(status, body)` pairs. -/
private def parseResponses (raw : ByteArray) : Array (Nat × String) := Id.run do
  let s := String.fromUTF8! raw
  let mut out : Array (Nat × String) := #[]
  let mut rest := s
  for _ in [0:128] do
    if rest.isEmpty then break
    let parts := rest.splitOn "\r\n\r\n"
    if parts.length < 2 then break
    let head := parts.head!
    let afterHead := String.intercalate "\r\n\r\n" parts.tail!
    let lines := head.splitOn "\r\n"
    let statusLine := lines.headD ""
    let statusTokens := statusLine.splitOn " "
    let status := (statusTokens[1]?.bind String.toNat?).getD 0
    let mut contentLen := 0
    for line in lines.tailD [] do
      let lower := line.toLower
      if lower.startsWith "content-length:" then
        let val := (line.drop 15).trimAscii.toString
        contentLen := val.toNat?.getD 0
    if afterHead.utf8ByteSize < contentLen then break
    let body := String.fromUTF8! (afterHead.toUTF8.extract 0 contentLen)
    let remBytes := afterHead.toUTF8.extract contentLen afterHead.toUTF8.size
    out := out.push (status, body)
    rest := String.fromUTF8! remBytes
  return out

private def reqBytes (path : String) (close : Bool := false) : ByteArray :=
  let connHdr := if close then "Connection: close\r\n" else ""
  s!"GET {path} HTTP/1.1\r\nHost: sim\r\n{connHdr}\r\n".toUTF8

/-- State of one simulated core actor. -/
private structure CoreActor where
  core : Cores.Core
  events : ByteArray := ByteArray.emptyWithCapacity 2048
  tickAt : Nat := 0
  «done» : Bool := false

/-- State of a simulated multi-core server on `SimWorld`. -/
private structure SimServer (numCores : Nat) where
  world : IO.Ref SimWorld
  net : Loop.Ops
  config : ServerConfig
  listener : UInt32
  shared : Cores.Shared
  root : Ops
  acceptor : Acceptor numCores
  accEvents : IO.Ref ByteArray
  accMore : IO.Ref Bool
  accDone : IO.Ref Bool
  actors : Array (IO.Ref CoreActor)
  wakes : Array (UInt32 × UInt32)
  holders : Array (IO.Ref Nat)
  violation : IO.Ref (Option String)

private def SimServer.recordViolation {n : Nat} (srv : SimServer n) (msg : String) : BaseIO Unit :=
  srv.violation.modify fun prev => prev <|> some msg

/-- Check all global serving-path invariants on every step. -/
private def SimServer.checkInvariants {n : Nat} (srv : SimServer n) (ctx : String) : BaseIO Unit := do
  let w ← srv.world.get
  if w.openFds > w.cfg.maxFds then
    srv.recordViolation s!"{ctx}: openFds ({w.openFds}) > maxFds ({w.cfg.maxFds})"
  let mut totalHeld := 0
  for i in [0:n] do
    if h : i < srv.shared.feeds.size then
      let feed := srv.shared.feeds[i]
      let left ← feed.left.get
      let dealt ← feed.dealt.get
      if left > dealt then
        srv.recordViolation s!"{ctx}: core {i} left ({left}) > dealt ({dealt})"
      totalHeld := totalHeld + Acceptor.held dealt left
  if totalHeld > srv.config.connections_max then
    srv.recordViolation s!"{ctx}: totalHeld ({totalHeld}) > connections_max ({srv.config.connections_max})"

private def SimServer.start (numCores : Nat) (simCfg : SimConfig) (srvCfg : ServerConfig)
    (make : Cores.Place → IO Cores.Served) (feedPipeCap : Option Nat := none) :
    IO (SimServer numCores) := do
  let world ← SimWorld.new simCfg
  let net := SimWorld.ops world
  let feedCap := feedPipeCap.getD simCfg.defaultPipeCap
  let mut feedPairs : Array (UInt32 × UInt32) := #[]
  let mut wakePairs : Array (UInt32 × UInt32) := #[]
  for _ in [0:numCores] do
    let fp ← SimWorld.createPipeWithCap world feedCap
    if fp == Loop.broken then throw (IO.userError "sim: failed to allocate feed pipe")
    feedPairs := feedPairs.push (fp.toUInt32, (fp >>> 32).toUInt32)
  for _ in [0:numCores] do
    let wp ← net.pipe
    if wp == Loop.broken then throw (IO.userError "sim: failed to allocate wake pipe")
    wakePairs := wakePairs.push (wp.toUInt32, (wp >>> 32).toUInt32)
  let streamWakes ← (Array.range numCores).mapM fun _ => IO.mkRef (∅ : Std.HashSet ReqId)
  let holders ← wakePairs.mapM fun _ => IO.mkRef 2
  let wakeFns := (wakePairs.zip holders).map fun ((wake, waker), held) => do
    if ← held.modifyGet fun k => if k > 0 then (true, k + 1) else (false, 0) then
      discard <| net.give waker 0
      Cores.releaseWake held wake waker net
  let ends : Vector (Cores.Feed × UInt32) numCores ← (Vector.range numCores).mapM fun c => do
    let (rfd, wfd) := feedPairs[c]!
    return ({ pipe := wfd, dealt := ← IO.mkRef 0, left := ← IO.mkRef 0 }, rfd)
  let feeds := ends.map (·.1)
  let shared : Cores.Shared := {
    phase := ← IO.mkRef .serving
    feeds := feeds.toArray
    inflight := ← (Array.range numCores).mapM fun _ => IO.mkRef 0
    offloaded := ← IO.mkRef 0
    jobs := ← Cores.JobQueue.newManual (max 1 srvCfg.offload_max)
    streamWakes
    streamWakesLimit := max 64 srvCfg.connections_max
    wakes := wakeFns
    reuseConns := ← IO.mkRef {}
  }
  let root ← Ops.new srvCfg.ops
  let acceptorOps ← root.part
  let mut actors : Array (IO.Ref CoreActor) := #[]
  for idx in [0:numCores] do
    if h : idx < numCores then
      let (feed, feedRead) := ends[idx]
      let (wake, waker) := wakePairs[idx]!
      if hh : idx < holders.size then
        let held := holders[idx]
        let core ← Cores.start idx numCores srvCfg id make shared root feedRead none
          feed.dealt feed.left wake waker held net
        actors := actors.push (← IO.mkRef { core })
  let accLoop ← net.new
  let listener ← SimWorld.createListener world
  if accLoop == Loop.failed || listener == Loop.failed then
    throw (IO.userError "sim: failed to allocate acceptor loop/listener")
  unless ← net.add accLoop listener do
    throw (IO.userError "sim: failed to add listener to acceptor loop")
  let acceptor : Acceptor numCores := {
    loop := accLoop
    listener
    connections_max := srvCfg.connections_max
    tick_ms := srvCfg.tick_ms
    feeds
    phase := shared.phase
    ops := acceptorOps
    logged_ms := ← IO.mkRef none
    log := { sink := .off }
    accepts_max := srvCfg.accepts_max
    net
  }
  return {
    world, net, config := srvCfg, listener, shared, root, acceptor
    accEvents := ← IO.mkRef (ByteArray.emptyWithCapacity 2048)
    accMore := ← IO.mkRef false
    accDone := ← IO.mkRef false
    actors, wakes := wakePairs, holders
    violation := ← IO.mkRef none
  }

private def SimServer.stepAcceptor {n : Nat} (srv : SimServer n) : BaseIO Unit := do
  if ← srv.accDone.get then return
  let ev ← srv.accEvents.get
  let more ← srv.accMore.get
  match ← srv.acceptor.stepOnce ev more with
  | .again ev' more' =>
    srv.accEvents.set ev'
    srv.accMore.set more'
  | .stop =>
    srv.acceptor.finish
    srv.accDone.set true

private def SimServer.stepCore {n : Nat} (srv : SimServer n) (idx : Nat) : BaseIO Unit := do
  let some actorRef := srv.actors[idx]? | return
  let st ← actorRef.get
  if st.done then return
  match ← st.core.stepOnce st.events st.tickAt with
  | .again ev' nextTick =>
    actorRef.set { st with events := ev', tickAt := nextTick }
  | .stop =>
    actorRef.set { st with «done» := true }
    srv.net.close st.core.loop
    Cores.releaseWake st.core.holders st.core.wake st.core.waker srv.net
    srv.net.close st.core.feed

private def SimServer.stepOffload {n : Nat} (srv : SimServer n) : BaseIO Bool :=
  Cores.stepOffloadJob srv.shared.phase srv.shared.jobs srv.net

/-- Step acceptor, all cores (in seeded order), and one offload job, checking invariants after each. -/
private def SimServer.stepRound {n : Nat} (srv : SimServer n) (tag : String) : BaseIO Unit := do
  let mut order : Array Nat := Array.range (n + 2)
  let (shuffled, _) ← srv.world.modifyGet fun w =>
    let (s, rng) := w.rng.shuffle order
    ((s, ()), { w with rng })
  order := shuffled
  for who in order do
    if who == 0 then
      srv.stepAcceptor
    else if who == 1 then
      discard <| srv.stepOffload
    else
      srv.stepCore (who - 2)
    srv.checkInvariants tag

private def SimServer.allCoresDone {n : Nat} (srv : SimServer n) : BaseIO Bool := do
  for a in srv.actors do
    if !(← a.get).done then return false
  return true

/-- Advance virtual clock by `ms` if no pending epoll events exist, or unconditionally if `force`. -/
private def SimServer.advanceIfIdle {n : Nat} (srv : SimServer n) (stepMs : Nat)
    (force : Bool := false) : BaseIO Unit := do
  if force then
    SimWorld.advanceMs srv.world stepMs
  else if !(← SimWorld.hasPendingEvents srv.world) then
    SimWorld.advanceMs srv.world stepMs

/-- Cleanly stop the simulated server and verify zero leaked FDs (`openFds == 0`). -/
private def SimServer.stopAndVerifyClean {n : Nat} (srv : SimServer n) (tag : String) :
    BaseIO Bool := do
  srv.shared.phase.set .stopping
  for wake in srv.shared.wakes do wake
  for _ in [0:400] do
    srv.stepRound s!"{tag}/stop"
    let accDone ← srv.accDone.get
    let coresDone ← srv.allCoresDone
    if accDone && coresDone then break
    srv.advanceIfIdle (max 1 srv.config.tick_ms)
  -- Drain any remaining queued offload jobs so they release their wake pipe holders.
  for _ in [0:200] do
    unless ← srv.stepOffload do break
  -- Server releases its own holder reference on every wake pipe (matching `Cores.serve`'s `release`).
  for (wake, waker) in srv.wakes, held in srv.holders do
    Cores.releaseWake held wake waker srv.net
  Cores.close srv.shared
  srv.checkInvariants s!"{tag}/post-stop"
  let w ← srv.world.get
  if w.openFds != 0 then
    srv.recordViolation s!"{tag}: FD leak after stop: openFds = {w.openFds}"
  let vio ← srv.violation.get
  let accDone ← srv.accDone.get
  let coresDone ← srv.allCoresDone
  return vio.isNone && accDone && coresDone && w.openFds == 0

private def simpleServed (handle : Request → Response) : Cores.Place → IO Cores.Served :=
  fun place => return {
    enter := fun id req => place.answer (id, handle req)
    pull := fun _ _ _ _ => pure .cut
    closed := fun _ => pure ()
    cancel := fun _ => pure ()
    ready := fun _ _ => pure ()
    tick := pure ()
    wakeAt := pure none
    stop := pure ()
  }

/-! ## Targeted Tests for the 6 TRUST.md Gaps + Bug Fixes -/

/-- Test 1: Stalled client triggers `write_ms` timeout starting from `now = 0` (Bug 2) and closes
immediately without entering `linger_ms` or calling `shutdown` (Bug 1). -/
def testWriteMsTimeout : IO (String × Bool) := do
  let bigBody := String.ofList (List.replicate 256 'A')
  let srvCfg : ServerConfig := {
    connections_max := 8, tick_ms := 10, write_ms := 50, linger_ms := 500
  }
  let simCfg : SimConfig := {
    seed := 101, maxFds := 32, defaultSendBufCap := 16, initialNowMs := 0
  }
  let srv ← SimServer.start 1 simCfg srvCfg (simpleServed fun _ => .text bigBody)
  let cid ← SimWorld.clientConnect srv.world srv.listener (sendBufCap := some 16)
  SimWorld.clientSend srv.world cid (reqBytes "/big")
  -- Drive at now = 0 so server writes 16 bytes, buffers the rest, and arms `waiting_ms := some 0`.
  for _ in [0:6] do
    srv.stepRound "write_ms/init"
  let cBefore := (← SimWorld.getConn srv.world cid).get!
  let bufferedBefore := !cBefore.serverClosed && cBefore.sendBuf.size == 16
  -- Advance past `write_ms` (50ms) but well before `write_ms + linger_ms` (550ms).
  for _ in [0:10] do
    SimWorld.advanceMs srv.world 10
    srv.stepRound "write_ms/tick"
    if ((← SimWorld.getConn srv.world cid).map (·.serverClosed)).getD false then break
  let cAfter := (← SimWorld.getConn srv.world cid).get!
  let closedPromptly := cAfter.serverClosed &&
    cAfter.closedAtMs.any (fun t => 50 ≤ t && t < 150) &&
    cAfter.shutdownCount == 0
  let clean ← srv.stopAndVerifyClean "write_ms"
  return ("sim: write_ms timeout at now=0 breaks and closes immediately without extra linger",
    bufferedBefore && closedPromptly && clean)

/-- Test 2: `linger_ms` half-close:
(a) client sends trailing bytes + FIN before `linger_ms` → clean close before `linger_ms`;
(b) silent client never sends FIN → closed on tick once `linger_ms` elapses. -/
def testLingerMs : IO (String × Bool) := do
  let srvCfg : ServerConfig := {
    connections_max := 8, tick_ms := 10, write_ms := 200, linger_ms := 200
  }
  let simCfg : SimConfig := { seed := 202, maxFds := 32, initialNowMs := 100 }
  let srv ← SimServer.start 1 simCfg srvCfg (simpleServed fun _ => .text "bye")
  -- (a) Trailing bytes + FIN before linger_ms
  let cidA ← SimWorld.clientConnect srv.world srv.listener
  SimWorld.clientSend srv.world cidA (reqBytes "/a" (close := true))
  for _ in [0:6] do srv.stepRound "linger/a1"
  discard <| SimWorld.clientDrain srv.world cidA 4096
  for _ in [0:4] do srv.stepRound "linger/a2"
  let cAMid := (← SimWorld.getConn srv.world cidA).get!
  let aLingering := cAMid.serverShutdown && !cAMid.serverClosed
  -- Advance 30ms (< 200ms), send trailing bytes then FIN.
  SimWorld.advanceMs srv.world 30
  SimWorld.clientSend srv.world cidA "trailing-junk".toUTF8
  SimWorld.clientFin srv.world cidA
  for _ in [0:6] do srv.stepRound "linger/a3"
  let cAAfter := (← SimWorld.getConn srv.world cidA).get!
  let aClosedEarly := cAAfter.serverClosed && cAAfter.shutdownCount == 1 &&
    cAAfter.closedAtMs.any (fun t => t < 200)
  -- (b) Silent client past linger_ms
  let cidB ← SimWorld.clientConnect srv.world srv.listener
  let bStart ← SimWorld.now srv.world
  SimWorld.clientSend srv.world cidB (reqBytes "/b" (close := true))
  for _ in [0:6] do srv.stepRound "linger/b1"
  discard <| SimWorld.clientDrain srv.world cidB 4096
  for _ in [0:4] do srv.stepRound "linger/b2"
  let cBMid := (← SimWorld.getConn srv.world cidB).get!
  let bLingering := cBMid.serverShutdown && !cBMid.serverClosed
  -- Advance past linger_ms (200ms) without sending FIN.
  for _ in [0:25] do
    SimWorld.advanceMs srv.world 10
    srv.stepRound "linger/b3"
    if ((← SimWorld.getConn srv.world cidB).map (·.serverClosed)).getD false then break
  let cBAfter := (← SimWorld.getConn srv.world cidB).get!
  let bClosedOnTimeout := cBAfter.serverClosed && cBAfter.shutdownCount == 1 &&
    cBAfter.closedAtMs.any (fun t => t ≥ bStart + 200)
  let clean ← srv.stopAndVerifyClean "linger"
  return ("sim: linger_ms closes early on trailing bytes+FIN and on timeout for silent client",
    aLingering && aClosedEarly && bLingering && bClosedOnTimeout && clean)

/-- Test 3: Socket still readable after 16 reads in one turn (`rounds == 16` → `core.again` →
`replayAgain`): 40 pipelined requests sent in a single write are all served without stalling. -/
def testMoreThan16Reads : IO (String × Bool) := do
  let srvCfg : ServerConfig := {
    connections_max := 8
    tick_ms := 10
    body_max := 0
    limits := { line_max := 28, head_max := 48, chunks_max := 0 }
    inflight_max := 48
  }
  let simCfg : SimConfig := { seed := 303, maxFds := 32, defaultSendBufCap := 32768 }
  let srv ← SimServer.start 1 simCfg srvCfg (simpleServed fun req =>
    .text s!"ok:{String.intercalate "/" req.path}")
  let cid ← SimWorld.clientConnect srv.world srv.listener
  -- Send 40 pipelined requests in ONE clientSend (single EPOLLET edge!).
  -- With message_max = 68 bytes (~2 reqs/read), 40 requests require ~20 reads (>16) in one turn.
  let mut payload := ByteArray.empty
  for i in [0:40] do
    payload := payload ++ reqBytes s!"/p/{i}"
  SimWorld.clientSend srv.world cid payload
  let mut sawAgain := false
  for _ in [0:40] do
    srv.stepRound "reads16"
    if let some a := srv.actors[0]? then
      if !(← (← a.get).core.again.get).isEmpty then
        sawAgain := true
    discard <| SimWorld.clientDrain srv.world cid 32768
  let c := (← SimWorld.getConn srv.world cid).get!
  let resps := parseResponses c.clientReceived
  let mut allMatch := resps.size == 40
  for i in [0:40] do
    if h : i < resps.size then
      if resps[i] != (200, s!"ok:p/{i}") then allMatch := false
  let clean ← srv.stopAndVerifyClean "reads16"
  return ("sim: >16 reads in one turn re-queues via core.again and serves all 40 pipelined requests",
    sawAgain && allMatch && clean)

/-- Test 4: Delayed answer for an earlier generation of a recycled FD is dropped; the new client
on the recycled FD never receives the stale response. -/
def testStaleGenerationRecycledFd : IO (String × Bool) := do
  let delayedAnswer : IO.Ref (Option (BaseIO Unit)) ← IO.mkRef none
  let make : Cores.Place → IO Cores.Served := fun place => return {
    enter := fun id req =>
      if req.path == ["slow"] then
        delayedAnswer.set (some (place.answer (id, .text "STALE-OLD-CLIENT")))
      else
        place.answer (id, .text "FRESH-NEW-CLIENT")
    pull := fun _ _ _ _ => pure .cut
    closed := fun _ => pure ()
    cancel := fun _ => pure ()
    ready := fun _ _ => pure ()
    tick := pure ()
    wakeAt := pure none
    stop := pure ()
  }
  let srvCfg : ServerConfig := { connections_max := 8, tick_ms := 10 }
  let simCfg : SimConfig := { seed := 404, maxFds := 32 }
  let srv ← SimServer.start 1 simCfg srvCfg make
  -- Client A connects and sends /slow.
  let cidA ← SimWorld.clientConnect srv.world srv.listener
  SimWorld.clientSend srv.world cidA (reqBytes "/slow")
  for _ in [0:8] do srv.stepRound "gen/a"
  let fdA := (← SimWorld.getConn srv.world cidA).bind (·.fd)
  -- Client A abruptly resets while /slow is still pending.
  SimWorld.clientRst srv.world cidA
  for _ in [0:6] do srv.stepRound "gen/rst"
  let aClosed := ((← SimWorld.getConn srv.world cidA).map (·.serverClosed)).getD false
  -- Client B connects immediately and reuses the exact same FD!
  let cidB ← SimWorld.clientConnect srv.world srv.listener
  for _ in [0:6] do srv.stepRound "gen/b-accept"
  let fdB := (← SimWorld.getConn srv.world cidB).bind (·.fd)
  let sameFd := fdA.isSome && fdA == fdB
  -- Now fire the delayed answer for Client A's request (fail if /slow never reached the handler!).
  let capturedDelayed ← match ← delayedAnswer.get with
    | some fire => do
      fire
      pure true
    | none => pure false
  for _ in [0:6] do srv.stepRound "gen/stale-deliver"
  -- Client B sends /fast and reads its response.
  SimWorld.clientSend srv.world cidB (reqBytes "/fast")
  for _ in [0:8] do
    srv.stepRound "gen/b-fast"
    discard <| SimWorld.clientDrain srv.world cidB 4096
  let cB := (← SimWorld.getConn srv.world cidB).get!
  let respsB := parseResponses cB.clientReceived
  let noStale := respsB == #[(200, "FRESH-NEW-CLIENT")]
  let clean ← srv.stopAndVerifyClean "gen"
  return ("sim: delayed answer for recycled FD generation is dropped without leaking to new client",
    aClosed && sameFd && capturedDelayed && noStale && clean)

/-- Test 5: `EMFILE` (`maxFds` exhaustion → `Loop.unaccepted` → backoff `tick_ms` → recovery)
and full feed pipe refusal with count rollback (`Acceptor.settle`). -/
def testEmfileAndPipeFull : IO (String × Bool) := do
  -- (a) EMFILE: 1 core + acceptor uses 7 base FDs (feed R/W, wake R/W, core loop, acc loop, listener).
  -- With maxFds = 9, at most 2 client sockets can be open simultaneously.
  let srvCfg : ServerConfig := { connections_max := 8, tick_ms := 25 }
  let simCfg : SimConfig := { seed := 505, maxFds := 9 }
  let srv ← SimServer.start 1 simCfg srvCfg (simpleServed fun req =>
    .text s!"hi:{String.intercalate "/" req.path}")
  let c1 ← SimWorld.clientConnect srv.world srv.listener
  let _c2 ← SimWorld.clientConnect srv.world srv.listener
  let c3 ← SimWorld.clientConnect srv.world srv.listener
  -- Step acceptor once: c1 and c2 are accepted, c3 hits EMFILE (Loop.unaccepted) and sets more=false.
  srv.stepAcceptor
  let emfileHit := (← srv.world.get).emfileCount > 0
  let noSpinAfterEmfile := !(← srv.accMore.get)
  -- Step acceptor again while still at maxFds: it must pass tick_ms (not 0 busy-spin) to Loop.wait.
  srv.stepAcceptor
  let backedOffToTick := (← SimWorld.lastWaitTimeout srv.world srv.acceptor.loop) == some srvCfg.tick_ms
  for _ in [0:6] do srv.stepRound "emfile/fill"
  -- Close c1 cleanly via Connection: close + FIN so an FD frees up.
  SimWorld.clientSend srv.world c1 (reqBytes "/1" (close := true))
  SimWorld.clientFin srv.world c1
  for _ in [0:12] do
    srv.stepRound "emfile/drain1"
    discard <| SimWorld.clientDrain srv.world c1 4096
    srv.advanceIfIdle 25
  -- Now c3 should be accepted on the next tick and served!
  SimWorld.clientSend srv.world c3 (reqBytes "/3")
  for _ in [0:16] do
    srv.stepRound "emfile/recover"
    discard <| SimWorld.clientDrain srv.world c3 4096
    srv.advanceIfIdle 25
  let resps3 := parseResponses ((← SimWorld.getConn srv.world c3).get!).clientReceived
  let recovered := resps3 == #[(200, "hi:3")]
  let cleanA ← srv.stopAndVerifyClean "emfile"
  -- (b) Full feed pipe refusal: feedPipeCap = 1, connect 3 clients and step acceptor BEFORE core.
  let srvCfgB : ServerConfig := { connections_max := 4, tick_ms := 10 }
  let simCfgB : SimConfig := { seed := 506, maxFds := 32 }
  let srvB ← SimServer.start 1 simCfgB srvCfgB (simpleServed fun _ => .text "ok") (feedPipeCap := some 1)
  let _ ← SimWorld.clientConnect srvB.world srvB.listener
  let _ ← SimWorld.clientConnect srvB.world srvB.listener
  let _ ← SimWorld.clientConnect srvB.world srvB.listener
  srvB.stepAcceptor
  srvB.checkInvariants "pipefull/after-acc"
  let pipeFullHit := (← srvB.world.get).pipeFullCount ≥ 2
  let dealtAfterRefusal ← match srvB.shared.feeds[0]? with
    | some f => f.dealt.get
    | none => pure 0
  let rolledBack := dealtAfterRefusal == 1
  let cleanB ← srvB.stopAndVerifyClean "pipefull"
  return ("sim: EMFILE backs off to tick_ms and recovers when FD closes, and full feed pipe rolls back dealt",
    emfileHit && noSpinAfterEmfile && backedOffToTick && recovered && cleanA && pipeFullHit && rolledBack && cleanB)

/-! ## Multi-Core Seeded Swarm Chaos -/

private structure ChaosClient where
  id : Nat
  connId : Nat
  sendQueue : ByteArray := .empty
  sendPos : Nat := 0
  sentReqs : Nat := 0
  targetReqs : Nat := 1
  closeOnLast : Bool := false
  finSent : Bool := false
  rstSent : Bool := false
  stalledReader : Bool := false

private def runChaosSeed (seed : UInt64) : IO (Bool × String × Nat × Nat) := do
  let numCores := 2 + (seed.toNat % 2) -- 2 or 3 cores
  let connMax := 6
  let srvCfg : ServerConfig := {
    connections_max := connMax
    tick_ms := 10
    write_ms := 80
    linger_ms := 60
    offload_max := 8
    accepts_max := 4
  }
  let simCfg : SimConfig := {
    seed
    maxFds := numCores * 6 + connMax + 6
    defaultSendBufCap := 96 + (seed.toNat % 160)
    defaultMaxWriteChunk := some (24 + (seed.toNat % 48))
    initialNowMs := if seed % 3 == 0 then 0 else 1000
    shuffleEvents := true
  }
  -- Handler mixes immediate responses and offloaded responses, echoing the exact request path.
  let make : Cores.Place → IO Cores.Served := fun place => return {
    enter := fun id req => do
      let tag := String.intercalate "/" req.path
      if req.path.head? == some "off" then
        discard <| place.offloadCancellable (pure ()) fun outcome =>
          match outcome with
          | .done () => place.answer (id, .text s!"echo:{tag}")
          | .failed => place.answer (id, .text "err" 500)
          | .expired => place.answer (id, .text "timeout" 504)
          | .stopped | .refused => place.answer (id, .text "busy" 503)
      else
        place.answer (id, .text s!"echo:{tag}")
    pull := fun _ _ _ _ => pure .cut
    closed := fun _ => pure ()
    cancel := fun _ => pure ()
    ready := fun _ _ => pure ()
    tick := pure ()
    wakeAt := pure none
    stop := pure ()
  }
  let srv ← SimServer.start numCores simCfg srvCfg make
  let mut clients : Array ChaosClient := #[]
  let mut nextClientId := 1
  -- Run 120 simulation rounds with adversarial client behavior.
  for step in [0:120] do
    -- Spawn new clients during the first 80 rounds.
    if step < 80 && clients.size < 20 then
      if ← SimWorld.chance srv.world 45 100 then
        let cid := nextClientId
        nextClientId := nextClientId + 1
        let targetReqs := 1 + (← SimWorld.nextNat srv.world 4)
        let closeOnLast ← SimWorld.chance srv.world 50 100
        let stalledReader ← SimWorld.chance srv.world 12 100
        let connId ← SimWorld.clientConnect srv.world srv.listener
        let mut q := ByteArray.empty
        for r in [0:targetReqs] do
          let isOff ← SimWorld.chance srv.world 35 100
          let prefixPath := if isOff then "/off" else "/ok"
          let closeHere := closeOnLast && r + 1 == targetReqs
          q := q ++ reqBytes s!"{prefixPath}/{cid}/{r}" (close := closeHere)
        clients := clients.push {
          id := cid, connId, sendQueue := q, targetReqs, closeOnLast, stalledReader
        }
    -- Drive active clients: partial sends, partial drains, occasional FIN/RST.
    for i in [0:clients.size] do
      if h : i < clients.size then
        let mut cl := clients[i]
        let some sc ← SimWorld.getConn srv.world cl.connId | continue
        if sc.serverClosed || cl.rstSent then continue
        -- Random abrupt RST
        if ← SimWorld.chance srv.world 3 100 then
          SimWorld.clientRst srv.world cl.connId
          cl := { cl with rstSent := true }
        else
          -- Send a small random chunk of queued request bytes
          if cl.sendPos < cl.sendQueue.size then
            let chunkLen := 1 + (← SimWorld.nextNat srv.world 24)
            let endPos := min cl.sendQueue.size (cl.sendPos + chunkLen)
            let chunk := cl.sendQueue.extract cl.sendPos endPos
            SimWorld.clientSend srv.world cl.connId chunk
            cl := { cl with sendPos := endPos }
          else if cl.closeOnLast && !cl.finSent then
            if ← SimWorld.chance srv.world 40 100 then
              SimWorld.clientFin srv.world cl.connId
              cl := { cl with finSent := true }
          -- Drain response bytes unless stalledReader
          if !cl.stalledReader then
            let drainLen := 16 + (← SimWorld.nextNat srv.world 128)
            discard <| SimWorld.clientDrain srv.world cl.connId drainLen
        clients := clients.set i cl h
    srv.stepRound s!"chaos/s{seed}/t{step}"
    srv.advanceIfIdle 10 (force := step % 3 == 0)
  -- Verify no client ever received another client's response body!
  let mut bodyMismatch : Option String := none
  let mut okCount := 0
  for cl in clients do
    if let some sc ← SimWorld.getConn srv.world cl.connId then
      let resps := parseResponses sc.clientReceived
      for (status, body) in resps do
        if status == 200 then
          okCount := okCount + 1
          let expectedPrefix1 := s!"echo:ok/{cl.id}/"
          let expectedPrefix2 := s!"echo:off/{cl.id}/"
          if !(body.startsWith expectedPrefix1 || body.startsWith expectedPrefix2) then
            bodyMismatch := some s!"seed {seed}: client {cl.id} got foreign response '{body}'"
  let recycled := (← srv.world.get).fdRecycleCount
  let clean ← srv.stopAndVerifyClean s!"chaos/s{seed}"
  if let some m := bodyMismatch then
    return (false, m, okCount, recycled)
  if let some v ← srv.violation.get then
    return (false, v, okCount, recycled)
  if !clean then
    return (false, s!"seed {seed}: unclean shutdown", okCount, recycled)
  return (true, "", okCount, recycled)

def testMultiCoreSwarmChaos : IO (String × Bool) := do
  let mut totalOk := 0
  let mut totalRecycled := 0
  for s in [1:31] do
    let (ok, err, okCount, recycled) ← runChaosSeed s.toUInt64
    totalOk := totalOk + okCount
    totalRecycled := totalRecycled + recycled
    if !ok then
      return (s!"sim: multi-core swarm chaos (30 seeds) [{err}]", false)
  let active := totalOk > 0 && totalRecycled > 0
  return ("sim: multi-core swarm chaos (30 seeds, partial IO/RST/backpressure/offload/FD-reuse)", active)

def tests : IO (List (String × Bool)) := do
  return [
    ← testWriteMsTimeout,
    ← testLingerMs,
    ← testMoreThan16Reads,
    ← testStaleGenerationRecycledFd,
    ← testEmfileAndPipeFull,
    ← testMultiCoreSwarmChaos
  ]

end LanesTests.Sim.Serve
