/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Net.IO.Loop
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
Deterministic, POSIX-faithful in-memory network/epoll/pipe/clock simulator (`SimWorld`) implementing
`Lanes.Loop.Ops` for serving-path deterministic simulation testing (DST):
- Seeded SplitMix64 PRNG (`Rng`)
- Virtual monotonic and wall clocks (`nowMs`, `wallBaseMs`)
- Bounded FD table (`maxFds`) with lowest-free FD recycling (stressing `ConnHandle` generations and `EMFILE`)
- Edge-triggered readiness (`EPOLLET`) with configurable event shuffling
- Bounded kernel send buffers (`sendBufCap`), short writes (`maxWriteChunk`), bounded pipes, FIN, and RST
-/

public section

namespace LanesTests.Sim

open Lanes

/-- Deterministic SplitMix64 PRNG. -/
structure Rng where
  state : UInt64
  deriving Inhabited

namespace Rng

def ofSeed (seed : UInt64) : Rng :=
  { state := if seed == 0 then 0x9E3779B97F4A7C15 else seed }

def nextUInt64 (r : Rng) : UInt64 × Rng :=
  let s := r.state + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  let z := z ^^^ (z >>> 31)
  (z, { state := s })

def nextNat (r : Rng) (bound : Nat) : Nat × Rng :=
  if bound ≤ 1 then (0, r)
  else
    let (v, r') := r.nextUInt64
    (v.toNat % bound, r')

def chance (r : Rng) (num den : Nat) : Bool × Rng :=
  if den == 0 then (false, r)
  else
    let (v, r') := r.nextNat den
    (v < num, r')

def shuffle {α : Type} (r : Rng) (xs : Array α) : Array α × Rng := Id.run do
  let mut arr := xs
  let mut rng := r
  if arr.size ≤ 1 then return (arr, rng)
  for k in [0:arr.size - 1] do
    let i := arr.size - 1 - k
    let (j, rng') := rng.nextNat (i + 1)
    rng := rng'
    if h1 : i < arr.size then
      if h2 : j < arr.size then
        arr := arr.swap i j h1 h2
  return (arr, rng)

end Rng

structure SimConfig where
  seed : UInt64 := 1
  maxFds : Nat := 128
  defaultSendBufCap : Nat := 4096
  defaultPipeCap : Nat := 64
  initialNowMs : Nat := 0
  wallBaseMs : Nat := 1700000000000
  shuffleEvents : Bool := true
  defaultMaxWriteChunk : Option Nat := none
  deriving Inhabited

inductive ConnectMode where
  | ok
  | failImmediate
  | rstOnConnect
  | blackhole
  deriving DecidableEq, Inhabited, Repr

structure SimConn where
  id : Nat
  fd : Option UInt32 := none
  peerAddr : ByteArray := ByteArray.mk #[127, 0, 0, 1]
  recvBuf : ByteArray := .empty
  recvPos : Nat := 0
  clientFin : Bool := false
  clientRst : Bool := false
  writeBroken : Bool := false
  connectingBlackhole : Bool := false
  sendBuf : ByteArray := .empty
  sendBufCap : Nat := 4096
  maxWriteChunk : Option Nat := none
  clientReceived : ByteArray := .empty
  serverShutdown : Bool := false
  serverClosed : Bool := false
  closedAtMs : Option Nat := none
  shutdownCount : Nat := 0
  readEdge : Bool := false
  writeEdge : Bool := false
  hupEdge : Bool := false
  deriving Inhabited

def SimConn.recvAvail (c : SimConn) : Nat :=
  c.recvBuf.size - c.recvPos

structure SimPipe where
  id : Nat
  items : Array UInt32 := #[]
  cap : Nat := 64
  readClosed : Bool := false
  writeClosed : Bool := false
  readEdge : Bool := false
  deriving Inhabited

structure SimEpoll where
  watched : Array UInt32 := #[]
  lastWaitTimeoutMs : Option Nat := none
  deriving Inhabited

structure SimListener where
  backlog : Array Nat := #[]
  readEdge : Bool := false
  deriving Inhabited

inductive FdEntry where
  | epoll (e : SimEpoll)
  | listener (l : SimListener)
  | pipeRead (pipeId : Nat)
  | pipeWrite (pipeId : Nat)
  | conn (connId : Nat)
  deriving Inhabited

structure SimWorld where
  cfg : SimConfig
  rng : Rng
  nowMs : Nat
  fds : Array (Option FdEntry)
  openFds : Nat := 0
  peakFds : Nat := 0
  nextConnId : Nat := 1
  nextPipeId : Nat := 1
  conns : Std.HashMap Nat SimConn := {}
  pipes : Std.HashMap Nat SimPipe := {}
  connectModes : Std.HashMap String ConnectMode := {}
  outboundConns : Array (Nat × ByteArray × UInt16) := #[]
  emfileCount : Nat := 0
  pipeFullCount : Nat := 0
  fdRecycleCount : Nat := 0
  fdUsedBefore : Std.HashSet UInt32 := {}

namespace SimWorld

def addrKey (addr : ByteArray) (port : UInt16) : String :=
  s!"{addr.toList}:{port.toNat}"

def new (cfg : SimConfig := {}) : BaseIO (IO.Ref SimWorld) :=
  IO.mkRef {
    cfg
    rng := Rng.ofSeed cfg.seed
    nowMs := cfg.initialNowMs
    fds := Array.replicate cfg.maxFds none
  }

/-- Pack a 64-bit event word in little-endian order into `out`. -/
private def pushUInt64LE (out : ByteArray) (v : UInt64) : ByteArray :=
  let out := out.push (v &&& 0xFF).toUInt8
  let out := out.push ((v >>> 8) &&& 0xFF).toUInt8
  let out := out.push ((v >>> 16) &&& 0xFF).toUInt8
  let out := out.push ((v >>> 24) &&& 0xFF).toUInt8
  let out := out.push ((v >>> 32) &&& 0xFF).toUInt8
  let out := out.push ((v >>> 40) &&& 0xFF).toUInt8
  let out := out.push ((v >>> 48) &&& 0xFF).toUInt8
  out.push ((v >>> 56) &&& 0xFF).toUInt8

/-- Unpack a little-endian `UInt64` at event index `index`. -/
def unpackEvent (events : ByteArray) (index : USize) : UInt64 :=
  let off := index.toNat * 8
  if off + 8 > events.size then 0
  else
    let b (k : Nat) : UInt64 := (events.get! (off + k)).toUInt64 <<< (k * 8).toUInt64
    b 0 ||| b 1 ||| b 2 ||| b 3 ||| b 4 ||| b 5 ||| b 6 ||| b 7

/-- Lowest-free POSIX FD allocator. -/
private def allocFd (w : SimWorld) (entry : FdEntry) : Option UInt32 × SimWorld := Id.run do
  for i in [0:w.fds.size] do
    if (w.fds[i]?).join.isNone then
      let fd := i.toUInt32
      let openFds := w.openFds + 1
      let peakFds := max w.peakFds openFds
      let (recycled, usedBefore) :=
        if w.fdUsedBefore.contains fd then (w.fdRecycleCount + 1, w.fdUsedBefore)
        else (w.fdRecycleCount, w.fdUsedBefore.insert fd)
      let fds := w.fds.set! i (some entry)
      return (some fd, { w with fds, openFds, peakFds, fdRecycleCount := recycled, fdUsedBefore := usedBefore })
  return (none, w)

private def removeFromEpolls (fds : Array (Option FdEntry)) (target : UInt32) :
    Array (Option FdEntry) :=
  fds.map fun
    | some (.epoll e) => some (.epoll { e with watched := e.watched.filter (· != target) })
    | other => other

private def closeFdPure (w : SimWorld) (fd : UInt32) : SimWorld :=
  let idx := fd.toNat
  match (w.fds[idx]?).join with
  | none => w
  | some entry =>
    let fds := removeFromEpolls (w.fds.set! idx none) fd
    let openFds := w.openFds - 1
    let w := { w with fds, openFds }
    match entry with
    | .conn cid =>
      match w.conns[cid]? with
      | some c =>
        let c := { c with fd := none, serverClosed := true, closedAtMs := some w.nowMs }
        { w with conns := w.conns.insert cid c }
      | none => w
    | .pipeRead pid =>
      match w.pipes[pid]? with
      | some p => { w with pipes := w.pipes.insert pid { p with readClosed := true } }
      | none => w
    | .pipeWrite pid =>
      match w.pipes[pid]? with
      | some p =>
        { w with pipes := w.pipes.insert pid { p with writeClosed := true, readEdge := true } }
      | none => w
    | .listener _ | .epoll _ => w

def advanceMs (ref : IO.Ref SimWorld) (delta : Nat) : BaseIO Unit :=
  ref.modify fun w => { w with nowMs := w.nowMs + delta }

def now (ref : IO.Ref SimWorld) : BaseIO Nat :=
  return (← ref.get).nowMs

def nextNat (ref : IO.Ref SimWorld) (bound : Nat) : BaseIO Nat :=
  ref.modifyGet fun w =>
    let (v, rng) := w.rng.nextNat bound
    (v, { w with rng })

def chance (ref : IO.Ref SimWorld) (num den : Nat) : BaseIO Bool :=
  ref.modifyGet fun w =>
    let (b, rng) := w.rng.chance num den
    (b, { w with rng })

/-- Allocate a listening socket FD in the simulated world. -/
def createListener (ref : IO.Ref SimWorld) : BaseIO UInt32 :=
  ref.modifyGet fun w =>
    match w.allocFd (.listener {}) with
    | (some fd, w') => (fd, w')
    | (none, w') => (Loop.failed, w')

/-- Allocate a pipe with a custom capacity (e.g. small capacity to test full-pipe refusal). -/
def createPipeWithCap (ref : IO.Ref SimWorld) (cap : Nat) : BaseIO UInt64 :=
  ref.modifyGet fun w =>
    let pid := w.nextPipeId
    match w.allocFd (.pipeRead pid) with
    | (none, w') => (Loop.broken, w')
    | (some rfd, w') =>
      match w'.allocFd (.pipeWrite pid) with
      | (none, w'') => (Loop.broken, closeFdPure w'' rfd)
      | (some wfd, w'') =>
        let pipe : SimPipe := { id := pid, cap }
        let packed : UInt64 := rfd.toUInt64 ||| (wfd.toUInt64 <<< 32)
        (packed, { w'' with nextPipeId := pid + 1, pipes := w''.pipes.insert pid pipe })

/-- Initiate a simulated client TCP connection into `listenerFd`'s backlog. Returns unique `connId`. -/
def clientConnect (ref : IO.Ref SimWorld) (listenerFd : UInt32)
    (sendBufCap : Option Nat := none) (maxWriteChunk : Option Nat := none) : BaseIO Nat :=
  ref.modifyGet fun w =>
    let cid := w.nextConnId
    let conn : SimConn := {
      id := cid
      sendBufCap := sendBufCap.getD w.cfg.defaultSendBufCap
      maxWriteChunk := maxWriteChunk <|> w.cfg.defaultMaxWriteChunk
    }
    let idx := listenerFd.toNat
    let fds := match (w.fds[idx]?).join with
      | some (.listener l) =>
        w.fds.set! idx (some (.listener { l with backlog := l.backlog.push cid, readEdge := true }))
      | _ => w.fds
    (cid, { w with nextConnId := cid + 1, conns := w.conns.insert cid conn, fds })

/-- Deliver client bytes into the server's receive buffer and arm `readEdge` (`EPOLLET`). -/
def clientSend (ref : IO.Ref SimWorld) (connId : Nat) (bytes : ByteArray) : BaseIO Unit :=
  ref.modify fun w =>
    match w.conns[connId]? with
    | none => w
    | some c =>
      if bytes.isEmpty then w
      else
        let c := { c with recvBuf := c.recvBuf ++ bytes, readEdge := true }
        { w with conns := w.conns.insert connId c }

/-- Client sends TCP FIN (half-close). Arms `readEdge` and `hupEdge`. -/
def clientFin (ref : IO.Ref SimWorld) (connId : Nat) : BaseIO Unit :=
  ref.modify fun w =>
    match w.conns[connId]? with
    | none => w
    | some c =>
      let c := { c with clientFin := true, readEdge := true, hupEdge := true }
      { w with conns := w.conns.insert connId c }

/-- Client sends TCP RST (abrupt reset). Arms `readEdge`, `writeEdge`, and `hupEdge`. -/
def clientRst (ref : IO.Ref SimWorld) (connId : Nat) : BaseIO Unit :=
  ref.modify fun w =>
    match w.conns[connId]? with
    | none => w
    | some c =>
      let c := { c with clientRst := true, readEdge := true, writeEdge := true, hupEdge := true }
      { w with conns := w.conns.insert connId c }

/-- Break writes on `connId` (`Loop.write` returns `Loop.broken`) while keeping reads open. -/
def breakWrite (ref : IO.Ref SimWorld) (connId : Nat) : BaseIO Unit :=
  ref.modify fun w =>
    match w.conns[connId]? with
    | none => w
    | some c =>
      let c := { c with writeBroken := true }
      { w with conns := w.conns.insert connId c }

/-- Configure how `ops.connect` behaves for `(addr, port)`. -/
def setConnectMode (ref : IO.Ref SimWorld) (addr : ByteArray) (port : UInt16)
    (mode : ConnectMode) : BaseIO Unit :=
  ref.modify fun w =>
    { w with connectModes := w.connectModes.insert (addrKey addr port) mode }

/-- Drain newly opened outbound connections `(connId, addr, port)`. -/
def drainOutbound (ref : IO.Ref SimWorld) : BaseIO (Array (Nat × ByteArray × UInt16)) :=
  ref.modifyGet fun w => (w.outboundConns, { w with outboundConns := #[] })

/-- Client reads up to `maxBytes` from the kernel send buffer, re-arming `writeEdge` when space opens. -/
def clientDrain (ref : IO.Ref SimWorld) (connId : Nat) (maxBytes : Nat) : BaseIO ByteArray :=
  ref.modifyGet fun w =>
    match w.conns[connId]? with
    | none => (.empty, w)
    | some c =>
      let avail := c.sendBuf.size
      let n := min avail maxBytes
      if n == 0 then (.empty, w)
      else
        let chunk := c.sendBuf.extract 0 n
        let rest := if n == avail then .empty else c.sendBuf.extract n avail
        let c := { c with
          sendBuf := rest
          clientReceived := c.clientReceived ++ chunk
          writeEdge := rest.size < c.sendBufCap
        }
        (chunk, { w with conns := w.conns.insert connId c })

def getConn (ref : IO.Ref SimWorld) (connId : Nat) : BaseIO (Option SimConn) :=
  return (← ref.get).conns[connId]?

/-- The most recent `timeout_ms` passed to `Loop.wait` on `loopFd`, if any. -/
def lastWaitTimeout (ref : IO.Ref SimWorld) (loopFd : UInt32) : BaseIO (Option Nat) := do
  let w ← ref.get
  match (w.fds[loopFd.toNat]?).join with
  | some (.epoll e) => return e.lastWaitTimeoutMs
  | _ => return none

/-- Minimum requested wait timeout across all currently open epoll loops, if any. -/
def minRequestedWait (ref : IO.Ref SimWorld) : BaseIO (Option Nat) := do
  let w ← ref.get
  let mut best : Option Nat := none
  for entry in w.fds do
    if let some (.epoll e) := entry then
      if let some t := e.lastWaitTimeoutMs then
        best := match best with
          | none => some t
          | some b => some (min b t)
  return best

/-- Whether any watched FD in any epoll loop currently has a pending edge. -/
def hasPendingEvents (ref : IO.Ref SimWorld) : BaseIO Bool := do
  let w ← ref.get
  for entry in w.fds do
    if let some (.epoll e) := entry then
      for fd in e.watched do
        match (w.fds[fd.toNat]?).join with
        | some (.listener l) => if l.readEdge then return true
        | some (.pipeRead pid) =>
          if let some p := w.pipes[pid]? then
            if p.readEdge then return true
        | some (.conn cid) =>
          if let some c := w.conns[cid]? then
            if c.readEdge || c.writeEdge || c.hupEdge then return true
        | _ => pure ()
  return false

/-- Build `Lanes.Loop.Ops` backed by `SimWorld`. -/
def ops (ref : IO.Ref SimWorld) : Loop.Ops := {
  new := ref.modifyGet fun w =>
    match w.allocFd (.epoll {}) with
    | (some fd, w') => (fd, w')
    | (none, w') => (Loop.failed, w')
  pin := fun _ => pure true
  add := fun loopFd socketFd => ref.modifyGet fun w =>
    let lIdx := loopFd.toNat
    let sIdx := socketFd.toNat
    match (w.fds[lIdx]?).join, (w.fds[sIdx]?).join with
    | some (.epoll e), some sEntry =>
      let watched := if e.watched.contains socketFd then e.watched else e.watched.push socketFd
      let fds := w.fds.set! lIdx (some (.epoll { e with watched }))
      let w := { w with fds }
      -- Arm initial EPOLLET edges matching Linux epoll_ctl(ADD) on already-ready descriptors.
      let w := match sEntry with
        | .listener l =>
          if !l.backlog.isEmpty then
            { w with fds := w.fds.set! sIdx (some (.listener { l with readEdge := true })) }
          else w
        | .pipeRead pid =>
          match w.pipes[pid]? with
          | some p =>
            if !p.items.isEmpty || p.writeClosed then
              { w with pipes := w.pipes.insert pid { p with readEdge := true } }
            else w
          | none => w
        | .conn cid =>
          match w.conns[cid]? with
          | some c =>
            if c.connectingBlackhole then w
            else
              let r := c.readEdge || c.recvAvail > 0 || c.clientFin || c.clientRst
              let h := c.hupEdge || c.clientFin || c.clientRst
              let wr := c.writeEdge || c.sendBuf.size < c.sendBufCap || c.clientRst
              { w with conns := w.conns.insert cid { c with readEdge := r, hupEdge := h, writeEdge := wr } }
          | none => w
        | _ => w
      (true, w)
    | _, _ => (false, w)
  wait := fun loopFd _events timeoutMs => ref.modifyGet fun w =>
    let lIdx := loopFd.toNat
    match (w.fds[lIdx]?).join with
    | some (.epoll e) => Id.run do
      let mut w := { w with fds := w.fds.set! lIdx (some (.epoll { e with lastWaitTimeoutMs := some timeoutMs.toNat })) }
      let mut ready : Array (UInt32 × UInt64) := #[]
      for fd in e.watched do
        let fIdx := fd.toNat
        let entry : Option FdEntry := (w.fds[fIdx]?).join
        match entry with
        | some (.listener l) =>
          if l.readEdge then
            ready := ready.push (fd, 1)
            w := { w with fds := w.fds.set! fIdx (some (.listener { l with readEdge := false })) }
        | some (.pipeRead pid) =>
          if let some p := w.pipes[pid]? then
            if p.readEdge then
              ready := ready.push (fd, 1)
              w := { w with pipes := w.pipes.insert pid { p with readEdge := false } }
        | some (.conn cid) =>
          if let some c := w.conns[cid]? then
            let r := c.readEdge || c.hupEdge
            let wr := c.writeEdge
            let h := c.hupEdge
            let flags : UInt64 := (if r then 1 else 0) ||| (if wr then 2 else 0) ||| (if h then 4 else 0)
            if flags != 0 then
              ready := ready.push (fd, flags)
              w := { w with conns := w.conns.insert cid { c with readEdge := false, writeEdge := false, hupEdge := false } }
        | _ => pure ()
      if w.cfg.shuffleEvents && ready.size > 1 then
        let (shuffled, rng) := w.rng.shuffle ready
        ready := shuffled
        w := { w with rng }
      let mut out := ByteArray.emptyWithCapacity (ready.size * 8)
      for (fd, flags) in ready do
        out := pushUInt64LE out ((fd.toUInt64 <<< 8) ||| (flags &&& 7))
      (out, w)
    | _ => (.empty, w)
  event := unpackEvent
  read := fun fd max => ref.modifyGet fun w =>
    match (w.fds[fd.toNat]?).join with
    | some (.conn cid) =>
      match w.conns[cid]? with
      | some c =>
        let avail := c.recvAvail
        if avail > 0 then
          let n := min avail max.toNat
          let chunk := c.recvBuf.extract c.recvPos (c.recvPos + n)
          let nextPos := c.recvPos + n
          let c := if nextPos == c.recvBuf.size then
              { c with recvBuf := .empty, recvPos := 0 }
            else
              { c with recvPos := nextPos }
          (.bytes chunk, { w with conns := w.conns.insert cid c })
        else if c.clientRst then (.broken, w)
        else if c.clientFin then (.ended, w)
        else (.again, w)
      | none => (.broken, w)
    | _ => (.broken, w)
  write := fun fd bytes start => ref.modifyGet fun w =>
    match (w.fds[fd.toNat]?).join with
    | some (.conn cid) =>
      match w.conns[cid]? with
      | some c =>
        if c.clientRst || c.serverShutdown || c.writeBroken then (Loop.broken, w)
        else if c.connectingBlackhole then (0, w)
        else
          let rem := bytes.size - start.toNat
          if rem == 0 then (0, w)
          else
            let space := c.sendBufCap - c.sendBuf.size
            if space == 0 then (0, w)
            else
              let limit := match c.maxWriteChunk with
                | some cap => min space cap
                | none => space
              let take := min rem limit
              let chunk := bytes.extract start.toNat (start.toNat + take)
              let c := { c with sendBuf := c.sendBuf ++ chunk }
              (take.toUInt64, { w with conns := w.conns.insert cid c })
      | none => (Loop.broken, w)
    | _ => (Loop.broken, w)
  shutdown := fun fd => ref.modify fun w =>
    match (w.fds[fd.toNat]?).join with
    | some (.conn cid) =>
      match w.conns[cid]? with
      | some c =>
        let c := { c with serverShutdown := true, shutdownCount := c.shutdownCount + 1 }
        { w with conns := w.conns.insert cid c }
      | none => w
    | _ => w
  close := fun fd => ref.modify fun w => closeFdPure w fd
  connect := fun addr port => ref.modifyGet fun w =>
    let mode := w.connectModes.getD (addrKey addr port) .ok
    match mode with
    | .failImmediate => (Loop.failed, w)
    | .ok =>
      let cid := w.nextConnId
      match w.allocFd (.conn cid) with
      | (none, w') => (Loop.failed, { w' with emfileCount := w'.emfileCount + 1 })
      | (some fd, w') =>
        let conn : SimConn := {
          id := cid
          fd := some fd
          peerAddr := addr
          sendBufCap := w'.cfg.defaultSendBufCap
          maxWriteChunk := w'.cfg.defaultMaxWriteChunk
          writeEdge := true
        }
        (fd, { w' with
          nextConnId := cid + 1
          conns := w'.conns.insert cid conn
          outboundConns := w'.outboundConns.push (cid, addr, port)
        })
    | .rstOnConnect =>
      let cid := w.nextConnId
      match w.allocFd (.conn cid) with
      | (none, w') => (Loop.failed, { w' with emfileCount := w'.emfileCount + 1 })
      | (some fd, w') =>
        let conn : SimConn := {
          id := cid
          fd := some fd
          peerAddr := addr
          sendBufCap := w'.cfg.defaultSendBufCap
          maxWriteChunk := w'.cfg.defaultMaxWriteChunk
          clientRst := true
          readEdge := true
          writeEdge := true
          hupEdge := true
        }
        (fd, { w' with nextConnId := cid + 1, conns := w'.conns.insert cid conn })
    | .blackhole =>
      let cid := w.nextConnId
      match w.allocFd (.conn cid) with
      | (none, w') => (Loop.failed, { w' with emfileCount := w'.emfileCount + 1 })
      | (some fd, w') =>
        let conn : SimConn := {
          id := cid
          fd := some fd
          peerAddr := addr
          sendBufCap := w'.cfg.defaultSendBufCap
          maxWriteChunk := w'.cfg.defaultMaxWriteChunk
          connectingBlackhole := true
        }
        (fd, { w' with nextConnId := cid + 1, conns := w'.conns.insert cid conn })
  accept := fun listenerFd => ref.modifyGet fun w =>
    let lIdx := listenerFd.toNat
    match (w.fds[lIdx]?).join with
    | some (.listener l) =>
      if h : 0 < l.backlog.size then
        let cid := l.backlog[0]
        match w.allocFd (.conn cid) with
        | (none, w') =>
          (Loop.unaccepted, { w' with emfileCount := w'.emfileCount + 1 })
        | (some fd, w') =>
          let rest := l.backlog.extract 1 l.backlog.size
          let fds := w'.fds.set! lIdx (some (.listener { l with backlog := rest }))
          let conns := match w'.conns[cid]? with
            | some c => w'.conns.insert cid { c with fd := some fd }
            | none => w'.conns
          (fd, { w' with fds, conns })
      else (Loop.failed, w)
    | _ => (Loop.failed, w)
  peer := fun fd => ref.modifyGet fun w =>
    match (w.fds[fd.toNat]?).join with
    | some (.conn cid) =>
      match w.conns[cid]? with
      | some c => (c.peerAddr, w)
      | none => (.empty, w)
    | _ => (.empty, w)
  pipe := ref.modifyGet fun w =>
    let cap := w.cfg.defaultPipeCap
    let pid := w.nextPipeId
    match w.allocFd (.pipeRead pid) with
    | (none, w') => (Loop.broken, w')
    | (some rfd, w') =>
      match w'.allocFd (.pipeWrite pid) with
      | (none, w'') => (Loop.broken, closeFdPure w'' rfd)
      | (some wfd, w'') =>
        let pipe : SimPipe := { id := pid, cap }
        let packed : UInt64 := rfd.toUInt64 ||| (wfd.toUInt64 <<< 32)
        (packed, { w'' with nextPipeId := pid + 1, pipes := w''.pipes.insert pid pipe })
  give := fun writeFd val => ref.modifyGet fun w =>
    match (w.fds[writeFd.toNat]?).join with
    | some (.pipeWrite pid) =>
      match w.pipes[pid]? with
      | some p =>
        if p.readClosed || p.items.size ≥ p.cap then
          (false, { w with pipeFullCount := w.pipeFullCount + 1 })
        else
          let p := { p with items := p.items.push val, readEdge := true }
          (true, { w with pipes := w.pipes.insert pid p })
      | none => (false, w)
    | _ => (false, w)
  receive := fun readFd => ref.modifyGet fun w =>
    match (w.fds[readFd.toNat]?).join with
    | some (.pipeRead pid) =>
      match w.pipes[pid]? with
      | some p =>
        if h : 0 < p.items.size then
          let item := p.items[0]
          let rest := p.items.extract 1 p.items.size
          let p := { p with items := rest }
          (item, { w with pipes := w.pipes.insert pid p })
        else if p.writeClosed then (Loop.ended, w)
        else (Loop.failed, w)
      | none => (Loop.failed, w)
    | _ => (Loop.failed, w)
  monoMsNow := return (← ref.get).nowMs
  wallMs := do
    let w ← ref.get
    return w.cfg.wallBaseMs + w.nowMs
}

end SimWorld

end LanesTests.Sim
