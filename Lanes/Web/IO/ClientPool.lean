/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Lib.Net.IO.Deadline
public import Lanes.Lib.Net.IO.Pool
public import Lanes.Lib.Net.IO.Resolve
public import Lanes.Lib.Net.IO.Tls
public import Lanes.Web.IO.Client

/-!
Bounded per-origin HTTP/1.1 keep-alive connection pool (`Http.Client.Pool`), built on the proved
`Lanes.Pool.Runner` and `Deadline.Watch`. Supports plain TCP, direct TLS, and HTTPS tunneled via
HTTP `CONNECT` proxy over IPv4 or IPv6, enforces per-call deadlines without racing `Tls.Session`,
checks response keep-alive framing via `Response.Reader.receiveKeepAlive`, and transparently
redials stale idle sockets once for safe requests (`GET`, `OPTIONS`, `HEAD`) only.
-/

public section

namespace Lanes.Http.Client

open Std Std.Async

/-- Pool key identifying one origin `(scheme, host, port)` and its effective `CONNECT` proxy, so
tunneled and direct connections never share a pool. -/
structure EndpointKey where
  scheme : Scheme
  host : String
  port : UInt16
  proxy : Option Proxy := none
  deriving DecidableEq, Hashable, Repr

/-- Explicit bounds for `Http.Client.Pool` (rule 2.6). -/
structure PoolConfig where
  /-- Per-origin connection pool limits (`max`, `waiting_max`). -/
  perHost : Lanes.Pool.Config := { max := 8, waiting_max := 64 }
  /-- Maximum distinct `(scheme, host, port, proxy)` origin pools kept at once (oldest evicted). -/
  hosts_max : Nat := 64
  /-- Idle connection lifetime in milliseconds; older connections are discarded before reuse. -/
  idle_ms : Nat := 60000
  /-- Per-request timeout, response byte limit, TLS trust store, and optional HTTPS proxy. -/
  client : Config := {}

private inductive Transport where
  | plain (socket : TCP.Socket.Client)
  | tls (socket : TCP.Socket.Client) (session : Tls.Session)

private def Transport.socket : Transport → TCP.Socket.Client
  | .plain s | .tls s _ => s

private structure PooledConn where
  transport : Transport
  reusable : IO.Ref Bool
  lastUsed_ms : IO.Ref Nat
  uses : IO.Ref Nat

/-- A closeable, bounded per-origin HTTP/1.1 keep-alive connection pool. -/
structure Pool where
  private mk ::
  config : PoolConfig
  private runners : IO.Ref (Std.HashMap EndpointKey (Lanes.Pool.Runner PooledConn))
  private order : IO.Ref (List EndpointKey)
  private closed : IO.Ref Bool
  private trusted : Std.Mutex (Option Tls.Trusted)

namespace Pool

private def onThread {α : Type} (work : IO α) : Async α := do
  match ← Async.ofIOTask (IO.asTask work (prio := .dedicated)) with
  | .ok a => return a
  | .error e => throw e

private def recvNow (socket : TCP.Socket.Client) : IO (Option ByteArray) := do
  match ← IO.wait (← socket.native.recv? 65536).result? with
  | some (.ok arrived) => return arrived
  | some (.error e) => throw e
  | none => throw (IO.userError "the read was dropped")

private def sendNow (socket : TCP.Socket.Client) (bytes : ByteArray) : IO Unit := do
  if bytes.isEmpty then return
  match ← IO.wait (← socket.native.send #[bytes]).result? with
  | some (.ok ()) => return
  | some (.error e) => throw e
  | none => throw (IO.userError "the send was dropped")

private def closeSocket (socket : TCP.Socket.Client) : BaseIO Unit := do
  match ← socket.close.toBaseIO with
  | .ok () | .error _ => pure ()

private def tlsCloseTimeout_ms : Nat := 300

private def armDeadline (watch : IO.Ref Deadline.Watch) (timeout_ms : Nat)
    (onTimeout : BaseIO Unit) : BaseIO Unit := do
  let now ← IO.monoMsNow
  match ← watch.modifyGet fun w =>
      let (w', start) := w.start now timeout_ms
      (start, w') with
  | .go true => Deadline.watch watch onTimeout
  | .go false => pure ()
  | .late => onTimeout

private def clearDeadline (watch : IO.Ref Deadline.Watch) : BaseIO Unit :=
  watch.modify fun w => w.finish.1

private def closeConn (c : PooledConn) : Async Unit := do
  c.reusable.set false
  match c.transport with
  | .plain socket => closeSocket socket
  | .tls socket session =>
    let closed ← IO.mkRef false
    let closeOnce : BaseIO Unit := do
      if ← closed.modifyGet fun done => (!done, true) then closeSocket socket
    let watch ← IO.mkRef (Deadline.Watch.idle false)
    armDeadline watch tlsCloseTimeout_ms closeOnce
    match ← observing (onThread do
        session.shutdown
        sendNow socket (← session.take)) with
    | .ok () | .error _ => pure ()
    clearDeadline watch
    closeOnce

private def isConnReusable (idle_ms : Nat) (c : PooledConn) : BaseIO Bool := do
  unless ← c.reusable.get do return false
  let now ← IO.monoMsNow
  let last ← c.lastUsed_ms.get
  return now - last ≤ idle_ms

private def loadTrusted (pool : Pool) : IO Tls.Trusted :=
  pool.trusted.atomically do
    match ← get with
    | some t => return t
    | none =>
      let t ← Tls.Trusted.load pool.config.client.trust
      set (some t)
      return t

private def handshakeTls (socket : TCP.Socket.Client) (session : Tls.Session)
    (initial : ByteArray) : Async Unit :=
  onThread do
    unless initial.isEmpty do session.feed initial
    repeat
      let done ← session.handshake
      sendNow socket (← session.take)
      if done then break
      let some arrived ← recvNow socket
        | throw (IO.userError "connection closed during TLS handshake")
      session.feed arrived

private def openConn (pool : Pool) (key : EndpointKey) : Async (Option PooledConn) := do
  let cfg := pool.config.client
  let socket ← TCP.Socket.Client.mk
  let timedOut ← IO.mkRef false
  let watch ← IO.mkRef (Deadline.Watch.idle false)
  let wake := do
    timedOut.set true
    closeSocket socket
  armDeadline watch cfg.timeout_ms wake
  let opened ← observing do
    match key.proxy with
    | some proxy =>
      let some connectBytes := Proxy.connectRequest key.host key.port proxy.credentials
        | throw (IO.userError s!"cannot write proxy CONNECT for {key.host}:{key.port}")
      let some address ← Net.resolve proxy.host proxy.port
        | throw (IO.userError s!"no address for proxy {proxy.host}")
      socket.connect address
      let limit := min cfg.maxResponseBytes Proxy.connectMaxHeadBytes
      let leftover ← onThread (establishTunnelIO socket connectBytes limit)
      let trusted ← loadTrusted pool
      let session ← Tls.Session.startTrusted trusted key.host
      handshakeTls socket session leftover
      return Transport.tls socket session
    | none =>
      let some address ← Net.resolve key.host key.port
        | throw (IO.userError s!"no address for {key.host}")
      socket.connect address
      match key.scheme with
      | .http => return Transport.plain socket
      | .https =>
        let trusted ← loadTrusted pool
        let session ← Tls.Session.startTrusted trusted key.host
        handshakeTls socket session .empty
        return Transport.tls socket session
  clearDeadline watch
  match opened with
  | .ok transport =>
    if ← timedOut.get then
      closeSocket socket
      return none
    let now ← IO.monoMsNow
    return some {
      transport
      reusable := ← IO.mkRef true
      lastUsed_ms := ← IO.mkRef now
      uses := ← IO.mkRef 0 }
  | .error _ =>
    closeSocket socket
    return none

private def runnerFor (pool : Pool) (key : EndpointKey) :
    Async (Option (Lanes.Pool.Runner PooledConn)) := do
  if ← pool.closed.get then return none
  if let some r := (← pool.runners.get)[key]? then
    return some r
  let maxHosts := max 1 pool.config.hosts_max
  let runner ← Lanes.Pool.Runner.new
    pool.config.perHost
    (openConn pool key)
    (isConnReusable pool.config.idle_ms)
    closeConn
  let (chosen, inserted) ← pool.runners.modifyGet fun m =>
    match m[key]? with
    | some existing => ((existing, false), m)
    | none => ((runner, true), m.insert key runner)
  if !inserted then
    background runner.close
  else
    let drop ← pool.order.modifyGet fun ord =>
      let ord := ord ++ [key]
      if ord.length > maxHosts then
        match ord with
        | oldest :: rest => (some oldest, rest)
        | [] => (none, [])
      else (none, ord)
    if let some oldKey := drop then
      if let some oldRunner ← pool.runners.modifyGet fun m => (m[oldKey]?, m.erase oldKey) then
        background oldRunner.close
  if ← pool.closed.get then
    pool.runners.modify (·.erase key)
    background chosen.close
    return none
  return some chosen

private inductive ExchangeOutcome where
  | ok (response : Response)
  | expiredIdle
  | stale
  | err (reason : String)

private def isSafeToRetry (call : Call) : Bool :=
  call.headOnly || match call.request.method with
    | .get | .options => true
    | .post | .put | .patch | .delete => false

private def exchangeOn (cfg : Config) (conn : PooledConn) (wireBytes : ByteArray)
    (body : Bool) : Async ExchangeOutcome := do
  let reused := (← conn.uses.get) > 0
  if reused && !(← conn.reusable.get) then
    return .expiredIdle
  let socket := conn.transport.socket
  let timedOut ← IO.mkRef false
  let watch ← IO.mkRef (Deadline.Watch.idle false)
  let wake := do
    timedOut.set true
    closeSocket socket
  armDeadline watch cfg.timeout_ms wake
  let res ← observing <| onThread do
    let read := Response.Reader.receiveKeepAlive body cfg.maxResponseBytes
    match conn.transport with
    | .plain s =>
      sendNow s wireBytes
      let mut reader : Response.Reader := {}
      let mut gotAny := false
      repeat
        let arrived ← recvNow s
        if let some chunk := arrived then
          if !chunk.isEmpty then gotAny := true
        let (reading, next) := read reader (arrived.getD .empty) arrived.isNone
        reader := next
        match reading with
        | .done (some (resp, keep)) => return (some (resp, keep), gotAny)
        | .done none => return (none, gotAny)
        | .more => pure ()
      return (none, gotAny)
    | .tls s session =>
      session.write wireBytes
      sendNow s (← session.take)
      let mut reader : Response.Reader := {}
      let mut gotAny := false
      repeat
        let arrived ← recvNow s
        if let some chunk := arrived then
          if !chunk.isEmpty then gotAny := true
          session.feed chunk
        let piece ← session.readAll
        sendNow s (← session.take)
        let (reading, next) := read reader piece (← session.closed)
        reader := next
        match reading with
        | .done (some (resp, keep)) => return (some (resp, keep), gotAny)
        | .done none => return (none, gotAny)
        | .more =>
          if arrived.isNone then return (none, gotAny)
      return (none, gotAny)
  clearDeadline watch
  match res with
  | .ok (some (resp, keep), _) =>
    let finished_ms ← IO.monoMsNow
    conn.lastUsed_ms.set finished_ms
    conn.uses.modify (· + 1)
    if !keep || (← timedOut.get) then
      conn.reusable.set false
    return .ok resp
  | .ok (none, gotAny) =>
    conn.reusable.set false
    if ← timedOut.get then return .err "no answer by the deadline"
    if reused && !gotAny then return .stale
    return .err "the connection ended without a whole answer"
  | .error e =>
    conn.reusable.set false
    if ← timedOut.get then return .err "no answer by the deadline"
    if reused then return .stale
    return .err (toString e)

/-- Create a new bounded per-origin keep-alive HTTP/1.1 connection pool. -/
def new (config : PoolConfig := {}) : BaseIO Pool := do
  return {
    config
    runners := ← IO.mkRef {}
    order := ← IO.mkRef []
    closed := ← IO.mkRef false
    trusted := ← Std.Mutex.new none }

/-- Close all origin pools and their idle connections; in-flight connections close on check-in. -/
def close (pool : Pool) : Async Unit := do
  pool.closed.set true
  let all ← pool.runners.modifyGet fun m => (m.toList, {})
  pool.order.set []
  for (_, r) in all do
    r.close

private def runOnce (pool : Pool) (runner : Lanes.Pool.Runner PooledConn)
    (wireBytes : ByteArray) (body : Bool) : Async ExchangeOutcome := do
  match ← runner.withSession pool.config.client.timeout_ms fun conn => do
      let now ← IO.monoMsNow
      if (← conn.uses.get) > 0 && now - (← conn.lastUsed_ms.get) > pool.config.idle_ms then
        conn.reusable.set false
        return ExchangeOutcome.expiredIdle
      exchangeOn pool.config.client conn wireBytes body with
  | .ok outcome => return outcome
  | .error .full => return .err "connection pool is full"
  | .error .timeout => return .err "no answer by the deadline"
  | .error .unavailable => return .err "could not open connection"

private def runFresh (pool : Pool) (runner : Lanes.Pool.Runner PooledConn)
    (wireBytes : ByteArray) (body : Bool) : Async ExchangeOutcome := do
  let maxIdleSkips := max 1 pool.config.perHost.max
  let mut outcome := ExchangeOutcome.expiredIdle
  for _ in [0:maxIdleSkips + 1] do
    outcome ← runOnce pool runner wireBytes body
    match outcome with
    | .expiredIdle => pure ()
    | .ok _ | .stale | .err _ => break
  return outcome

/-- Send one HTTP/1.1 call using a pooled keep-alive connection. Expired idle connections are
replaced before sending; a reused connection closed by the peer after send is retried once only
for safe requests (`GET`, `OPTIONS`, `HEAD`). -/
def exchangeExplained (pool : Pool) (call : Call) : Async (Except String Response) := do
  let wire := if call.headOnly then call.request.wireHeadKeepAlive else call.request.wireKeepAlive
  let some wireBytes := wire call.authority | return .error "the request cannot be written"
  let activeProxy := Proxy.route pool.config.client.proxy call.scheme call.host call.port
  if let some proxy := activeProxy then
    if (Proxy.connectRequest call.host call.port proxy.credentials).isNone then
      return .error "the proxy CONNECT request cannot be written"
  let key : EndpointKey := {
    scheme := call.scheme
    host := call.host
    port := call.port
    proxy := activeProxy }
  let some runner ← runnerFor pool key | return .error "connection pool is closed"
  match ← runFresh pool runner wireBytes (!call.headOnly) with
  | .ok resp => return .ok resp
  | .err reason => return .error reason
  | .expiredIdle => return .error "no fresh connection available"
  | .stale =>
    if isSafeToRetry call then
      match ← runFresh pool runner wireBytes (!call.headOnly) with
      | .ok resp => return .ok resp
      | .err reason => return .error reason
      | .expiredIdle | .stale => return .error "the connection ended without a whole answer"
    else
      return .error "the pooled connection closed before answering"

/-- Send one HTTP/1.1 call using a pooled keep-alive connection; `none` on failure or timeout. -/
def exchange (pool : Pool) (call : Call) : Async (Option Response) :=
  (·.toOption) <$> pool.exchangeExplained call

/-- Adapter handler backed by a keep-alive `Pool`. -/
def handler (pool : Pool) (port : Port σ) (input : σ.In → BaseIO Bool) (out : σ.Out) : Async Unit := do
  if let some (id, call) := port.called out then
    background do
      let answer ← match ← observing (pool.exchange call) with
        | .ok a => pure a
        | .error _ => pure none
      discard <| input (port.reply id answer)

/-- Adapter handler backed by a keep-alive `Pool` with idempotency keys (`Call.keyed`). -/
def handlerKeyed (pool : Pool) (port : Port σ) (key : σ.Out → Option String)
    (input : σ.In → BaseIO Bool) (out : σ.Out) : Async Unit := do
  if let some (id, call) := port.called out then
    let call := match key out with
      | some k => call.keyed k
      | none => call
    background do
      let answer ← match ← observing (pool.exchange call) with
        | .ok a => pure a
        | .error _ => pure none
      discard <| input (port.reply id answer)

end Pool

end Lanes.Http.Client
