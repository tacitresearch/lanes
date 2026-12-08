/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Runtime.IO.Log
public import Lanes.Runtime.IO.Environment
public import Lanes.Web.Http.Client
public import Lanes.Lib.Net.IO.Deadline
public import Lanes.Lib.Net.IO.Pool
public import Lanes.Lib.Net.IO.Resolve
public import Lanes.Lib.Net.IO.Tls
public import Lanes.Lib.Net.IO.Transport

/-!
The HTTP/1.1 client and bounded keep-alive connection pool (`Http.Client` and `Http.Client.Pool`).

Runs plain TCP, direct TLS, and HTTPS tunneled via HTTP `CONNECT` proxy over IPv4 or IPv6 directly
on `Std.Async` using `Net.Transport`, cancellable `Deadline.Slot`, and `IO.Ref Response.Reader`
(no per-request dedicated OS threads). Pure request/response wire framing lives in
`Lanes/Web/Http/Wire.lean`, `Lanes/Web/Http/Proxy.lean`, and `Lanes/Web/Http/Client.lean`.
-/

public section

namespace Lanes.Http.Client

open Std Std.Async

/-- Read `HTTPS_PROXY` / `https_proxy` and `NO_PROXY` / `no_proxy` from the process environment
once at startup and pass the result in `Config.proxy`. Returns `.error` if a proxy
variable is set to a malformed or unsupported URL instead of silently bypassing. -/
def Proxy.fromEnv : IO (Except String (Option Proxy)) :=
  return Proxy.ofVars (← Environment.vars ["HTTPS_PROXY", "https_proxy", "NO_PROXY", "no_proxy"])

/-- Send `CONNECT` over a connected TCP socket and read the proxy's response head asynchronously.
Returns any bytes received past `\r\n\r\n`, or why there is no tunnel. -/
def establishTunnel (socket : TCP.Socket.Client) (connectBytes : ByteArray)
    (limit : Nat) : Async (Except Failure ByteArray) := do
  socket.send connectBytes
  let received ← IO.mkRef ByteArray.empty
  repeat
    let arrived ← socket.recv? 65536
    let ended := arrived.isNone
    let reading ← received.modifyGet fun buf =>
      let buf' := match arrived with
        | some chunk => buf ++ chunk
        | none => buf
      (Proxy.readConnectResponse limit buf' ended, buf')
    match reading with
    | .more => pure ()
    | .done (.established _ rest) => return .ok rest
    | .done (.rejected status) => return .error (.proxyRejected status)
    | .done .malformed => return .error (.proxyFailed "the response was malformed")
  return .error (.proxyFailed "the proxy closed without a response")

/-- What `x` gave, or `wrap` of why it threw. -/
private def attempt (wrap : String → Failure) (x : Async α) : ExceptT Failure Async α :=
  ExceptT.mk do
    match ← observing x with
    | .ok a => return .ok a
    | .error e => return .error (wrap (toString e))

private def connect (socket : TCP.Socket.Client) (host : String) (port : UInt16) :
    ExceptT Failure Async Unit := do
  let some address ← attempt (fun _ => .noAddress host) (Net.resolve host port)
    | throw (.noAddress host)
  attempt .connect (socket.connect address)

/-- Connect `socket` to the origin, through the proxy's tunnel when `tunnel` gives one, and
`upgrade` it to TLS (with the bytes already read past the tunnel's head) for `https`. -/
private def dial (socket : TCP.Socket.Client) (base : Net.Transport) (host : String)
    (port : UInt16) (scheme : Scheme) (tunnel : Option (Proxy × ByteArray)) (limit : Nat)
    (upgrade : ByteArray → Async Net.Transport) : ExceptT Failure Async Net.Transport := do
  match tunnel with
  | some (proxy, connectBytes) =>
    connect socket proxy.host proxy.port
    match ← attempt .proxyFailed (establishTunnel socket connectBytes limit) with
    | .ok leftover => attempt .tls (upgrade leftover)
    | .error why => throw why
  | none =>
    connect socket host port
    match scheme with
    | .http => pure base
    | .https => attempt .tls (upgrade .empty)

private def joinChunks (base : ByteArray) (revChunks : List ByteArray) (total : Nat) : ByteArray :=
  if revChunks.isEmpty then base
  else
    let out := ByteArray.emptyWithCapacity total
    let out := out ++ base
    revChunks.reverse.foldl (fun acc c => acc ++ c) out

private def canDefer (seen : Response.Seen) (ended : Bool) (total limit : Nat) : Bool :=
  if ended || limit < total then false
  else match seen with
    | .length stop => total < stop
    | .toEnd => true
    | .head _ _ | .chunks _ | .trailer _ _ => false

private def readResponse (transport : Net.Transport) (body : Bool) (limit : Nat) :
    Async (Option Response) := do
  let mut reader : Response.Reader := {}
  let mut pending : List ByteArray := []
  let mut total : Nat := 0
  let read := Response.Reader.receive body limit
  repeat
    let arrived ← transport.recv? 65536
    let piece := arrived.getD .empty
    let ended := arrived.isNone || (← transport.isTlsClosed)
    unless piece.isEmpty do
      pending := piece :: pending
      total := total + piece.size
    if !canDefer reader.seen ended total limit then
      let received := joinChunks reader.received pending total
      pending := []
      let (reading, nextReader) := read ⟨received, reader.seen⟩ .empty ended
      reader := nextReader
      match reading with
      | .done answer => return answer
      | .more =>
        if arrived.isNone then return none
    else if arrived.isNone then
      return none
  return none

private def readResponseKeepAlive (transport : Net.Transport) (body : Bool) (limit : Nat) :
    Async (Option (Response × Bool) × Bool) := do
  let mut reader : Response.Reader := {}
  let mut pending : List ByteArray := []
  let mut total : Nat := 0
  let mut gotAny := false
  let read := Response.Reader.receiveKeepAlive body limit
  repeat
    let arrived ← transport.recv? 65536
    let piece := arrived.getD .empty
    unless piece.isEmpty do
      gotAny := true
      pending := piece :: pending
      total := total + piece.size
    let ended := arrived.isNone || (← transport.isTlsClosed)
    if !canDefer reader.seen ended total limit then
      let received := joinChunks reader.received pending total
      pending := []
      let (reading, nextReader) := read ⟨received, reader.seen⟩ .empty ended
      reader := nextReader
      match reading with
      | .done answer => return (answer, gotAny)
      | .more =>
        if arrived.isNone then return (none, gotAny)
    else if arrived.isNone then
      return (none, gotAny)
  return (none, gotAny)

/-- Make one call on a fresh connection: its response, or why there is none by the deadline. -/
def exchange (call : Call) (config : Config) : Async (Except Failure Response) := do
  let isHead := call.headOnly || call.request.method == .head
  let wire := if isHead then call.request.wireHead else call.request.wire
  let some request := wire call.authority | return .error .unwritable
  let tunnel ← match Proxy.route config.proxy call.scheme call.host call.port with
    | none => pure none
    | some proxy =>
      match Proxy.connectRequest call.host call.port proxy.credentials with
      | some bytes => pure (some (proxy, bytes))
      | none => return .error .unwritable
  let socket ← TCP.Socket.Client.mk
  let baseTransport ← Net.Transport.ofPlain socket
  let transportRef ← IO.mkRef baseTransport
  let timedOut ← IO.mkRef false
  let deadline ← Deadline.Slot.new
  let onTimeout : BaseIO Unit := do
    timedOut.set true
    baseTransport.closeSocket
  if !(← deadline.arm config.timeout_ms onTimeout) then
    baseTransport.closeSocket
    return .error .timedOut
  let res ← ExceptT.run do
    let transport ← dial socket baseTransport call.host call.port call.scheme tunnel
      (min config.maxResponseBytes Proxy.connectMaxHeadBytes)
      (baseTransport.upgradeTrust config.trust call.host ·)
    transportRef.set transport
    attempt .broken (transport.send request)
    let some answer ← attempt .broken (readResponse transport (!isHead) config.maxResponseBytes)
      | throw .incomplete
    return answer
  let late ← deadline.finish
  let finalTransport ← transportRef.get
  match res, late || (← timedOut.get) with
  | _, true =>
    finalTransport.closeSocket
    return .error .timedOut
  | .ok r, false =>
    finalTransport.close
    return .ok r
  | .error why, false =>
    finalTransport.closeSocket
    return .error why

/-! ## Bounded per-origin HTTP/1.1 keep-alive connection pool -/

private structure PooledConn where
  transport : Net.Transport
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
  private trusted : IO.Ref (Option Tls.Trusted)

namespace Pool

private def closeConn (c : PooledConn) : Async Unit := do
  c.reusable.set false
  c.transport.close

private def isConnReusable (idle_ms : Nat) (c : PooledConn) : BaseIO Bool := do
  unless ← c.reusable.get do return false
  let now ← IO.monoMsNow
  let last ← c.lastUsed_ms.get
  return now - last ≤ idle_ms

private def loadTrusted (pool : Pool) : Async Tls.Trusted := do
  if let some t ← pool.trusted.get then return t
  match ← Async.ofIOTask (IO.asTask (Tls.Trusted.load pool.config.client.trust)) with
  | .ok t =>
    pool.trusted.set (some t)
    return t
  | .error e => throw e

private def openConn (pool : Pool) (key : EndpointKey) : Async (Option PooledConn) := do
  let cfg := pool.config.client
  let tunnel ← match key.proxy with
    | none => pure none
    | some proxy =>
      match Proxy.connectRequest key.host key.port proxy.credentials with
      | some bytes => pure (some (proxy, bytes))
      | none => return none
  let socket ← TCP.Socket.Client.mk
  let base ← Net.Transport.ofPlain socket
  let timedOut ← IO.mkRef false
  let deadline ← Deadline.Slot.new
  let onTimeout : BaseIO Unit := do
    timedOut.set true
    base.closeSocket
  if !(← deadline.arm cfg.timeout_ms onTimeout) then
    base.closeSocket
    return none
  let opened ← ExceptT.run <| dial socket base key.host key.port key.scheme tunnel
    (min cfg.maxResponseBytes Proxy.connectMaxHeadBytes)
    fun leftover => do base.upgradeTrusted (← loadTrusted pool) key.host leftover
  let late ← deadline.finish
  match opened, late || (← timedOut.get) with
  | .ok transport, false =>
    let now ← IO.monoMsNow
    return some {
      transport
      reusable := ← IO.mkRef true
      lastUsed_ms := ← IO.mkRef now
      uses := ← IO.mkRef 0 }
  | .ok _, true | .error _, _ =>
    base.closeSocket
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
  | err (why : Failure)

private def exchangeOn (cfg : Config) (remaining_ms : Nat) (conn : PooledConn)
    (wireBytes : ByteArray) (body : Bool) : Async ExchangeOutcome := do
  let reused := (← conn.uses.get) > 0
  if reused && !(← conn.reusable.get) then
    return .expiredIdle
  if remaining_ms == 0 then
    return .err .timedOut
  let timedOut ← IO.mkRef false
  let deadline ← Deadline.Slot.new
  let onTimeout : BaseIO Unit := do
    timedOut.set true
    conn.transport.closeSocket
  if !(← deadline.arm remaining_ms onTimeout) then
    conn.reusable.set false
    conn.transport.closeSocket
    return .err .timedOut
  let res ← observing do
    conn.transport.send wireBytes
    readResponseKeepAlive conn.transport body cfg.maxResponseBytes
  let late ← deadline.finish
  let expired := late || (← timedOut.get)
  match res with
  | .ok (some (resp, keep), _) =>
    let finished_ms ← IO.monoMsNow
    conn.lastUsed_ms.set finished_ms
    conn.uses.modify (· + 1)
    if !keep || expired then
      conn.reusable.set false
    return .ok resp
  | .ok (none, gotAny) =>
    conn.reusable.set false
    if expired then return .err .timedOut
    if reused && !gotAny then return .stale
    return .err .incomplete
  | .error e =>
    conn.reusable.set false
    if expired then return .err .timedOut
    if reused then return .stale
    return .err (.broken (toString e))

/-- Create a new bounded per-origin keep-alive HTTP/1.1 connection pool. -/
def new (config : PoolConfig := {}) : BaseIO Pool := do
  return {
    config
    runners := ← IO.mkRef {}
    order := ← IO.mkRef []
    closed := ← IO.mkRef false
    trusted := ← IO.mkRef none }

/-- Close all origin pools and their idle connections; in-flight connections close on check-in. -/
def close (pool : Pool) : Async Unit := do
  pool.closed.set true
  let all ← pool.runners.modifyGet fun m => (m.toList, {})
  pool.order.set []
  for (_, r) in all do
    r.close

private def runOnce (pool : Pool) (runner : Lanes.Pool.Runner PooledConn)
    (remaining : BaseIO Nat) (wireBytes : ByteArray) (body : Bool) : Async ExchangeOutcome := do
  let left ← remaining
  if left == 0 then return .err .timedOut
  match ← runner.withSession left fun conn => do
      let now ← IO.monoMsNow
      if (← conn.uses.get) > 0 && now - (← conn.lastUsed_ms.get) > pool.config.idle_ms then
        conn.reusable.set false
        return ExchangeOutcome.expiredIdle
      let leftNow ← remaining
      exchangeOn pool.config.client leftNow conn wireBytes body with
  | .ok outcome => return outcome
  | .error .full => return .err .poolFull
  | .error .timeout => return .err .timedOut
  | .error .unavailable => return .err .noConnection

private def runFresh (pool : Pool) (runner : Lanes.Pool.Runner PooledConn)
    (remaining : BaseIO Nat) (wireBytes : ByteArray) (body : Bool) : Async ExchangeOutcome := do
  let maxIdleSkips := max 1 pool.config.perHost.max
  let mut outcome := ExchangeOutcome.expiredIdle
  for _ in [0:maxIdleSkips + 1] do
    outcome ← runOnce pool runner remaining wireBytes body
    match outcome with
    | .expiredIdle => pure ()
    | .ok _ | .stale | .err _ => break
  return outcome

/-- Send one HTTP/1.1 call using a pooled keep-alive connection within one total deadline budget
(`timeout_ms`, defaulting to `pool.config.client.timeout_ms`). Expired idle connections are
replaced before sending; a reused connection closed by the peer after send is retried once only
for safe requests (`GET`, `OPTIONS`, `HEAD`). Gives the response, or why there is none. -/
def exchange (pool : Pool) (call : Call) (timeout_ms : Option Nat := none) :
    Async (Except Failure Response) := do
  let budget_ms := timeout_ms.getD pool.config.client.timeout_ms
  let start_ms ← IO.monoMsNow
  let remaining : BaseIO Nat := do
    let elapsed := (← IO.monoMsNow) - start_ms
    return budget_ms - elapsed
  let isHead := call.headOnly || call.request.method == .head
  let wire := if isHead then call.request.wireHeadKeepAlive else call.request.wireKeepAlive
  let some wireBytes := wire call.authority | return .error .unwritable
  let activeProxy := Proxy.route pool.config.client.proxy call.scheme call.host call.port
  if let some proxy := activeProxy then
    if (Proxy.connectRequest call.host call.port proxy.credentials).isNone then
      return .error .unwritable
  let key : EndpointKey := {
    scheme := call.scheme
    host := call.host
    port := call.port
    proxy := activeProxy }
  let some runner ← runnerFor pool key | return .error .poolClosed
  match ← runFresh pool runner remaining wireBytes (!isHead) with
  | .ok resp => return .ok resp
  | .err why => return .error why
  | .expiredIdle => return .error .noConnection
  | .stale =>
    if isSafeToRetry call then
      match ← runFresh pool runner remaining wireBytes (!isHead) with
      | .ok resp => return .ok resp
      | .err why => return .error why
      | .expiredIdle => return .error .noConnection
      | .stale => return .error .incomplete
    else
      return .error .incomplete

end Pool

end Lanes.Http.Client
