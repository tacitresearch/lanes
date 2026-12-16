/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Runtime.IO.Log
public import Lanes.Runtime.IO.Environment
public import Lanes.Web.Http.Client
public import Lanes.Web.Http.ClientPool
public import Lanes.Lib.Net.IO.Deadline
public import Lanes.Lib.Net.IO.Pool
public import Lanes.Lib.Net.IO.Resolve
public import Lanes.Lib.Net.IO.Tls
public import Lanes.Lib.Net.IO.Transport

/-!
The HTTP/1.1 client and bounded keep-alive connection pool (`Http.Client` and `Http.Client.Pool`).

Runs plain TCP, direct TLS, and HTTPS tunneled via HTTP `CONNECT` proxy over IPv4 or IPv6 directly
on `Std.Async` using `Net.Transport`, cancellable `Deadline.Slot`, and `IO.Ref Response.Reader`
(no per-request dedicated OS threads). Pure request/response wire framing and pool policy live in
`Lanes/Web/Http/Wire.lean`, `Lanes/Web/Http/Proxy.lean`, `Lanes/Web/Http/Client.lean`, and
`Lanes/Web/Http/ClientPool.lean`.

Use it where an application's `call` adapter or a test performs a `Call` (`Http.Client.exchange`,
`Http.Client.Pool.exchange`; `Http.Client.fetch` in a test). Instead of: a socket or an HTTP client
of the application's own.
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

private def connect (socket : TCP.Socket.Client) (host : String) (port : UInt16)
    (timeout_ms : Nat) : ExceptT Failure Async Unit := do
  -- The call's deadline closes the socket, which does not end a lookup: the lookup has the
  -- call's time of its own.
  match ← attempt (fun _ => .noAddress host) (Net.resolveWithin timeout_ms host port) with
  | none => throw .timedOut
  | some none => throw (.noAddress host)
  | some (some address) => attempt .connect (socket.connect address)

/-- Connect `socket` to the origin, through the proxy's tunnel when `tunnel` gives one, and
`upgrade` it to TLS (with the bytes already read past the tunnel's head) for `https`. -/
private def dial (socket : TCP.Socket.Client) (base : Net.Transport) (host : String)
    (port : UInt16) (scheme : Scheme) (tunnel : Option (Proxy × ByteArray)) (limit : Nat)
    (timeout_ms : Nat) (upgrade : ByteArray → Async Net.Transport) :
    ExceptT Failure Async Net.Transport := do
  match tunnel with
  | some (proxy, connectBytes) =>
    connect socket proxy.host proxy.port timeout_ms
    match ← attempt .proxyFailed (establishTunnel socket connectBytes limit) with
    | .ok leftover => attempt .tls (upgrade leftover)
    | .error why => throw why
  | none =>
    connect socket host port timeout_ms
    match scheme with
    | .http => pure base
    | .https => attempt .tls (upgrade .empty)

private def readLoop {α : Type} (transport : Net.Transport) (limit : Nat)
    (step : Response.Reader → ByteArray → Bool → Reading α × Response.Reader) :
    Async (Option α × Bool) := do
  let mut reader : Response.Reader := {}
  let mut pending : List ByteArray := []
  let mut total : Nat := 0
  let mut gotAny := false
  repeat
    let arrived ← transport.recv? 65536
    let piece := arrived.getD .empty
    unless piece.isEmpty do
      gotAny := true
      pending := piece :: pending
      total := total + piece.size
    let tlsClosed ← transport.isTlsClosed
    let ended := arrived.isNone || tlsClosed
    if !canDefer reader.seen ended total limit then
      let received := joinChunks reader.received pending total
      pending := []
      let (reading, nextReader) := step ⟨received, reader.seen⟩ .empty ended
      reader := nextReader
      match reading with
      | .done answer => return (answer, gotAny)
      | .more =>
        if arrived.isNone then return (none, gotAny)
    else if arrived.isNone then
      return (none, gotAny)
  return (none, gotAny)

private def readResponse (transport : Net.Transport) (body : Bool) (limit : Nat) :
    Async (Option Response) := do
  return (← readLoop transport limit (Response.Reader.receive body limit)).1

private def readResponseKeepAlive (transport : Net.Transport) (body : Bool) (limit : Nat) :
    Async (Option (Response × Bool) × Bool) :=
  readLoop transport limit (Response.Reader.receiveKeepAlive body limit)

private def withFreshTransport (call : Call) (config : Config)
    (body : Net.Transport → ByteArray → Bool → ExceptT Failure Async Response) :
    Async (Except Failure Response) := do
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
      (min config.maxResponseBytes Proxy.connectMaxHeadBytes) config.timeout_ms
      (baseTransport.upgradeTrust config.trust call.host ·)
    transportRef.set transport
    body transport request isHead
  let late ← deadline.finish
  let finalTransport ← transportRef.get
  let timedOut ← timedOut.get
  match res, late || timedOut with
  | _, true =>
    finalTransport.closeSocket
    return .error .timedOut
  | .ok r, false =>
    finalTransport.close
    return .ok r
  | .error why, false =>
    finalTransport.closeSocket
    return .error why

/-- Make one call on a fresh connection: its response, or why there is none by the deadline. -/
def exchange (call : Call) (config : Config) : Async (Except Failure Response) :=
  withFreshTransport call config fun transport request isHead => do
    attempt .broken (transport.send request)
    let some answer ← attempt .broken (readResponse transport (!isHead) config.maxResponseBytes)
      | throw .incomplete
    return answer

private def streamHeadMax : Nat := 65536

/-- Read the final non-1xx HTTP response head from `transport` (skipping any 1xx interim heads),
bounding cumulative head bytes (including interim 1xx heads) by `headLimit` and discarding
consumed interim heads from the buffer. Returns `(status, headers, leftoverBytes)`. -/
private def readResponseHead (transport : Net.Transport) (headLimit : Nat) :
    Async (Option (Nat × List (String × String) × ByteArray)) := do
  let mut buf : ByteArray := .empty
  let mut consumed : Nat := 0
  let mut scanned : Nat := 0
  repeat
    match headEnd buf scanned with
    | some bodyStart =>
      if consumed + bodyStart > headLimit then return none
      let headBytes := buf.extract 0 (bodyStart - 4)
      match (String.fromUTF8? headBytes).bind (head? ·.toList) with
      | none => return none
      | some (status, headers) =>
        if status < 200 then
          consumed := consumed + bodyStart
          buf := buf.extract bodyStart buf.size
          scanned := 0
        else
          return some (status, headers, buf.extract bodyStart buf.size)
    | none =>
      if consumed + buf.size > headLimit then return none
      scanned := max scanned (buf.size - 3)
      let arrived ← transport.recv? 65536
      let tlsClosed ← transport.isTlsClosed
      match arrived with
      | some piece =>
        if piece.isEmpty then
          if tlsClosed then return none
        else
          buf := buf ++ piece
      | none => return none
  return none

/-- Stream an HTTP response body framed by `framing?` into `onChunk`, enforcing
`maxBodyBytes` without buffering the whole body in memory. -/
private def readResponseBodyStream (transport : Net.Transport) (status : Nat)
    (headers : List (String × String)) (leftover : ByteArray) (maxBodyBytes : Nat)
    (headLimit : Nat) (onChunk : ByteArray → Async Unit) : Async Bool := do
  match framing? status headers with
  | none => return false
  | some (.length total) =>
    if total > maxBodyBytes then return false
    let mut written : Nat := 0
    if !leftover.isEmpty && written < total then
      let take := min leftover.size (total - written)
      onChunk (leftover.extract 0 take)
      written := written + take
    while written < total do
      let some piece ← transport.recv? (min 65536 (total - written)) | return false
      if piece.isEmpty then return false
      let take := min piece.size (total - written)
      onChunk (piece.extract 0 take)
      written := written + take
    return true
  | some .chunked =>
    let mut buf := leftover
    let mut written : Nat := 0
    repeat
      let mut size : Nat := 0
      let mut dataStart : Nat := 0
      repeat
        match chunkHead buf 0 with
        | .done (some (s, start)) =>
          size := s
          dataStart := start
          break
        | .done none => return false
        | .more =>
          if buf.size > headLimit then return false
          let some piece ← transport.recv? 65536 | return false
          if piece.isEmpty then return false
          buf := buf ++ piece
      buf := buf.extract dataStart buf.size
      if size == 0 then
        repeat
          match crlf buf 0 with
          | .done (some _) => return true
          | .done none =>
            -- Trailers present: consume through `\r\n\r\n`.
            repeat
              match headEnd buf 0 with
              | some _ => return true
              | none =>
                if buf.size > headLimit then return false
                let some piece ← transport.recv? 65536 | return false
                if piece.isEmpty then return false
                buf := buf ++ piece
          | .more =>
            if buf.size > headLimit then return false
            let some piece ← transport.recv? 65536 | return false
            if piece.isEmpty then return false
            buf := buf ++ piece
      else
        if written + size > maxBodyBytes then return false
        let mut rem := size
        while rem > 0 do
          if buf.isEmpty then
            let some piece ← transport.recv? 65536 | return false
            if piece.isEmpty then return false
            buf := piece
          let take := min buf.size rem
          onChunk (buf.extract 0 take)
          written := written + take
          rem := rem - take
          buf := buf.extract take buf.size
        repeat
          match crlf buf 0 with
          | .done (some next) =>
            buf := buf.extract next buf.size
            break
          | .done none => return false
          | .more =>
            let some piece ← transport.recv? 65536 | return false
            if piece.isEmpty then return false
            buf := buf ++ piece
    return false
  | some .toEnd =>
    let mut written : Nat := 0
    if !leftover.isEmpty then
      if leftover.size > maxBodyBytes then return false
      onChunk leftover
      written := leftover.size
    repeat
      let arrived ← transport.recv? 65536
      let tlsClosed ← transport.isTlsClosed
      match arrived with
      | none => return true
      | some piece =>
        unless piece.isEmpty do
          if written + piece.size > maxBodyBytes then return false
          onChunk piece
          written := written + piece.size
        if tlsClosed then return true
    return true

/-- Make one call on a fresh connection, streaming its response body chunk by chunk to `onChunk`
when `onHead status headers` returns `true` (bounded by `maxBodyBytes`), or buffering up to
`min config.maxResponseBytes 65536` bytes into `Response.body` when `onHead` returns `false`
(e.g. for error responses). When streamed, the returned `Response.body` is empty. -/
def exchangeStream (call : Call) (config : Config) (maxBodyBytes : Nat)
    (onHead : Nat → List (String × String) → Async Bool)
    (onChunk : ByteArray → Async Unit) : Async (Except Failure Response) :=
  withFreshTransport call config fun transport request isHead => do
    let headLimit := min config.maxResponseBytes streamHeadMax
    attempt .broken (transport.send request)
    let some (status, headers, leftover) ← attempt .broken (readResponseHead transport headLimit)
      | throw .incomplete
    if isHead then
      return { status, headers, body := .empty }
    let stream ← attempt .broken (onHead status headers)
    if stream then
      let ok ← attempt .broken
        (readResponseBodyStream transport status headers leftover maxBodyBytes headLimit onChunk)
      unless ok do throw .incomplete
      return { status, headers, body := .empty }
    else
      let errBuf ← IO.mkRef ByteArray.empty
      let ok ← attempt .broken
        (readResponseBodyStream transport status headers leftover headLimit headLimit
          fun chunk => errBuf.modify (· ++ chunk))
      unless ok do throw .incomplete
      return { status, headers, body := ← errBuf.get }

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
  private origins : IO.Ref (ClientPool.Origins.State EndpointKey (Lanes.Pool.Shell PooledConn))
  private trusted : IO.Ref (Option Tls.Trusted)

namespace Pool

private def closeConn (c : PooledConn) : Async Unit := do
  c.reusable.set false
  c.transport.close

private def isConnReusable (idle_ms : Nat) (c : PooledConn) : BaseIO Bool := do
  unless ← c.reusable.get do return false
  let now ← IO.monoMsNow
  let last ← c.lastUsed_ms.get
  return !ClientPool.Attempt.isIdleExpired idle_ms last now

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
    (min cfg.maxResponseBytes Proxy.connectMaxHeadBytes) cfg.timeout_ms
    fun leftover => do base.upgradeTrusted (← loadTrusted pool) key.host leftover
  let late ← deadline.finish
  let timedOut ← timedOut.get
  match opened, late || timedOut with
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
    Async (Option (Lanes.Pool.Shell PooledConn)) := do
  let maxHosts := max 1 pool.config.hosts_max
  let first ← pool.origins.modifyGet fun st =>
    let (st', act) := ClientPool.Origins.step maxHosts st (.touch key)
    (act, st')
  match first with
  | .use runner _ _ => return some runner
  | .rejected _ | .closedAll _ => return none
  | .miss =>
    let fresh ← Lanes.Pool.Shell.new
      pool.config.perHost
      (openConn pool key)
      (isConnReusable pool.config.idle_ms)
      closeConn
    let second ← pool.origins.modifyGet fun st =>
      let (st', act) := ClientPool.Origins.step maxHosts st (.acquire key fresh)
      (act, st')
    match second with
    | .use runner evicted unused =>
      for (_, oldRunner) in evicted do
        background oldRunner.close
      if let some dup := unused then
        background dup.close
      return some runner
    | .rejected unused =>
      if let some dup := unused then
        background dup.close
      return none
    | .miss | .closedAll _ =>
      background fresh.close
      return none

private def exchangeOn (cfg : Config) (remaining_ms : Nat) (conn : PooledConn)
    (wireBytes : ByteArray) (body : Bool) :
    Async (ClientPool.Attempt.ExchangeOutcome × Option Response) := do
  let reused := (← conn.uses.get) > 0
  let timedOut ← IO.mkRef false
  let deadline ← Deadline.Slot.new
  let onTimeout : BaseIO Unit := do
    timedOut.set true
    conn.transport.closeSocket
  if !(← deadline.arm remaining_ms onTimeout) then
    conn.reusable.set false
    conn.transport.closeSocket
    return (.err .timedOut, none)
  let res ← observing do
    conn.transport.send wireBytes
    readResponseKeepAlive conn.transport body cfg.maxResponseBytes
  let late ← deadline.finish
  let timedOut ← timedOut.get
  let expired := late || timedOut
  match res with
  | .ok (some (resp, keep), _) =>
    if expired then
      conn.reusable.set false
      conn.transport.closeSocket
      return (.err .timedOut, none)
    let finished_ms ← IO.monoMsNow
    conn.lastUsed_ms.set finished_ms
    conn.uses.modify (· + 1)
    if !keep then
      conn.reusable.set false
    return (.ok, some resp)
  | .ok (none, gotAny) =>
    conn.reusable.set false
    if expired then return (.err .timedOut, none)
    if reused && !gotAny then return (.stale, none)
    return (.err .incomplete, none)
  | .error e =>
    conn.reusable.set false
    if expired then return (.err .timedOut, none)
    if reused then return (.stale, none)
    return (.err (.broken (toString e)), none)

/-- Create a new bounded per-origin keep-alive HTTP/1.1 connection pool. -/
def new (config : PoolConfig := {}) : BaseIO Pool := do
  return {
    config
    origins := ← IO.mkRef {}
    trusted := ← IO.mkRef none }

/-- Close all origin pools and their idle connections; in-flight connections close on check-in. -/
def close (pool : Pool) : Async Unit := do
  let maxHosts := max 1 pool.config.hosts_max
  let act ← pool.origins.modifyGet fun st =>
    let (st', act) := ClientPool.Origins.step maxHosts st .close
    (act, st')
  match act with
  | .closedAll evicted =>
    for (_, r) in evicted do
      r.close
  | .rejected _ | .miss | .use _ _ _ => pure ()

private def exchangeWithAttempt (pool : Pool) (runner : Lanes.Pool.Shell PooledConn)
    (wireBytes : ByteArray) (body : Bool) (initState : ClientPool.Attempt.State) :
    Async (Except Failure Response) := do
  let mut st := initState
  -- At most `2 * (st.skip_max + 1)` iterations; `ClientPool.Attempt.step` bounds both
  -- idle skips (`≤ skip_max`) and stale retries (`≤ 1`). Recompute remaining budget from
  -- a fresh monotonic timestamp immediately before every checkout so check-in / scheduling
  -- time is never added back to the deadline.
  for _ in [0:2 * (st.skip_max + 1)] do
    let beforeCheckout ← IO.monoMsNow
    let (stStart, actStart) := ClientPool.Attempt.step st (.begin beforeCheckout)
    st := stStart
    let checkoutLeft ← match actStart with
      | .checkout left => pure left
      | .fail why => return .error why
      | .discardAndCheckout _ | .discardAndFail _ | .send _ | .succeed | .noop =>
        return .error .noConnection
    match ← runner.withSession checkoutLeft fun conn => do
        let now ← IO.monoMsNow
        let reusable ← conn.reusable.get
        let lastUsed ← conn.lastUsed_ms.get
        let (st1, act1) := ClientPool.Attempt.step st (.checkedOut reusable lastUsed now)
        match act1 with
        | .discardAndCheckout _ =>
          conn.reusable.set false
          return (st1, Sum.inl ())
        | .discardAndFail why =>
          conn.reusable.set false
          return (st1, Sum.inr (Except.error why))
        | .fail why =>
          return (st1, Sum.inr (Except.error why))
        | .send left =>
          let (outcome, resp?) ← exchangeOn pool.config.client left conn wireBytes body
          let afterNow ← IO.monoMsNow
          let (st2, act2) := ClientPool.Attempt.step st1 (.exchangeResult outcome afterNow)
          match act2 with
          | .succeed =>
            match resp? with
            | some resp => return (st2, Sum.inr (Except.ok resp))
            | none => return (st2, Sum.inr (Except.error .incomplete))
          | .checkout _ =>
            return (st2, Sum.inl ())
          | .fail why =>
            return (st2, Sum.inr (Except.error why))
          | .discardAndCheckout _ | .discardAndFail _ | .send _ | .noop =>
            return (st2, Sum.inr (Except.error .noConnection))
        | .checkout _ | .succeed | .noop =>
          return (st1, Sum.inr (Except.error .noConnection)) with
    | .ok (st', .inl ()) =>
      st := st'
    | .ok (_, .inr res) =>
      return res
    | .error refusal =>
      let (st', act) := ClientPool.Attempt.step st (.poolRefused refusal)
      st := st'
      match act with
      | .fail why => return .error why
      | .checkout _ | .discardAndCheckout _ | .discardAndFail _ | .send _ | .succeed | .noop =>
        return .error .noConnection
  return .error .noConnection

/-- Send one HTTP/1.1 call using a pooled keep-alive connection within one total deadline budget
(`timeout_ms`, defaulting to `pool.config.client.timeout_ms`). Expired idle connections are
replaced before sending; a reused connection closed by the peer after send is retried once only
for safe requests (`GET`, `OPTIONS`, `HEAD`). Gives the response, or why there is none. -/
def exchange (pool : Pool) (call : Call) (timeout_ms : Option Nat := none) :
    Async (Except Failure Response) := do
  let budget_ms := timeout_ms.getD pool.config.client.timeout_ms
  let start_ms ← IO.monoMsNow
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
  let initState := ClientPool.Attempt.init
    (isSafeToRetry call) start_ms budget_ms (max 1 pool.config.idle_ms) pool.config.perHost.max
  exchangeWithAttempt pool runner wireBytes (!isHead) initState

end Pool

end Lanes.Http.Client
