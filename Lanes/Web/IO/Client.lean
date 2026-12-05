/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Runtime.IO.Log
public import Lanes.Outside.Basic
public import Lanes.Outside.IO.Environment
public import Lanes.Web.Http.Proxy
public import Lanes.Web.Http.Sse
public import Lanes.Lib.Net.IO.Deadline
public import Lanes.Lib.Net.IO.Resolve
public import Lanes.Lib.Net.IO.Tls
public import Lanes.Lib.Net.Url

/-!
The HTTP client as an adapter. A system calls another service with an output and gets the
response, or the news that there is none, as an input. `Client.outside` is what such a service
may do, which the checker explores; `Client.handler` does it over a socket.

HTTP/1.1, or HTTPS through `Tls.Session` (directly or tunneled via HTTP `CONNECT` proxy), over
IPv4 or IPv6. One-shot calls (`exchange`) use one connection per request; `Client.Pool`
(`Lanes/Web/IO/ClientPool.lean`) pools keep-alive connections per `(scheme, host, port, proxy)`.
What is sent and what the bytes received mean are the pure `Request.wire` / `Request.wireKeepAlive`,
`Proxy.connectRequest` / `Proxy.readConnectResponse`, and `Response.Reader.receive` either way.
-/

public section

namespace Lanes.Http.Client

open Std Std.Async

variable {σ : Signature}

structure Call where
  /-- An IPv4 or IPv6 address literal (unbracketed), or a DNS name resolved via `Net.resolve`. -/
  host : String
  port : UInt16
  request : Request
  scheme : Scheme := .http
  /-- Sent as `HEAD`, whatever the request's method, and the answer read without a body. -/
  headOnly : Bool := false
  deriving DecidableEq, Hashable

/-- A call prints as where it goes. Its headers, query and body may hold a secret: a bearer
token, a session token, a signature. -/
instance : Repr Call where
  reprPrec call _ :=
    s!"<call {repr call.request.method} {call.host}:{call.port}/{"/".intercalate call.request.path}>"

/-- What the `Host` header names: the host (bracketed when an IPv6 literal), and the port when it
is not the scheme's. -/
def Call.authority (call : Call) : String :=
  let host := if call.host.contains ':' && !call.host.startsWith "[" then "[" ++ call.host ++ "]" else call.host
  if call.port == (if call.scheme == .https then 443 else 80) then host
  else host ++ ":" ++ toString call.port

/-- A call to the origin `url` names, `http://host[:port]` or `https://host[:port]` with at most a
`/` after it, the port the scheme's when it gives none; the request carries the path. -/
def Call.at (url : String) (request : Request) : Option Call := do
  let u ← Url.parse url
  let scheme ← match u.scheme with
    | some s =>
      if s == "http" then some Scheme.http
      else if s == "https" then some Scheme.https
      else none
    | none => none
  let a ← u.authority
  unless a.userinfo.isNone && (u.path == "" || u.path == "/") && u.query.isNone
      && u.fragment.isNone do none
  let host ← match a.host with
    | .ip (.v4 n) => some (String.ofList (Ip.print4 n.val))
    | .ip (.v6 n) => some (String.ofList (Ip.print6 n.val))
    | .name s => if s.isEmpty || s.contains '%' then none else some s
  let port ← match a.port.filter (· != "") with
    | none => some (if scheme == .https then 443 else 80)
    | some digits => digits.toNat?.filter (fun n => 0 < n && n < 65536) |>.map (·.toUInt16)
  return { host, port, request, scheme }

/-- Which outputs are calls and which inputs answer them. `none` for a response means there was
none: the service could not be reached, took too long, or answered what is not HTTP. -/
structure Port (σ : Signature) where
  called : σ.Out → Option (Nat × Call)
  reply : (call : Nat) → Option Response → σ.In
  replied : σ.In → Option Nat

/-- What a service may do: answer a call that is open, once, with any response or with none. It
may also never answer, so whoever calls keeps its own deadline. It remembers the open calls. -/
@[expose] def outside (port : Port σ) : Outside σ (List Nat) where
  init := []
  allow calls x :=
    match port.replied x with
    | some call => if call ∈ calls then some (calls.erase call) else none
    | none => none
  observe calls out :=
    match port.called out with
    | some (call, _) => call :: calls
    | none => calls

/-- Read `HTTPS_PROXY` / `https_proxy` and `NO_PROXY` / `no_proxy` from the process environment
once at startup and pass the result in `Config.proxy` (rule 2.5). Returns `.error` if a proxy
variable is set to a malformed or unsupported URL instead of silently bypassing. -/
def Proxy.fromEnv : IO (Except String (Option Proxy)) :=
  return Proxy.ofVars (← Environment.vars ["HTTPS_PROXY", "https_proxy", "NO_PROXY", "no_proxy"])

/-- Every limit is explicit (rule 2.6). -/
structure Config where
  timeout_ms : Nat := 10000
  maxResponseBytes : Nat := 1048576
  /-- What an `https` server's certificate must chain to. -/
  trust : Tls.Trust := .system
  /-- Optional HTTP `CONNECT` proxy for `https` calls (read once via `Proxy.fromEnv`, rule 2.5). -/
  proxy : Option Proxy := none

private def onThread {α : Type} (work : IO α) : Async α := do
  -- Lean never updates in place a value held across an `await`, as an `Async` loop's state is.
  match ← Async.ofIOTask (IO.asTask work (prio := .dedicated)) with
  | .ok a => return a
  | .error e => throw e

private def recvNow (socket : TCP.Socket.Client) : IO (Option ByteArray) := do
  -- An `Async` run by `.block` whose result is discarded may not wait (issue #583).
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

private def converse (socket : TCP.Socket.Client) (address : Std.Net.SocketAddress)
    (request : ByteArray)
    (read : Response.Reader → ByteArray → Bool → Reading Response × Response.Reader) :
    Async (Option Response) := do
  socket.connect address
  socket.send request
  onThread do
    let mut reader : Response.Reader := {}
    repeat
      let arrived ← recvNow socket
      let (reading, now) := read reader (arrived.getD .empty) arrived.isNone
      reader := now
      if let .done answer := reading then
        return answer
    return none

/-- Send `CONNECT` over a connected TCP socket and read the proxy's response head on the current
OS thread (inside `onThread`). Returns any bytes received past `\r\n\r\n`. -/
def establishTunnelIO (socket : TCP.Socket.Client) (connectBytes : ByteArray)
    (limit : Nat) : IO ByteArray := do
  sendNow socket connectBytes
  let mut received := ByteArray.empty
  repeat
    let arrived ← recvNow socket
    let ended := arrived.isNone
    if let some chunk := arrived then
      received := received ++ chunk
    match Proxy.readConnectResponse limit received ended with
    | .more => pure ()
    | .done (.established _ rest) => return rest
    | .done (.rejected status) =>
      throw (IO.userError s!"proxy CONNECT rejected with status {status}")
    | .done .malformed =>
      throw (IO.userError "proxy CONNECT response was malformed")
  throw (IO.userError "proxy CONNECT ended without response")

/-- Over TLS on an already-connected socket: the handshake, the request, then what is decrypted
until the answer is whole. Only the server's `close_notify` ends the response: a connection that
ends without it may have been cut by an attacker, so a response framed by its end is then no
answer. -/
private def converseTlsConnected (socket : TCP.Socket.Client) (initial : ByteArray)
    (request : ByteArray) (session : Tls.Session)
    (read : Response.Reader → ByteArray → Bool → Reading Response × Response.Reader) :
    Async (Option Response) := do
  unless initial.isEmpty do session.feed initial
  let flush : Async Unit := do
    let out ← session.take
    unless out.isEmpty do socket.send out
  repeat
    let done ← session.handshake
    flush
    if done then break
    let some arrived ← socket.recv? 65536 | return none
    session.feed arrived
  session.write request
  flush
  onThread do
    let mut reader : Response.Reader := {}
    repeat
      let arrived ← recvNow socket
      if let some bytes := arrived then session.feed bytes
      let piece ← session.readAll
      sendNow socket (← session.take)
      let (reading, now) := read reader piece (← session.closed)
      reader := now
      if let .done answer := reading then
        match ← (do session.shutdown; sendNow socket (← session.take)).toBaseIO with
        | .ok () | .error _ => pure ()
        return answer
      if arrived.isNone then return none
    return none

private def converseTls (socket : TCP.Socket.Client) (address : Std.Net.SocketAddress)
    (request : ByteArray) (session : Tls.Session)
    (read : Response.Reader → ByteArray → Bool → Reading Response × Response.Reader) :
    Async (Option Response) := do
  socket.connect address
  converseTlsConnected socket .empty request session read

/-- Make one call: its response, or why there is none by the deadline (the address not found, the
connection, proxy tunnel, or handshake refused, with OpenSSL's reason, no whole answer, or the
time run out). The socket is closed whoever wins (`Async.within`): that fails what a call given up
on still waits for, and ends its task. -/
def exchangeExplained (call : Call) (config : Config) : Async (Except String Response) := do
  let wire := if call.headOnly then call.request.wireHead else call.request.wire
  let some request := wire call.authority | return .error "the request cannot be written"
  let activeProxy := Proxy.route config.proxy call.scheme call.host call.port
  let connectBytes? ← match activeProxy with
    | none => pure none
    | some proxy =>
      match Proxy.connectRequest call.host call.port proxy.credentials with
      | some bytes => pure (some (proxy, bytes))
      | none => return .error "the proxy CONNECT request cannot be written"
  let read := Response.Reader.receive (!call.headOnly) config.maxResponseBytes
  let socket ← TCP.Socket.Client.mk
  let attempt : Async (Except String Response) := do
    let res ← observing do
      let answer ← match connectBytes? with
        | some (proxy, connectBytes) =>
          let some address ← Net.resolve proxy.host proxy.port
            | return .error s!"no address for proxy {proxy.host}"
          socket.connect address
          let limit := min config.maxResponseBytes Proxy.connectMaxHeadBytes
          let leftover ← onThread (establishTunnelIO socket connectBytes limit)
          converseTlsConnected socket leftover request (← Tls.Session.start config.trust call.host) read
        | none =>
          let some address ← Net.resolve call.host call.port
            | return .error s!"no address for {call.host}"
          match call.scheme with
          | .http => converse socket address request read
          | .https =>
            converseTls socket address request (← Tls.Session.start config.trust call.host) read
      return match answer with
        | none => .error "the connection ended without a whole answer"
        | some r => .ok r
    match res with
    | .ok r => pure r
    | .error e => pure (.error (toString e))
  try return (← Async.within config.timeout_ms attempt).getD (.error "no answer by the deadline")
  finally socket.close

/-- Make one call: its response, or `none` if there is none by the deadline. -/
def exchange (call : Call) (config : Config) : Async (Option Response) :=
  (·.toOption) <$> exchangeExplained call config

/-- One request to a server on this machine, for tests: its response, or an error that says why
there is none. -/
def fetch (port : UInt16) (request : Request) (config : Config := {}) (host := "127.0.0.1") :
    IO Response := do
  match ← (exchangeExplained { host, port, request } config).block with
  | .ok response => return response
  | .error why => throw (IO.userError s!"lanes: no response from {host}:{port} to {request.target}: {why}")

/-- A stream of events from a server on this machine, for tests: the events read once `enough`
holds of them, or when the server ends the stream, or at the deadline. `onEvent` is run on each
event, in order, as it arrives and while the stream stays open, so that a test can act on what
the stream said and read what the stream says next; the deadline counts its time too. -/
def events (port : UInt16) (request : Request) (enough : List Sse.Event → Bool)
    (timeout_ms : Nat := 5000) (host := "127.0.0.1")
    (onEvent : Sse.Event → Async Unit := fun _ => pure ()) : IO (List Sse.Event) := do
  let some addr := Std.Net.IPv4Addr.ofString host | return []
  let some bytes := request.wire host | return []
  let socket ← TCP.Socket.Client.mk
  let received ← IO.mkRef ByteArray.empty
  let read : Async Unit := do
    socket.connect (.v4 ⟨addr, port⟩)
    socket.send bytes
    let mut told := 0
    repeat
      let some more ← socket.recv? 65536 | break
      received.modify (· ++ more)
      let events := Sse.received (← received.get)
      for e in events.drop told do onEvent e
      told := events.length
      if enough events then break
  try
    let reading ← (Async.within timeout_ms (discard (observing read))).asTask
    discard <| IO.ofExcept (← IO.wait reading)
  finally discard socket.close.toBaseIO
  return Sse.received (← received.get)

/-- Makes the call on a task of its own, so the worker that put the output out does not wait for
the network, and hands the answer back as an input. An answer that finds the inbox full is dropped. -/
def handler (port : Port σ) (config : Config := {})
    (input : σ.In → BaseIO Bool) (out : σ.Out) : Async Unit := do
  if let some (id, call) := port.called out then
    background do
      let answer ← match ← observing (exchange call config) with
        | .ok a => pure a
        | .error _ => pure none
      discard <| input (port.reply id answer)

/-- The call with `key` in `header`, by default `Idempotency-Key`, the header Stripe reads,
unless it has one. A key already in the call comes first: the application chose it from its own
data, and its own retries, and its own calls made outside the adapter, carry it too. -/
def Call.keyed (key : String) (call : Call) (header := "Idempotency-Key") : Call :=
  if (headerValue? call.request.headers header).isSome then call
  else { call with request := { call.request with
    headers := call.request.headers ++ [(header, key)] } }

/-- `handler`, with the idempotency key the application gives for each output (`Call.keyed`):
a key it chose from its own data, such as the id of the payment, so that a call made again, by
the application or after a restart, carries the key it carried the first time, and a service
that takes keys, as Stripe does, has its effect once. With no key, the call is made as it is. -/
def handlerKeyed (port : Port σ) (key : σ.Out → Option String)
    (config : Config := {}) (input : σ.In → BaseIO Bool) (out : σ.Out) : Async Unit := do
  if let some (id, call) := port.called out then
    let call := match key out with
      | some k => call.keyed k
      | none => call
    background do
      let answer ← match ← observing (exchange call config) with
        | .ok a => pure a
        | .error _ => pure none
      discard <| input (port.reply id answer)

end Lanes.Http.Client
