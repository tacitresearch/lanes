/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Rpc
public import Lanes.Web.Http.Proxy
public import Lanes.Lib.Net.Tls
public import Lanes.Lib.Net.Url
public import Lanes.Lib.Pool

/-!
Pure HTTP client data types: `Call`, `Scheme` (from `Proxy`), `Failure`, `Config`, `EndpointKey`,
and `PoolConfig`. Kept free of IO so pure service clients such as `Lanes.Services.S3.Basic` do not
import trusted IO modules.

Use it for a call to another service: a `Call` performed by a handler's `HandlerM.call` (modelled,
so the checker explores its failures) or by a job (`Jobs.http`, `Lanes.Web.IO.Client` on a
connection pool). Instead of: an HTTP request made from `IO` inside a handler or a transaction.
-/

@[expose] public section

namespace Lanes.Http.Client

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

/-- The call with `key` in `header`, by default `Idempotency-Key`, the header Stripe reads,
unless it has one. A key already in the call comes first: the application chose it from its own
data, and its own retries, and its own calls made outside the adapter, carry it too. -/
def Call.keyed (key : String) (call : Call) (header := "Idempotency-Key") : Call :=
  if (headerValue? call.request.headers header).isSome then call
  else { call with request := { call.request with
    headers := call.request.headers ++ [(header, key)] } }

/-- Why a call has no response. -/
inductive Failure where
  /-- The request, or the proxy's `CONNECT`, cannot be written. -/
  | unwritable
  | noAddress (host : String)
  /-- The connection to the server, or to the proxy, could not be made. -/
  | connect (reason : String)
  /-- The proxy answered `CONNECT` with a status other than 2xx. -/
  | proxyRejected (status : Nat)
  /-- The proxy's answer to `CONNECT` was malformed or missing. -/
  | proxyFailed (reason : String)
  /-- The TLS handshake failed, with OpenSSL's reason. -/
  | tls (reason : String)
  | timedOut
  /-- What came was not a whole answer within `Config.maxResponseBytes`: the connection ended
  first, or the answer was malformed or too long. -/
  | incomplete
  /-- Sending or receiving failed once connected. -/
  | broken (reason : String)
  /-- The pool's connections to the origin, and its queue for them, are full. -/
  | poolFull
  | poolClosed
  /-- The pool could not open a connection to the origin, or had no fresh one to give. -/
  | noConnection
  deriving DecidableEq, Repr, Hashable

instance : ToString Failure where
  toString
    | .unwritable => "the request cannot be written"
    | .noAddress host => s!"no address for {host}"
    | .connect reason => s!"could not connect: {reason}"
    | .proxyRejected status => s!"proxy CONNECT rejected with status {status}"
    | .proxyFailed reason => s!"proxy CONNECT failed: {reason}"
    | .tls reason => s!"TLS failed: {reason}"
    | .timedOut => "no answer by the deadline"
    | .incomplete => "the connection ended without a whole answer"
    | .broken reason => s!"the connection broke: {reason}"
    | .poolFull => "connection pool is full"
    | .poolClosed => "connection pool is closed"
    | .noConnection => "could not open connection"

/-- Map an HTTP client exchange result into an `Rpc.Reply`: any transport, proxy, TLS, timeout,
or pool failure maps to `.unknown` because the remote effect may or may not have occurred. -/
def Failure.toReply {α : Type} : Except Failure α → Rpc.Reply α
  | .ok a => .answer a
  | .error .unwritable | .error (.noAddress _) | .error (.connect _)
  | .error (.proxyRejected _) | .error (.proxyFailed _) | .error (.tls _) | .error .timedOut
  | .error .incomplete | .error (.broken _) | .error .poolFull | .error .poolClosed
  | .error .noConnection => .unknown

/-- Every limit is explicit. -/
structure Config where
  timeout_ms : Nat := 10000
  maxResponseBytes : Nat := 1048576
  /-- What an `https` server's certificate must chain to. -/
  trust : Tls.Trust := .system
  /-- Optional HTTP `CONNECT` proxy for `https` calls (read once via `Proxy.fromEnv`). -/
  proxy : Option Proxy := none

/-- Pool key identifying one origin `(scheme, host, port)` and its effective `CONNECT` proxy, so
tunneled and direct connections never share a pool. -/
structure EndpointKey where
  scheme : Scheme
  host : String
  port : UInt16
  proxy : Option Proxy := none
  deriving DecidableEq, Hashable, Repr

/-- Explicit bounds for `Http.Client.Pool`. -/
structure PoolConfig where
  /-- Per-origin connection pool limits (`max`, `waiting_max`). -/
  perHost : Lanes.Pool.Config := { max := 8, waiting_max := 64 }
  /-- Maximum distinct `(scheme, host, port, proxy)` origin pools kept at once (oldest evicted). -/
  hosts_max : Nat := 64
  /-- Idle connection lifetime in milliseconds; older connections are discarded before reuse. -/
  idle_ms : Nat := 60000
  /-- Per-request timeout, response byte limit, TLS trust store, and optional HTTPS proxy. -/
  client : Config := {}

/-- Whether a call uses a safe HTTP method that may be retried once on a stale pooled socket. -/
def isSafeToRetry (call : Call) : Bool :=
  call.headOnly || match call.request.method with
    | .get | .head | .options => true
    | .post | .put | .patch | .delete => false

/-- Join accumulated reverse-ordered received chunks onto `base` with pre-allocated capacity `total`. -/
def joinChunks (base : ByteArray) (revChunks : List ByteArray) (total : Nat) : ByteArray :=
  if revChunks.isEmpty then base
  else
    let out := ByteArray.emptyWithCapacity total
    let out := out ++ base
    revChunks.reverse.foldl (fun acc c => acc ++ c) out

/-- Whether the HTTP client reader can safely defer calling `Response.Reader.receive` until more
bytes arrive: only for a fixed-length body still below `stop` or an EOF-delimited `.toEnd` body,
never on EOF or past `limit`, and never while parsing heads, chunks, or trailers. -/
def canDefer (seen : Response.Seen) (ended : Bool) (total limit : Nat) : Bool :=
  if ended || limit < total then false
  else match seen with
    | .length stop => total < stop
    | .toEnd => true
    | .head _ _ | .chunks _ | .trailer _ _ => false

end Lanes.Http.Client
