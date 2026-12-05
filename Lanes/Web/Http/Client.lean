/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Outside.Basic
public import Lanes.Web.Http.Proxy
public import Lanes.Lib.Net.Tls
public import Lanes.Lib.Net.Url
public import Lanes.Lib.Pool

/-!
Pure HTTP client data types and outside model: `Call`, `Scheme` (from `Proxy`), `Port`, `outside`,
`Config`, `EndpointKey`, and `PoolConfig`. Kept free of IO so pure service clients such as
`Lanes.Services.S3.Basic` do not import trusted IO modules.
-/

@[expose] public section

namespace Lanes.Http.Client

open Lanes.Model

variable {In Out : Type}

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

/-- Which outputs are calls and which inputs answer them. `none` for a response means there was
none: the service could not be reached, took too long, or answered what is not HTTP. -/
structure Port (In Out : Type) where
  called : Out → Option (Nat × Call)
  reply : (call : Nat) → Option Response → In
  replied : In → Option Nat

/-- What a service may do: answer a call that is open, once, with any response or with none. It
may also never answer, so whoever calls keeps its own deadline. It remembers the open calls. -/
def outside (port : Port In Out) : Outside In Out (List Nat) where
  init := []
  allow calls x :=
    match port.replied x with
    | some call => if call ∈ calls then some (calls.erase call) else none
    | none => none
  observe calls out :=
    match port.called out with
    | some (call, _) => call :: calls
    | none => calls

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

end Lanes.Http.Client
