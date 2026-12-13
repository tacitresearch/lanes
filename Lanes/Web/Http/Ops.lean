/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Metrics
public import Lanes.Lib.Crypto.Native
public import Lanes.Lib.Encoding.Json
public import Lanes.Lib.Log
public import Lanes.Lib.Net.Ip
public import Lanes.Web.Http.Basic

/-!
What the HTTP server tells its operators, as pure functions: which requests are theirs (a
metrics page, liveness, readiness), what each answers, the server's counts and how they render
as metrics, a request id taken from the client or made, and a line of the access log. The metrics
page holds the server's counts, then what `OpsConfig.metrics` reads.

Nothing here reaches a system: an operator's request is answered by the server.
With the default configuration no request is the
operators' (`route?_default`), and a request is one only at a path configured for it
(`route?_some`). The metrics page is answered only to a peer `OpsConfig.metricsAccess` allows, by
default one on a loopback address, however the client wrote its path (`route?_metrics`), and to
any other as if there were none (`route?_hidden`); liveness and readiness answer every peer
alike (`route?_peer`). Readiness answers `200` exactly when the server is
not stopping (`answer_ready`). A request id taken from a client is bounded and has only letters,
digits and `-._` (`RequestId.accept?_eq_some`), and so does one made (`RequestId.accept?_ofBytes`);
a response carries exactly one (`header_tag`). A line of the access log is a log record
(`Lanes/Lib/Log.lean`): one line, the JSON text of its record (`Ops.Access.parse_line`, in
`Lanes/Web/Http/OpsSound.lean`). It holds the method, the path without its query, the status,
the time taken, the size of the body and the request id; never a header, a query or a body.
A request the connection refuses itself (`Conn.refused`) is counted by its status and logged with
its status alone (`Ops.Refused`), for it was not read as a request.
-/

@[expose] public section

namespace Lanes.Http

/-- Who may read the metrics page. Its path is matched after percent-decoding, so a rule of a
load balancer on the path as written (`/metrics`) lets `/%6Detrics` by; this is what keeps the
page from the internet. -/
inductive MetricsAccess where
  /-- A peer on a loopback address whose request no proxy passed on (`relayed`): a scraper on
  the same machine. A reverse proxy there that adds none of those headers must refuse the path
  itself. -/
  | loopback
  /-- A request with `Authorization: Bearer` and this token, compared in a time that depends on the
  lengths only. -/
  | token (secret : String)
  /-- Every peer: only where something else keeps the page from the internet. -/
  | anyone
  deriving DecidableEq, Repr

/-- Everything is off by default. A path is the request's path as the server reads it, with no
query (`/metrics`). -/
structure OpsConfig where
  /-- The metrics page, in the Prometheus text format. -/
  metricsPath : Option String := none
  /-- Who may read it. Any other peer is answered `404` at its path. -/
  metricsAccess : MetricsAccess := .loopback
  /-- More metrics for the page, read each time it is asked for: a store's counts, or an
  application's own. -/
  metrics : BaseIO (List Metrics.Family) := pure []
  /-- `200` while the server answers at all. -/
  livenessPath : Option String := none
  /-- `200` once the runtime has booted, and `503` from `Server.drain` or `stop`. -/
  readinessPath : Option String := none
  accessLog : Log.Sink := .off
  /-- Answer every request with an `X-Request-Id`: the client's if it is well formed, else a
  new one. The access log carries it either way. -/
  requestIds : Bool := false
  requestId_max : Nat := 64
  /-- Extract a valid W3C `traceparent` header into the structured access log (arbitrary values are
  ignored so untrusted headers never enter the log). -/
  traceContext : Bool := false
  /-- The bounds of the latency histogram. -/
  latencyBounds_us : List Nat :=
    [1000, 2500, 5000, 10000, 25000, 50000, 100000, 250000, 500000, 1000000, 2500000, 5000000,
      10000000]

namespace OpsConfig

/-- Whether the server keeps counts: only for a metrics page. -/
def counting (c : OpsConfig) : Bool :=
  c.metricsPath.isSome

/-- Whether anything is on. When nothing is, the server is as it was without operators. -/
def active (c : OpsConfig) : Bool :=
  c.metricsPath.isSome || c.livenessPath.isSome || c.readinessPath.isSome || c.accessLog.isOn
    || c.requestIds || c.traceContext

end OpsConfig

namespace Ops

/-- The path as text, each segment percent-encoded again, with no query. -/
def pathText (path : List String) : String :=
  if path.isEmpty then "/" else String.join (path.map fun s => "/" ++ percentEncode s)

inductive Endpoint where
  | metrics
  /-- The metrics page, asked for by a peer it is not for: `404`, as if there were none. -/
  | hidden
  | live
  | ready
  deriving DecidableEq, Repr

/-- Whether the peer is on a loopback address. `none` is a peer the server could not read. -/
def fromLoopback (peer : Option Ip.Addr) : Bool :=
  peer.any Ip.Addr.isLoopback

/-- The token of an `Authorization: Bearer` header. -/
def bearer? (r : Request) : Option String :=
  (r.header? "authorization").bind fun v =>
    match v.splitOn " " with
    | [scheme, token] => if scheme.toLower == "bearer" && !token.isEmpty then some token else none
    | _ => none

/-- Whether a proxy says it passed `r` on: it carries a header a proxy adds for the client it
speaks for. A reverse proxy on the same machine reaches the server from a loopback address
whoever its client is, so such a request is not the machine's own. -/
def relayed (r : Request) : Bool :=
  ["x-forwarded-for", "forwarded", "x-real-ip", "via"].any fun name => (r.header? name).isSome

/-- Whether `access` lets `peer` read the metrics page with request `r`. -/
def allows : MetricsAccess → Option Ip.Addr → Request → Bool
  | .loopback, peer, r => fromLoopback peer && !relayed r
  | .token secret, _, r =>
    (bearer? r).any fun given => Bytes.same given.toUTF8 secret.toUTF8
  | .anyone, _, _ => true

theorem allows_eq_true {a : MetricsAccess} {peer : Option Ip.Addr} {r : Request} :
    allows a peer r = true ↔
      (a = .loopback ∧ fromLoopback peer = true ∧ relayed r = false) ∨ a = .anyone ∨
      ∃ secret, a = .token secret ∧ bearer? r = some secret := by
  cases a with
  | loopback => simp [allows]
  | anyone => simp [allows]
  | token secret =>
    simp only [allows, Option.any_eq_true, Bytes.same_iff, String.toUTF8,
      String.toByteArray_inj, reduceCtorEq, MetricsAccess.token.injEq, false_and, false_or]
    constructor
    · rintro ⟨given, h, rfl⟩
      exact ⟨given, rfl, h⟩
    · rintro ⟨_, rfl, h⟩
      exact ⟨_, h, rfl⟩

/-- The operators' endpoint a request from `peer` asks for, if any: a `GET` at a configured
path. -/
def route? (c : OpsConfig) (peer : Option Ip.Addr) (r : Request) : Option Endpoint :=
  if r.method != .get then none
  else
    let path := some (pathText r.path)
    if c.metricsPath == path then
      some (if allows c.metricsAccess peer r then .metrics else .hidden)
    else if c.livenessPath == path then some .live
    else if c.readinessPath == path then some .ready
    else none

theorem route?_default (peer : Option Ip.Addr) (r : Request) : route? {} peer r = none := by
  simp [route?]

/-- Only a `GET` at a path configured for it is the operators'. -/
theorem route?_some {c : OpsConfig} {peer : Option Ip.Addr} {r : Request} {e : Endpoint}
    (h : route? c peer r = some e) :
    r.method = .get ∧ (c.metricsPath = some (pathText r.path) ∨
      c.livenessPath = some (pathText r.path) ∨ c.readinessPath = some (pathText r.path)) := by
  unfold route? at h
  split at h
  · simp at h
  · rename_i hm
    refine ⟨by simpa using hm, ?_⟩
    by_cases h1 : c.metricsPath = some (pathText r.path)
    · exact .inl h1
    by_cases h2 : c.livenessPath = some (pathText r.path)
    · exact .inr (.inl h2)
    by_cases h3 : c.readinessPath = some (pathText r.path)
    · exact .inr (.inr h3)
    simp [h1, h2, h3] at h

/-- The metrics page is answered only to a peer the configuration lets in. The path is compared
once decoded, so this holds however it was written. -/
theorem route?_metrics {c : OpsConfig} {peer : Option Ip.Addr} {r : Request}
    (h : route? c peer r = some .metrics) :
    (c.metricsAccess = .loopback ∧ fromLoopback peer = true ∧ relayed r = false) ∨
      c.metricsAccess = .anyone ∨
      ∃ secret, c.metricsAccess = .token secret ∧ bearer? r = some secret := by
  refine allows_eq_true.mp ?_
  dsimp only [route?] at h
  split at h
  · simp at h
  · split at h
    · split at h
      · assumption
      · simp at h
    · split at h
      · simp at h
      · split at h <;> simp at h

/-- By default, only to a peer on a loopback address, and not through a proxy that names the
client it speaks for. -/
theorem route?_metrics_loopback {c : OpsConfig} {peer : Option Ip.Addr} {r : Request}
    (hc : c.metricsAccess = .loopback) (h : route? c peer r = some .metrics) :
    fromLoopback peer = true ∧ relayed r = false := by
  rcases route?_metrics h with ⟨_, h⟩ | h | ⟨_, h, _⟩ <;> simp_all

/-- A `GET` at the metrics page's path, from a peer it is not for, is answered as no page. -/
theorem route?_hidden {c : OpsConfig} {peer : Option Ip.Addr} {r : Request}
    (hm : r.method = .get) (hp : c.metricsPath = some (pathText r.path))
    (ha : allows c.metricsAccess peer r = false) : route? c peer r = some .hidden := by
  simp [route?, hm, hp, ha]

/-- A `GET` at the metrics page's path, from a peer it is for, is answered the page. -/
theorem route?_allowed {c : OpsConfig} {peer : Option Ip.Addr} {r : Request}
    (hm : r.method = .get) (hp : c.metricsPath = some (pathText r.path))
    (ha : allows c.metricsAccess peer r = true) : route? c peer r = some .metrics := by
  simp [route?, hm, hp, ha]

/-- Liveness and readiness are the same to every peer: a load balancer, wherever it is, reaches
them. -/
theorem route?_peer {c : OpsConfig} {peer : Option Ip.Addr} {r : Request} {e : Endpoint}
    (he : e = .live ∨ e = .ready) (h : route? c peer r = some e) (other : Option Ip.Addr) :
    route? c other r = some e := by
  dsimp only [route?] at h ⊢
  split at h
  · simp at h
  · rename_i hm
    simp only [hm]
    split at h
    · split at h <;> rcases he with rfl | rfl <;> simp at h
    · rename_i h1
      simp only [h1]
      exact h

structure Health where
  /-- The server is draining or stopping. -/
  stopping : Bool

def Health.ready (h : Health) : Bool :=
  !h.stopping

/-- The line a server writes to standard error as it starts. Operators and scripts read it, so its
wording stays. -/
def startNotice (cores : Nat) : String :=
  s!"lanes: serving on {cores} loops"

def answer (e : Endpoint) (health : Health) (metrics : String) : Response :=
  match e with
  | .metrics => { headers := [("content-type", Metrics.contentType)], body := metrics.toUTF8 }
  | .hidden => .text "not found\n" 404
  | .live => .text "ok\n"
  | .ready => if health.ready then .text "ready\n" else .text "not ready\n" 503

/-- Readiness answers `200` exactly when the server is not stopping; otherwise `503`. -/
theorem answer_ready (health : Health) (metrics : String) :
    ((answer .ready health metrics).status = 200 ↔ health.stopping = false) ∧
    ((answer .ready health metrics).status = 503 ↔ ¬health.ready = true) := by
  cases hs : health.stopping <;>
    simp [answer, Health.ready, hs, Response.text, Response.ofText]

/-! ## Counts -/

def methodName : Method → String
  | .get => "GET"
  | .head => "HEAD"
  | .post => "POST"
  | .put => "PUT"
  | .patch => "PATCH"
  | .delete => "DELETE"
  | .options => "OPTIONS"

private def statusClass (status : Nat) : String :=
  toString (status / 100) ++ "xx"

/-- Add one to the count under `k`, or start it at one. -/
def bumpKey {κ : Type} [BEq κ] (k : κ) : List (κ × Nat) → List (κ × Nat)
  | [] => [(k, 1)]
  | (k', n) :: rest => if k' == k then (k', n + 1) :: rest else (k', n) :: bumpKey k rest

theorem lookup_bumpKey {κ : Type} [DecidableEq κ] (k j : κ) : ∀ l : List (κ × Nat),
    (bumpKey k l).lookup j = if j = k then some ((l.lookup j).getD 0 + 1) else l.lookup j
  | [] => by
    by_cases h : j = k
    · simp [bumpKey, List.lookup, h]
    · simp [bumpKey, List.lookup, h, beq_eq_false_iff_ne.mpr h]
  | (k', n) :: rest => by
    have ih := lookup_bumpKey k j rest
    by_cases hk : k' = k
    · subst hk
      by_cases h : j = k'
      · simp [bumpKey, List.lookup, h]
      · simp [bumpKey, List.lookup, h, beq_eq_false_iff_ne.mpr h]
    · by_cases h : j = k'
      · subst h; simp [bumpKey, List.lookup, hk]
      · simp [bumpKey, List.lookup, hk, ih, beq_eq_false_iff_ne.mpr h]

/-- Add `n` to the count under `k`, or start it at `n`. -/
private def addKey {κ : Type} [BEq κ] (k : κ) (n : Nat) : List (κ × Nat) → List (κ × Nat)
  | [] => [(k, n)]
  | (k', m) :: rest => if k' == k then (k', m + n) :: rest else (k', m) :: addKey k n rest

private theorem lookup_addKey {κ : Type} [DecidableEq κ] (k j : κ) (n : Nat) : ∀ l : List (κ × Nat),
    (addKey k n l).lookup j = if j = k then some ((l.lookup j).getD 0 + n) else l.lookup j
  | [] => by
    by_cases h : j = k
    · simp [addKey, List.lookup, h]
    · simp [addKey, List.lookup, h, beq_eq_false_iff_ne.mpr h]
  | (k', m) :: rest => by
    have ih := lookup_addKey k j n rest
    by_cases hk : k' = k
    · subst hk
      by_cases h : j = k'
      · simp [addKey, List.lookup, h]
      · simp [addKey, List.lookup, h, beq_eq_false_iff_ne.mpr h]
    · by_cases h : j = k'
      · subst h; simp [addKey, List.lookup, hk]
      · simp [addKey, List.lookup, hk, ih, beq_eq_false_iff_ne.mpr h]

/-- What the server counts. -/
structure Stats (bounds : List Nat) where
  /-- Answers, by method and status class. -/
  requests : List ((String × String) × Nat) := []
  latency : Metrics.Histogram bounds := {}
  /-- Connections closed on accepting them: the server had no room for them. -/
  refused : Nat := 0
  /-- Times the system could not give the server a connection. -/
  unaccepted : Nat := 0
  /-- Requests a connection refused itself, by status: `400`, `408`, `413`, `414`, `431`, `501`
  and `505`. -/
  refusals : List (Nat × Nat) := []
  /-- Offloaded calls whose request deadline passed before completion. -/
  offloadExpired : Nat := 0

namespace Stats

variable {bounds : List Nat}

@[no_expose] def answered (method : Method) (status duration_us : Nat) (s : Stats bounds) : Stats bounds :=
  { s with requests := bumpKey (methodName method, statusClass status) s.requests
           latency := s.latency.observe duration_us }

def refuse (s : Stats bounds) : Stats bounds :=
  { s with refused := s.refused + 1 }

def unaccept (s : Stats bounds) : Stats bounds :=
  { s with unaccepted := s.unaccepted + 1 }

def refusal (status : Nat) (s : Stats bounds) : Stats bounds :=
  { s with refusals := bumpKey status s.refusals }

def offloadExpire (s : Stats bounds) : Stats bounds :=
  { s with offloadExpired := s.offloadExpired + 1 }

/-- The counts of two cores of one server, as one. -/
@[no_expose] def add (a b : Stats bounds) : Stats bounds :=
  { requests := b.requests.foldl (fun l (k, n) => addKey k n l) a.requests
    latency := a.latency.add b.latency
    refused := a.refused + b.refused
    unaccepted := a.unaccepted + b.unaccepted
    refusals := b.refusals.foldl (fun l (k, n) => addKey k n l) a.refusals
    offloadExpired := a.offloadExpired + b.offloadExpired }

end Stats

/-- What is read when the page is asked for rather than counted. -/
structure Gauges where
  connections : Nat
  inflight : Nat
  ready : Bool
  /-- Offloaded calls currently queued or running (including timed-out work still holding a slot
  within `offload_max`). -/
  offloaded : Nat := 0

def families {bounds : List Nat} (s : Stats bounds) (g : Gauges) : List Metrics.Family :=
  [ { name := "lanes_http_requests_total", help := "Requests answered, by method and status class."
      series := .counter (s.requests.map fun ((m, c), n) => ([("method", m), ("status_class", c)], n)) },
    { name := "lanes_http_request_duration_seconds"
      help := "From a request read to its answer handed to its connection.", scale := 6
      series := .histogram bounds [([], s.latency)] },
    { name := "lanes_http_requests_in_flight", help := "Requests the runtime has taken and not answered."
      series := .gauge [([], g.inflight)] },
    { name := "lanes_http_offload_in_flight"
      help := "Offloaded jobs queued or running (including timed-out jobs still holding a slot)."
      series := .gauge [([], g.offloaded)] },
    { name := "lanes_http_offload_expired_total"
      help := "Offloaded calls whose deadline passed before completion."
      series := .counter [([], s.offloadExpired)] },
    { name := "lanes_http_connections", help := "Connections open."
      series := .gauge [([], g.connections)] },
    { name := "lanes_http_connections_refused_total", help := "Connections closed for want of room."
      series := .counter [([], s.refused)] },
    { name := "lanes_http_accepts_failed_total"
      help := "Times the system could not give the server a connection."
      series := .counter [([], s.unaccepted)] },
    { name := "lanes_http_requests_refused_total"
      help := "Requests a connection refused before any system saw them, by status."
      series := .counter (s.refusals.map fun (status, n) => ([("status", toString status)], n)) },
    { name := "lanes_ready", help := "1 when readiness answers 200."
      series := .gauge [([], if g.ready then 1 else 0)] } ]

/-! ## Request ids -/

namespace RequestId

def allowed (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '-' || c == '_'
    || c == '.'

/-- A client's id, if it is not empty, at most `max` characters, and only letters, digits and
`-._`: safe in a header and in a log. -/
def accept? (max : Nat) (s : String) : Option String :=
  if 0 < s.length && s.length ≤ max && s.toList.all allowed then some s else none

theorem accept?_eq_some {max : Nat} {s t : String} :
    accept? max s = some t ↔
      t = s ∧ 0 < s.length ∧ s.length ≤ max ∧ ∀ c ∈ s.toList, allowed c = true := by
  unfold accept?
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    simp only [Option.some.injEq]
    exact ⟨fun e => ⟨e.symm, h.1.1, h.1.2, h.2⟩, fun ⟨e, _⟩ => e.symm⟩
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    simp only [reduceCtorEq, false_iff, not_and]
    exact fun _ a b c => h ⟨⟨a, b⟩, c⟩

/-- Bytes as hexadecimal. -/
def ofBytes (b : List UInt8) : String :=
  String.ofList (b.flatMap fun x => [hexDigit (x.toNat / 16), hexDigit (x.toNat % 16)])

theorem allowed_hexDigit : ∀ k, k < 16 → allowed (hexDigit k) = true := by
  decide

/-- An id made from `n` random bytes is accepted from a client when `2 * n ≤ max`. -/
theorem accept?_ofBytes {max : Nat} {b : List UInt8} (hpos : 0 < b.length)
    (hmax : 2 * b.length ≤ max) : accept? max (ofBytes b) = some (ofBytes b) := by
  have len : (ofBytes b).length = 2 * b.length := by
    simp [ofBytes, List.length_flatMap, List.map_const', List.sum_replicate_nat, Nat.mul_comm]
  refine accept?_eq_some.mpr ⟨rfl, by omega, by omega, ?_⟩
  simp only [ofBytes, String.toList_ofList, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false]
  rintro c ⟨x, _, rfl | rfl⟩
  · exact allowed_hexDigit _ (by have := x.toNat_lt; omega)
  · exact allowed_hexDigit _ (Nat.mod_lt _ (by decide))

/-- The response with `x-request-id` set to `id`, and no other. -/
def tag (id : String) (r : Response) : Response :=
  { r with headers := r.headers.filter (·.1.toLower != "x-request-id") ++ [("x-request-id", id)] }

theorem header_tag (id : String) (r : Response) :
    (tag id r).headers.filter (·.1 == "x-request-id") = [("x-request-id", id)] := by
  simp only [tag, List.filter_append, List.filter_filter]
  have hnil : (r.headers.filter fun a =>
      (a.1 == "x-request-id") && (a.1.toLower != "x-request-id")) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x _ h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    exact h.2 (by rw [h.1]; apply String.ext; simp [String.toLower])
  rw [hnil]
  simp

end RequestId

/-! ## W3C Trace Context (`traceparent`) -/

namespace TraceParent

private def isLowerHex (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

@[no_expose] def allowed (c : Char) : Bool :=
  isLowerHex c || c == '-'

/-- Validate a W3C Trace Context `traceparent` header (`vv-<32hex>-<16hex>-<2hex>`): exact length
55, lowercase hex, version `!= "ff"`, non-zero trace-id, and non-zero parent-id. -/
@[no_expose] def accept? (s : String) : Option String :=
  if s.length == 55 && s.toList.all allowed then
    match s.splitOn "-" with
    | [ver, traceId, parentId, flags] =>
      if ver.length == 2 && traceId.length == 32 && parentId.length == 16 && flags.length == 2
          && ver != "ff"
          && ver.toList.all isLowerHex && traceId.toList.all isLowerHex
          && parentId.toList.all isLowerHex && flags.toList.all isLowerHex
          && traceId.toList.any (· != '0') && parentId.toList.any (· != '0') then
        some s
      else none
    | _ => none
  else none

/-- Every accepted `traceparent` has exact length 55 and contains only lowercase hex digits and
`-`: safe in headers and structured logs. -/
theorem accept?_safe {s t : String} (h : accept? s = some t) :
    t = s ∧ t.length = 55 ∧ ∀ c ∈ t.toList, allowed c = true := by
  unfold accept? at h
  split at h
  · rename_i hok
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
    have hts : t = s := by
      split at h
      · split at h
        · exact (Option.some.inj h).symm
        · cases h
      · cases h
    subst hts
    exact ⟨rfl, hok.1, hok.2⟩
  · cases h

end TraceParent

/-! ## The access log -/

/-- One request, as the access log records it. -/
structure Access where
  /-- Milliseconds since the epoch, by the wall clock. -/
  time_ms : Nat
  method : Method
  path : List String
  status : Nat
  duration_us : Nat
  /-- The size of the response's body. -/
  bytes : Nat
  requestId : String
  traceparent : Option String := none

/-- The record of a request, as `slog`'s JSON handler writes an attribute list: the time, `INFO`,
`request`, then the fields in a fixed order and the request id (plus validated `traceparent` when
present). -/
def Access.record (a : Access) : Log.Record where
  time_ms := a.time_ms
  level := .info
  msg := "request"
  attrs := [("method", .str (methodName a.method)), ("path", .str (pathText a.path)),
    ("status", .num a.status), ("duration_ms", .num (JsonNumber.ofDecimal a.duration_us 3)),
    ("bytes", .num a.bytes)]
    ++ match a.traceparent with
       | some tp => [("traceparent", .str tp)]
       | none => []
  requestId := some a.requestId

def Access.json (a : Access) : Json :=
  a.record.json

def Access.line (a : Access) : String :=
  Log.render a.record

/-- A request the connection refused itself, as the access log records it. -/
structure Refused where
  /-- Milliseconds since the epoch, by the wall clock. -/
  time_ms : Nat
  status : Nat

def Refused.record (a : Refused) : Log.Record where
  time_ms := a.time_ms
  level := .info
  msg := "refused"
  attrs := [("status", .num a.status)]

def Refused.json (a : Refused) : Json :=
  a.record.json

def Refused.line (a : Refused) : String :=
  Log.render a.record

/-- What the server reads of itself when an operator asks. -/
structure Probe where
  stopping : Bool
  connections : Nat
  inflight : Nat
  offloaded : Nat := 0

/-- Convert a server probe and readiness flag into metrics gauges. -/
def Probe.gauges (probe : Probe) (ready : Bool) : Gauges :=
  { connections := probe.connections, inflight := probe.inflight, ready, offloaded := probe.offloaded }

/-- Extract a validated W3C `traceparent` header when `traceContext` is enabled. -/
def traceParentOf? (config : OpsConfig) (request : Request) : Option String :=
  if config.traceContext then (request.header? "traceparent").bind TraceParent.accept? else none

/-- Build a JSON access log line for a completed request. -/
def accessLine (time_ms : Nat) (request : Request) (response : Response) (duration_us : Nat)
    (requestId : String) (traceparent : Option String) : String :=
  Access.line {
    time_ms, method := request.method, path := request.path
    status := response.status, duration_us, bytes := response.body.size, requestId, traceparent }

end Ops

end Lanes.Http
