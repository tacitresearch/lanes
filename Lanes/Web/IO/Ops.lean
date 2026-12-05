/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Crypto.Random
public import Lanes.Runtime.IO.Log
public import Std.Async
public import Std.Sync
public import Lanes.Web.Http.Ops

/-!
The IO of what the HTTP server tells its operators. It keeps the server's counts in a reference,
times each request, writes its line of the access log and tags its response with a request id,
and answers the operators' requests with what `Http.Ops` decides. What is counted, which request
is the operators', what each answers, what an id may be and what a line holds are decided there,
pure and proved.

It never enters a system and never changes what enters one: an operator's request is answered
here, before the request is prepared or has an id; any other request goes on as it came.
With nothing configured, `front` returns what it is
given.
-/

public section

namespace Lanes.Http

/-- What a server keeps for its operators. -/
structure Ops where
  private mk ::
  config : OpsConfig
  private stats : IO.Ref (Ops.Stats config.latencyBounds_us)
  private draining : IO.Ref Bool
  /-- The counts of each core of a server on loops (`part`). -/
  private parts : IO.Ref (Array (IO.Ref (Ops.Stats config.latencyBounds_us)))

namespace Ops

/-- What the server reads of itself when an operator asks. -/
structure Probe where
  stopping : Bool
  connections : Nat
  inflight : Nat

def new (config : OpsConfig) : BaseIO Ops :=
  return { config, stats := ← IO.mkRef {}, draining := ← IO.mkRef false, parts := ← IO.mkRef #[] }

/-- What one core of the server keeps: counts of its own, which only its thread writes, and the
rest shared. The metrics page of any core adds the counts of them all. -/
def part (ops : Ops) : BaseIO Ops := do
  let stats ← IO.mkRef {}
  ops.parts.modify (·.push stats)
  return { ops with stats }

/-- From now on readiness answers `503`, so that a load balancer stops sending requests. -/
def drain (ops : Ops) : BaseIO Unit :=
  ops.draining.set true

/-- A connection was closed on accepting it: the server had no room for it. -/
def refused (ops : Ops) : BaseIO Unit := do
  if ops.config.counting then ops.stats.modify (·.refuse)

/-- The system could not give the server a connection. -/
def unaccepted (ops : Ops) : BaseIO Unit := do
  if ops.config.counting then ops.stats.modify (·.unaccept)

/-- A connection refused a request itself, with `status`: counted, and written to the access
log. -/
def refusal (ops : Ops) (status : Nat) : BaseIO Unit := do
  if ops.config.counting then ops.stats.modify (·.refusal status)
  if ops.config.accessLog.isOn then
    ops.config.accessLog.write (Refused.line { time_ms := ← Clock.wallMsOrZero, status })

def health (ops : Ops) (probe : Probe) : BaseIO Health :=
  return { stopping := probe.stopping || (← ops.draining.get) }

/-- The server's counts, then what `OpsConfig.metrics` reads. -/
def metrics (ops : Ops) (probe : Probe) : BaseIO (List Metrics.Family) := do
  let ready := (← ops.health probe).ready
  let gauges := { connections := probe.connections, inflight := probe.inflight, ready }
  let parts ← ops.parts.get
  let own ← if parts.isEmpty then ops.stats.get else pure {}
  let stats ← parts.foldlM (fun sum part => return sum.add (← part.get)) own
  return families stats gauges ++ (← ops.config.metrics)

/-- The metrics page. -/
def page (ops : Ops) (probe : Probe) : BaseIO String :=
  return Metrics.render (← ops.metrics probe)

/-- A new request id, from eight random bytes. -/
def freshId : BaseIO String := do
  match ← (Random.randomBytes 8).toBaseIO with
  | .ok bytes => return RequestId.ofBytes bytes.data.toList
  | .error _ => return toString (← IO.monoNanosNow)

/-- Wrap a response callback with operators' timing, metrics counters, access log entry, and
`X-Request-Id` tagging. Used by both `front` and upgraded/streamed request heads (WS/SSE/streams). -/
def observe (ops : Ops) (request : Request) (answer : Response → BaseIO Unit) :
    BaseIO (Response → BaseIO Unit) := do
  if !ops.config.active then return answer
  let config := ops.config
  let start ← IO.monoNanosNow
  let tagged := config.requestIds || config.accessLog.isOn
  let id ← if !tagged then pure "" else
    match (request.header? "x-request-id").bind (RequestId.accept? config.requestIdMax) with
    | some id => pure id
    | none => freshId
  let traceparent := if config.traceContext then
    (request.header? "traceparent").bind TraceParent.accept?
  else none
  return fun response => do
    let duration_us := ((← IO.monoNanosNow) - start) / 1000
    if config.counting then
      ops.stats.modify (·.answered request.method response.status duration_us)
    if config.accessLog.isOn then
      config.accessLog.write <| Access.line {
        time_ms := ← Clock.wallMsOrZero, method := request.method, path := request.path
        status := response.status, duration_us, bytes := response.body.size, requestId := id
        traceparent }
    answer (if config.requestIds then RequestId.tag id response else response)

/--
`submit` with the operators' part around it, for a connection from `peer`: an operator's request
is answered here, from `probe`; any other goes to `submit`. Either way its answer is counted,
logged and tagged with its request id before it is handed on. When `offloadMetrics` is given,
`/metrics` rendering runs off the core event loop.
-/
def frontOffloaded (ops : Ops) (probe : BaseIO Probe) (peer : Option Ip.Addr)
    (submit : Request → (Response → BaseIO Unit) → BaseIO Unit)
    (offloadMetrics : Option (IO Response → (Response → BaseIO Unit) → BaseIO Unit)) :
    Request → (Response → BaseIO Unit) → BaseIO Unit :=
  if !ops.config.active then submit
  else fun request answer => do
    let finish ← ops.observe request answer
    match route? ops.config peer request with
    | some endpoint =>
      if endpoint == .metrics then
        match offloadMetrics with
        | some runOff =>
          runOff (do
            let p ← probe
            let page ← ops.page p
            return Ops.answer .metrics (← ops.health p) page) finish
        | none =>
          let p ← probe
          let page ← ops.page p
          finish (Ops.answer endpoint (← ops.health p) page)
      else
        let p ← probe
        finish (Ops.answer endpoint (← ops.health p) "")
    | none => submit request finish

/--
`submit` with the operators' part around it, for a connection from `peer`: an operator's request
is answered here, from `probe`; any other goes to `submit`. Either way its answer is counted,
logged and tagged with its request id before it is handed on.
-/
def front (ops : Ops) (probe : BaseIO Probe) (peer : Option Ip.Addr)
    (submit : Request → (Response → BaseIO Unit) → BaseIO Unit) :
    Request → (Response → BaseIO Unit) → BaseIO Unit :=
  ops.frontOffloaded probe peer submit none

end Ops

end Lanes.Http
