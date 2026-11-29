/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Tests.Direct
import Tests.Ops

/-!
`Http.serveCores` over sockets, with a store made on each core's thread that holds no socket:
a call that ends at a later tick, a request the gate refuses meanwhile, a call that ends at
once, the operators' endpoints with the counts of every core, readiness while draining, and a
stop with a request in flight.
-/

namespace Tests.CoresLive

open Lanes Lanes.Http Tests.Direct

/-- A call for `true` ends committed at the first tick after `held` is resolved, and a call for
`false` ends at once, unknown. `calls` notes the calls made. -/
def backend (calls : IO.Ref (List Q)) (held : IO.Promise Unit) : Cores.Backend Q A := fun seat => do
  let waiting ← IO.mkRef ([] : List (Db.Call Q))
  return {
    call := fun c => do
      calls.modify (· ++ [c.request])
      if c.request then waiting.modify (c :: ·)
      else seat.reply { id := c.id, result := .unknown }
    ready := fun _ _ => pure ()
    tick := do
      if ← held.isResolved then
        for c in ← waiting.modifyGet fun w => (w, []) do
          seat.reply { id := c.id, result := .committed 7 }
    wakeAt := pure none
    stop := pure () }

def get (port : UInt16) (path : String) : IO Response :=
  Client.fetch port { method := .get, path := [path] }

/-- The sum of the samples of `name`, whatever their labels. -/
def total (page name : String) : Nat :=
  ((page.splitOn "\n").filterMap fun line =>
    if line.startsWith (name ++ "{") || line.startsWith (name ++ " ") then
      (line.splitOn " ").getLast?.bind String.toNat?
    else none).sum

def untilCalled (calls : IO.Ref (List Q)) : IO Unit := do
  for _ in [0:300] do
    if (← calls.get).isEmpty then IO.sleep 10

open Std Std.Async in
/-- A second request on a kept connection, with the client's end sent at once behind it: whether
the server answered it and closed within two seconds. -/
def halfClose (port : UInt16) : Async Bool := do
  let socket ← TCP.Socket.Client.mk
  socket.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  let request := "GET /abort HTTP/1.1\r\nHost: localhost\r\n\r\n".toUTF8
  socket.send request
  let some _ ← socket.recv? 4096 | return false
  socket.send request
  socket.shutdown
  let rest : Async (Option ByteArray) := do
    let mut received := ByteArray.empty
    repeat
      match ← socket.recv? 4096 with
      | some bytes => received := received ++ bytes
      | none => break
    return some received
  let got ← Async.race rest (do Async.sleep 2000; return none)
  socket.close
  return got.any fun bytes => ((String.fromUTF8? bytes).getD "").endsWith "unknown\n"

def gated : IO (List (String × Bool)) := do
  let calls ← IO.mkRef ([] : List Q)
  let held : IO.Promise Unit ← IO.Promise.new
  let lines ← IO.mkRef #[]
  let server ← serveCores bridge (backend calls held)
    { port := 0, cores := 1, gate := { maxPending := 1, requestTimeout_ms := 5000 }
      ops := Tests.Ops.opsConfig lines }
  let some port := server.port | return [("cores: the server reports its port", false)]
  let waiting ← IO.asTask (prio := .dedicated) (get port "commit")
  untilCalled calls
  let refused ← get port "commit"
  let inFlight ← server.inFlight
  held.resolve ()
  let first ← IO.ofExcept (← IO.wait waiting)
  let atOnce ← get port "abort"
  let missing ← get port "nowhere"
  let alive ← (Tests.Web.fetch port "/healthz").block
  let ready ← (Tests.Web.fetch port "/readyz").block
  let page ← (Tests.Web.fetch port "/metrics").block
  let mut closed := 0
  for _ in [0:40] do
    if ← (halfClose port).block then closed := closed + 1
  server.drain
  let draining ← (Tests.Web.fetch port "/readyz").block
  let served ← get port "abort"
  server.stop.block
  let after ← (get port "abort").toBaseIO
  return [
    ("cores: a call that ends at a later tick is answered with its result",
      answer (.ok first) == some (200, "7\n")),
    ("cores: a request the gate refuses is answered 503, and no call is made for it",
      refused.status == 503 && inFlight == 1 && (← calls.get).take 2 == [true, false]),
    ("cores: a call that ends at once is answered with its result",
      answer (.ok atOnce) == some (504, "unknown\n")),
    ("cores: a request the bridge does not decode is answered by it", missing.status == 404),
    ("cores: liveness and readiness answer 200",
      Tests.Ops.status alive == "200" && Tests.Ops.status ready == "200"),
    ("cores: the metrics page has the server's counts and the application's",
      total page "lanes_http_requests_total" == 6 && total page "app_orders_total" == 7
        && Tests.Ops.valueOf page "lanes_http_connections" == some 1),
    ("cores: every request is in the access log", (← lines.get).size == 89),
    ("cores: a request sent with the client's end behind it is answered, and the connection closes, 40 times of 40",
      closed == 40),
    ("cores: readiness answers 503 while draining, and requests are still served",
      Tests.Ops.status draining == "503" && served.status == 504),
    ("cores: a server that has stopped takes no connection", !after.toBool) ]

/-- Two cores, each with its own gate, store and counts: every request is answered, and the
metrics page of whichever core answers it has the requests of both. Then a stop with a request
in flight. -/
def spread : IO (List (String × Bool)) := do
  let calls ← IO.mkRef ([] : List Q)
  let held : IO.Promise Unit ← IO.Promise.new
  let lines ← IO.mkRef #[]
  let server ← serveCores bridge (backend calls held)
    { port := 0, cores := 2, ops := Tests.Ops.opsConfig lines }
  let some port := server.port | return [("cores: the server reports its port", false)]
  let mut statuses := []
  for _ in [0:12] do statuses := (← get port "abort").status :: statuses
  let page ← (Tests.Web.fetch port "/metrics").block
  calls.set []
  let waiting ← IO.asTask (prio := .dedicated) (get port "commit")
  untilCalled calls
  server.stop.block
  let stopped ← IO.wait waiting
  return [
    ("cores: two cores answer every request", statuses.all (· == 504) && statuses.length == 12),
    ("cores: the metrics page adds the counts of every core",
      total page "lanes_http_requests_total" == 12),
    ("cores: a request in flight when the server stops is answered 503",
      (stopped.toOption.map (·.status)) == some 503) ]

def live : IO (List (String × Bool)) :=
  return (← gated) ++ (← spread)

end Tests.CoresLive
