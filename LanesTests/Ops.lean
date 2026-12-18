/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import LanesTests.Web
import LanesTests.Live
import LanesTests.Log

/-!
Metrics, health and the access log. The rendering against text checked by hand; who may read the
metrics page; then a server with all of it on: readiness once the runtime has booted, and while
draining; a scrape of the metrics page, with the metrics the configuration reads, its path
written as itself and percent-encoded, and the page hidden from a peer elsewhere; request ids; access-log lines read
back as JSON; a request the connection refuses, counted and logged; a connection refused at the
bound, counted; and the same inputs entering the system
with all of it on as with all of it off. Last, a process stopped by SIGTERM with a request in flight
(`Server.stopOnSignal`).
-/

namespace LanesTests.Ops

open Lanes Lanes.Http Lanes.Metrics Std Std.Async LanesTests.Live
open LanesTests.Log (field)

def sample : List Family :=
  [ { name := "http_requests_total", help := "Requests.\nWith a \\ backslash."
      series := .counter [([("method", "GET"), ("path", "/a\"b\nc\\d")], 3), ([], 0)] },
    { name := "temperature", help := "Degrees", scale := 1
      series := .gauge [([], -15), ([("room", "x")], 200)] },
    { name := "latency_seconds", help := "Latency.", scale := 3
      series := .histogram [5, 250, 1000]
        [([("route", "home")], Histogram.observeAll [5, 250, 1000] [1, 5, 6, 300, 2000])] },
    { name := "9 bad-name", help := "", series := .counter [([("bad label", "v")], 1)] } ]

def sampleText : String :=
  "# HELP http_requests_total Requests.\\nWith a \\\\ backslash.\n" ++
  "# TYPE http_requests_total counter\n" ++
  "http_requests_total{method=\"GET\",path=\"/a\\\"b\\nc\\\\d\"} 3\n" ++
  "http_requests_total 0\n" ++
  "# HELP temperature Degrees\n" ++
  "# TYPE temperature gauge\n" ++
  "temperature -1.5\n" ++
  "temperature{room=\"x\"} 20\n" ++
  "# HELP latency_seconds Latency.\n" ++
  "# TYPE latency_seconds histogram\n" ++
  "latency_seconds_bucket{route=\"home\",le=\"0.005\"} 2\n" ++
  "latency_seconds_bucket{route=\"home\",le=\"0.25\"} 3\n" ++
  "latency_seconds_bucket{route=\"home\",le=\"1\"} 4\n" ++
  "latency_seconds_bucket{route=\"home\",le=\"+Inf\"} 5\n" ++
  "latency_seconds_sum{route=\"home\"} 2.312\n" ++
  "latency_seconds_count{route=\"home\"} 5\n" ++
  "# HELP _9_bad_name \n" ++
  "# TYPE _9_bad_name counter\n" ++
  "_9_bad_name{bad_label=\"v\"} 1\n"

def access : Ops.Access :=
  { time_ms := 1700000000123, method := .get, path := ["videos", "42"], status := 200
    duration_us := 1500, bytes := 12, requestId := "abc" }

def awkward : Ops.Access :=
  { access with path := ["a\nb", "q\"x"], method := .post, status := 503, duration_us := 7 }

def loopback : Option Ip.Addr := Ip.parse "127.0.0.1"

def elsewhere : Option Ip.Addr := Ip.parse "10.0.3.7"

def isLoopback (text : String) : Option Bool :=
  (Ip.parse text).map (·.isLoopback)

def bearer (token : String) : String × String :=
  ("authorization", "Bearer " ++ token)

def metricsFrom (access : OpsConfig) (peer : Option Ip.Addr)
    (headers : List (String × String) := []) : Option Ops.Endpoint :=
  Ops.route? { access with metricsPath := some "/metrics" } peer
    { method := .get, path := ["metrics"], headers }

def health : OpsConfig :=
  { metricsPath := some "/metrics", livenessPath := some "/healthz", readinessPath := some "/readyz" }

def stats : Ops.Stats [1000] :=
  (({} : Ops.Stats [1000]).answered .get 200 500 |>.answered .get 204 2000
    |>.answered .post 503 10 |>.refuse |>.refusal 431 |>.refusal 400 |>.refusal 431)

def tests : List (String × Bool) :=
  let page := Metrics.render (Ops.families stats
    { connections := 2, inflight := 1, ready := true })
  [ ("ops: the start line says the loops",
      Ops.startNotice 4 == "lanes: serving on 4 loops"),
    ("ops: the request of an ops path is the one the server answers it at",
      let c : OpsConfig := { readinessPath := some "/readyz" }
      (Ops.get "/readyz").path == ["readyz"] && Ops.pathText (Ops.get "/readyz").path == "/readyz"
        && (Ops.get "readyz/").path == ["readyz"]
        && c.readinessPath == some (Ops.pathText (Ops.get "/readyz").path)),
    ("metrics: a page is rendered in the text format, escaped, as checked by hand",
      Metrics.render sample == sampleText),
    ("metrics: a valid name is left as it is and an invalid one made valid",
      sanitize "lanes_http_requests_total" == "lanes_http_requests_total"
        && sanitize "" == "_" && sanitize "a.b" == "a_b"),
    ("metrics: the server's counts render with their labels and gauges",
      page.contains "lanes_http_requests_total{method=\"GET\",status_class=\"2xx\"} 2\n"
        && page.contains "lanes_http_requests_total{method=\"POST\",status_class=\"5xx\"} 1\n"
        && page.contains "lanes_http_request_duration_seconds_bucket{le=\"0.001\"} 2\n"
        && page.contains "lanes_http_request_duration_seconds_count 3\n"
        && page.contains "lanes_http_request_duration_seconds_sum 0.00251\n"
        && page.contains "lanes_http_connections_refused_total 1\n"
        && page.contains "lanes_http_connections 2\n" && page.contains "lanes_ready 1\n"),
    ("metrics: the connections' own refusals are counted by status",
      page.contains "lanes_http_requests_refused_total{status=\"431\"} 2\n"
        && page.contains "lanes_http_requests_refused_total{status=\"400\"} 1\n"),
    ("ops: a refusal's line is its time, its status and nothing of the request",
      ({ time_ms := 1700000000123, status := 408 } : Ops.Refused).line
        == "{\"time\":\"2023-11-14T22:13:20.123Z\",\"level\":\"INFO\",\"msg\":\"refused\","
          ++ "\"status\":408}"),
    ("ops: an access line is the record's fields, in order",
      access.line == "{\"time\":\"2023-11-14T22:13:20.123Z\",\"level\":\"INFO\","
        ++ "\"msg\":\"request\",\"method\":\"GET\","
        ++ "\"path\":\"/videos/42\",\"status\":200,\"duration_ms\":1.5,\"bytes\":12,"
        ++ "\"request_id\":\"abc\"}"),
    ("ops: an awkward path stays on its line and reads back",
      !awkward.line.contains '\n'
        && field awkward.line "path" == some (.str "/a%0Ab/q%22x")
        && field awkward.line "duration_ms" == some (.num (JsonNumber.ofDecimal 7 3))
        && field awkward.line "method" == some (.str "POST")),
    ("ops: a client's request id is taken only when well formed and bounded",
      Ops.RequestId.accept? 64 "trace-42.a_b" == some "trace-42.a_b"
        && Ops.RequestId.accept? 64 "" == none && Ops.RequestId.accept? 64 "has space" == none
        && Ops.RequestId.accept? 4 "abcde" == none && Ops.RequestId.accept? 64 "é" == none
        && Ops.RequestId.accept? 64 "a\nb" == none),
    ("ops: an id made from bytes is hexadecimal",
      Ops.RequestId.ofBytes [0, 15, 171, 255] == "000FABFF"),
    ("ops: W3C traceparent accepts valid 55-char lowercase hex and rejects invalid version/zeros/casing/extra",
      let good := "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"
      let traced : Ops.Access := { access with traceparent := some good }
      Ops.TraceParent.accept? good == some good
        && Ops.TraceParent.accept? "ff-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01" == none
        && Ops.TraceParent.accept? "00-00000000000000000000000000000000-00f067aa0ba902b7-01" == none
        && Ops.TraceParent.accept? "00-4bf92f3577b34da6a3ce929d0e0e4736-0000000000000000-01" == none
        && Ops.TraceParent.accept? "00-4BF92F3577B34DA6A3CE929D0E0E4736-00f067aa0ba902b7-01" == none
        && Ops.TraceParent.accept? (good ++ "-extra") == none
        && field traced.line "traceparent" == some (.str good)
        && field access.line "traceparent" == none),
    ("ops: a response carries exactly one request id, replacing any casing",
      (Ops.RequestId.tag "x" { headers := [("X-Request-Id", "app"), ("x-request-id", "old"), ("a", "b")] }).headers
        == [("a", "b"), ("x-request-id", "x")]),
    ("ops: with nothing configured no request is the operators'",
      Ops.route? {} loopback { method := .get, path := ["metrics"] } == none
        && !({} : OpsConfig).active && !({} : OpsConfig).counting),
    ("ops: counts are kept only for a metrics page, and a log alone is active",
      ({ metricsPath := some "/m" } : OpsConfig).counting
        && !({ accessLog := .stderr } : OpsConfig).counting
        && ({ accessLog := .stderr } : OpsConfig).active),
    ("ops: a GET at a configured path is, and nothing else",
      Ops.route? { metricsPath := some "/metrics" } loopback { method := .get, path := ["metrics"] }
          == some .metrics
        && Ops.route? { metricsPath := some "/metrics" } loopback
          { method := .post, path := ["metrics"] } == none
        && Ops.route? { readinessPath := some "/readyz" } loopback { method := .get, path := [] }
          == none),
    ("ops: a request a proxy on the same machine passed on is not the machine's own: the metrics \
      page is hidden from it, whichever header the proxy named its client in",
      ["x-forwarded-for", "forwarded", "x-real-ip", "via"].all fun name =>
        Ops.route? { metricsPath := some "/metrics" } loopback
          { method := .get, path := ["metrics"], headers := [(name, "203.0.113.9")] } == some .hidden),
    ("ops: loopback addresses are 127.0.0.0/8, ::1 and 127.0.0.0/8 mapped into IPv6",
      ["127.0.0.1", "127.255.3.4", "::1", "::ffff:127.0.0.1"].all (isLoopback · == some true)
        && ["126.255.255.255", "128.0.0.1", "10.0.0.1", "0.0.0.0", "::", "::2", "::ffff:10.0.0.1",
          "fe80::1", "::127.0.0.1"].all (isLoopback · == some false)),
    ("ops: by default the metrics page is answered to a loopback peer only, and hidden from others",
      metricsFrom {} loopback == some .metrics && metricsFrom {} (Ip.parse "::1") == some .metrics
        && metricsFrom {} elsewhere == some .hidden && metricsFrom {} none == some .hidden
        && (Ops.answer .hidden { stopping := false } "").status == 404),
    ("ops: with a token, every peer including loopback reads the page only with it",
      metricsFrom { metricsAccess := .token "s3cret" } elsewhere [bearer "s3cret"] == some .metrics
        && metricsFrom { metricsAccess := .token "s3cret" } elsewhere
          [("authorization", "bearer s3cret")] == some .metrics
        && metricsFrom { metricsAccess := .token "s3cret" } loopback [bearer "s3cret"] == some .metrics
        && metricsFrom { metricsAccess := .token "s3cret" } loopback == some .hidden
        && [[], [bearer "s3cre"], [bearer "s3cret!"], [bearer ""], [("authorization", "s3cret")],
            [("authorization", "Basic s3cret")], [("authorization", "Bearer s3cret x")]].all
          (metricsFrom { metricsAccess := .token "s3cret" } elsewhere · == some .hidden)),
    ("http: Request.bearer? refuses two Authorization headers, a valid one first included",
      ({ method := .get, path := [], headers := [bearer "t", bearer "u"] } : Request).bearer?.isNone
        && ({ method := .get, path := [], headers := [bearer "t", ("Authorization", "Basic x")] } : Request).bearer?.isNone),
    ("http: Request.bearer? reads the token after a Bearer scheme in any case, and nothing else",
      ({ method := .get, path := [], headers := [bearer "t0k.en"] } : Request).bearer? == some "t0k.en"
        && ({ method := .get, path := [], headers := [("authorization", "BEARER t")] } : Request).bearer? == some "t"
        && [[], [bearer ""], [("authorization", "Bearer  t")], [("authorization", "Bearer t x")],
            [("authorization", "Basic t")], [("authorization", "t")]].all
          fun headers => ({ method := .get, path := [], headers } : Request).bearer?.isNone),
    ("http: Response.jsonError answers its status with an ErrorBody, as formatError answers JSON",
      let r := Response.jsonError "no such thing" 404
      r.status == 404 && r.header? "content-type" == some "application/json"
        && ((String.fromUTF8? r.body).bind fun t => (Json.parse t).toOption.bind
              fun j => (fromJson? j : Except String ErrorBody).toOption) == some ⟨"no such thing", 404⟩
        && (formatError { method := .get, path := [], headers := [("accept", "application/json")] } 404 "no such thing").body
          == r.body),
    ("ops: with anyone, every peer reads the page",
      metricsFrom { metricsAccess := .anyone } elsewhere == some .metrics),
    ("ops: liveness and readiness answer every peer",
      [loopback, elsewhere, none].all fun peer =>
        Ops.route? health peer { method := .get, path := ["healthz"] } == some .live
          && Ops.route? health peer { method := .get, path := ["readyz"] } == some .ready) ]

/-! A server with all of it on. -/

def opsConfig (lines : IO.Ref (Array String)) : OpsConfig :=
  { metricsPath := some "/metrics", livenessPath := some "/healthz"
    readinessPath := some "/readyz", accessLog := .call fun l => lines.modify (·.push l)
    requestIds := true
    metrics := pure [{ name := "app_orders_total", help := "Orders.", series := .counter [([], 7)] }] }

/-- The value of the sample that starts with `name`, followed by a space. -/
def valueOf (page name : String) : Option Nat :=
  (page.splitOn "\n").findSome? fun line =>
    if line.startsWith (name ++ " ") then (line.drop (name.length + 1)).toString.toNat? else none

def status (response : String) : String :=
  ((response.drop 9).take 3).toString

/-- Readiness, metrics and the access log of a server with all of it on. -/
def readyTest : Async (List (String × Bool)) := do
  let lines ← IO.mkRef #[]
  let server ← Http.serve (.respond fun _ => .text "ok")
      { port := 0, ops := opsConfig lines }
  let port := server.port
  let alive ← LanesTests.Web.fetch port "/healthz"
  let mut polls := 0
  let mut ready := ""
  for _ in [0:200] do
    polls := polls + 1
    ready ← LanesTests.Web.fetch port "/readyz"
    if status ready == "200" then break
    Async.sleep 10
  for _ in [0:3] do discard <| LanesTests.Web.fetch port "/"
  /- A connection the server closed is counted until its loop leaves, just after the close is
  sent, so the client may read the close first and its next connection see the last one still
  open. The page is asked again until only its own connection is counted. Each page is counted
  once it is answered, so the last counts those before it. -/
  let mut page := ""
  let mut scrapes := 0
  for _ in [0:200] do
    scrapes := scrapes + 1
    page ← LanesTests.Web.fetch port "/metrics"
    if valueOf page "lanes_http_connections" == some 1 then break
    Async.sleep 10
  let encoded ← LanesTests.Web.fetch port "/%6Detrics"
  server.drain
  let draining ← LanesTests.Web.fetch port "/readyz"
  let stillAlive ← LanesTests.Web.fetch port "/healthz"
  let served ← LanesTests.Web.fetch port "/"
  server.stop
  let logged ← lines.get
  return [
    ("ops: alive, and ready once the runtime has booted",
      status alive == "200" && status ready == "200"),
    ("ops: the metrics page is served in the text format, to a peer on the loopback address",
      status page == "200" && page.contains ("content-type: " ++ Metrics.contentType)),
    ("ops: the page holds the metrics the configuration reads, after the server's own",
      valueOf page "app_orders_total" == some 7),
    ("ops: process counters come from the live server and the sampled peak covers this reading",
      let current := (valueOf page "lanes_process_threads").getD 0
      let high := (valueOf page "lanes_process_threads_peak").getD 0
      current > 0 && high ≥ current &&
        (valueOf encoded "lanes_process_threads_peak").getD 0 ≥ high &&
        (valueOf page "lanes_process_resident_memory_bytes").getD 0 > 0 &&
        (valueOf page "lanes_process_virtual_memory_bytes").getD 0 > 0),
    ("ops: metrics rendering occupies a worker and the pool snapshot balances",
      let created := (valueOf page "lanes_http_offload_workers_created_total").getD 0
      let active := (valueOf page "lanes_http_offload_workers_active").getD 0
      active > 0 && valueOf page "lanes_http_offload_workers_idle" == some (created - active)
        && active ≤ created && created ≤ (valueOf page "lanes_http_offload_workers_limit").getD 0
        && valueOf page "lanes_http_offload_queued" == some 0),
    ("ops: its path is matched once decoded",
      status encoded == "200" && encoded.contains "lanes_ready 1"),
    ("ops: it counts what was answered, by method and status class",
      valueOf page "lanes_http_requests_total{method=\"GET\",status_class=\"2xx\"}"
          == some (4 + scrapes)
        && ((valueOf page "lanes_http_requests_total{method=\"GET\",status_class=\"5xx\"}").getD 0)
          + 1 == polls
        && valueOf page "lanes_http_request_duration_seconds_count"
          == some (polls + 3 + scrapes)
        && valueOf page "lanes_http_access_log_dropped_total" == some 0
        && valueOf page "lanes_ready" == some 1 && valueOf page "lanes_http_connections" == some 1),
    ("ops: draining is not ready, still alive, and still serves",
      status draining == "503" && status stillAlive == "200" && status served == "200"),
    ("ops: every answer has its line in the access log, and each line is JSON",
      logged.size == polls + 8 + scrapes && logged.all fun l => (Json.parse l).toOption.isSome) ]

/-- `Ops.front` for a connection from elsewhere: the metrics page, however its path was written,
is answered `404` and never handed on; liveness is answered. -/
def hiddenTest : Async (List (String × Bool)) := do
  let lines ← IO.mkRef #[]
  let ops ← Ops.new (opsConfig lines)
  let handed ← IO.mkRef 0
  let submit : Request → (Response → BaseIO Unit) → BaseIO Unit := fun _ answer => do
    handed.modify (· + 1)
    answer (.text "app\n")
  let probe : BaseIO Ops.Probe :=
    return { stopping := false, connections := 1, inflight := 0 }
  let ask (peer : Option Ip.Addr) (target : String) : BaseIO Response := do
    let .ok (path, _) := Request.target? target.toList | return .text "unparsed" 400
    let request : Request := { method := .get, path }
    let answered ← IO.Promise.new
    ops.front probe peer submit request answered.resolve
    return answered.result?.get.getD (.text "unanswered" 500)
  let plain ← ask elsewhere "/metrics"
  let encoded ← ask elsewhere "/%6Detrics"
  let alive ← ask elsewhere "/healthz"
  let here ← ask loopback "/%6D%65trics"
  let handedCount ← handed.get
  return [
    ("ops: from elsewhere, the metrics page is not found, written plainly or percent-encoded",
      plain.status == 404 && encoded.status == 404 && handedCount == 0
        && !(String.fromUTF8! plain.body).contains "lanes_"),
    ("ops: from elsewhere, liveness answers; from the loopback address, the page does",
      alive.status == 200 && here.status == 200
        && (String.fromUTF8! here.body).contains "lanes_ready 1") ]

/-- Request ids, and what the log leaves out. -/
def logTest : Async (List (String × Bool)) := do
  let lines ← IO.mkRef #[]
  let server ← Http.serve (.respond fun r => if r.path == ["bad"] then .text "bad\n" 400 else .text "ok")
      { port := 0, ops := opsConfig lines }
  let port := server.port
  let given ← LanesTests.Web.fetch port "/videos/42?secret=s3"
    (headers := "X-Request-Id: trace-42\r\nAuthorization: Bearer hunter2\r\nCookie: sid=c00k\r\n")
  let bad ← LanesTests.Web.fetch port "/" (headers := "X-Request-Id: not a good id\r\n")
  let missing ← LanesTests.Web.fetch port "/"
  let longest := String.ofList (List.replicate 64 'a')
  let atMax ← LanesTests.Web.fetch port "/" (headers := s!"X-Request-Id: {longest}\r\n")
  let over ← LanesTests.Web.fetch port "/" (headers := s!"X-Request-Id: {longest}b\r\n")
  server.stop
  let logged ← lines.get
  let first := logged[0]?.getD ""
  let idOf := fun (response : String) =>
    ((response.splitOn "x-request-id: ")[1]?.getD "").takeWhile (· != '\r') |>.toString
  return [
    ("ops: a well-formed request id is echoed and logged",
      idOf given == "trace-42" && field first "request_id" == some (.str "trace-42")),
    ("ops: a malformed or missing one is replaced by a new one, echoed and logged",
      (idOf bad).length == 16 && (idOf missing).length == 16 && idOf bad != idOf missing
        && field (logged[1]?.getD "") "request_id" == some (.str (idOf bad))),
    ("ops: an id of the longest length allowed is echoed, and one longer replaced",
      idOf atMax == longest && (idOf over).length == 16),
    ("ops: the log has the path without its query, the status and the size of the body",
      field first "path" == some (.str "/videos/42") && field first "status" == some (.num 200)
        && field first "bytes" == some (.num 2) && field first "method" == some (.str "GET")),
    ("ops: and never the query, a credential or a cookie",
      logged.all fun l => !l.contains "s3" && !l.contains "hunter2" && !l.contains "c00k"
        && !l.contains "secret") ]

/-- A request the connection refuses itself is counted by its status and logged, and its
response carries the date. -/
def refusalTest : Async (List (String × Bool)) := do
  let lines ← IO.mkRef #[]
  let server ← Http.serve (.respond fun _ => .text "ok")
      { port := 0, ops := opsConfig lines }
  let port := server.port
  let refused ← LanesTests.Web.fetch port "/a b"
  let page ← LanesTests.Web.fetch port "/metrics"
  server.stop
  let logged := (← lines.get).filter fun l => field l "msg" == some (.str "refused")
  return [
    ("ops: a request the connection refuses is answered 400, with the date",
      status refused == "400" && refused.contains "\r\nDate: "),
    ("ops: it is counted by its status and has its line in the access log",
      valueOf page "lanes_http_requests_refused_total{status=\"400\"}" == some 1
        && logged.size == 1 && logged.all fun l => field l "status" == some (.num 400)) ]

/-- One connection beyond the bound is closed and counted. -/
def refusedTest : Async (List (String × Bool)) := do
  let lines ← IO.mkRef #[]
  let server ← Http.serve (.respond fun _ => .text "ok")
      { port := 0, connections_max := 1, ops := opsConfig lines }
  let port := server.port
  let held ← TCP.Socket.Client.mk
  held.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  -- Until the server has counted the held connection, another is let in and answered.
  let refused ← waitFor 10000 do
    return (← try LanesTests.Web.fetch port "/metrics" catch _ => pure "").isEmpty
  held.close
  let mut page := ""
  let mut more := 0
  for _ in [0:200] do
    page ← try LanesTests.Web.fetch port "/metrics" catch _ => pure ""
    if status page == "200" then break
    more := more + 1
    Async.sleep 10
  server.stop
  return [
    ("ops: a connection beyond the bound is closed and counted",
      refused && valueOf page "lanes_http_connections_refused_total" == some (1 + more)) ]

/-- The same requests, with all of it off and with all of it on and probed between them: the
same requests are handed on past the operators' front, as the core's gate admits them, but for
when they arrived; the operators' own are answered before it. -/
def inputsTest : Async (List (String × Bool)) := do
  let run := fun (ops : OpsConfig) (probe : Bool) => do
    let seen ← IO.mkRef (#[] : Array Request)
    let handle (r : Request) : Response := if r.path == ["bad"] then .text "bad\n" 400 else .text "ok"
    let app : Http.Site := { start := fun _ _ => return { core := fun place => return {
      enter := fun id r => do
        seen.modify (·.push { r with arrived_ms := 0 })
        place.answer (id, handle r)
      pull := fun _ _ _ _ => pure .cut
      closed := fun _ => pure (), cancel := fun _ => pure ()
      ready := fun _ _ => pure (), tick := pure (), wakeAt := pure none, stop := pure () } } }
    let server ← Http.serve app { port := 0, ops }
    let port := server.port
    let mut page := ""
    for path in ["/a", "/b?q=1", "/bad", "/c", "/"] do
      discard <| LanesTests.Web.fetch port path (headers := "X-Request-Id: fixed\r\n")
      if probe then
        discard <| LanesTests.Web.fetch port "/healthz"
        discard <| LanesTests.Web.fetch port "/readyz"
        page ← LanesTests.Web.fetch port "/metrics"
    server.stop
    return ((← seen.get).toList, page)
  let lines ← IO.mkRef #[]
  let (off, _) ← run {} false
  let (on, page) ← run (opsConfig lines) true
  return [
    ("ops: with metrics, health and logs on, the same requests are handed on as with them off",
      off.length == 5 && off == on && status page == "200") ]

/-! ## A stop -/

/-- Whether readiness answers `want` within ten seconds. -/
def readiness (port : UInt16) (want : String) : Async Bool :=
  waitFor 10000 do return status (← LanesTests.Web.fetch port "/readyz") == want

/-- A child serves, a request starts work, and the child is sent SIGTERM; the work is done during
the drain if `finish`. What the request was answered, whether each step was seen, and the exit
status. -/
def stopRun (drain_ms : Nat) (finish : Bool) : Async (Option (String × Bool × Option UInt32)) := do
  let some (child, port) ← spawnChild #[toString drain_ms] | return none
  let ready ← readiness port "200"
  let request ← async (LanesTests.Web.fetch port "/work")
  let started := (← lineWithin child.stdout 10000) == "working"
  discard <| IO.Process.output { cmd := "kill", args := #["-TERM", toString child.pid] }
  let draining ← if finish then readiness port "503" else pure true
  let (stdin, child) ← child.takeStdin
  if finish then
    stdin.putStrLn "done"
    stdin.flush
  let response ← within 10000 (await request)
  let code ← exitWithin child 10000
  return some ((response.getD "").take 12 |>.toString, ready && started && draining, code)

def stopTest : Async (List (String × Bool)) := do
  let finished ← stopRun 30000 true
  let cut ← stopRun 300 false
  return [
    ("stop: on SIGTERM, readiness answers 503 while a request in flight is answered, and the "
      ++ "process exits 0",
      finished == some ("HTTP/1.1 200", true, some 0)),
    ("stop: a request still in flight at the drain's deadline is answered 503, and the process "
      ++ "exits 0",
      cut == some ("HTTP/1.1 503", true, some 0)) ]

/-- Saturation of `ServerConfig.logRing_max` increments `lanes_http_access_log_dropped_total` on `/metrics`. -/
def droppedLogTest : Async (List (String × Bool)) := do
  let entered ← IO.Promise.new
  let release ← IO.Promise.new
  let kept ← IO.mkRef 0
  let ops : OpsConfig := {
    metricsPath := some "/metrics"
    accessLog := .call fun _ => do
      entered.resolve ()
      discard <| IO.wait release.result?
      kept.modify (· + 1) }
  let server ← Http.serve (.respond fun _ => .text "ok")
    { port := 0, cores := 1, logRing_max := 1, ops }
  let port := server.port
  discard <| LanesTests.Web.fetch port "/one"
  let some () ← within 10000 (await entered) | do
    release.resolve ()
    server.stop
    return [("ops: logRing_max saturation increments lanes_http_access_log_dropped_total", false)]
  for p in ["/two", "/three", "/four"] do
    discard <| LanesTests.Web.fetch port p
  let page ← LanesTests.Web.fetch port "/metrics"
  release.resolve ()
  server.stop
  let keptCount ← kept.get
  return [
    ("ops: logRing_max saturation increments lanes_http_access_log_dropped_total",
      valueOf page "lanes_http_access_log_dropped_total" == some 2 && keptCount == 2) ]

def live : Async (List (String × Bool)) := do
  return (← readyTest) ++ (← hiddenTest) ++ (← logTest) ++ (← droppedLogTest) ++ (← refusalTest)
    ++ (← refusedTest) ++ (← inputsTest) ++ (← stopTest)

end LanesTests.Ops
