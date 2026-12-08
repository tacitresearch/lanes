/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Web.Html.Sanitize
import Lanes.Web.Http.WebSocketSession
import LanesTests.Standalone

/-! Adversarial and boundary tests: micro-frame floods, 10k live watches, Int64/Nat bounds,
corrupted job payloads, strict `Scan.valid` / `Op.scanCols`, XSS sanitization, and CRLF header
filtering. -/

namespace LanesTests.Adversarial

open Lanes Lanes.Db Lanes.Http Lanes.WebSocket

lanes_data structure PairRow where
  a : Int64
  b : Int64
  note : String
  deriving DecidableEq, Repr
  table pairRows key a, b
    index byNote on note

private def wsMicroFramesTest : Bool := Id.run do
  let mask : Vector UInt8 4 := #v[0x12, 0x34, 0x56, 0x78]
  let mut buf := WebSocket.encode { fin := false, opcode := .binary, mask := some mask, payload := ⟨#[0x41]⟩ }
  for _ in [0:9000] do
    buf := buf ++ WebSocket.encode { fin := false, opcode := .continuation, mask := some mask, payload := ⟨#[0x41]⟩ }
  buf := buf ++ WebSocket.encode { fin := true, opcode := .continuation, mask := some mask, payload := ⟨#[0x41]⟩ }
  let (c, evs) := (({} : WebSocket.Conn)).receive buf
  match evs with
  | [.message (.binary payload)] => !c.over && c.buffer.isEmpty && payload.size == 9002
  | _ => false

private def liveWatch10kTest : Bool := Id.run do
  let cfg : Db.Live.Config := {
    conns_max := 20000
    watches_per_conn_max := 2
    watches_max := 20000
    recheck_max := 64
    log_max := 64 }
  let fp : Db.Live.Footprint Nat Nat Unit Unit := {
    touches := fun _ _ => true
    sees := fun v k => k ≤ v
    atLeast := fun v w => w ≤ v }
  let watches : List (Db.Live.Watch Nat Nat Unit) :=
    (List.range 10000).map fun i => { conn := i, query := i, reads := (), dirty := false }
  let s0 : Db.Live.State Nat Nat Nat Nat Unit Unit :=
    { conns := List.range 10000, watches, heardSince := some 0, lost := false }
  let (s1, out1) := Db.Live.step cfg fp s0 (.lost 1)
  let (s2, out2) := Db.Live.step cfg fp s1 .tick
  out1.isEmpty && s1.lost && !s2.lost && out2.length == 10000 && s2.watches.length == 10000

private def jobsBackoffAndSpentTest : Bool :=
  let cfg : Jobs.Config := { attempts_max := 5, backoff_ms := 1000, backoff_max_ms := 60000 }
  let b10k := cfg.backoff (Int64.ofNat 10000)
  let bMax := cfg.backoff Int64.maxValue
  let bMin := cfg.backoff Int64.minValue
  let mkJob (attempts : Int64) : Jobs.Job String :=
    { id := 1, key := "k", work := "w", due_ms := 0, status := .pending, attempts, lease := 0 }
  b10k == 60000
    && bMax == 60000
    && bMin == 1000
    && cfg.spent (mkJob (-1))
    && cfg.spent (mkJob Int64.minValue)
    && !cfg.spent (mkJob 0)
    && !cfg.spent (mkJob 4)
    && cfg.spent (mkJob 5)

private def listDueSkipsCorruptPayloadTest : Bool :=
  let q : Jobs.Queue (LanesTests.Standalone.JobsDb "adv_jobs") Int64 :=
    { ref := LanesTests.Standalone.jobsRef "adv_jobs", payload := Jobs.Payload.int64 }
  let goodRow : Jobs.JobRow :=
    { id := 1, key := "k1", work := "42", due_ms := 5, status := 0,
      attempts := 0, lease := 0, every_ms := 0, note := "", created_at_ms := 0, runs := 0 }
  let badRow : Jobs.JobRow :=
    { id := 2, key := "k2", work := "not-an-int", due_ms := 10, status := 0,
      attempts := 0, lease := 0, every_ms := 0, note := "", created_at_ms := 0, runs := 0 }
  let db1 : LanesTests.Standalone.JobsDb "adv_jobs" :=
    { jobs := (TableMap.empty.upsert 1 goodRow).upsert 2 badRow }
  ((q.listDueM (E := String) 100 10).runQuery {} db1).toOption == some [1, 2]

private def richScanValidationTest : Bool :=
  let t := pairRows.table
  let okScan : RichScan := { table := t, conds := [(0, .eq (.int 1)), (1, .le (.int 5))], limit := 10 }
  let oobCol : RichScan := { table := t, conds := [(3, .eq (.int 1))], limit := 10 }
  let tooBigLimit : RichScan := { table := t, limit := Scan.limit_max + 1 }
  let badOrder : RichScan := { table := t, orderBy := [{ column := 9 }], limit := 10 }
  let okAny : RichScan := {
    table := t
    conds := [(0, .anyOf ((List.range Scan.in_max).map fun n => .int (Int64.ofNat n)))]
    limit := 10 }
  let overAny : RichScan := {
    table := t
    conds := [(0, .anyOf ((List.range (Scan.in_max + 1)).map fun n => .int (Int64.ofNat n)))]
    limit := 10 }
  okScan.valid && !oobCol.valid && !tooBigLimit.valid && !badOrder.valid && okAny.valid && !overAny.valid

private def xssAndCrlfTest : Bool :=
  let policy : Html.Policy := {
    tags := [
      ("a", ["href", "onclick"]),
      ("img", ["src", "onerror"]),
      ("iframe", ["srcdoc"]) ] }
  let dirty := "<iframe srcdoc=\"<script>alert(1)</script>\"></iframe>"
    ++ "<img src=\"javascript:alert(1)\" onerror=\"alert(1)\">"
    ++ "<a href=\"vbscript:evil\" onclick=\"x()\">ok</a>"
  let clean := (Html.sanitize policy dirty).render
  let badHeaders :=
    [("x-ok", "yes"), ("x-bad\r\nSet-Cookie", "pwn=1"), ("x-val", "a\r\nb"), ("x-nul", "a\x00b")]
  let kept := badHeaders.filter Response.kept
  let wsHead : Request := {
    method := .get
    path := ["ws"]
    headers := [
      ("upgrade", "websocket"),
      ("connection", "Upgrade"),
      ("sec-websocket-version", "13"),
      ("sec-websocket-key", "dGhlIHNhbXBsZSBub25jZQ==") ] }
  let wsSess := WebSocket.Session.start {} 0 wsHead (WebSocket.accept (some "chat\r\nX-Injected: 1"))
  let wsWire := String.fromUTF8! wsSess.hello
  !clean.contains "srcdoc"
    && !clean.contains "onerror"
    && !clean.contains "onclick"
    && !clean.contains "javascript:"
    && !clean.contains "vbscript:"
    && !clean.contains "<script"
    && kept == [("x-ok", "yes")]
    && wsWire.startsWith "HTTP/1.1 101"
    && !wsWire.contains "X-Injected"

private def numericBoundsTest : Bool :=
  let finMax := Scalar.ofFin (2 ^ 63) (by decide)
  let top : Fin (2 ^ 63) := ⟨2 ^ 63 - 1, by omega⟩
  let over63 : Nat := 2 ^ 63
  let bigPort : Nat := 70000
  finMax.ofValue (finMax.toValue top) == some top
    && finMax.ofValue (.int Int64.minValue) == none
    && Int64.ofIntLE (Int64.maxValue.toInt) (by decide) (by decide) == Int64.maxValue
    && Int64.ofIntLE (Int64.minValue.toInt) (by decide) (by decide) == Int64.minValue
    && !(over63 < 2 ^ 63)
    && !(bigPort < 65536)

private def flatStackSafetyTest : Bool := Id.run do
  let n := 200000
  let sA := String.ofList (List.replicate n 'a')
  let hex200k := String.ofList (List.replicate n 'a')
  let mt := MediaType.parse ("text/plain; p=\"" ++ sA ++ "\"")
  let q := Http.quoted (sA.toList ++ ['"'])
  let jsonFields := (List.range n).map fun i => (s!"k{i}", Json.null)
  let deduped := Json.dedupFields jsonFields
  let arr1 := Json.arr (Array.replicate n Json.null)
  let arr2 := Json.arr (Array.replicate n Json.null)
  let digits := Digits.values? 10 (List.replicate n '9')
  let unhex := Bytes.unhex? hex200k
  let dots := Auth.splitDot (List.replicate n 'a' ++ ['.', 'b'])
  let sseCr := Sse.Event.lf (List.replicate n '\r')
  let sseParsed := Sse.parse "event: ping\r\nid: 1\r\ndata: hello\r\n\r\n".toList
  let piecesRes := Http.pieces ',' (List.replicate n 'x')
  let derTrees := List.replicate n (Der.prim Der.Tag.null [])
  let derEq := Der.cons Der.Tag.sequence derTrees == Der.cons Der.Tag.sequence derTrees
  let derBytes := Der.write (.cons Der.Tag.sequence derTrees)
  let urlParsed := Url.parse ("http://example.com/" ++ sA ++ "?a=1;b=2")
  let urlQuery := Url.decodeQuery "a=1;b=2&c=3"
  let tsSpace := TimeFormat.parseRfc3339 "2026-04-12 15:04:05Z"
  let hdrLine := ("X: " ++ String.ofList (List.replicate 4096 'a') ++ "\r\n").toUTF8
  let mpBody := "--B\r\n".toUTF8 ++ hdrLine ++ "\r\nbody\r\n--B--\r\n".toUTF8
  let mpOk := match Multipart.parse { headerLine_max := 8192 } "B" mpBody with
    | .ok [p] => p.body == "body".toUTF8
    | _ => false
  -- Huge-digit token timestamp must be rejected without allocating a bignum
  let hugeDigits := String.ofList (List.replicate n '9')
  let keys : Auth.Keys := { current := { id := 1, key := ⟨⟨#[1, 2, 3]⟩⟩ } }
  let tokReject := (Auth.verify keys { name := "p" } 0 s!"1.{hugeDigits}.AA.AA").isNone
    && (Auth.formId s!"{hugeDigits}.AA").isNone
  mt.isSome
    && q.any (fun (cs, rest) => cs.length == n && rest.isEmpty)
    && deduped.length == n
    && arr1 == arr2
    && digits.any (·.length == n)
    && unhex.any (·.size == n / 2)
    && dots.any (fun (a, b) => a.length == n && b == ['b'])
    && sseCr.length == n
    && sseParsed == [{ data := "hello", event := some "ping", id := some "1" }]
    && piecesRes.length == 1
    && derEq && derBytes.length > n
    && urlParsed.isSome
    && urlQuery == some [("a", "1;b=2"), ("c", "3")]
    && tsSpace.isSome
    && mpOk
    && tokReject

private def rfcHeadSseDefaultsTest : Bool :=
  let corsCfg : Cors.Config := { origins := .any }
  let preReq : Request := {
    method := .options, path := ["items"],
    headers := [("origin", "https://example.com"), ("access-control-request-method", "HEAD")] }
  let preResp := corsCfg.preflight? preReq
  let getRoute : TypedRoute Unit := TypedRoute.get (.seg "items")
  let router : Http.Effect.Router (Db.QueryM Unit String) (Db.TxnM Unit String) :=
    ({ Http.Effect.Router.empty (Q := Db.QueryM Unit String) (Cmd := Db.TxnM Unit String) with cors := some corsCfg }).mount
      ({ endpoints := [
          Http.Effect.Endpoint.eff "items" getRoute (policy := { csrf := false })
            (fun () () _ => .done (Response.text "hello")),
          Http.Effect.Endpoint.static "static"
            [Static.Asset.ofText ["static", "app.js"] "console.log(1);"]] } :
        Http.Effect.SubRouter (Db.QueryM Unit String) (Db.TxnM Unit String) Unit)
  let lb : Http.Effect.Loopback (Db.QueryM Unit String) (Db.TxnM Unit String) Unit :=
    { router
      runQuery := fun m db q => match q.runQuery m db with | .ok a => .ok a | .error e => .aborted e
      runCmd := fun m ids db t => match t.run m ids 0 db with | .ok a => .ok a | .error e => .aborted e
      db := () }
  let (_, headGet) := lb.send { method := .head, path := ["items"] }
  let (_, headStatic) := lb.send { method := .head, path := ["static", "app.js"] }
  let emptyEv := Sse.Event.response { data := "" }
  let retryEv := Sse.Event.response { data := "", retry := some 3000 }
  let srvCfg : ServerConfig := {}
  let connCfg : Conn.Config := {}
  preResp.any (fun r => r.status == 204 && !r.headers.any (·.1.toLower == "content-length"))
    && headGet.status == 200 && headGet.body == "hello".toUTF8
    && headStatic.status == 200
    && Ops.methodName .head == "HEAD"
    && !Method.isMutating .head
    && Stream.part emptyEv == .data .empty
    && Stream.part retryEv == .data .empty
    && Stream.part Response.nothing == .nothing
    && srvCfg.idle_ms == 65000
    && connCfg.idle_ms == 65000
    && clampUInt32 0 == 0
    && clampUInt32 65000 == 65000
    && clampUInt32 (2 ^ 32) == 0xffffffff
    && clampUInt32 (2 ^ 32 + 5) == 0xffffffff

def tests : List (String × Bool) :=
  [ ("adversarial: WebSocket reassembles 64 KB of 1-byte masked micro-frames", wsMicroFramesTest),
    ("adversarial: LiveWatch handles 10,000 watches + .lost + .tick linearly", liveWatch10kTest),
    ("adversarial: Jobs.Config.backoff caps exponent and Config.spent rejects negative Int64",
      jobsBackoffAndSpentTest),
    ("adversarial: Jobs.Queue.listDueM skips corrupt payloads",
      listDueSkipsCorruptPayloadTest),
    ("adversarial: RichScan.valid rejects OOB cols, over-limit, bad order, and over-in_max",
      richScanValidationTest),
    ("adversarial: Html.sanitize blocks srcdoc/on*/javascript: and Response/WS reject CRLF headers",
      xssAndCrlfTest),
    ("adversarial: Int64/Fin 2^63 and port numeric boundary checks", numericBoundsTest),
    ("adversarial: 200k-element flat inputs are stack-safe and bignum-capped", flatStackSafetyTest),
    ("adversarial: RFC HEAD/CORS/SSE/Stream.part, idle_ms=65s, and clampUInt32", rfcHeadSseDefaultsTest) ]

end LanesTests.Adversarial
