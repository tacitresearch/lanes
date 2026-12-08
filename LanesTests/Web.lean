/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing
import LanesTests.Live

/-! End-to-end tests of the HTTP adapter over a real socket using `Router` and `App.serve`. -/

namespace LanesTests.Web

open Lanes Lanes.Db Lanes.Http Lanes.Http.Effect Std Std.Async LanesTests.Live

/-- Std has no HTTP client, so this speaks HTTP/1.1 over a TCP socket. -/
def fetch (port : UInt16) (path : String) (method : String := "GET") (body : String := "")
    (headers : String := "") : Async String := do
  let socket ← TCP.Socket.Client.mk
  socket.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  let head := s!"{method} {path} HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n{headers}"
  let length := if body.isEmpty then "" else s!"Content-Length: {body.utf8ByteSize}\r\n"
  socket.send (head ++ length ++ "\r\n" ++ body).toUTF8
  let mut received := ByteArray.empty
  repeat
    match ← socket.recv? 4096 with
    | some bytes => received := received ++ bytes
    | none => break
  socket.close
  return (String.fromUTF8? received).getD ""

lanes_data structure WebCounterRow where
  id : Int64
  n : Int64
  deriving DecidableEq, Repr
  table counters key id

lanes_data schema WebCounterDb where
  counters : Rows counters

def incCounterTxn : TxnM WebCounterDb String Nat := do
  let cur := (← WebCounterDb.countersRef.get 0).map (·.n) |>.getD 0
  let next := cur + 1
  discard <| WebCounterDb.countersRef.upsert { id := 0, n := next }
  return next.toNatClampNeg

def counterRouter : Router (QueryM WebCounterDb String) (TxnM WebCounterDb String) :=
  (Router.empty (Q := QueryM WebCounterDb String) (Cmd := TxnM WebCounterDb String)).mount
    ({ endpoints := [
        { name := "counter"
          method := .get
          policy := { csrf := false, securityHeaders := false }
          matchPath := fun _ => true
          match? := fun r => some fun _ _ =>
            Db.Program.Of.map .response <|
              if r.path == ["bad"] then .done (.text "bad" 400)
              else do
                match ← RouteProgram.runTxn incCounterTxn with
                | .ok n => return .text s!"{n}"
                | .aborted e | .unknown e => return .text e 500
                | .failed e => return .text e.describe 500 }] } :
      SubRouter (QueryM WebCounterDb String) (TxnM WebCounterDb String) Unit)

def serveTest : Async (List (String × Bool)) := do
  let echo := Http.App.respond fun r =>
    if r.path == ["bad"] then .text "bad" 400 else .text "ok"
  let server ← Http.serve echo { port := 0 }
  let port := server.port
  let ok ← fetch port "/"
  let now_ms ← Clock.wallMs
  let refused ← fetch port "/bad"
  let many ← Async.concurrentlyAll ((List.range 50).toArray.map fun _ => fetch port "/")
  let head ← fetch port "/" (method := "HEAD")
  let options ← fetch port "/" (method := "OPTIONS")
  let trace ← fetch port "/" (method := "TRACE")
  let left ← server.inFlight
  server.stop
  let mem ← Db.Memory.Database.new
  discard <| mem.declareSchema WebCounterDb.schema
  let counting ← Http.serve (App.serve counterRouter (mem.store WebCounterDb String) id) { port := 0 }
  let countPort := counting.port
  discard <| fetch countPort "/bad"
  let counted ← Async.concurrentlyAll ((List.range 50).toArray.map fun _ => fetch countPort "/")
  let last ← fetch countPort "/"
  counting.stop
  let counts := counted.toList.filterMap fun r => (((r.splitOn "\r\n\r\n").drop 1).headD "").toNat?
  return [
    ("web: the system is handed each request the gate admits once, and none it refuses",
      last.endsWith "51"),
    ("web: each of fifty concurrent requests gets the answer to its own input, under an id of its own",
      counts.mergeSort (· ≤ ·) == (List.range 50).map (· + 1)),
    ("web: a request is answered through the gate",
      ok.startsWith "HTTP/1.1 200" && ok.endsWith "ok"),
    ("web: a request the router refuses gets its response",
      refused.startsWith "HTTP/1.1 400" && refused.endsWith "bad"),
    ("web: fifty concurrent requests are each answered",
      many.all fun response => response.startsWith "HTTP/1.1 200" && response.endsWith "ok"),
    ("web: once each request is answered none is in flight", left == 0),
    ("web: HEAD is answered as GET without the body",
      head.startsWith "HTTP/1.1 200" && !head.endsWith "ok"),
    ("web: OPTIONS is handed to the application, and an unsupported method is refused",
      options.startsWith "HTTP/1.1 200" && trace.startsWith "HTTP/1.1 501"),
    ("web: an answer carries the date by the wall clock, as IMF-fixdate",
      let date := (((ok.splitOn "\r\nDate: ")[1]?.getD "").splitOn "\r\n").headD ""
      (TimeFormat.parseHttpDate 2000 date).any fun t =>
        (t.toUnix - ((now_ms / 1000 : Nat) : Int)).natAbs ≤ 60) ]

/-! Links through a real server: what `Route.link` prints, sent over a socket and decoded by
the server's reader, must match the route it came from with the value it was printed from. -/

def echoSlug : TypedRoute Slug Unit := .get ("echo" /> .slug)

/-- Answers a slug route itself and lets everything else wait for a backend that never answers. -/
def slugRouter : Router (QueryM Unit String) (TxnM Unit String) :=
  (Router.empty (Q := QueryM Unit String) (Cmd := TxnM Unit String)).mount
    ({ endpoints := [
        { name := "slug-or-hang"
          method := .get
          policy := { csrf := false, securityHeaders := false }
          matchPath := fun _ => true
          match? := fun request => some fun _ _ =>
            Db.Program.Of.map .response <|
              match echoSlug.match? request with
              | some (slug, _) => .done (.text slug.text)
              | none => do
                match ← RouteProgram.runTxn (pure () : TxnM Unit String Unit) with
                | .ok () => return .text "ok"
                | .aborted e | .unknown e => return .text e 500
                | .failed e => return .text e.describe 500 }] } :
      SubRouter (QueryM Unit String) (TxnM Unit String) Unit)

def muteEffectBackend : Cores.EffectBackend (QueryM Unit String) (TxnM Unit String) where
  State := Unit
  openCore _ := pure ()
  driver _ := {
    query := fun _ _ _ _ => pure ()
    txn := fun _ _ _ _ => pure ()
  }

def edgeSegments : List String :=
  ["plain", "a b", "a%b", "a+b", "%41", "é", "a?b", "a#b", "a.b", "...", "a&b=c", "\"q\""]

def linkTest : Async (List (String × Bool)) := do
  let server ← Http.serve (App.serveBackend slugRouter muteEffectBackend)
      { port := 0, maxBodyBytes := 16 }
  let port := server.port
  let echoed ← edgeSegments.mapM fun text => do
    let some slug := Slug.ofString? text | return false
    let response ← fetch port (echoSlug.link slug)
    return response.startsWith "HTTP/1.1 200" && response.endsWith text
  let tooLarge ← fetch port "/upload" (method := "POST") (body := "more than sixteen bytes of body")
  let pending ← IO.Promise.new
  background do pending.resolve (← fetch port "/never")
  let unanswered ← waitFor 10000 do return (← server.inFlight) == 1
  server.stop
  let abandoned ← within 10000 (await pending)
  return [
    ("web: a link reaches its route with the value it was printed from, whatever the text",
      echoed.all (·)),
    ("web: a body over the limit is refused", tooLarge.startsWith "HTTP/1.1 413"),
    ("web: stopping with a request in flight answers it and ends",
      unanswered && abandoned.any (·.startsWith "HTTP/1.1 503")) ]

def deadlineTest : Async (List (String × Bool)) := do
  let server ← Http.serve (App.serveBackend slugRouter muteEffectBackend)
      { port := 0, gate := { requestTimeout_ms := 50 } }
  let port := server.port
  let answers ← Async.concurrentlyAll ((List.range 10).toArray.map fun _ => fetch port "/never")
  let left ← server.inFlight
  server.stop
  return [
    ("web: requests the system never answers get 504 at their deadline, and none is left in "
      ++ "flight", answers.all (·.startsWith "HTTP/1.1 504") && left == 0) ]

/-! A tiny in-memory bank over HTTP: stop the server, start another. -/

lanes_data structure BankAcct where
  id : Int64
  balance : Int64
  deriving DecidableEq, Repr
  table accounts key id

lanes_data schema BankDb where
  accounts : Rows accounts

def getBalTxn (k : Nat) : TxnM BankDb String Nat := do
  return (← BankDb.accountsRef.get (Int64.ofNat k)).map (·.balance.toNatClampNeg) |>.getD 100

def transferTxn (src dst amount : Nat) : TxnM BankDb String (Except String Nat) := do
  let sb ← getBalTxn src
  if sb < amount then return .error "insufficient"
  let db ← getBalTxn dst
  discard <| BankDb.accountsRef.upsert { id := Int64.ofNat src, balance := Int64.ofNat (sb - amount) }
  discard <| BankDb.accountsRef.upsert { id := Int64.ofNat dst, balance := Int64.ofNat (db + amount) }
  return .ok (sb - amount)

def bankRouter : Router (QueryM BankDb String) (TxnM BankDb String) :=
  (Router.empty (Q := QueryM BankDb String) (Cmd := TxnM BankDb String)).mount
    ({ endpoints := [
        Endpoint.eff "account" (TypedRoute.get ("accounts" /> .slug))
          (policy := { csrf := false, securityHeaders := false })
          (fun k () _ =>
            match k.text.toNat? with
            | some n => do
              match ← RouteProgram.runTxn (getBalTxn n) with
              | .ok b => return .text s!"<span>{b}</span>"
              | .aborted e | .unknown e => return .text e 500
              | .failed e => return .text e.describe 500
            | none => .done (.text "bad" 400)),
        Endpoint.eff "transfer" (TypedRoute.post (.seg "transfer"))
          (policy := { csrf := false, securityHeaders := false })
          (fun () () ctx =>
            match (ctx.request.field? "src").bind String.toNat?,
                  (ctx.request.field? "dst").bind String.toNat?,
                  (ctx.request.field? "amount").bind String.toNat? with
            | some s, some d, some a => do
              match ← RouteProgram.runTxn (transferTxn s d a) with
              | .ok (.ok b) => return .text s!"<span>{b}</span>"
              | .ok (.error msg) => return .text msg
              | .aborted e | .unknown e => return .text e 500
              | .failed e => return .text e.describe 500
            | _, _, _ => .done (.text "bad" 400))] } :
      SubRouter (QueryM BankDb String) (TxnM BankDb String) Unit)

def restartTest : Async (List (String × Bool)) := do
  let start : Async Running := do
    let mem ← Db.Memory.Database.new
    discard <| mem.declareSchema BankDb.schema
    Http.serve (App.serve bankRouter (mem.store BankDb String) id) { port := 0 }
  let server ← start
  let port := server.port
  let moved ← fetch port "/transfer" (method := "POST") (body := "src=0&dst=1&amount=30")
  let before ← fetch port "/accounts/1"
  server.stop
  let server ← start
  let port := server.port
  let after ← fetch port "/accounts/1"
  let taken ← try
      let mem ← Db.Memory.Database.new
      discard <| mem.declareSchema BankDb.schema
      discard <| Http.serve (App.serve bankRouter (mem.store BankDb String) id) { port }
      pure false
    catch _ => pure true
  server.stop
  return [
    ("web: an in-memory store lives as long as its process: a restart starts it afresh",
      moved.startsWith "HTTP/1.1 200" && before.endsWith "<span>130</span>"
        && after.endsWith "<span>100</span>"),
    ("web: a server that cannot bind its port fails", taken) ]

/-- Strips `x-secret` in `prepare` and signals it via the path; refuses if the secret survived. -/
def prepareTest : Async (List (String × Bool)) := do
  let prepare (r : Request) : Request :=
    if r.headers.any (·.1 == "x-secret") then
      { r with headers := r.headers.filter (·.1 != "x-secret"), path := ["checked"] }
    else r
  let handle (r : Request) : Response :=
    if r.headers.any (·.1.toLower == "x-secret") then .text "unprepared" 500
    else if r.path == ["checked"] then .text "checked"
    else if r.path == ["bad"] then .text "bad" 400
    else .text "ok"
  let server ← Http.serve (.respond handle (prepare := prepare)) { port := 0 }
  let port := server.port
  let secret ← fetch port "/" (headers := "X-Secret: hunter2hunter2\r\n")
  let plain ← fetch port "/"
  server.stop
  return [
    ("web: dispatch decodes a request as it prepared it, and not as it was sent",
      secret.startsWith "HTTP/1.1 200" && secret.endsWith "checked"
        && plain.startsWith "HTTP/1.1 200" && plain.endsWith "ok") ]

/-- Work a route hands off its core. -/
inductive Work : Type → Type where
  | wait : Work Unit

/-- Every request's route waits off the core (`Work.wait`), then answers `worked`. -/
def workRouter : Router (QueryM Unit String) (TxnM Unit String) Work :=
  Router.empty.mount (U := Unit) {
    endpoints := [
      { name := "work"
        method := .get
        policy := { csrf := false, securityHeaders := false }
        matchPath := fun _ => true
        match? := fun _ => some fun _ _ =>
          .offload (.ext .wait) fun () => .done (.response (.text "worked")) }] }

/-- A route's work in IO runs for at most `offload_max` requests at once, each on a thread of its
own: one more is answered `503` before its work begins, and once one is done the next is taken. -/
def arriveTest : Async (List (String × Bool)) := do
  let entered ← IO.Promise.new
  let release ← IO.Promise.new
  let opts : EffectOptions Work := { runExt := fun | .wait => do
    entered.resolve ()
    discard <| IO.wait release.result? }
  let server ← Http.serve (App.serveBackend workRouter muteEffectBackend opts)
      { port := 0, offload_max := 1 }
  let port := server.port
  let first ← IO.Promise.new
  background do first.resolve (← fetch port "/a")
  let some () ← within 10000 (await entered) |
    release.resolve ()
    server.stop
    return [("web: a request whose work is in IO begins it", false)]
  let second ← within 5000 (fetch port "/b")
  release.resolve ()
  let first ← await first
  let third ← fetch port "/c"
  server.stop
  return [
    ("web: beyond offload_max, a request whose work is in IO is answered 503 at once",
      second.any (·.startsWith "HTTP/1.1 503") && first.endsWith "worked"
        && third.endsWith "worked") ]

/-! The connection loop over a real socket. -/

def exchange (port : UInt16) (pieces : List String) (gap_ms : Nat := 0) (wait_ms : Nat := 0) :
    Async (Option String) := do
  let socket ← TCP.Socket.Client.mk
  socket.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  for piece in pieces do
    socket.send piece.toUTF8
    if gap_ms > 0 then Async.sleep (.ofNat gap_ms)
  if wait_ms > 0 then Async.sleep (.ofNat wait_ms)
  let reading : Async (Option ByteArray) := do
    let mut received := ByteArray.empty
    repeat
      match ← socket.recv? 65536 with
      | some bytes => received := received ++ bytes
      | none => break
    return some received
  let got ← try Async.race reading (do Async.sleep 3000; return none) catch _ => pure none
  socket.close
  return got.map fun bytes => (String.fromUTF8? bytes).getD ""

def get (path : String) (close : Bool := false) : String :=
  s!"GET {path} HTTP/1.1\r\nHost: h\r\n" ++ (if close then "Connection: close\r\n" else "") ++ "\r\n"

def statuses (text : String) : List String :=
  (text.splitOn "HTTP/1.1 ").drop 1 |>.map (·.take 3 |>.toString)

def slugApp : Http.App :=
  Http.App.respond fun r =>
    match echoSlug.match? r with
    | some (slug, _) => .text slug.text
    | none => .text "no" 404

def wireTest : Async (List (String × Bool)) := do
  let server ← Http.serve slugApp
      { port := 0, head_ms := 300, idle_ms := 300, connections_max := 3 }
  let port := server.port
  let pipelined ← exchange port [get "/echo/a" ++ get "/echo/b" ++ get "/echo/c" true]
  let pieces ← exchange port ["GE", "T /echo/s HTTP/1.1\r\nHo", "st: h\r\nConnection: close\r\n", "\r\n"]
    (gap_ms := 30)
  let many ← exchange port ((List.range 100).map (fun _ => get "/echo/k") ++ [get "/echo/end" true])
  let refused ← exchange port
    ["GET /echo/x HTTP/1.1\r\nHost: h\r\nContent-Length: 1\r\nContent-Length: 1\r\n\r\nx"
      ++ String.ofList (List.replicate 200000 'z')] (wait_ms := 300)
  let slow ← exchange port ["GET /echo/x HTTP/1.1\r\nHost: h\r\n"]
  let started ← IO.monoMsNow
  let idle ← exchange port []
  let idled := (← IO.monoMsNow) - started
  let ended ← Async.race (do server.stop; return true) (do Async.sleep 3000; return false)
  let bound ← Http.serve slugApp
      { port := 0, head_ms := 10000, idle_ms := 10000, connections_max := 3 }
  let boundPort := bound.port
  let held ← (List.range 3).mapM fun _ => do
    let socket ← TCP.Socket.Client.mk
    socket.connect (.v4 ⟨.ofParts 127 0 0 1, boundPort⟩)
    socket.send (get "/echo/held").toUTF8
    let answer ← try Async.race (socket.recv? 65536) (do Async.sleep 3000; return none)
      catch _ => pure none
    return (socket, answer.isSome)
  let beyond ← exchange boundPort [get "/echo/n" true]
  for (socket, _) in held do socket.close
  discard <| Async.race (do bound.stop; return true) (do Async.sleep 3000; return false)
  let server ← Http.serve slugApp { port := 0 }
  let port := server.port
  let socket ← TCP.Socket.Client.mk
  socket.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  socket.send (get "/echo/kept").toUTF8
  let first ← socket.recv? 65536
  let stopped ← Async.race (do server.stop; return true) (do Async.sleep 3000; return false)
  let after ← try Async.race (socket.recv? 65536) (do Async.sleep 3000; return some ByteArray.empty)
    catch _ => pure none
  socket.close
  return [
    ("web: pipelined requests in one write are answered in order, and the connection closes "
      ++ "after the one that asks", pipelined.any fun text =>
        statuses text == ["200", "200", "200"]
          && ((text.splitOn "\r\n\r\n").drop 1).map (·.takeWhile (· != 'H') |>.toString)
            == ["a", "b", "c"]),
    ("web: a request sent in pieces is read", pieces.any (·.endsWith "s")),
    ("web: a hundred and one requests on one connection are each answered",
      many.any fun text => (statuses text).length == 101 && text.endsWith "end"),
    ("web: a request refused with more bytes behind it is answered 400, not reset",
      refused.any (statuses · == ["400"])),
    ("web: a head that does not arrive in time is answered 408 and the connection closed",
      slow.any (statuses · == ["408"])),
    ("web: an idle connection is closed at its deadline, with nothing written",
      idle == some "" && 250 ≤ idled),
    ("web: a connection beyond the bound is closed without an answer",
      held.all (·.2) && beyond.getD "" == ""),
    ("web: and stop then returns, every connection answered and closed", ended),
    ("web: stop closes a connection kept open, after its response",
      (first.bind String.fromUTF8?).any (·.endsWith "kept") && stopped && after == none) ]

/-! Streamed responses and SSE over a real socket. -/

def streamHandle (r : Request) : Response :=
  if r.path == ["count"] || r.path == ["later"] then Response.stream
  else if r.path == ["events"] then Response.events
  else .text "no" 404

def streamPull (head : Request) (index : Nat) (lastId : Option String) : BaseIO Response :=
  return match head.path with
    | ["count"] => if index < 3 then Response.part s!"{index}\n".toUTF8 else Response.finished
    | ["later"] => match index with
      | 0 => Response.nothing
      | 1 => Response.part "late\n".toUTF8
      | _ => Response.finished
    | ["events"] =>
      let k := ((lastId.bind String.toNat?).map (· + 1)).getD 0
      if k < 3 then Sse.Event.response { data := s!"e{k}", id := some s!"{k}" }
      else Response.finished
    | _ => Serving.unpulled

def endlessApp : Http.App :=
  Http.App.respond (fun r => if r.path == ["events"] then Response.events else .text "no" 404)
    fun _ _ _ => return Response.nothing

def timedHandle (r : Request) : Response :=
  if r.path != ["events"] then .text (toString r.arrived_ms)
  else if r.arrived_ms == 0 then .text "no time" 500
  else Response.events

def timedPull (head : Request) (index : Nat) (_after : Option String) : BaseIO Response :=
  return (match index with
    | 0 | 2 => Sse.Event.response { data := toString head.arrived_ms, id := some s!"{index}" }
    | 1 => Response.nothing
    | _ => Response.finished)

def arrivalTest : Async (List (String × Bool)) := do
  let server ← Http.serve (.respond timedHandle timedPull) { port := 0, poll_ms := 20 }
  let port := server.port
  let before ← Clock.wallMs
  let plain ← (Client.fetch port { method := .get, path := ["when"] } : IO Response)
  let events ← (Client.events port { method := .get, path := ["events"] } (·.length ≥ 2) : IO _)
  let after ← Clock.wallMs
  server.stop
  let at_ms := ((String.fromUTF8? plain.body).getD "").toNat?
  let pulls := events.filterMap (·.data.toNat?)
  return [
    ("web: a request carries the time the server read it",
      at_ms.any fun t => before ≤ t && t ≤ after),
    ("web: a stream's head carries a time, and each pull its own, the later the later",
      match pulls with
      | [first, third] => before ≤ first && first < third && third ≤ after
      | _ => false) ]

def streamTest : Async (List (String × Bool)) := do
  let server ← Http.serve (.respond streamHandle streamPull) { port := 0, poll_ms := 20 }
  let port := server.port
  let counted ← (Client.fetch port { method := .get, path := ["count"] } : IO Response)
  let later ← (Client.fetch port { method := .get, path := ["later"] } : IO Response)
  let told ← IO.mkRef #[]
  let events ← (Client.events port { method := .get, path := ["events"] } (·.length ≥ 3)
    (onEvent := fun e => told.modify (·.push e)) : IO _)
  let resumed ← (Client.events port
    { method := .get, path := ["events"], headers := [("last-event-id", "1")] } (·.length ≥ 1) : IO _)
  server.stop
  let quiet ← Http.serve endlessApp { port := 0, poll_ms := 20, heartbeat_ms := 50 }
  let quietPort := quiet.port
  background do
    discard <| (Client.events quietPort { method := .get, path := ["events"] } (fun _ => false) 1500 : IO _)
  let asked ← IO.monoMsNow
  let reading ← IO.asTask
    (Client.events quietPort { method := .get, path := ["events"] } (fun _ => false) 200)
  let mut waited := 0
  while !(← IO.hasFinished reading) && waited < 2000 do
    Async.sleep 20
    waited := (← IO.monoMsNow) - asked
  let cut := if ← IO.hasFinished reading then reading.get.toOption.getD [{ data := "" }]
    else [{ data := "" }]
  let stopped ← Async.race (do quiet.stop; return true) (do Async.sleep 3000; return false)
  let text := fun (r : Response) => (String.fromUTF8? r.body).getD ""
  return [
    ("web: a streamed response is read back whole, in chunks",
      text counted == "0\n1\n2\n" && counted.headers.contains ("transfer-encoding", "chunked")),
    ("web: a stream asked again after the system had nothing yet carries what it has later",
      text later == "late\n"),
    ("web: a client reading a stream that never ends gives up at its deadline",
      cut.isEmpty && waited < 2000),
    ("web: a stream of events carries each event once, in order",
      events.map (·.data) == ["e0", "e1", "e2"] && events.map (·.id) == [some "0", some "1", some "2"]),
    ("web: a client reading a stream of events is told each one once, in order",
      (← told.get).toList == events),
    ("web: a stream of events resumes after the event the client last read",
      resumed.map (·.data) == ["e2"]),
    ("web: stop ends a stream of events that is open", stopped) ]

def hangUpTest : Async (List (String × Bool)) := do
  let poll_ms := 10
  let count ← IO.mkRef 0
  let tallyApp : Http.App :=
    .respond (fun r => if r.path == ["events"] then Response.events else .text "no" 404)
      fun _ _ _ => do
        count.modify (· + 1)
        return Response.nothing
  let server ← Http.serve tallyApp { port := 0, poll_ms, heartbeat_ms := 600000 }
  let port := server.port
  let pulls : Async Nat := count.get
  discard <| (Client.events port { method := .get, path := ["events"] } (fun _ => false) 300 : IO _)
  let left ← pulls
  let start ← IO.monoMsNow
  let mut last := left
  let mut since := start
  let mut still := false
  while !still && (← IO.monoMsNow) - start < 5000 do
    Async.sleep (.ofNat poll_ms)
    let n ← pulls
    let now ← IO.monoMsNow
    if n != last then
      last := n
      since := now
    else if 30 * poll_ms ≤ now - since then still := true
  server.stop
  return [("web: a stream of events whose client sent Connection: close and left stops pulling "
    ++ "the system", 0 < left && still)]

def tests : IO (List (String × Bool)) := do
  let run := safely "web"
  return (← run serveTest) ++ (← run linkTest) ++ (← run deadlineTest)
    ++ (← run restartTest)
    ++ (← run prepareTest)
    ++ (← run arriveTest) ++ (← run wireTest)
    ++ (← run streamTest) ++ (← run arrivalTest) ++ (← run hangUpTest)

end LanesTests.Web
