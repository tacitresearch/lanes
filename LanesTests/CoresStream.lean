/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import LanesTests.CoresLive

/-!
Requests that stream, served on a core's loop: a stream of events whose every pull carries the
time its core read it, a download of parts of a megabyte each, read at once and by a client that
waits, a stream opened by a call to the store, an upload whose pieces `ServerConfig.onPiece`
takes, a part not compressed for a client that takes gzip, a stop with a stream of events open, a
stream no one answers, a body no one takes, and an upload cut short told to `ServerConfig.onAbort`.
-/

namespace LanesTests.CoresStream

open Lanes Lanes.Http LanesTests.CoresLive

def streams (r : Request) : Bool :=
  r.path == ["events"] || r.path == ["large"] || r.path == ["called"] || r.path == ["upload"]
    || r.path == ["endless"] || r.path == ["texts"] || r.path == ["orphan"] || r.path == ["sink"]

def large (index : Nat) : ByteArray :=
  ⟨Array.replicate 1000000 (65 + index).toUInt8⟩

/-- A part that compresses, were compression applied to parts. -/
def plain : String := String.ofList (List.replicate 4000 'a')

/-- The head of a request that streams is answered directly, except those of `called` and
`upload`, which are calls to the store. `sink` is limited to three requests. -/
def answering : Effect.Router CoreQ CoreCmd :=
  (Effect.Router.empty.mount (U := Unit) {
    endpoints := [
      { name := "stream"
        method := .get
        policy := { csrf := false, securityHeaders := false }
        matchPath := fun _ => true
        match? := fun r =>
          match r.path with
          | ["events"] | ["endless"] => some fun _ _ => .done Response.events
          | ["large"] | ["texts"] | ["orphan"] => some fun _ _ => .done Response.stream
          | ["called"] => some fun _ _ => .txn (.call true) fun o =>
            .done (.stream 200 [] [(renderResult o).body])
          | ["upload"] | ["commit"] => some fun _ _ => .txn (.call true) fun o => .done (renderResult o)
          | ["abort"] => some fun _ _ => .txn (.call false) fun o => .done (renderResult o)
          | _ => none }] }).mount (U := Unit) {
    prefixSegs := ["sink"]
    rateLimit := some {
      config := { bucket := { count := 3, period_ms := 600000, burst := 3 }, maxKeys := 8, sweep_ms := 600000 }
      keyOf := fun _ _ => some "sink" }
    endpoints := [
      { name := "sink"
        method := .post
        policy := { csrf := false, securityHeaders := false }
        matchPath := fun _ => true
        match? := fun _ => some fun _ _ => .done (.response (.text "sunk\n")) }] }

/-- What answers the pulls of the streams whose heads `answering` opened directly, and says that
`endless` was pulled. -/
def pulls (pulled : IO.Ref Bool) (head : Request) (_headId index : Nat) (_after : Option String) :
    BaseIO (Option Response) := do
  match head.path with
  | ["events"] =>
    return some (if index < 3 then
      Sse.Event.response { data := toString head.arrived_ms, id := some (toString index) }
      else Response.finished)
  | ["large"] => return some (if index < 8 then Response.part (large index) else Response.finished)
  | ["texts"] => return some (if index < 1 then .text plain else Response.finished)
  | ["endless"] =>
    pulled.set true
    return some Response.nothing
  | _ => return none

/-- `upload`'s pieces are taken and their bytes counted; any other body is refused. -/
def pieces (taken : IO.Ref Nat) (head : Request) (_headId _index : Nat) (data : ByteArray)
    (_last : Bool) : BaseIO Response := do
  if head.path == ["upload"] then
    taken.modify (· + data.size)
    return Response.taken
  else return .text "no\n" 400

def config : ServerConfig :=
  { port := 0, cores := 1, streams := some streams, poll_ms := 20, piece_max := 8192 }

def text (r : Response) : String := (String.fromUTF8? r.body).getD ""

open Std Std.Async in
/-- The bytes of a download from a client that reads nothing for half a second, then reads until
the server ends the response or `want` bytes came. -/
def slowly (port : UInt16) (want : Nat) : Async ByteArray := do
  let socket ← TCP.Socket.Client.mk
  socket.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  socket.send "GET /large HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n".toUTF8
  Async.sleep 500
  let mut got := ByteArray.empty
  while got.size < want do
    let some more ← socket.recv? 1048576 | break
    got := got ++ more
  socket.close
  return got

open Std Std.Async in
/-- What the server writes for `request` until it closes the connection. -/
def raw (port : UInt16) (request : String) : Async ByteArray := do
  let socket ← TCP.Socket.Client.mk
  socket.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  socket.send request.toUTF8
  let mut got := ByteArray.empty
  repeat
    let some more ← socket.recv? 65536 | break
    got := got ++ more
  socket.close
  return got

def abortOnDisconnect : IO (List (String × Bool)) := do
  let started ← IO.mkRef ([] : List Nat)
  let aborted ← IO.mkRef ([] : List Nat)
  let taken ← IO.mkRef 0
  let drv : Cores.EffectBackend CoreQ CoreCmd String := {
    State := Unit
    openCore := fun _ => pure ()
    driver := fun () => {
      query := fun _ _ q _ => (nomatch q)
      txn := fun id _ _ _ => started.modify (id :: ·)
    }
  }
  let server ← Http.serve (App.serveBackend answering drv)
    { config with onPiece := some (pieces taken), onAbort := some fun head => aborted.modify (head :: ·) }
  let port := server.port
  stopOnThrow server do
    let sendPartial : Std.Async.Async Unit := do
      let socket ← Std.Async.TCP.Socket.Client.mk
      socket.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
      socket.send ("PUT /upload HTTP/1.1\r\nHost: localhost\r\nContent-Length: 100000\r\n\r\n"
        ++ "partial body").toUTF8
      Std.Async.sleep 50
      socket.close
    sendPartial.block
    let got ← (Lanes.Testing.waitFor 5000 do return !(← aborted.get).isEmpty).block
    let heads ← started.get
    let aborts ← aborted.get
    server.stop.block
    return [("cores stream: disconnecting mid-upload tells onAbort the id the upload's head entered with",
      got && !heads.isEmpty && aborts.any (heads.contains ·))]

def queriedThenStreamed : IO (List (String × Bool)) := do
  let held ← IO.Promise.new
  held.resolve ()
  let server ← Http.serve (App.serveBackend answering (backend (← IO.mkRef []) held))
    { config with streams := none }
  stopOnThrow server do
    let called ← Client.fetch server.port { method := .get, path := ["called"] }
    server.stop.block
    return [("cores stream: an endpoint that calls the store and then streams answers a request "
      ++ "the server reads whole with the stream's body", called.status == 200 && text called == "7\n")]

def live : IO (List (String × Bool)) := do
  let calls ← IO.mkRef []
  let held ← IO.Promise.new
  held.resolve ()
  let pulled ← IO.mkRef false
  let taken ← IO.mkRef 0
  let server ← Http.serve (App.serveBackend answering (backend calls held))
    { config with onPull := some (pulls pulled), onPiece := some (pieces taken) }
  let port := server.port
  stopOnThrow server do
    let before ← Clock.wallMs
    let events ← Client.events port { method := .get, path := ["events"] } (·.length ≥ 3)
    let after ← Clock.wallMs
    let download ← Client.fetch port { method := .get, path := ["large"] } { maxResponseBytes := 9000000 }
    let parts := (List.range 8).foldl (fun b i => b ++ large i) ByteArray.empty
    let slow ← (Async.within 20000 (slowly port (parts.size + 1000))).block
    let called ← Client.fetch port { method := .get, path := ["called"] }
    let uploaded ← Client.fetch port { method := .put, path := ["upload"], body := large 0 }
    let texts ← Client.fetch port
      { method := .get, path := ["texts"], headers := [("accept-encoding", "gzip")] }
    let orphan ← (Async.within 10000
      (raw port "GET /orphan HTTP/1.1\r\nHost: localhost\r\n\r\n")).block
    -- Each `sink` is one request of its limit of three, however many pieces its body comes in.
    let sunk ← (List.range 3).mapM fun _ => (Async.within 10000
      (raw port ("POST /sink HTTP/1.1\r\nHost: localhost\r\nContent-Length: 100000\r\n\r\n"
        ++ String.ofList (List.replicate 100000 'x')))).block
    let limited ← Client.fetch port { method := .post, path := ["sink"] }
    let open_ ← IO.asTask (Client.events port { method := .get, path := ["endless"] } (fun _ => false) 3000)
    let isOpen ← (Lanes.Testing.waitFor 30000 do return (← pulled.get)).block
    let asked ← IO.monoMsNow
    server.stop.block
    let stopped_ms := (← IO.monoMsNow) - asked
    discard <| IO.wait open_
    let times := events.filterMap (·.data.toNat?)
    let headOf (b : ByteArray) : String := ((String.fromUTF8? (b.extract 0 12)).getD "")
    return [
      ("cores stream: a stream of events on a loop carries each event once, in order",
        events.map (·.id) == [some "0", some "1", some "2"]),
      ("cores stream: each pull of a stream on a loop carries the time its core read it, the later "
        ++ "the later",
        match times with
        | [a, b, c] => before ≤ a + 25 && a ≤ b && b ≤ c && c ≤ after
        | _ => false),
      ("cores stream: a download of eight parts of a megabyte each is read back whole",
        download.status == 200 && download.body == parts
          && download.headers.contains ("transfer-encoding", "chunked")),
      ("cores stream: a client that reads nothing for a while, so that the socket holds what was "
        ++ "written, is given every part once it reads",
        match slow with
        | some got => parts.size < got.size && (got.extract (got.size - 5) got.size) == "0\r\n\r\n".toUTF8
        | none => false),
      ("cores stream: a stream opened by a call to the store carries the store's answer",
        called.status == 200 && text called == "7\n"),
      ("cores stream: a part is sent as the system gave it, not compressed, to a client that takes gzip",
        texts.status == 200 && text texts == plain),
      ("cores stream: onPiece takes every byte of an upload, and its head is answered by the store",
        uploaded.status == 200 && text uploaded == "7\n" && (← taken.get) == (large 0).size),
      ("cores stream: a stream whose pulls no one answers is cut short, not asked for again",
        match orphan with
        | some got => headOf got == "HTTP/1.1 200" && (got.extract (got.size - 5) got.size) != "0\r\n\r\n".toUTF8
        | none => false),
      ("cores stream: a body no one takes is refused after its head is answered, and its pieces "
        ++ "are no requests of the route's rate limit",
        sunk.all (fun got => got.any (headOf · == "HTTP/1.1 200")) && limited.status == 429),
      ("cores stream: stop ends a stream of events that is open", isOpen && stopped_ms < 3000) ]
      ++ (← abortOnDisconnect) ++ (← queriedThenStreamed)

end LanesTests.CoresStream
