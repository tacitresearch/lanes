/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import LanesTests.CoresLive

/-!
Streamed answers, served on a core's loop: a stream of events whose every pull carries the time
its core read it, a download of parts of a megabyte each, read at once and by a client that waits,
a stream opened by a call to the store, a part not compressed for a client that takes gzip, a stop
with a stream of events open, a stream no one answers, a body read whole under a rate limit, and a
route that asks the store before it streams.
-/

namespace LanesTests.CoresStream

open Lanes Lanes.Http LanesTests.CoresLive

def large (index : Nat) : ByteArray :=
  ⟨Array.replicate 1000000 (65 + index).toUInt8⟩

/-- A part that compresses, were compression applied to parts. -/
def plain : String := String.ofList (List.replicate 4000 'a')

/-- `called` is a call to the store that opens a stream of its answer, `orphan` a stream head no
source answers, and `sink` is limited to three requests. -/
def answering : Router Unit String CoreCmd :=
  Router.of [SubRouter.mount (U := Unit) {
    name := "main"
    endpoints := [
      Endpoint.read "orphan" (.get (.seg "orphan")) .anon (policy := some { csrf := false, securityHeaders := false })
        (fun _ => return Response.stream),
      Endpoint.writeGet "called" (.get (.seg "called")) .anon (policy := some { csrf := false, securityHeaders := false })
        -- A handler's monad has one universe: one ending in a `RouteResult` (`Type 1`) cannot bind
        -- the `Response` of `committed`, so the program is mapped in `RouteM` and lifted whole.
        (fun _ => monadLift ((committed true).map fun answer =>
          (RouteResult.stream 200 [] [answer.body] : RouteResult Unit String CoreCmd Empty Empty) :
            RouteM.Of Unit String CoreCmd Empty Empty _)) ] },
    SubRouter.mount (U := Unit) {
    name := "sink"
    prefixSegs := ["sink"]
    rateLimit := some {
      config := { bucket := { count := 3, period_ms := 600000, burst := 3 }, keys_max := 8, sweep_ms := 600000 }
      keyOf := fun _ _ => some "sink" }
    endpoints := [
      Endpoint.write "sink" (.post .root) .anon
        (fun _ => return Response.text "sunk\n") (policy := some { csrf := false, securityHeaders := false }) ] }]

/-- The streams a handler opens: their heads. -/
def heads (r : Request) : Response :=
  match r.path with
  | ["events"] | ["endless"] => Response.events
  | ["large"] | ["texts"] => Response.stream
  | _ => .text "no\n" 404

/-- What answers the pulls of the streams `heads` opened, and says that `endless` was pulled. -/
def pulls (pulled : IO.Ref Bool) (head : Request) (index : Nat) (_after : Option String) :
    BaseIO Stream.Part := do
  match head.path with
  | ["events"] =>
    return (if index < 3 then
      .event { data := toString head.arrived_ms, id := some (toString index) }
      else .finish)
  | ["large"] => return (if index < 8 then .data (large index) else .finish)
  | ["texts"] => return (if index < 1 then .data plain.toUTF8 else .finish)
  | ["endless"] =>
    pulled.set true
    return .nothing
  | _ => return .cut

def config : ServerConfig :=
  { port := 0, cores := 1, poll_ms := 20 }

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

/-- `queried` calls the store, then answers with a pulled stream: the store's answer, a part
whose work waits off the core (`.call`), then `end`. -/
def queried : Router Unit String CoreCmd Unit Unit :=
  Router.of [SubRouter.mount (U := Unit) {
    name := "main"
    endpoints := [
      Endpoint.writeGet "queried" (.get (.seg "queried")) .anon (policy := some { csrf := false, securityHeaders := false })
        fun _ => monadLift ((committed true).map fun answer =>
          (RouteResult.streamPull 200 [] {
            State := Nat, init := 0
            step := fun
              | 0 => .yield answer.body 1
              | 1 => .call () 5000 fun _ => .yield "end".toUTF8 2
              | _ => .done } : RouteResult Unit String CoreCmd Unit Unit) :
            RouteM.Of Unit String CoreCmd Unit Unit _) ] }]

/-- A route that asks the store before it opens a pulled stream is streamed in chunks, the part
of it worked off the core is counted against `offload_max`, and the open stream in flight. -/
def queriedThenStreamed : IO (List (String × Bool)) := do
  let held ← IO.Promise.new
  held.resolve ()
  let release ← IO.Promise.new
  let opts : RouterOptions Unit Unit := { call := fun () _ => do
    discard <| IO.wait release.result?
    return .answer () }
  let server ← Http.serve (Site.serveBackend queried (backend (← IO.mkRef []) held) opts)
    { port := 0, cores := 1, poll_ms := 20, offload_max := 1 }
  stopOnThrow server (release := release.resolve ()) do
    let fetching ← IO.asTask (Client.fetch server.port { method := .get, path := ["queried"] })
    let counted ← (Lanes.Testing.waitFor 30000 do
      return (← server.offloading) == 1 && (← server.inFlight) ≥ 1).block
    -- The one place off the core is held: a second stream's step is refused at once, and the
    -- stream is cut short then, not left asked for nothing for ever.
    let refused ← (Async.within 10000
      (raw server.port "GET /queried HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n")).block
    let cut := refused.any fun got =>
      got.extract (got.size - 5) got.size != "0\r\n\r\n".toUTF8
    release.resolve ()
    let got ← IO.ofExcept (← IO.wait fetching)
    let drained ← (Lanes.Testing.waitFor 30000 do return (← server.inFlight) == 0).block
    server.stop.block
    return [
      ("cores stream: a route that asks the store and then opens a pulled stream is streamed in "
        ++ "chunks",
        got.status == 200 && text got == "7\nend"
          && got.headers.contains ("transfer-encoding", "chunked")),
      ("cores stream: the work of a pull of a stream opened after a store call is counted against "
        ++ "offload_max, and the open stream in flight until it ends", counted && drained),
      ("cores stream: a stream whose step off the core is refused, the places all taken, is cut "
        ++ "short at once", cut)]

/-- A stream whose part worked off the core fails is cut short, not finished. -/
def pullFails : IO (List (String × Bool)) := do
  let held ← IO.Promise.new
  held.resolve ()
  let opts : RouterOptions Unit Unit := { call := fun () _ => throw (IO.userError "lost") }
  let server ← Http.serve (Site.serveBackend queried (backend (← IO.mkRef []) held) opts)
    { port := 0, cores := 1, poll_ms := 20 }
  stopOnThrow server do
    let got ← (Async.within 10000
      (raw server.port "GET /queried HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n")).block
    server.stop.block
    let headOf (b : ByteArray) : String := ((String.fromUTF8? (b.extract 0 12)).getD "")
    return [
      ("cores stream: a stream whose part worked off the core fails is cut short, not finished",
        match got with
        | some got => headOf got == "HTTP/1.1 200" && (got.extract (got.size - 5) got.size) != "0\r\n\r\n".toUTF8
        | none => false)]

/-- The bytes of a body, refused or not, are never read as a request of their own: a body within
`body_max` is taken by its length and the request after it answered, and one past it is
refused `413` and the connection closed. -/
def smuggled : IO (List (String × Bool)) := do
  let server ← Http.serve (.respond fun r => .text ("/" ++ "/".intercalate r.path ++ "\n"))
    { port := 0, cores := 1, body_max := 64 }
  stopOnThrow server do
    let inner := "GET /secret HTTP/1.1\r\nHost: x\r\n\r\n"
    let taken ← (Async.within 10000 (raw server.port
      (s!"POST /sink HTTP/1.1\r\nHost: localhost\r\nContent-Length: {inner.utf8ByteSize}\r\n\r\n"
        ++ inner ++ "GET /last HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n"))).block
    let body := String.join (List.replicate 30 inner)
    let refused ← (Async.within 10000 (raw server.port
      (s!"POST /sink HTTP/1.1\r\nHost: localhost\r\nContent-Length: {body.utf8ByteSize}\r\n\r\n"
        ++ body))).block
    server.stop.block
    let read (got : Option ByteArray) : String := (got.bind (String.fromUTF8? ·)).getD ""
    let count (got : String) : Nat := (got.splitOn "HTTP/1.1 ").length - 1
    return [
      ("cores stream: a body within the limit holding a request is taken by its length: the "
        ++ "request after it is answered, and the one in it never",
        count (read taken) == 2 && (read taken).contains "/sink\n" && (read taken).contains "/last\n"
          && !(read taken).contains "/secret"),
      ("cores stream: a body past the limit holding requests is refused 413 on a connection kept "
        ++ "alive, which closes, and none of its requests is answered",
        refused.isSome && count (read refused) == 1 && (read refused).startsWith "HTTP/1.1 413"
          && !(read refused).contains "/secret")]

def live : IO (List (String × Bool)) := do
  let calls ← IO.mkRef []
  let held ← IO.Promise.new
  held.resolve ()
  let pulled ← IO.mkRef false
  let routed ← Http.serve (Site.serveBackend answering (backend calls held)) config
  let server ← Http.serve (.respond heads (pulls pulled)) config
  let port := server.port
  stopOnThrow routed <| stopOnThrow server do
    let before ← Clock.wallMs
    let events ← Client.events port { method := .get, path := ["events"] } (·.length ≥ 3)
    let after ← Clock.wallMs
    let download ← Client.fetch port { method := .get, path := ["large"] } { maxResponseBytes := 9000000 }
    let parts := (List.range 8).foldl (fun b i => b ++ large i) ByteArray.empty
    let slow ← (Async.within 20000 (slowly port (parts.size + 1000))).block
    let called ← Client.fetch routed.port { method := .get, path := ["called"] }
    let texts ← Client.fetch port
      { method := .get, path := ["texts"], headers := [("accept-encoding", "gzip")] }
    let orphan ← (Async.within 10000
      (raw routed.port "GET /orphan HTTP/1.1\r\nHost: localhost\r\n\r\n")).block
    let sunk ← (List.range 3).mapM fun _ => (Async.within 10000
      (raw routed.port ("POST /sink HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\nContent-Length: 100000\r\n\r\n"
        ++ String.ofList (List.replicate 100000 'x')))).block
    let limited ← Client.fetch routed.port { method := .post, path := ["sink"] }
    let open_ ← IO.asTask (Client.events port { method := .get, path := ["endless"] } (fun _ => false) 3000)
    let isOpen ← (Lanes.Testing.waitFor 30000 do return (← pulled.get)).block
    let asked ← IO.monoMsNow
    server.stop.block
    let stopped_ms := (← IO.monoMsNow) - asked
    routed.stop.block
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
      ("cores stream: a stream whose pulls no one answers is cut short, not asked for again",
        match orphan with
        | some got => headOf got == "HTTP/1.1 200" && (got.extract (got.size - 5) got.size) != "0\r\n\r\n".toUTF8
        | none => false),
      ("cores stream: a body is read whole, and each request is one of the route's rate limit",
        sunk.all (fun got => got.any (headOf · == "HTTP/1.1 200")) && limited.status == 429),
      ("cores stream: stop ends a stream of events that is open", isOpen && stopped_ms < 3000) ]
      ++ (← queriedThenStreamed) ++ (← pullFails) ++ (← smuggled)

end LanesTests.CoresStream
