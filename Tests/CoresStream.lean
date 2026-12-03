/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Tests.CoresLive

/-!
Requests that stream, served on a core's loop (`Http.Cores.serveRelay`): a stream of events whose
every pull carries the time its core read it, a download of parts of a megabyte each, read at
once and by a client that waits, a stream whose part is a call to the store, an upload whose
pieces reach the gate, a part not compressed for a client that takes gzip, a stop with a
stream of events open, and pulls answered by `ServerConfig.pulled` without the system.
-/

namespace Tests.CoresStream

open Lanes Lanes.Http Tests.Direct Tests.CoresLive

def streams (r : Request) : Bool :=
  r.path == ["events"] || r.path == ["large"] || r.path == ["called"] || r.path == ["upload"]
    || r.path == ["endless"] || r.path == ["texts"]

def large (index : Nat) : ByteArray :=
  ⟨Array.replicate 1000000 (65 + index).toUInt8⟩

/-- A part that compresses, were compression applied to parts. -/
def plain : String := String.ofList (List.replicate 4000 'a')

/-- A request that streams is answered by the bridge itself, but a part of `called` and the head
of `upload`, which are calls to the store. -/
def answering : Bridge (Db.Relay.sig Q A) :=
  { bridge with
    decode := fun id r =>
      match Stream.msg? r, r.path with
      | none, ["events"] | none, ["endless"] => .error Response.events
      | none, ["large"] | none, ["called"] | none, ["texts"] => .error Response.stream
      | none, ["upload"] => .ok (.request id true)
      | some (.pull _ index _), ["events"] =>
        if index < 3 then .error (Sse.Event.response { data := toString r.arrived_ms, id := some (toString index) })
        else .error Response.finished
      | some (.pull _ index _), ["large"] =>
        if index < 8 then .error (Response.part (large index)) else .error Response.finished
      | some (.pull _ index _), ["called"] =>
        if index < 1 then .ok (.request id true) else .error Response.finished
      | some (.pull _ index _), ["texts"] =>
        if index < 1 then .error (.text plain) else .error Response.finished
      | some (.pull _ _ _), ["endless"] => .error Response.nothing
      | some (.piece _ _ _ _), ["upload"] => .error Response.taken
      | _, _ => bridge.decode id r }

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

/-- The first two pulls of `events`, and the first of `called`, answered by `pulled` without the
system. -/
def hook (r : Request) : BaseIO (Option Response) :=
  return match Stream.msg? r, r.path with
    | some (.pull _ index _), ["events"] =>
      if index < 2 then some (Sse.Event.response { data := "hooked", id := some s!"h{index}" }) else none
    | some (.pull _ index _), ["called"] => if index < 1 then some (Response.part "hooked".toUTF8) else none
    | some (.pull ..), _ | some (.piece ..), _ | some (.abort _), _ | none, _ => none

def hooked : IO (List (String × Bool)) := do
  let calls ← IO.mkRef []
  let held ← IO.Promise.new
  held.resolve ()
  let server ← Http.serve (.backend answering (backend calls held))
      { config with pulled := some hook }
  let some port := server.port | return [("cores stream: the server reports its port", false)]
  stopOnThrow server do
    let events ← Client.events port { method := .get, path := ["events"] } (·.length ≥ 3)
    let called ← Client.fetch port { method := .get, path := ["called"] }
    server.stop.block
    return [("cores stream: a pull that `pulled` answers is answered so, without the system, and one "
        ++ "it does not reaches the system",
      (match events.map (·.data) with
        | ["hooked", "hooked", d] => d.toNat?.isSome
        | _ => false)
      && called.status == 200 && text called == "hooked" && (← calls.get).isEmpty)]

def opened (pulled : IO.Ref Bool) (r : Request) : BaseIO (Option Response) := do
  if r.path == ["endless"] && Stream.msg? r matches some (.pull ..) then pulled.set true
  return none

def abortBridge : Bridge (Db.Relay.sig (Option Nat) Nat) where
  decode id r :=
    match Stream.msg? r, r.path with
    | none, ["upload"] => .ok (.request id none)
    | some (.piece ..), ["upload"] => .error Response.taken
    | some (.abort head), ["upload"] => .ok (.request id (some head))
    | _, _ => .error (.text "no\n" 404)
  encode
    | .answered id _ => some (id, .text "ok\n")
    | .failed id => some (id, .text "err\n" 503)
    | .unknown id => some (id, .text "err\n" 504)
    | .call _ => none

def abortOnDisconnect : IO (List (String × Bool)) := do
  let started ← IO.mkRef ([] : List Nat)
  let aborted ← IO.mkRef ([] : List Nat)
  let drv : Cores.Backend (Option Nat) Nat := fun seat => return {
    call := fun c => do
      match c.request with
      | none => started.modify (c.id :: ·)
      | some head =>
        aborted.modify (head :: ·)
        seat.reply { id := c.id, result := .committed 0 }
    ready := fun _ _ => pure ()
    tick := pure ()
    wakeAt := pure none
    stop := pure () }
  let server ← Http.serve (.backend abortBridge drv) config
  let some port := server.port | return [("cores stream: mid-upload disconnect reports its port", false)]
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
    return [("cores stream: disconnecting mid-upload notifies the handler via Stream.Msg.abort with the upload head id",
      got && !heads.isEmpty && aborts.any (heads.contains ·))]

def live : IO (List (String × Bool)) := do
  let calls ← IO.mkRef []
  let held ← IO.Promise.new
  held.resolve ()
  let pulled ← IO.mkRef false
  let server ← Http.serve (.backend answering (backend calls held))
    { config with pulled := some (opened pulled) }
  let some port := server.port | return [("cores stream: the server reports its port", false)]
  stopOnThrow server do
    let before ← Log.wallMs
    let events ← Client.events port { method := .get, path := ["events"] } (·.length ≥ 3)
    let after ← Log.wallMs
    let download ← Client.fetch port { method := .get, path := ["large"] } { maxResponseBytes := 9000000 }
    let parts := (List.range 8).foldl (fun b i => b ++ large i) ByteArray.empty
    let slow ← (Async.within 20000 (slowly port (parts.size + 1000))).block
    let called ← Client.fetch port { method := .get, path := ["called"] }
    let uploaded ← Client.fetch port { method := .put, path := ["upload"], body := large 0 }
    let texts ← Client.fetch port
      { method := .get, path := ["texts"], headers := [("accept-encoding", "gzip")] }
    let open_ ← IO.asTask (Client.events port { method := .get, path := ["endless"] } (fun _ => false) 3000)
    let isOpen ← (Lanes.Testing.waitFor 30000 do return (← pulled.get)).block
    let asked ← IO.monoMsNow
    server.stop.block
    let stopped_ms := (← IO.monoMsNow) - asked
    discard <| IO.wait open_
    let times := events.filterMap (·.data.toNat?)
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
      ("cores stream: a part that is a call to the store is the store's answer",
        called.status == 200 && text called == "7\n"),
      ("cores stream: a part is sent as the system gave it, not compressed, to a client that takes gzip",
        texts.status == 200 && text texts == plain),
      ("cores stream: an upload's pieces reach the gate, and its head is answered by the store",
        uploaded.status == 200 && text uploaded == "7\n"),
      ("cores stream: stop ends a stream of events that is open", isOpen && stopped_ms < 3000) ]
      ++ (← hooked) ++ (← abortOnDisconnect)

end Tests.CoresStream
