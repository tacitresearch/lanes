/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import LanesTests.CoresLive

/-!
Requests that stream, served on a core's loop (`Http.Cores.serveDispatch`): a stream of events whose
every pull carries the time its core read it, a download of parts of a megabyte each, read at
once and by a client that waits, a stream whose part is a call to the store, an upload whose
pieces reach the gate, a part not compressed for a client that takes gzip, a stop with a
stream of events open, and pulls answered by `ServerConfig.pulled` without the system.
-/

namespace LanesTests.CoresStream

open Lanes Lanes.Http LanesTests.CoresLive

def streams (r : Request) : Bool :=
  r.path == ["events"] || r.path == ["large"] || r.path == ["called"] || r.path == ["upload"]
    || r.path == ["endless"] || r.path == ["texts"]

def large (index : Nat) : ByteArray :=
  ⟨Array.replicate 1000000 (65 + index).toUInt8⟩

/-- A part that compresses, were compression applied to parts. -/
def plain : String := String.ofList (List.replicate 4000 'a')

/-- A request that streams is answered directly, except a part of `called` and the head
of `upload`, which are calls to the store. -/
def answering : Effect.EffectRouter CoreQ CoreCmd :=
  Effect.EffectRouter.empty.mount (U := Unit) {
    endpoints := [
      { name := "stream"
        method := .get
        policy := { csrf := false, securityHeaders := false }
        matchPath := fun _ => true
        match? := fun r =>
          match Stream.msg? r, r.path with
          | none, ["events"] | none, ["endless"] => some fun _ _ => .pure Response.events
          | none, ["large"] | none, ["called"] | none, ["texts"] => some fun _ _ => .pure Response.stream
          | none, ["upload"] => some fun _ _ => .txn (.call true) fun o => .pure (renderResult o)
          | some (.pull _ index _), ["events"] => some fun ctx _ =>
            if index < 3 then .pure (Sse.Event.response { data := toString ctx.request.arrived_ms, id := some (toString index) })
            else .pure Response.finished
          | some (.pull _ index _), ["large"] => some fun _ _ =>
            if index < 8 then .pure (Response.part (large index)) else .pure Response.finished
          | some (.pull _ index _), ["called"] => some fun _ _ =>
            if index < 1 then .txn (.call true) fun o => .pure (renderResult o) else .pure Response.finished
          | some (.pull _ index _), ["texts"] => some fun _ _ =>
            if index < 1 then .pure (.text plain) else .pure Response.finished
          | some (.pull _ _ _), ["endless"] => some fun _ _ => .pure Response.nothing
          | some (.piece _ _ _ _), ["upload"] => some fun _ _ => .pure Response.taken
          | _, ["commit"] => some fun _ _ => .txn (.call true) fun o => .pure (renderResult o)
          | _, ["abort"] => some fun _ _ => .txn (.call false) fun o => .pure (renderResult o)
          | _, _ => none }] }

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
  let server ← Http.serve (App.serveEffect answering (backend calls held))
      { config with pulled := some hook }
  let port := server.port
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

inductive AbortCmd : Type → Type where
  | event (head : Option Nat) : AbortCmd Nat

def abortRouter : Effect.EffectRouter CoreQ AbortCmd :=
  Effect.EffectRouter.empty.mount (U := Unit) {
    endpoints := [
      { name := "upload"
        method := .put
        policy := { csrf := false, securityHeaders := false }
        matchPath := fun _ => true
        match? := fun r =>
          match Stream.msg? r, r.path with
          | none, ["upload"] => some fun _ _ => .txn (.event none) fun _ => .pure (.text "ok\n")
          | some (.piece ..), ["upload"] => some fun _ _ => .pure Response.taken
          | some (.abort head), ["upload"] => some fun _ _ => .txn (.event (some head)) fun _ => .pure (.text "ok\n")
          | _, _ => none }] }

def abortOnDisconnect : IO (List (String × Bool)) := do
  let started ← IO.mkRef ([] : List Nat)
  let aborted ← IO.mkRef ([] : List Nat)
  let drv : Cores.EffectBackend CoreQ AbortCmd String := {
    State := Unit
    openCore := fun _ => pure ()
    driver := fun () => {
      query := fun _ _ q _ => (nomatch q)
      txn := fun id _ c onDone =>
        match c with
        | .event none => started.modify (id :: ·)
        | .event (some head) => do
          aborted.modify (head :: ·)
          onDone (.ok 0)
    }
  }
  let server ← Http.serve (App.serveEffect abortRouter drv) config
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
    return [("cores stream: disconnecting mid-upload notifies the handler via Stream.Msg.abort with the upload head id",
      got && !heads.isEmpty && aborts.any (heads.contains ·))]

def live : IO (List (String × Bool)) := do
  let calls ← IO.mkRef []
  let held ← IO.Promise.new
  held.resolve ()
  let pulled ← IO.mkRef false
  let server ← Http.serve (App.serveEffect answering (backend calls held))
    { config with pulled := some (opened pulled) }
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

end LanesTests.CoresStream
