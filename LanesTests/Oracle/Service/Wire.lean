/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Std.Async
import Lanes.Services.Postgres.Sql

/-!
A connection to PostgreSQL for the oracles of `oracles/postgres`: a socket, and the pure
connection (`Postgres.Conn.step`), which is told what the socket did and whose answers are
performed. It uses nothing of `Lanes/Services/Postgres/IO/`. A request is sent without waiting
(`Wire.submit`) and its reply is waited for a bounded time (`Wire.await`), so one thread drives
several connections in an order it chooses, and goes on when the server says one waits for a
lock (`Pg.Client.advance`). `Wire.cut`
closes the socket where it stands.
-/

namespace LanesTests.Oracle.Service

open Lanes Lanes.Postgres Std.Async

structure Wire where
  socket : TCP.Socket.Client
  cfg : Conn.Config
  conn : IO.Ref Conn
  next : IO.Ref Nat
  reading : IO.Ref (Option (IO.Promise (Except IO.Error (Option ByteArray))))
  replies : IO.Ref (List (Nat × Reply))

namespace Wire

/-- Perform what the connection answered; whether a send failed. -/
def act (w : Wire) (actions : List Conn.Action) : IO Bool := do
  let mut failed := false
  for a in actions do
    match a with
    | .send bytes | .query _ bytes =>
      unless failed do
        try
          let sent ← w.socket.native.send #[bytes]
          unless (← IO.wait sent.result?) matches some (.ok ()) do failed := true
        catch _ => failed := true
    | .reply id r => w.replies.modify (· ++ [(id, r)])
    | .close _ => try w.socket.close catch _ => pure ()
    | .opened | .startTls | .notified .. => pure ()
  return failed

def tell (w : Wire) (e : Conn.Event) : IO Unit := do
  let step := fun (e : Conn.Event) => w.conn.modifyGet fun c => let (c, actions) := c.step w.cfg e; (actions, c)
  if ← w.act (← step e) then discard <| w.act (← step .broken)

def closed (w : Wire) : IO Bool := return (← w.conn.get).phase = .closed

/-- Tell the connection what has arrived, without waiting; whether there was anything to do. -/
def poll (w : Wire) : IO Bool := do
  if ← w.closed then return false
  match ← w.reading.get with
  | none =>
    let room := min ((← w.conn.get).room w.cfg) 262144
    try w.reading.set (some (← w.socket.native.recv? room.toUInt64)) catch _ => w.tell .broken
    return true
  | some read =>
    unless ← read.isResolved do return false
    w.reading.set none
    match read.result?.get with
    | some (.ok (some bytes)) => w.tell (if bytes.isEmpty then .broken else .received bytes)
    | some (.ok none) => w.tell .ended
    | _ => w.tell .broken
    return true

def taken (w : Wire) (id : Nat) : IO (Option Reply) :=
  w.replies.modifyGet fun rs => (rs.lookup id, rs.filter (·.1 != id))

/-- Whether the reply to the request `id` has come, or the connection has closed; nothing is taken. -/
def arrived (w : Wire) (id : Nat) : IO Bool := do
  while ← w.poll do pure ()
  let closed ← w.closed
  let replies ← w.replies.get
  return closed || (replies.lookup id).isSome

def backendPid (w : Wire) : IO (Option Nat) := return (← w.conn.get).backendKey.map (·.1)

/-- The reply to the request `id`, waited for at most `wait_ms`. -/
def await (w : Wire) (id : Nat) (wait_ms : Nat) : IO (Option Reply) := do
  let start ← IO.monoNanosNow
  repeat
    if let some r ← w.taken id then return some r
    if ← w.poll then continue
    let waited := (← IO.monoNanosNow) - start
    if wait_ms * 1000000 ≤ waited then break
    if 1000000 < waited then IO.sleep 1
  w.taken id

def submit (w : Wire) (r : Request) : IO Nat := do
  let id ← w.next.modifyGet fun n => (n, n + 1)
  w.tell (.submit id r)
  return id

def exec (w : Wire) (r : Request) (wait_ms : Nat := 60000) : IO Reply := do
  return (← w.await (← w.submit r) wait_ms).getD .unknown

def sql (w : Wire) (sql : String) (params : List (Option String) := []) : IO Reply :=
  w.exec (.statement { sql, params })

/-- The rows a statement answers; an error if it answers anything else. -/
def rows (w : Wire) (sql : String) (params : List (Option String) := []) : IO (List (List (Option String))) := do
  match ← w.sql sql params with
  | .rows r => return r.rows
  | other => throw (IO.userError s!"{sql}: {repr other}")

/-- Close the socket where it stands: every request in flight is answered `unknown`. -/
def cut (w : Wire) : IO Unit := do
  try w.socket.close catch _ => pure ()
  w.tell .broken

def close (w : Wire) : IO Unit := w.tell .stop

end Wire

/-- A connection as `lanes_trust` to a database of the server `scripts/postgres-test-server`
makes, open for requests. -/
def Wire.connect (host : String) (port : UInt16) (database : String := "lanes_test") : IO Wire := do
  let some ip := Std.Net.IPv4Addr.ofString host | throw (IO.userError s!"{host} is not an IPv4 address")
  let cfg : Conn.Config := { user := "lanes_trust", database }
  let socket ← TCP.Socket.Client.mk
  (socket.connect (.v4 ⟨ip, port⟩)).block
  socket.noDelay
  let (c, actions) := Conn.start cfg
  let w : Wire := { socket, cfg, conn := ← IO.mkRef c, next := ← IO.mkRef 0,
                    reading := ← IO.mkRef none, replies := ← IO.mkRef [] }
  discard <| w.act actions
  let start ← IO.monoMsNow
  repeat
    let phase := (← w.conn.get).phase
    if phase = .ready then return w
    if phase = .closed then break
    if start + 10000 < (← IO.monoMsNow) then break
    unless ← w.poll do IO.sleep 1
  throw (IO.userError s!"no connection to PostgreSQL at {host}:{port}")

end LanesTests.Oracle.Service
