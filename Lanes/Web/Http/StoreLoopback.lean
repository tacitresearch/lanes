/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Conn
public import Lanes.Web.Http.Direct

/-!
A handler-backed application's front end with no socket and no actor kernel, for tests:
the bytes of a request go through `Conn.step`, the bridge's `prepare`, and `Gate.step`, and
what the gate admits runs `Direct.memory` on a database in memory at the loopback's time
(`now_ms`), with the response read back by `Response.read`.
-/

@[expose] public section

namespace Lanes.Http

structure StoreLoopback {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (bridge : Bridge (Db.Relay.sig Q A)) (gate : GateConfig) where
  handler : Db.Handler Q A
  db : Db.Db
  /-- The gate's state: the requests waiting for the store. -/
  pending : List ReqId := []
  /-- When each waiting request is due. -/
  deadlines : List (ReqId × Nat) := []
  /-- The gate's answers not yet told to the connection, oldest first. -/
  answers : List (ReqId × Response) := []
  /-- The answers of `Direct.memory` the gate has not yet been given, oldest first. -/
  taken : List (ReqId × Response) := []
  conn : Conn.Config := {}
  nextId : ReqId := 0
  now_ms : Nat := 0
  /-- The host a request is written to. -/
  host : String := "localhost"
  /-- Steps before an exchange gives up. -/
  fuel : Nat := 100000
  /-- How long an exchange lets time pass, for a stream that does not end. -/
  wait_ms : Nat := 600000

namespace StoreLoopback

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
variable {bridge : Bridge (Db.Relay.sig Q A)} {gate : GateConfig}

def start (bridge : Bridge (Db.Relay.sig Q A)) (handler : Db.Handler Q A) (db : Db.Db)
    (gate : GateConfig := {}) (conn : Conn.Config := {}) : StoreLoopback bridge gate :=
  { handler, db, conn }

/-- Do what the gate decided; what it passes on runs `Direct.memory` on `lb.db`. -/
def act (lb : StoreLoopback bridge gate) :
    List (Gate.Act (Db.Relay.sig Q A)) → StoreLoopback bridge gate
  | [] => lb
  | a :: acts =>
    let lb := match a with
      | .respond id response => { lb with answers := lb.answers ++ [(id, response)] }
      | .forward x =>
        let (db, answer) := Direct.memory bridge lb.handler { now_ms := lb.now_ms } x lb.db
        { lb with db, taken := lb.taken ++ answer.toList }
      | .arm id =>
        { lb with deadlines := lb.deadlines ++ [(id, lb.now_ms + gate.requestTimeout_ms)] }
      | .disarm id => { lb with deadlines := lb.deadlines.filter (·.1 != id) }
    act lb acts

def decide (lb : StoreLoopback bridge gate) (msg : GateMsg (Db.Relay.sig Q A)) :
    StoreLoopback bridge gate :=
  let (pending, acts) := Gate.step bridge gate Gate.acts lb.pending msg
  { lb with pending }.act acts

def receive (lb : StoreLoopback bridge gate) (answer : ReqId × Response) :
    StoreLoopback bridge gate :=
  let (pending, acts) := Gate.receive Gate.acts lb.pending answer
  { lb with pending }.act acts

def expire (lb : StoreLoopback bridge gate) (now_ms : Nat) : StoreLoopback bridge gate :=
  let (due, rest) := lb.deadlines.partition (·.2 ≤ now_ms)
  due.foldl (fun lb (id, _) => lb.decide (.expire id)) { lb with deadlines := rest }

/-- Let time pass to `now_ms`, which is never earlier than now, and fire deadlines due by then. -/
def advance (lb : StoreLoopback bridge gate) (now_ms : Nat) : StoreLoopback bridge gate :=
  let now_ms := max lb.now_ms now_ms
  { lb with now_ms }.expire now_ms

structure Exchange where
  conn : Conn
  asked : List (ReqId × (Response → Conn.Event)) := []
  written : ByteArray := .empty
  closed : Bool := false
  heads : List (Nat × ReqId) := []
  until_ms : Nat := 0

def submit (lb : StoreLoopback bridge gate) (x : Exchange) (request : Request)
    (reply : Response → Conn.Event) : StoreLoopback bridge gate × Exchange :=
  let id := lb.nextId
  let request := bridge.prepare { request with arrived_ms := lb.now_ms }
  let lb := lb.decide (.arrive id request)
  ({ lb with nextId := id + 1 }, { x with asked := x.asked ++ [(id, reply)] })

def told (x : Exchange) (out : ReqId × Response) : Exchange × Option Conn.Event :=
  match x.asked.find? (·.1 == out.1) with
  | some (_, reply) => ({ x with asked := x.asked.filter (·.1 != out.1) }, some (reply out.2))
  | none => (x, none)

def perform (lb : StoreLoopback bridge gate) (x : Exchange) :
    List Conn.Action → StoreLoopback bridge gate × Exchange
  | [] => (lb, x)
  | action :: rest =>
    let (lb, x) := match action with
      | .submit seq request => lb.submit x request (.answered seq)
      | .begin seq request =>
        let (lb', x) := lb.submit x request (.responded seq)
        (lb', { x with heads := (seq, lb.nextId) :: x.heads })
      | .piece seq index request => match x.heads.lookup seq with
        | some id => lb.submit x (Stream.tag request id) (.took seq index)
        | none => (lb, x)
      | .pull seq index request => match x.heads.lookup seq with
        | some id => lb.submit x (Stream.tag request id) (.pulled seq index)
        | none => (lb, x)
      | .abort seq request => match x.heads.lookup seq with
        | some id =>
          let req := bridge.prepare { Stream.tag (Stream.abort request) id with arrived_ms := lb.now_ms }
          let lb := lb.decide (.arrive lb.nextId req)
          ({ lb with nextId := lb.nextId + 1 }, x)
        | none => (lb, x)
      | .interim _ bytes | .write _ bytes | .part _ bytes =>
        (lb, { x with written := x.written ++ bytes })
      | .switch .. | .close => (lb, { x with closed := true })
    perform lb x rest

def tell (lb : StoreLoopback bridge gate) (x : Exchange) (e : Conn.Event) (fuel : Nat := 8) :
    StoreLoopback bridge gate × Exchange :=
  let (conn, actions) := x.conn.step lb.conn lb.now_ms e
  let (lb, x) := lb.perform { x with conn } actions
  match fuel with
  | 0 => (lb, x)
  | fuel + 1 => if x.conn.unsent then tell lb x .sent fuel else (lb, x)

def tellAnswers (lb : StoreLoopback bridge gate) (x : Exchange) :
    StoreLoopback bridge gate × Exchange :=
  let answers := lb.answers
  answers.foldl (init := ({ lb with answers := [] }, x)) fun (lb, x) out =>
    match told x out with
    | (x, some e) => tell lb x e
    | (x, none) => (lb, x)

def settle (lb : StoreLoopback bridge gate) (x : Exchange) (timers : Bool) :
    Nat → StoreLoopback bridge gate × Exchange
  | 0 => (lb, x)
  | fuel + 1 =>
    if x.closed then (lb, x)
    else if !lb.answers.isEmpty then
      let (lb, x) := lb.tellAnswers x
      settle lb x timers fuel
    else if !lb.taken.isEmpty then
      settle (lb.taken.foldl receive { lb with taken := [] }) x timers fuel
    else
      let deadline := (lb.deadlines.map (·.2)).min?
      match Conn.earlier deadline (x.conn.wakeAt lb.conn) with
      | some at_ms =>
        if !timers || x.until_ms < at_ms then (lb, x)
        else
          let (lb, x) := tell (lb.advance at_ms) x .tick
          settle lb x timers fuel
      | none => (lb, x)

def converse (lb : StoreLoopback bridge gate) (pieces : List ByteArray) :
    StoreLoopback bridge gate × ByteArray :=
  let x : Exchange := { conn := { since_ms := lb.now_ms }, until_ms := lb.now_ms + lb.wait_ms }
  let (lb, x) := pieces.foldl (init := (lb, x)) fun (lb, x) bytes =>
    let (lb, x) := lb.tell x (.received bytes)
    lb.settle x false lb.fuel
  let (lb, x) := lb.settle x true lb.fuel
  let (lb, x) := lb.tell x .ended
  let (lb, x) := lb.settle x true lb.fuel
  (lb, x.written)

def send (lb : StoreLoopback bridge gate) (request : Request) :
    StoreLoopback bridge gate × Except String Response :=
  match request.wire lb.host with
  | none => (lb, .error "the request cannot be written")
  | some bytes =>
    let (lb, written) := lb.converse [bytes]
    match Response.read written.size written true with
    | .done (some response) => (lb, .ok response)
    | _ => (lb, .error s!"no response to /{"/".intercalate request.path}")

def get (lb : StoreLoopback bridge gate) (path : List String)
    (headers : List (String × String) := []) :
    StoreLoopback bridge gate × Except String Response :=
  lb.send { method := .get, path, headers }

def post (lb : StoreLoopback bridge gate) (path : List String) (fields : List (String × String))
    (headers : List (String × String) := []) :
    StoreLoopback bridge gate × Except String Response :=
  lb.send { method := .post, path, body := (encodeForm fields).toUTF8
            headers := ("Content-Type", "application/x-www-form-urlencoded") :: headers }

def postParts (lb : StoreLoopback bridge gate) (path : List String) (parts : List Multipart.Part)
    (boundary : String := "lanes-loopback-boundary") (headers : List (String × String) := []) :
    StoreLoopback bridge gate × Except String Response :=
  lb.send { method := .post, path, body := Multipart.write boundary parts
            headers := ("Content-Type", s!"multipart/form-data; boundary={boundary}") :: headers }

end StoreLoopback

end Lanes.Http
