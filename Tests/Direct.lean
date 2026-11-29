/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Proofs

/-!
The model check of the relay off the runtime (`Lanes/Web/Http/DirectSound.lean`) beside the
store's model: two requests in either order behind a gate that lets one wait, one of them a
transaction that aborts. A deadline may pass at any moment, the store fails calls and loses
answers, and the process restarts once.

Every transition is also judged as the refinement theorem states it: from the state of
`fronted` over the relay that the path is in (`Direct.abs`), the events `World.Event.spec` gives
lead to the state the path is in afterwards.

Then the same application on `Http.Loopback`, against a database in memory.
-/

namespace Tests.Direct

open Lanes Lanes.Db Lanes.Http

abbrev Q := Bool
abbrev A := Nat

/-- `true` commits, `false` aborts. -/
def handler : Handler Q A where
  txn
    | true => pure 7
    | false => .abort "refused"

def bridge : Bridge (Relay.sig Q A) where
  decode id request :=
    match request.path with
    | ["commit"] => .ok (.request id true)
    | ["abort"] => .ok (.request id false)
    | _ => .error (.text "not found\n" 404)
  encode
    | .answered id a => some (id, .text s!"{a}\n")
    | .failed id => some (id, .text "failed\n" 503)
    | .unknown id => some (id, .text "unknown\n" 500)
    | .call _ => none

def gate : GateConfig := { maxPending := 1 }

def requests : List (ReqId × Request) := [(1, { method := .get, path := ["commit"] }), (2, { method := .get, path := ["abort"] })]

def store := Db.outside {} handler (Db.Db.empty []) (Relay.port Q A)

/-- The path, whether the relay of the specification has started, and the outside: the requests
not yet sent, the answers handed over, the replies the store gave and what its model
remembers. -/
structure State where
  world : Direct.World Q A := {}
  up : Bool := false
  toSend : List (ReqId × Request) := requests
  handed : List (ReqId × Response) := []
  replies : List (Reply A) := []
  store : Db.State Q A := store.init
  restarts : Nat := 0
  deriving DecidableEq, Hashable

instance : BEq State := instBEqOfDecidableEq

/-- The events enabled, each with what the outside remembers after it. -/
def enabled (s : State) : List (Direct.World.Event Q A × State) :=
  s.toSend.map (fun (id, request) =>
      (.arrive id request, { s with toSend := s.toSend.erase (id, request) }))
    ++ s.world.front.armed.map (fun id => (.expire id, s))
    ++ (Db.samples handler (Relay.port Q A) true true s.store).filterMap (fun x =>
      match x, store.allow s.store x with
      | .store r, some d => some (.input x, { s with store := d, replies := s.replies ++ [r] })
      | _, _ => none)
    ++ s.world.replies.eraseDups.map (fun out => (.take out, s))
    ++ s.world.outbox.eraseDups.map (fun out =>
      (.output out, match out with
        | .inl answer => { s with handed := s.handed ++ [answer] }
        | .inr out => { s with store := store.observe s.store out }))
    ++ (if s.restarts < 1 then [(.restart, { s with restarts := s.restarts + 1 })] else [])

def model : Check.Model State (Direct.World.Event Q A) where
  init := [{}]
  next s := (enabled s).filterMap fun (ev, s') =>
    (s.world.step bridge gate ev).map fun world =>
      (ev, { s' with world, up := ev.up bridge gate s.up s.world })

abbrev Spec := SysState (fronted (Relay.system Q A) bridge gate)

def same (a b : Spec) : Bool :=
  decide ((a.state (.inl ()) : List ReqId) = b.state (.inl ()))
    && a.up (.inl ()) == b.up (.inl ()) && a.up (.inr ()) == b.up (.inr ())
    && decide ((a.timers (.inl ()) : List (GateMsg (Relay.sig Q A))) = b.timers (.inl ()))
    && decide ((a.timers (.inr ()) : List (Relay.In Q A)) = b.timers (.inr ()))
    && decide (a.net = b.net) && decide (a.outbox = b.outbox) && decide (a.clock = b.clock)

/-- Each event enabled in `s` is the run of the specification the theorem says it is. -/
def simulated (s : State) : Bool :=
  (enabled s).all fun (ev, _) =>
    match s.world.step bridge gate ev with
    | none => true
    | some world =>
      ((Direct.abs bridge gate s.up s.world).run Direct.env
          (ev.spec bridge gate s.up s.world)).any
        (same · (Direct.abs bridge gate (ev.up bridge gate s.up s.world) world))

def timedOutAt (s : State) (id : ReqId) : Bool := s.handed.contains (id, timedOut)

def report :=
  Check.search model
    [ .always "each event is a run of the relay behind the gate, to the state the path is in"
        simulated,
      .always "no request is answered twice" fun s => (s.handed.map (·.1)).Nodup,
      .always "at most one request waits" fun s => s.world.front.pending.length ≤ 1,
      .always "an answer of the store's is a committed reply's" fun s =>
        s.handed.all fun (id, response) =>
          response != .text "7\n" || s.replies.contains ⟨id, .committed 7⟩,
      .sometimes "a request is answered by its transaction" fun s =>
        s.handed.contains (1, .text "7\n"),
      .sometimes "a request whose transaction aborts is answered as failed" fun s =>
        s.handed.contains (2, .text "failed\n" 503),
      .sometimes "a request whose answer the store lost is answered as unknown" fun s =>
        s.handed.contains (1, .text "unknown\n" 500),
      .sometimes "a request that arrives while one waits is answered 503" fun s =>
        s.handed.any fun (_, response) => response == busy,
      .sometimes "a deadline passes while the transaction runs: 504, and it commits after" fun s =>
        timedOutAt s 1 && s.replies.contains ⟨1, .committed 7⟩ && s.world.replies.isEmpty,
      .sometimes "the relay's answer waits for the gate" fun s => !s.world.replies.isEmpty,
      .sometimes "the process restarts with a call outstanding" fun s =>
        s.restarts == 1 && s.store.worlds.any (!·.pending.isEmpty) ]
    {} (fun
      | .arrive .. => "arrive" | .expire _ => "expire" | .input _ => "input" | .take _ => "take"
      | .output _ => "output" | .restart => "restart")

def startSame : Bool :=
  same (SysState.init (fronted (Relay.system Q A) bridge gate) Direct.env)
    (Direct.abs bridge gate false {})

/-! On `Http.Loopback`: a counter in a table, so that what one request wrote the next reads. -/

lanes_data structure Count where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable
  table counts key name

/-- `true` adds one and answers the count; `false` aborts. -/
def counting : Handler Q A where
  txn
    | true => do
      let c := (← counts.get [.text "main"]).getD { name := "main", value := 0 }
      let _ ← counts.upsert { c with value := c.value + 1 }
      return (c.value + 1).toInt.toNat
    | false => .abort "refused"

def loopback (gate : GateConfig := {}) : Loopback (Relay.system Q A) bridge gate :=
  Loopback.handler bridge counting (Db.Db.empty [counts.table]) gate

def answer (r : Except String Response) : Option (Nat × String) :=
  r.toOption.map fun r => (r.status, (String.fromUTF8? r.body).getD "")

def loopbackTests : List (String × Bool) :=
  let (lb, first) := (loopback).get ["commit"]
  let (lb, refused) := lb.get ["abort"]
  let (lb, second) := lb.get ["commit"]
  let (_, missing) := lb.get ["nowhere"]
  let (_, full) := (loopback { maxPending := 0 }).get ["commit"]
  [ ("direct: on the loopback a request is answered by its transaction", answer first == some (200, "1\n")),
    ("direct: on the loopback a transaction that aborts is answered as failed, and writes nothing",
      answer refused == some (503, "failed\n") && answer second == some (200, "2\n")),
    ("direct: on the loopback a request the bridge does not decode never reaches the store",
      (answer missing).map (·.1) == some 404),
    ("direct: on the loopback a request beyond maxPending is answered 503",
      answer full == some (503, "the system is busy\n")) ]

def tests : List (String × Bool) :=
  [ ("direct: the path's start is the specification's", startSame),
    ("direct: beside the store's model, every event is a run of the relay behind the gate",
      report.ok),
    ("direct: the check is not vacuous: an answer, a failure, an unknown, 503, 504 and a restart are reached",
      report.witnesses.length == 7) ] ++ loopbackTests

/-- `Http.serveHandler` over a socket, behind a gate that holds one request: a call that ends on
another task, a request the gate refuses meanwhile, and a call that ends at once. -/
def live : IO (List (String × Bool)) := do
  let calls ← IO.mkRef ([] : List Q)
  let held : IO.Promise Unit ← IO.Promise.new
  let call (q : Q) : Std.Async.Async (Db.Result A) := do
    calls.modify (· ++ [q])
    if q then
      discard <| Std.Async.await held.result?
      return .committed 7
    else return .unknown
  let server ← (serveHandler bridge call
    { port := 0, gate := { maxPending := 1, requestTimeout_ms := 2000 } }).block
  let some port := server.port | return [("direct live: the server reports its port", false)]
  let waiting ← IO.asTask (prio := .dedicated)
    (Client.fetch port { method := .get, path := ["commit"] })
  for _ in [0:200] do
    if (← calls.get).isEmpty then IO.sleep 10
  let refused ← Client.fetch port { method := .get, path := ["commit"] }
  held.resolve ()
  let first ← IO.ofExcept (← IO.wait waiting)
  let atOnce ← Client.fetch port { method := .get, path := ["abort"] }
  server.stop.block
  return [
    ("direct live: a call that ends on another task is answered with its result",
      answer (.ok first) == some (200, "7\n")),
    ("direct live: a call that ends at once is answered with its result",
      answer (.ok atOnce) == some (500, "unknown\n")),
    ("direct live: a request the gate refuses is answered 503, and no call is made for it",
      refused.status == 503 && (← calls.get) == [true, false]) ]

end Tests.Direct
