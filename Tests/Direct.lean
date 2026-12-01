/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Proofs
import Lanes.Testing.Http

/-!
The model check of the relay off the runtime (`Lanes/Web/Http/DirectSound.lean`) beside the
store's model: two requests in either order behind a gate that lets one wait, one of them a
transaction that aborts. A deadline may pass at any moment, the store fails calls and loses
answers, and the process restarts once.

Every transition is also judged as the refinement theorem states it: from the state of
`fronted` over the relay that the path is in (`Direct.abs`), the events `World.Event.spec` gives
lead to the state the path is in afterwards.

`toTheEnd` is the same model with no restart, for `Direct.World.Run.pending_answered` and
`Direct.World.Run.admitted_replied`: each event uses something up, so a run ends, and a run that
can go no further has passed every deadline, taken every reply the store could give, handed each
to the gate and let every answer leave. The check fails if such a run leaves a request
unanswered. `behind` checks the same of `fronted` over the relay as a system, for
`Relay.fronted_pending_answered` and `Relay.fronted_admitted_replied`.

Then the same application on `Http.Loopback`, against a database in memory, and a handler that
reads the time of its call there.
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
    | .unknown id => some (id, .text "unknown\n" 504)
    | .call _ => none

/-- The premise of the theorems about answers holds of this bridge. -/
example : Direct.Reads bridge where
  request id request x h := by
    simp only [bridge] at h
    split at h <;> simp at h <;> exact ⟨_, h.symm⟩
  call _ := rfl
  reply r := by
    obtain ⟨id, _ | _ | _⟩ := r <;> exact ⟨_, rfl⟩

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
  expired : List ReqId := []
  replies : List (Reply A) := []
  store : Db.State Q A := store.init
  restarts : Nat := 0
  deriving DecidableEq, Hashable

instance : BEq State := instBEqOfDecidableEq

/-- The events enabled, each with what the outside remembers after it. -/
def enabled (s : State) : List (Direct.World.Event Q A × State) :=
  s.toSend.map (fun (id, request) =>
      (.arrive id request, { s with toSend := s.toSend.erase (id, request) }))
    ++ s.world.front.armed.map (fun id => (.expire id, { s with expired := s.expired ++ [id] }))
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

def storeCanReply (s : State) (id : ReqId) : Bool :=
  (Db.samples handler (Relay.port Q A) true true s.store).any fun
    | .store r => r.id == id && (store.allow s.store (.store r)).isSome
    | _ => false

/-- The call of the request `id` waits to leave, is at the store, or its reply waits for the
gate. -/
def onItsWay (s : State) (id : ReqId) : Bool :=
  (s.world.outbox.any fun
    | .inr (.call c) => c.id == id
    | _ => false)
  || storeCanReply s id
  || s.world.replies.any fun out => (bridge.encode out).any (·.1 == id)

def answers : List (Check.Property State) :=
  [ .always "an answer is 503, the bridge's reading of a reply the store gave under its id, or 504 after its deadline passed"
      fun s => s.handed.all fun (id, response) =>
        response == busy
          || (s.replies.any fun r => bridge.encode (Relay.relay (.store r)) == some (id, response))
          || (response == timedOut && s.expired.contains id),
    .always "a waiting request has its deadline armed and its call on its way" fun s =>
      s.world.front.pending.all fun id => s.world.front.armed.contains id && onItsWay s id,
    .sometimes "a request waits while its call is at the store" fun s =>
      s.world.front.pending.any (storeCanReply s) ]

def eventName : Direct.World.Event Q A → String
  | .arrive .. => "arrive" | .expire _ => "expire" | .input _ => "input" | .take _ => "take"
  | .output _ => "output" | .restart => "restart"

def report :=
  Check.search model
    ([ .always "each event is a run of the relay behind the gate, to the state the path is in"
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
        s.handed.contains (1, .text "unknown\n" 504),
      .sometimes "a request that arrives while one waits is answered 503" fun s =>
        s.handed.any fun (_, response) => response == busy,
      .sometimes "a deadline passes while the transaction runs: 504, and it commits after" fun s =>
        timedOutAt s 1 && s.replies.contains ⟨1, .committed 7⟩ && s.world.replies.isEmpty,
      .sometimes "the relay's answer waits for the gate" fun s => !s.world.replies.isEmpty,
      .sometimes "the process restarts with a call outstanding" fun s =>
        s.restarts == 1 && s.store.worlds.any (!·.pending.isEmpty) ] ++ answers)
    {} eventName

def answered (s : State) : Bool := requests.all fun (id, _) => s.handed.any (·.1 == id)

def toTheEnd :=
  Check.search { model with init := [{ restarts := 1 }] }
    (answers ++
      [ .sometimes "a run ends with both requests answered by the store's replies" fun s =>
          answered s && s.handed.all fun (_, response) => response != busy && response != timedOut ])
    { checkDeadlock := true, terminal := answered } eventName

/-! The relay behind the gate as a system (`Lanes/Semantics/Relay.lean`), beside the store's
model, on links that reorder and lose nothing. The checker fires a deadline at any moment, and a
run that can go no further has answered every request. -/

instance : (frontedSig (Relay.sig Q A)).Inspect := .fronted
instance : (fronted (Relay.system Q A) bridge gate).Inspect := .fronted

def storeBehind := Db.outside {} handler (Db.Db.empty []) (Direct.port (Q := Q) (A := A))

/-- The client and the store: the requests not yet sent, the answers handed over, the replies
the store gave and what its model remembers. -/
structure Outer where
  toSend : List (ReqId × Request) := requests
  handed : List (ReqId × Response) := []
  replies : List (Reply A) := []
  store : Db.State Q A := storeBehind.init
  deriving DecidableEq, Hashable

def outer : Driver (frontedSig (Relay.sig Q A)) Outer where
  init := {}
  inputs d :=
    d.toSend.map (fun (id, request) =>
        (.inl (id, request), { d with toSend := d.toSend.erase (id, request) }))
      ++ (Db.samples handler (Direct.port (Q := Q) (A := A)) true true d.store).filterMap fun x =>
        match x, storeBehind.allow d.store x with
        | .inr (.store r), some s => some (x, { d with store := s, replies := d.replies ++ [r] })
        | _, _ => none
  observe d
    | .inl answer => { d with handed := d.handed ++ [answer] }
    | .inr out => { d with store := storeBehind.observe d.store (.inr out) }

def behind :=
  Check.system (fronted (Relay.system Q A) bridge gate)
    { env := { link := fun _ _ => Link.unordered }, driver := outer }
    [ .always "an answer is 503, the bridge's reading of a reply the store gave under its id, or 504"
        fun w => w.driver.handed.all fun (id, response) =>
          response == busy || response == timedOut
            || w.driver.replies.any fun r =>
              bridge.encode (Relay.relay (.store r)) == some (id, response),
      .sometimes "a request is answered by its transaction" fun w =>
        w.driver.handed.contains (1, .text "7\n"),
      .sometimes "a request is answered 504 and its transaction commits" fun w =>
        w.driver.handed.contains (1, timedOut) && w.driver.replies.contains ⟨1, .committed 7⟩ ]
    { checkDeadlock := true
      terminal := fun w => w.driver.toSend.isEmpty
        && requests.all fun (id, _) => w.driver.handed.any (·.1 == id) }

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

/-- `true` takes a lease of 1000 ms unless one is held at the moment of the call, and answers
whether it did. -/
def leasing : Handler Q A where
  txnAt c q :=
    match q with
    | true => do
      let held := (← counts.get [.text "lease"]).any fun l => c.now_ms < l.value.toInt.toNat
      if held then return 0
      let _ ← counts.upsert { name := "lease", value := Int64.ofNat (c.now_ms + 1000) }
      return 1
    | false => .abort "refused"

def clockTests : List (String × Bool) :=
  let lb : Loopback (Relay.system Q A) bridge {} :=
    Loopback.handler bridge leasing (Db.Db.empty [counts.table])
  let (lb, taken) := lb.get ["commit"]
  let (lb, held) := (lb.advance 999).get ["commit"]
  let (lb, expired) := (lb.advance 1000).get ["commit"]
  let (_, back) := (lb.advance 0).get ["commit"]
  [ ("direct: on the loopback a transaction runs at the loopback's time, which a test advances",
      answer taken == some (200, "1\n") && answer held == some (200, "0\n")
        && answer expired == some (200, "1\n")),
    ("direct: the loopback's time never goes back", answer back == some (200, "0\n")) ]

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

/-- What a call run off a core's thread is answered, in each case of what became of its work. -/
def offloadedTests : List (String × Bool) :=
  let ran : Option (Db.Result Nat) := some (.committed 7)
  let none' : Option (Db.Result Nat) := none
  [ ("offloaded: a call whose work ran to its end is answered what it wrote",
      Offloaded.result ran (.done ()) == (.committed 7 : Db.Result Nat)
        && Offloaded.result (some (.failed .conflict) : Option (Db.Result Nat)) (.done ()) == .failed .conflict),
    ("offloaded: a call whose work ended writing nothing may have committed",
      Offloaded.result none' (.done ()) == .unknown),
    ("offloaded: a call whose work threw may have committed", Offloaded.result ran .failed == .unknown),
    ("offloaded: a call past its deadline may have committed", Offloaded.result ran .expired == .unknown),
    ("offloaded: a call the stop cut off may have committed", Offloaded.result ran .stopped == .unknown),
    ("offloaded: a call never started failed for want of the store",
      Offloaded.result none' .refused == .failed .unavailable) ]

def tests : List (String × Bool) :=
  [ ("direct: the path's start is the specification's", startSame),
    ("direct: beside the store's model, every event is a run of the relay behind the gate",
      report.ok),
    ("direct: the check is not vacuous: an answer, a failure, an unknown, 503, 504 and a restart are reached",
      report.witnesses.length == 8),
    ("direct: with no restart, a run that can go no further has answered every request, with the "
        ++ "store's reply or 504 after its deadline",
      toTheEnd.ok && toTheEnd.witnesses.length == 2),
    ("direct: behind the gate as a system, a run that can go no further has answered every "
        ++ "request, with the store's reply or 504",
      behind.ok && behind.witnesses.length == 2) ] ++ loopbackTests ++ clockTests ++ offloadedTests

/-- A store that is a function, served on a loop with each call on an offload thread
(`Cores.offloaded`), behind a gate that holds one request: a call that ends on another task, a
request the gate refuses meanwhile, and a call that ends at once. -/
def live : IO (List (String × Bool)) := do
  let calls ← IO.mkRef ([] : List Q)
  let held : IO.Promise Unit ← IO.Promise.new
  let call (q : Q) : Std.Async.Async (Db.Result A) := do
    calls.modify (· ++ [q])
    if q then
      discard <| Std.Async.await held.result?
      return .committed 7
    else return .unknown
  let server ← Lanes.Testing.served (.backend bridge (Cores.offloaded call))
      { port := 0, cores := 1, gate := { maxPending := 1, requestTimeout_ms := 2000 } }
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
  -- One call in flight at most, on two threads, so that the first runs while the second is refused.
  let made ← IO.mkRef ([] : List Q)
  let holdFull : IO.Promise Unit ← IO.Promise.new
  let callFull (q : Q) : Std.Async.Async (Db.Result A) := do
    made.modify (· ++ [q])
    if q then
      discard <| Std.Async.await holdFull.result?
      return .committed 7
    else return .unknown
  let full ← Lanes.Testing.served (.backend bridge (Cores.offloaded callFull))
      { port := 0, cores := 1, offload_max := 1, offloadThreads := 2,
        gate := { maxPending := 4, requestTimeout_ms := 2000 } }
  let some fullPort := full.port | return [("direct live: the server reports its port", false)]
  let holding ← IO.asTask (prio := .dedicated)
    (Client.fetch fullPort { method := .get, path := ["commit"] })
  for _ in [0:200] do
    if (← made.get).isEmpty then IO.sleep 10
  let beyond ← Client.fetch fullPort { method := .get, path := ["abort"] }
  holdFull.resolve ()
  let firstFull ← IO.ofExcept (← IO.wait holding)
  full.stop.block
  return [
    ("direct live: a call past offload_max is refused at once, answered failed, and not made",
      beyond.status == 503 && answer (.ok firstFull) == some (200, "7\n") && (← made.get) == [true]),
    ("direct live: a call on an offload thread that ends on another task is answered with its result",
      answer (.ok first) == some (200, "7\n")),
    ("direct live: a call that ends at once is answered with its result",
      answer (.ok atOnce) == some (504, "unknown\n")),
    ("direct live: a request the gate refuses is answered 503, and no call is made for it",
      refused.status == 503 && (← calls.get) == [true, false]) ]

end Tests.Direct
