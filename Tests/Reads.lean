/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Tests.Web
import Tests.Fixtures.BankWeb

/-!
Reads answered from the state (`Http.View`): the cores' peeks; the bank's balances and their
total read from the accounts' states, through `Loopback` and over a socket; and a read's
deadline and bound.
-/

namespace Tests.Reads

open Lanes Lanes.Http Std Std.Async Tests.Fixtures.Bank Tests.Fixtures.BankWeb
open Tests.Web (fetch)
open Tests.Live (waitFor)

abbrev bankSys := bank Acct 100

def total : Route Unit := .get (.seg "total")

/-- A balance, as the bridge answers a `balance` that enters the system. -/
def balanceView (a : Acct) : View bankSys where
  reads := [a]
  answer get _ := Response.html (OutcomeView (.balance (get a List.mem_cons_self).balance)).render

/-- The total of every account. On the runtime each account is read between its own steps, at its
own moment, so beside transfers in flight the total is no consistent cut:
a transfer whose source was read after its debit and whose
destination before its credit is missed, and one whose source was read before its debit and whose
destination after its credit is counted twice. -/
def totalView : View bankSys where
  reads := List.finRange 3
  answer get _ := .text s!"{((List.finRange 3).attach.map fun ⟨a, h⟩ => (get a h).balance).sum}"

/-- The balances and the total are reads; the routes are the bridge's. -/
def view (r : Request) : Option (View bankSys) :=
  (dispatch [Routes.account.handle fun n _ => (toAcct n).map balanceView,
    total.handle fun () _ => some totalView] r).join

/-- A balance read from the state is what the query that enters the system answers from the same
state, which the query leaves as it was. -/
theorem balanceView_answers (id : Http.ReqId) (a : Acct) (s : Account) :
    (bankSys.actor a).step s (.query id) = (s, [.emit ⟨id, .balance s.balance⟩])
      ∧ bridge.encode ⟨id, .balance s.balance⟩ = some (id, (balanceView a).answer (fun _ _ => s) []) :=
  ⟨rfl, rfl⟩

/-! The runtime's peeks. -/

def transfer (req src dst amount : Nat) : Tests.Fixtures.Bank.Request Acct :=
  .transfer { req, src := Fin.ofNat 3 src, dst := Fin.ofNat 3 dst, amount }

/-- What a peek read: each actor's balance, then those of the others it asked for. -/
def balances {ids : List Acct} (p : Peek bankSys ids) : List (Nat × Int) × List (Nat × Int) :=
  (p.states.map fun e => (e.1.val, e.2.balance),
    (p.others.map fun e => (e.1.val, e.2.balance)).mergeSort (·.1 ≤ ·.1))

/-- Peeks of actors on two cores, read by each core of its own; account 2 is never
started. -/
def coresPeekTest : IO (List (String × Bool)) := do
  let rt ← Cores.Runtime.start bankSys { cores := 2 } (home := fun a => a.val)
  rt.input (transfer 0 0 1 30)
  rt.idle
  let named ← IO.Promise.new
  let asked ← rt.shared.tryPeek (List.finRange 3) fun p => named.resolve (p.map balances)
  let others ← IO.Promise.new
  let askedEvery ← rt.shared.tryPeek [] (every := fun _ => true) fun p => others.resolve (p.map balances)
  let named ← IO.wait named.result?
  let others ← IO.wait others.result?
  rt.idle
  -- A read left on core 0, whose thread is parked and not woken.
  let some lane := rt.shared.lane 0 | return [("reads on cores: the runtime has a core 0", false)]
  lane.asks.modify ({ ids := [], every := fun _ => false, reply := fun _ _ => pure () } :: ·)
  let full := !(← rt.shared.tryPeek [] (asks_max := 1) fun _ => pure ())
  lane.wake
  rt.stop
  let refused := !(← rt.shared.tryPeek [] fun _ => pure ())
  return [
    ("reads on cores: a peek reads each actor it names on its core, one never started at its "
        ++ "initial state", asked && named == some (some ([(0, 70), (1, 130), (2, 100)], []))),
    ("reads on cores: a peek of every actor started reads each once, from every core, and "
        ++ "not one never started", askedEvery && others == some (some ([], [(0, 70), (1, 130)]))),
    ("reads on cores: a core that holds asks_max reads not answered is asked nothing", full),
    ("reads on cores: cores that have stopped are asked nothing", refused) ]

/-! Through `Loopback`. -/

def status (r : Except String Http.Response) : Nat :=
  match r with
  | .ok r => r.status
  | .error _ => 0

def text (r : Except String Http.Response) : String :=
  match r with
  | .ok r => (String.fromUTF8? r.body).getD ""
  | .error _ => ""

def loopbackTests : List (String × Bool) :=
  let lb := Loopback.start bankSys bridge (view := view)
  let (lb, before) := lb.get ["accounts", "1"]
  let (lb, moved) := lb.post ["transfer"] [("src", "0"), ("dst", "1"), ("amount", "30")]
  let (lb, after) := lb.get ["accounts", "1"]
  let (lb, sum) := lb.get ["total"]
  let (lb, missing) := lb.get ["accounts", "7"]
  [ ("reads: through the loopback a balance is read from the state, and sees a transfer before it",
      status before == 200 && text before == "<span>100</span>" && status moved == 200
        && text after == "<span>130</span>"),
    ("reads: the total of every account is read at one boundary; the bridge has no such route",
      text sum == "300" && status missing == 404),
    ("reads: no read is left waiting", lb.reads.isEmpty && lb.peeks.isEmpty && lb.pending.isEmpty) ]

/-! Over a socket. -/

def body (response : String) : String :=
  ((response.splitOn "\r\n\r\n").drop 1).headD ""

/-- The bank's bridge, but a request for the total, were it to enter the system, would move 5
from account 0 to account 2. -/
def trapped : Bridge (sig Acct) :=
  { bridge with decode := fun id r =>
      match r.path, parseAcct "0", parseAcct "2" with
      | ["total"], some src, some dst => .ok (.transfer { req := id, src, dst, amount := 5 })
      | _, _, _ => bridge.decode id r }

/-- Balances and totals over a socket on two loops, the accounts on both cores. -/
def loopsSocketTest : Async (List (String × Bool)) := do
  let running ← Http.serve (.actors bankSys trapped { home := fun a => a.val, view := view })
      { port := 0, cores := 2 }
  try
    let some port := running.port | return [("reads on loops: the server reports its port", false)]
    let before ← fetch port "/accounts/0"
    let moved ← fetch port "/transfer" (method := "POST") (body := "src=0&dst=1&amount=30")
    let after ← fetch port "/accounts/0"
    let total ← fetch port "/total"
    let mixed ← Async.concurrentlyAll ((List.range 40).toArray.map fun n =>
      if n % 4 == 0 then fetch port "/transfer" (method := "POST") (body := s!"src={n % 3}&dst={(n + 1) % 3}&amount=1")
      else fetch port "/total")
    let totals := (mixed.toList.zipIdx.filter (·.2 % 4 != 0)).map (body ·.1)
    let final ← [0, 1, 2].mapM fun n => do return body (← fetch port s!"/accounts/{n}")
    running.stop
    let within := totals.length == 30 && totals.all fun t => t.toNat?.any fun n => 290 ≤ n && n ≤ 310
    unless within do IO.eprintln s!"reads on loops: the totals read beside the transfers: {totals}"
    return [
      ("reads on loops: a balance is read from the state of an actor on another core, and the "
          ++ "account that answered a transfer has it",
        body before == "<span>100</span>" && moved.startsWith "HTTP/1.1 200"
          && body after == "<span>70</span>" && body total == "300"),
      ("reads on loops: a total read beside concurrent transfers is off by at most the transfers "
          ++ "under way", within),
      -- Of the ten transfers of 1, four leave account 0 for 1, three leave 1 for 2, three 2 for 0.
      ("reads on loops: only the transfers enter the system",
        final == ["<span>69</span>", "<span>131</span>", "<span>100</span>"]) ]
  catch e =>
    running.stop
    throw e

/-! A read's deadline and bound, beside an actor held up by its output handler. -/

inductive Ask where
  | add (id : Http.ReqId)
  | stall (id : Http.ReqId)
  deriving DecidableEq, Repr, Hashable

inductive Told where
  | done (id : Http.ReqId) (count : Nat)
  | stalled
  deriving DecidableEq, Repr, Hashable

def counter : Service Ask Told Nat where
  init := 0
  step n
    | .add id => (n + 1, [.done id (n + 1)])
    | .stall id => (n, [.stalled, .done id n])

abbrev counterSys := Server.system counter

def counterBridge : Bridge (Server.sig Ask Told) where
  decode id r := if r.path == ["stall"] then .ok (.stall id) else .ok (.add id)
  encode
    | .done id n => some (id, .text s!"{n}")
    | .stalled => none

def countView (r : Request) : Option (View counterSys) :=
  if r.path == ["count"] then some { reads := [()], answer := fun get _ => .text s!"{get () List.mem_cons_self}" }
  else none

/-- On two loops, the counter on core 0, whose thread its output handler holds up: a read on
core 1 waits for core 0's peek past its deadline, and one past core 1's share of the bound is
refused. A read on core 0 is taken once its thread is free. -/
def loopsDeadlineTest : Async (List (String × Bool)) := do
  let holding ← IO.mkRef false
  let release : IO.Promise Unit ← IO.Promise.new
  let onOutput : Told → BaseIO Unit
    | .stalled => do holding.set true; discard <| IO.wait release.result?
    | .done _ _ => pure ()
  let running ← Http.serve (.actors counterSys counterBridge { home := fun _ => 0, onOutput := onOutput, view := countView })
      { port := 0, cores := 2, reads := { requestTimeout_ms := 50, maxPending := 2 } }
  let some port := running.port | return [("reads on loops: the server reports its port", false)]
  try
    let added ← fetch port "/add" (method := "POST")
    let stall ← async (fetch port "/stall" (method := "POST"))
    let held ← waitFor 30000 holding.get
    let before ← running.connections
    let answered ← IO.mkRef 0
    let wave ← async (Async.concurrentlyAll ((List.range 6).toArray.map fun _ => do
      let r ← fetch port "/count"
      answered.modify (· + 1)
      return r))
    -- Core 0 takes nothing while held, so a wave's read is either answered by core 1 or held there.
    let settled ← waitFor 30000 do
      let onZero := (← running.connections).getD 0 0 - before.getD 0 0
      return (← answered.get) + onZero == 6
    -- Core 0 holds the reads it has not taken, so a lone connection goes to core 1, which has a
    -- share of one read: the wave left one ask on core 0, the first lone read a second.
    let lone ← fetch port "/count"
    let lone' ← fetch port "/count"
    release.resolve ()
    let reads ← await wave
    let stalled ← await stall
    let read ← fetch port "/count"
    running.stop
    let late := reads.any (·.startsWith "HTTP/1.1 504")
    let refused := reads.any (·.startsWith "HTTP/1.1 503")
    let known := reads.all fun r => r.startsWith "HTTP/1.1 504" || r.startsWith "HTTP/1.1 503"
      || body r == "1"
    unless known && late && refused do IO.eprintln s!"reads on loops: the reads beside a stall: {reads}"
    unless lone.startsWith "HTTP/1.1 504" && lone'.startsWith "HTTP/1.1 503" do
      IO.eprintln s!"reads on loops: the lone reads: {lone} / {lone'}"
    return [
      ("reads on loops: a read whose peek a held-up core does not answer by its deadline gets 504, "
          ++ "and the cores go on", held && settled && body added == "1" && late && known
          && body stalled == "1" && body read == "1"),
      ("reads on loops: beyond its core's share of the bound a read gets 503", refused && known
          && lone.startsWith "HTTP/1.1 504"),
      ("reads on loops: a read is refused 503 once a held-up core holds reads.maxPending reads "
          ++ "not answered, those given up included", lone'.startsWith "HTTP/1.1 503") ]
  catch e =>
    release.resolve ()
    running.stop
    throw e

def live : Async (List (String × Bool)) := do
  return (← coresPeekTest) ++ (← loopsSocketTest) ++ (← loopsDeadlineTest)

def tests : List (String × Bool) := loopbackTests

end Tests.Reads
