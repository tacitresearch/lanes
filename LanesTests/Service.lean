/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check

/-! # Tests of `Check.Service.model`: tasks interleaved between their steps, with faults -/

namespace LanesTests.ServiceModel

open Lanes Lanes.Db Lanes.Check Lanes.Http

lanes_data structure Counter where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable
  table counters key name

lanes_data schema CounterDb where
  counters : Rows counters

deriving instance Hashable for CounterDb

abbrev Q := QueryM CounterDb String
abbrev Cmd := TxnM CounterDb String
abbrev Eff := RouteProgram CounterDb String Cmd Http.Response

def read : Q Int64 := do
  return ((← CounterDb.countersRef.get "main").map (·.value)).getD 0

def write (value : Int64) : Cmd Unit :=
  discard <| CounterDb.countersRef.upsert { name := "main", value }

def add : Cmd Int64 := do
  let value := (← DbM.liftQuery read) + 1
  write value
  return value

def status : Db.Outcome String α → Http.Response
  | .ok _ => Http.Response.text "" 200
  | .aborted _ => Http.Response.text "" 409
  | .failed _ => Http.Response.text "" 503
  | .unknown _ => Http.Response.text "" 504

/-- Reads, then writes what it read plus one: two of these may write the same value. -/
def readThenWrite : Eff := do
  match ← RouteProgram.runQuery read with
  | .ok value => return status (← RouteProgram.runCmd (write (value + 1)))
  | .aborted e => return status (.aborted e : Db.Outcome String Unit)
  | .failed why => return status (.failed why : Db.Outcome String Unit)
  | .unknown why => return status (.unknown why : Db.Outcome String Unit)

def inOne : Eff := do return status (← RouteProgram.runCmd add)

/-- A transaction that reads and writes nothing. -/
def look : Eff := do return status (← RouteProgram.runCmd (DbM.liftQuery read))

def routes : Service.Routes CounterDb String Cmd Unit Nat where
  cmd c := c

/-- An outside that counts the calls it received and answers each `200`. -/
def counting : Lanes.Model.Rpc.Server Nat Unit Nat Empty where
  init := 0
  receive n _ := n + 1
  answer n _ _ := some n

abbrev CounterApp := Service.Setup Nat CounterDb String Unit Nat Nat Nat Empty
abbrev St := Service.State Nat CounterDb Nat Nat Nat

instance : BEq St := instBEqOfDecidableEq

def app (programs : List Eff) (faults : Service.Faults := {}) : CounterApp where
  task i := match programs[i]? with
    | some e => routes.task (·.status) (e.map .response)
    | none => .done 0
  db := CounterDb.empty
  todo := List.range programs.length
  outside := counting
  answers _ _ := [200]
  faults

def value (s : St) : Int64 := ((s.db.counters.get "main").map (·.value)).getD 0

def answered (s : St) (status : Nat) : Nat := (s.results.filter (·.2 == status)).length

def idle (s : St) : Bool := s.todo.isEmpty && s.tasks.isEmpty && s.lost.isEmpty

def counted : Check.Property St :=
  .always "the counter is the number of requests answered 200" fun s =>
    !idle s || value s == Int64.ofNat (answered s 200)

def check (programs : List Eff) (props : List (Check.Property St)) (faults : Service.Faults := {}) :=
  Check.search (Service.model (app programs faults)) props {} Service.Label.kind

lanes_data structure LoggedStamp where
  id : Int64
  at_ms : Int64
  deriving DecidableEq, Repr, Hashable
  table logged_stamps key id

lanes_data structure EphemCache where
  id : Int64
  tag : String
  deriving DecidableEq, Repr, Hashable
  unlogged table ephem_cache key id

lanes_data schema CrashTickDb where
  logged : Rows logged_stamps
  ephem : Rows ephem_cache

lanes_data inductive CrashTickCmd : Type → Type where
  | stamp (at_ms : Int64) : CrashTickCmd Unit
  | noop : CrashTickCmd Unit
  deriving CmdKind

def crashTickSpec : App.Spec CrashTickDb String CrashTickCmd where
  handler := {
    run
      | .stamp at_ms => do
        discard <| CrashTickDb.loggedRef.upsert { id := 1, at_ms }
        discard <| CrashTickDb.ephemRef.upsert { id := 1, tag := "cached" }
      | .noop => pure ()
  }

def crashTickSub : Http.SubRouter CrashTickDb String CrashTickCmd Unit := {
  endpoints := [
    Http.Endpoint.write "stamp" (.post (.seg "stamp")) .anon Http.RoutePolicy.api
      fun () () ctx () =>
        Http.RouteProgram.withCmd (.stamp (Int64.ofNat ctx.arrived_ms)) fun _ =>
          return Http.Response.text "stamped" 201,
    Http.Endpoint.write "hold" (.post (.seg "hold")) .anon Http.RoutePolicy.api
      fun () () _ () =>
        Http.RouteProgram.withCmd .noop fun _ =>
          return Http.Response.text "ok" 200
  ]
}

def crashTickRouter : Http.Router CrashTickDb String CrashTickCmd :=
  Http.Router.of crashTickSub.mount

abbrev CrashTickSt := Service.State
  (Service.AppTask crashTickSpec) CrashTickDb
  (Service.AppReply crashTickSpec Empty)
  (Service.AppResult crashTickSpec Nat) Unit

local instance : Hashable Empty := ⟨fun e => nomatch e⟩
local instance : BEq CrashTickSt := instBEqOfDecidableEq

def tests (_ : Unit) : List (String × Bool) :=
  let racy := check [readThenWrite, readThenWrite] [counted]
  let atomic := check [inOne, inOne]
    [counted, .sometimes "both are answered" fun s => idle s && value s == 2]
  let faulty := check [inOne, inOne]
    [ .always "the counter is at least the requests answered 200, and at most the requests" fun s =>
        Int64.ofNat (answered s 200) ≤ value s && value s ≤ 2,
      .sometimes "a transaction answered unknown commits late" fun s =>
        idle s && answered s 504 == 1 && value s == 2,
      .sometimes "a transaction answered unknown is still lost when the rest is done" fun s =>
        s.tasks.isEmpty && s.todo.isEmpty && !s.lost.isEmpty && value s == 1,
      .sometimes "a transaction is answered failed, and did nothing" fun s =>
        idle s && answered s 503 == 1 && value s == 1,
      .sometimes "a task crashes after its transaction committed" fun s =>
        idle s && s.results.length == 1 && value s == 2 ]
    { crashes := 1, storeFails := 1, storeUnknowns := 1 }
  let dst := Check.dstWithRole (Service.model (app [inOne, inOne, readThenWrite] { crashes := 1 }))
    [.always "the counter is at most the requests" fun s => value s ≤ 3]
    Service.Label.role { runs := 40, maxSteps := 40 }
  let again := Check.search
    (Service.model
      { app [] with recur := fun _ _ _ => [0], keep := fun _ => false, tasks_max := 2 })
    [ .always "at most tasks_max tasks are in flight" fun s => s.tasks.length ≤ 2,
      .sometimes "tasks_max tasks are in flight" fun s => s.tasks.length == 2 ] {}
    Service.Label.kind
  let s := (app []).init
  let quiet := Check.search
    (Service.model { app [look] with recur := fun _ _ _ => [0], keep := fun _ => false, tasks_max := 2 })
    [ .always "a transaction that writes nothing is not counted" fun s => s.commits == 0,
      .sometimes "two of them are in flight" fun s => s.tasks.length == 2 ] {}
    Service.Label.kind
  [ ("Service.model: a commit is counted when its run writes, and not when it only reads or aborts",
      ((app []).commit add s).commits == 1 && ((app []).commit (write 0) s).commits == 1
        && ((app []).commit (DbM.liftQuery read) s).commits == 0
        && ((app []).commit (DbM.liftQuery read) s).db == s.db
        && ((app []).commit (DbM.abort "no" : Cmd Unit) s).commits == 0
        && ((app []).commit add ((app []).commit add s)).commits == 2),
    ("Service.model: a transaction that writes nothing, started again without end, comes back to its states",
      quiet.ok),
    ("Service.model: a route that reads then writes loses an update between its steps",
      racy.failure.isSome),
    ("Service.model: one transaction for each request counts every request", atomic.ok),
    ("Service.model: failed, unknown and late commits, and a crash between steps", faulty.ok),
    ("Service.model: every kind of step is taken",
      ["start", "ran", "failed", "unknown", "crash", "late"].all fun kind =>
        (faulty.coverage.lookup kind).any (· > 0)),
    ("Service.model: a task that may start again is started up to tasks_max, and not past it",
      again.ok),
    ("Service.model under Check.dstWithRole", dst.ok) ] ++ crashAndTickTests
where
  crashAndTickTests : List (String × Bool) :=
    [ ("Service.ofApp: dbCrashes clears unlogged tables while keeping logged rows, restarts wipe in-flight tasks, and .tick stamps Request.arrived_ms",
        ofAppCrashTickOk) ]

  ofAppCrashTickOk : Bool :=
    let setup := Check.Service.ofApp crashTickSpec crashTickRouter CrashTickDb.empty
      [ { method := .post, path := ["stamp"] },
        { method := .post, path := ["hold"] } ]
      (·.status)
      { clock := fun _ t => if t == 0 then [5000] else []
        faults := { restarts := 1, dbCrashes := 1 } }
    let props : List (Check.Property CrashTickSt) :=
      [ .always "logged stamped_ms is 0 or 5000" fun s =>
          (s.db.logged.get 1).all fun r => r.at_ms == 0 || r.at_ms == 5000,
        .sometimes "ofApp stamps Request.arrived_ms from s.now_ms after .tick" fun s =>
          s.db.logged.get 1 == some { id := 1, at_ms := 5000 }
            && s.db.ephem.get 1 == some { id := 1, tag := "cached" },
        .sometimes "dbCrash clears unlogged table while preserving logged row" fun s =>
          s.db.logged.get 1 == some { id := 1, at_ms := 5000 }
            && s.db.ephem.entries.isEmpty,
        .sometimes "restart wipes in-flight tasks before they finish" fun s =>
          s.faults.restarts == 0 && s.todo.isEmpty && s.tasks.isEmpty && s.results.isEmpty ]
    let report := Check.search (Check.Service.model setup) props {} Check.Service.Label.kind
    report.ok

end LanesTests.ServiceModel
