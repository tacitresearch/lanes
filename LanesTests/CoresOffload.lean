/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.CoresLive

/-!
A route whose program first hands work off its core: work that blocks while the core answers other
requests, the bound on calls across the cores, work that answers the request itself or throws, a
result that wakes its core, a call past its deadline, a stop with a call in flight, and calls that
wait for the one offload thread there is.
-/

namespace LanesTests.CoresOffload

open Lanes Lanes.Http LanesTests.CoresLive

/-- What a route's work off the core made of its request: the call to the store it makes, or the
answer. -/
inductive Arrival where
  | call (commit : Q)
  | answer (response : Response)

/-- Every route first hands its path off the core, then makes the call or gives the answer. -/
def arriving : Router Unit String CoreCmd (List String) Arrival :=
  Router.of [SubRouter.mount (U := Unit) {
    name := "main"
    endpoints := [
      Endpoint.writeGet "arrive" (.catchAllGet .root) .anon (policy := some { csrf := false, securityHeaders := false })
        fun r => do
          match ← HandlerM.call (r.captures.2.map (·.text)) 5000 with
          | .unknown => return Serving.Lost.failed.response
          | .answer (.answer response) => return response
          | .answer (.call commit) => monadLift (committed commit : RouteM.Of Unit String CoreCmd (List String) Arrival Mem.None Response) ] }]

/-- `slow` waits for `held` and calls as `abort`; `refuse` is answered `403` by its work;
`throw` throws; `cpus` answers the CPUs the thread its work runs on may use; `wait` waits for `gate`; any other request calls as `commit` or `abort`.
`started` counts the calls of `slow` and `wait`. -/
def arrive (held : IO.Promise Unit) (started : IO.Ref Nat) (gate : IO.Promise Unit)
    (path : List String) (_deadline_ms : Nat) : IO (Rpc.Reply Arrival) := do
  match path with
  | ["wait"] =>
    started.modify (· + 1)
    discard <| IO.wait gate.result?
    return .answer (.call false)
  | ["slow"] =>
    started.modify (· + 1)
    discard <| IO.wait held.result?
    return .answer (.call false)
  | ["refuse"] => return .answer (.answer (.text "no\n" 403))
  | ["throw"] => throw (IO.userError "the work failed")
  | ["cpus"] => return .answer (.answer (.text s!"{← Loop.threadCpus}\n" 200))
  | _ => return .answer (.call (path == ["commit"]))

def serve (held : IO.Promise Unit) (started : IO.Ref Nat) (offload_max : Nat)
    (tick_ms : Nat := 25) (cores : Nat := 1) (requestTimeout_ms : Nat := 5000)
    (calls : Option (IO.Ref (List Q)) := none) (offloadThreads : Nat := 8)
    (gate : Option (IO.Promise Unit) := none) (metrics : Bool := false) : IO Running := do
  let gate ← gate.getDM IO.Promise.new
  Http.serve (Site.serveBackend arriving (backend (← calls.getDM (IO.mkRef [])) (← IO.Promise.new))
      { call := arrive held started gate })
    { port := 0, cores, offload_max, offloadThreads, tick_ms, gate := { requestTimeout_ms }
      ops := { metricsPath := if metrics then some "/metrics" else none } }

def untilStarted (started : IO.Ref Nat) (n : Nat) : IO Bool := do
  for _ in [0:500] do
    if (← started.get) ≥ n then return true
    IO.sleep 10
  return false

def untilOffloading (server : Running) (n : Nat) : IO Bool :=
  (Lanes.Testing.waitFor 30000 do return (← server.offloading) ≥ n).block

def says (r : Except IO.Error Response) (status : Nat) (body : String) : Bool :=
  match r with
  | .ok r => r.status == status && (String.fromUTF8? r.body).getD "" == body
  | .error _ => false

/-- Every request's work runs off the core, so each holds one of the 3 calls of `offload_max`
while its work runs. -/
def blocking : IO (List (String × Bool)) := do
  let held ← IO.Promise.new
  let started ← IO.mkRef 0
  let server ← serve held started 3
  let port := server.port
  stopOnThrow server (release := held.resolve ()) do
    let first ← IO.asTask (prio := .dedicated) (get port "slow")
    let second ← IO.asTask (prio := .dedicated) (get port "slow")
    let both ← untilStarted started 2
    let meanwhile ← (get port "abort").toBaseIO
    let refused ← (get port "refuse").toBaseIO
    let thrown ← (get port "throw").toBaseIO
    let cpus ← (get port "cpus").toBaseIO
    let allowed ← Loop.cpus
    let third ← IO.asTask (prio := .dedicated) (get port "slow")
    let all ← untilStarted started 3
    let past ← (get port "abort").toBaseIO
    held.resolve ()
    let first ← IO.wait first
    let second ← IO.wait second
    let third ← IO.wait third
    let after ← (get port "slow").toBaseIO
    server.stop.block
    return [
      ("offload: while two calls block, the core answers another request",
        both && says meanwhile 504 "unknown\n"),
      ("offload: a request past offload_max calls running is answered 503 before its work begins",
        all && says past 503 "the system is busy\n"),
      ("offload: a blocked call's request goes on as its work made it, once its work is done",
        says first 504 "unknown\n" && says second 504 "unknown\n" && says third 504 "unknown\n"
          && says after 504 "unknown\n"),
      ("offload: work that answers the request itself is that answer, and work that throws is 500",
        says refused 403 "no\n" && says thrown 500 "internal error\n"),
      ("offload: work runs on a thread that may use every CPU of the process, not the one its \
        core is pinned to", says cpus 200 s!"{allowed}\n") ]

/-- A stop with a call in flight: the request is answered `503` at once, and the stop returns
while the work still runs. -/
def stopping : IO (List (String × Bool)) := do
  let held ← IO.Promise.new
  let started ← IO.mkRef 0
  let server ← serve held started 4
  let port := server.port
  stopOnThrow server (release := held.resolve ()) do
    let request ← IO.asTask (prio := .dedicated) (get port "slow")
    let began ← untilStarted started 1
    let stop ← IO.asTask (prio := .dedicated) server.stop.block
    let mut stopped := false
    for _ in [0:500] do
      if ← IO.hasFinished stop then
        stopped := true
        break
      IO.sleep 10
    let answer ← IO.wait request
    held.resolve ()
    return [
      ("offload: a stop answers a request whose work runs 503 at once, and returns while the work "
        ++ "still runs", began && stopped && says answer 503 "the system is busy\n") ]

/-- A call whose work runs past the gate's deadline: its request is answered `504`, and its
result, when it comes, is dropped. -/
def overdue : IO (List (String × Bool)) := do
  let held ← IO.Promise.new
  let started ← IO.mkRef 0
  let calls ← IO.mkRef []
  let server ← serve held started 2 (requestTimeout_ms := 300) (calls := some calls) (metrics := true)
  let port := server.port
  stopOnThrow server (release := held.resolve ()) do
    let before ← IO.monoMsNow
    let answer ← (get port "slow").toBaseIO
    let took ← IO.monoMsNow
    held.resolve ()
    IO.sleep 300
    let entered ← calls.get
    let after ← (get port "abort").toBaseIO
    let metrics ← (get port "metrics").toBaseIO
    let metricsText := match metrics with
      | .ok r => if r.status == 200 then (String.fromUTF8? r.body).getD "" else ""
      | .error _ => ""
    let hasExpiredMetric := (metricsText.splitOn "lanes_http_offload_expired_total 1").length > 1
    server.stop.block
    let made ← calls.get
    return [
      ("offload: a request whose work runs past requestTimeout_ms is answered 504 near it, and the "
        ++ "late result is dropped: nothing reaches the store",
        says answer 504 "the system did not answer in time\n" && took - before < 2000
          && entered.isEmpty && says after 504 "unknown\n" && made == [false]),
      ("offload: Gate 504 timeout increments lanes_http_offload_expired_total",
        hasExpiredMetric) ]

/-- `offload_max` bounds the calls across the cores: with 1 and two cores, a call on either
core while one runs is refused, and with 0 every request is. -/
def across : IO (List (String × Bool)) := do
  let held ← IO.Promise.new
  let started ← IO.mkRef 0
  let server ← serve held started 1 (cores := 2)
  let port := server.port
  stopOnThrow server (release := held.resolve ()) do
    let first ← IO.asTask (prio := .dedicated) (get port "slow")
    let began ← untilStarted started 1
    let mut refused := true
    for _ in [0:4] do
      let answer ← (get port "abort").toBaseIO
      refused := refused && says answer 503 "the system is busy\n"
    held.resolve ()
    let first ← IO.wait first
    server.stop.block
    let none ← serve held started 0 (cores := 2)
    let port := none.port
    stopOnThrow none (release := held.resolve ()) do
      let zero ← (get port "abort").toBaseIO
      none.stop.block
      return [
        ("offload: with offload_max 1 on two cores, a request on either core is refused while a "
          ++ "call runs", began && refused && says first 504 "unknown\n"),
        ("offload: with offload_max 0 every request is refused", says zero 503 "the system is busy\n") ]

/-- A call's result wakes its core: the request is answered well within the 2 s between the
core's ticks. -/
def woken : IO (List (String × Bool)) := do
  let held ← IO.Promise.new
  let started ← IO.mkRef 0
  let server ← serve held started 2 (tick_ms := 2000)
  let port := server.port
  stopOnThrow server (release := held.resolve ()) do
    let request ← IO.asTask (prio := .dedicated) (get port "slow")
    let began ← untilStarted started 1
    IO.sleep 100
    let released ← IO.monoMsNow
    held.resolve ()
    let answer ← IO.wait request
    let took ← IO.monoMsNow
    server.stop.block
    return [
      ("offload: a call's result is answered within 500 ms, with 2 s between the core's ticks",
        began && says answer 504 "unknown\n" && took - released < 500) ]

/-- One offload thread and room for 2 calls: a second call waits for the thread while the first's
work runs, and is skipped, its work never run, once its request was answered `504`; both give
back their places; and at a stop, a call that waits for the thread is skipped too. -/
def pooled : IO (List (String × Bool)) := do
  let held ← IO.Promise.new
  let started ← IO.mkRef 0
  let gate ← IO.Promise.new
  let server ← serve held started 2 (requestTimeout_ms := 1000) (offloadThreads := 1) (gate := some gate)
  let port := server.port
  let (began, waited, first, second, skipped, after, holds, roomQueued, holding, room) ←
    stopOnThrow server (release := do held.resolve (); gate.resolve ()) do
      let first ← IO.asTask (prio := .dedicated) (get port "slow")
      let began ← untilStarted started 1
      let second ← IO.asTask (prio := .dedicated) (get port "slow")
      let queued ← untilOffloading server 2
      let startedNow ← started.get
      let waited := queued && startedNow == 1
      let first ← IO.wait first
      let second ← IO.wait second
      held.resolve ()
      let drained ← (Lanes.Testing.waitFor 30000 do return (← server.offloading) == 0).block
      let startedNow ← started.get
      let skipped := drained && startedNow == 1
      let holding ← IO.asTask (prio := .dedicated) (get port "wait")
      -- The one thread took the skipped call before this one, so its place is back once this runs.
      let holds ← untilStarted started 2
      let room ← IO.asTask (prio := .dedicated) (get port "abort")
      let roomQueued ← untilOffloading server 2
      gate.resolve ()
      let holding ← IO.wait holding
      let room ← IO.wait room
      let after ← (get port "abort").toBaseIO
      server.stop.block
      return (began, waited, first, second, skipped, after, holds, roomQueued, holding, room)
  let held ← IO.Promise.new
  let started ← IO.mkRef 0
  let server ← serve held started 4 (offloadThreads := 1)
  let port := server.port
  stopOnThrow server (release := held.resolve ()) do
    let running ← IO.asTask (prio := .dedicated) (get port "slow")
    let runs ← untilStarted started 1
    let waiting ← IO.asTask (prio := .dedicated) (get port "slow")
    let bothTaken ← untilOffloading server 2
    server.stop.block
    let running ← IO.wait running
    let waiting ← IO.wait waiting
    held.resolve ()
    let drained ← (Lanes.Testing.waitFor 30000 do return (← server.offloading) == 0).block
    let startedAtStop ← started.get
    return [
      ("offload: with one offload thread a second call waits for it while the first's work runs",
        began && waited),
      ("offload: a call that waited for the thread past its deadline is answered 504, and its work "
        ++ "never runs",
        says first 504 "the system did not answer in time\n"
          && says second 504 "the system did not answer in time\n" && skipped
          && says after 504 "unknown\n"),
      ("offload: the run call and the skipped one each give back their place: with offload_max 2, "
        ++ "a call waits for a thread while another is taken",
        holds && roomQueued && says holding 504 "unknown\n" && says room 504 "unknown\n"),
      ("offload: at a stop a call that waits for the thread is answered 503, and its work never runs",
        runs && bothTaken && drained && says running 503 "the system is busy\n" && says waiting 503 "the system is busy\n"
          && startedAtStop == 1) ]

/-- `Cores.JobQueue` caps concurrent worker spawns at `maxWorkers` and rejects past `cap`. -/
def jobQueueBounds : IO (List (String × Bool)) := do
  let q ← Cores.JobQueue.new 3 2
  let spawned ← IO.mkRef 0
  let spawn : BaseIO Unit := spawned.modify (· + 1)
  let dummy : Cores.Job := { due_ms := 0, cancelled := ← IO.mkRef false, run := pure (), skip := pure () }
  let a1 ← q.trySend dummy spawn
  let a2 ← q.trySend dummy spawn
  let a3 ← q.trySend dummy spawn
  let a4 ← q.trySend dummy spawn
  let s ← spawned.get
  let snapshot := Metrics.render (← q.metrics)
  q.close
  return [
    ("offload: queued jobs are counted once and a reserved spawn is not a started worker",
      snapshot.contains "lanes_http_offload_queued 3\n" &&
      snapshot.contains "lanes_http_offload_workers_limit 2\n" &&
      snapshot.contains "lanes_http_offload_workers_created_total 0\n" &&
      snapshot.contains "lanes_http_offload_workers_active 0\n" &&
      snapshot.contains "lanes_http_offload_workers_idle 0\n"),
    ("offload: JobQueue enforces maxWorkers spawn cap and queue capacity bound",
      q.cap == 3 && q.maxWorkers == 2 && a1 && a2 && a3 && !a4 && s == 2) ]

/-- An offload call deadline wakes `Core.stepOnce` promptly (via `callDeadlines.nextDue?`) even
when `tick_ms` is large (5 s) and no gate deadline is armed (the HTTP request already answered). -/
def callDeadlineWake : IO (List (String × Bool)) := do
  let held ← IO.Promise.new
  let expired ← IO.Promise.new
  let site : Site := {
    start := fun _ _ => return {
      core := fun place => return {
        enter := fun id _ => do
          place.answer (id, .text "ok\n" 200)
          discard <| place.offloadCancellable
            (do discard <| IO.wait held.result?)
            (fun out =>
              let isExpired := match out with | .expired => true | _ => false
              expired.resolve isExpired)
        pull := fun _ _ _ _ => pure .finish
        closed := fun _ => pure ()
        cancel := fun _ => pure ()
        ready := fun _ _ => pure ()
        tick := pure ()
        wakeAt := pure none
        stop := pure () } } }
  let server ← Http.serve site
    { port := 0, cores := 1, offload_max := 2, tick_ms := 5000, gate := { requestTimeout_ms := 100 } }
  let port := server.port
  stopOnThrow server (release := held.resolve ()) do
    let before ← IO.monoMsNow
    let answer ← (get port "go").toBaseIO
    let got ← IO.wait expired.result?
    let took ← IO.monoMsNow
    held.resolve ()
    server.stop.block
    return [
      ("offload: callDeadlines wakes Core.stepOnce promptly (< 1 s) even with tick_ms := 5000",
        says answer 200 "ok\n" && got == some true && took - before < 1000) ]

def live : IO (List (String × Bool)) :=
  return (← jobQueueBounds) ++ (← blocking) ++ (← stopping) ++ (← woken) ++ (← overdue)
    ++ (← across) ++ (← pooled) ++ (← callDeadlineWake)

end LanesTests.CoresOffload
