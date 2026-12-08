/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Lib.Pool
import Lanes.Services.Postgres.IO.Database
import Lanes.Check.Search
import LanesTests.Fake

/-!
The pool's policy (`Lanes/Lib/Pool.lean`) against an IO that does what it may: clients
ask for connections whenever they like, a connection asked for opens or fails, a client hands
its connection back reusable or broken, and a client's deadline passes, in every order. The
search checks the bounds and that a connection handed back broken is never handed out again,
beside the proofs (`Pool.run_size`, `Pool.run_waiting`, `Pool.never_again`), and
that every client is answered once; with a connection shed at any moment, that only an idle
one is closed and that it is never handed out again; and, with the pool closed at any moment, that from then on
it gives and opens nothing (`Pool.closed_quiet`), has answered every client, and has closed
every connection not in a client's hands. Then the pool's IO against a server that takes the
connection and never answers: a client is refused at its own deadline, not the connection's, and
a dial fails at its own, closed by its deadline.
-/

namespace LanesTests.PostgresPool

open Lanes Lanes.Check

def cfg : Pool.Config := { max := 2, waiting_max := 2 }

structure World where
  pool : Pool.State := {}
  /-- Clients that have asked, and connections the IO has opened: their next numbers. -/
  clients : Nat := 0
  conns : Nat := 0
  /-- Connections asked for and not yet opened or failed. -/
  pending : Nat := 0
  holding : List Nat := []
  broken : List Nat := []
  answered : List Nat := []
  shut : List Nat := []
  /-- A broken connection handed out, a client answered twice, or a connection given or asked
  for by a closed pool. -/
  violation : Bool := false
  /-- A connection closed in a client's hands. -/
  taken : Bool := false
  shedIdle : Bool := false
  closedWaiting : Bool := false
  closedOpening : Bool := false
  full : Bool := false
  timedOut : Bool := false
  replaced : Bool := false
  deriving DecidableEq, Hashable

def perform (w : World) : Pool.Action → World
  | .connect => { w with pending := w.pending + 1, violation := w.violation || w.pool.closed }
  | .give client conn =>
    { w with holding := conn :: w.holding, answered := client :: w.answered,
             violation := w.violation || w.answered.contains client || w.broken.contains conn
               || w.pool.closed,
             replaced := w.replaced || !w.broken.isEmpty }
  | .refuse client why =>
    { w with answered := client :: w.answered, violation := w.violation || w.answered.contains client,
             full := w.full || why == .full, timedOut := w.timedOut || why == .timeout }
  | .close conn => { w with shut := conn :: w.shut, taken := w.taken || w.holding.contains conn }

def tell (w : World) (e : Pool.Event) : World :=
  let (pool, actions) := Pool.step cfg w.pool e
  actions.foldl perform { w with pool }

def next (w : World) : List (String × World) :=
  let asks := if w.clients < 4 then
      [("a client asks", tell { w with clients := w.clients + 1 } (.checkout w.clients))] else []
  let opens := if 0 < w.pending && w.conns < 4 then
      [("a connection opens",
          tell { w with pending := w.pending - 1, conns := w.conns + 1 } (.opened w.conns)),
        ("a connection fails", tell { w with pending := w.pending - 1 } .failed)] else []
  let back := w.holding.flatMap fun c =>
    let w' := { w with holding := w.holding.erase c }
    [("handed back", tell w' (.checkin c true)),
      ("handed back broken", tell { w' with broken := c :: w.broken } (.checkin c false))]
  let expires := (List.range w.clients).filterMap fun client =>
    if w.answered.contains client then none
    else some ("a deadline passes", tell w (.expire client))
  let closes := if w.pool.closed then [] else
    [("the pool closes", tell { w with closedWaiting := !w.pool.waiting.isEmpty,
                                       closedOpening := 0 < w.pool.opening } .close)]
  let sheds := (List.range w.conns).map fun c =>
    let idle := w.pool.idle.contains c
    ("a connection is shed",
      tell { w with broken := if idle then c :: w.broken else w.broken,
                    shedIdle := w.shedIdle || idle } (.shed c))
  asks ++ opens ++ back ++ expires ++ sheds ++ closes

def model : Model World String where
  init := [{}]
  next := next

def properties : List (Property World) :=
  [ .always "at most max connections are open or being opened" fun w => w.pool.size ≤ cfg.max,
    .always "at most waiting_max clients wait" fun w => w.pool.waiting.length ≤ cfg.waiting_max,
    .always "a broken connection is never handed out again, and no client is answered twice"
      fun w => !w.violation,
    .always "the connections being opened are those asked for" fun w => w.pool.opening == w.pending,
    .always "a client waits only while there is no idle connection" fun w =>
      w.pool.waiting.isEmpty || w.pool.idle.isEmpty,
    .always "a closed pool has answered every client, and has none idle or waiting" fun w =>
      !w.pool.closed || ((List.range w.clients).all w.answered.contains
        && w.pool.idle.isEmpty && w.pool.waiting.isEmpty),
    .always "a closed pool has closed every connection not in a client's hands" fun w =>
      !w.pool.closed || (List.range w.conns).all fun c => w.holding.contains c || w.shut.contains c,
    .always "no connection is closed in a client's hands" fun w => !w.taken,
    .sometimes "an idle connection is shed" (·.shedIdle),
    .sometimes "the pool closes with a client waiting" (·.closedWaiting),
    .sometimes "a connection opens after the pool closed, and is closed" fun w =>
      w.closedOpening && w.pool.opening == 0 && w.shut.length == w.conns && 0 < w.conns,
    .sometimes "every connection is out and a client waits" fun w =>
      w.pool.size == cfg.max && !w.pool.waiting.isEmpty,
    .sometimes "a client is refused because too many wait" (·.full),
    .sometimes "a client's deadline passes" (·.timedOut),
    .sometimes "a connection is handed out after another was handed back broken" (·.replaced) ]

@[never_extract] def report := search model properties {} id

def checks : IO (List (String × Bool)) := do
  let r := report
  return [("postgres pool: the bounds hold and a broken connection is never handed out again",
    r.ok),
    ("postgres pool: a broken connection handed back with no client waiting is closed, none opened",
      (Pool.step cfg { busy := [0] } (.checkin 0 false)).2 == [.close 0]
        && (Pool.step cfg { busy := [0], waiting := [5] } (.checkin 0 false)).2 == [.close 0, .connect]),
    ("pool: an idle connection shed is closed and leaves the pool; one in a client's hands, or not the pool's, is left",
      Pool.step cfg { idle := [1, 2], busy := [0] } (.shed 1) == ({ idle := [2], busy := [0] }, [.close 1])
        && Pool.step cfg { idle := [1], busy := [0] } (.shed 0) == ({ idle := [1], busy := [0] }, [])
        && Pool.step cfg { closed := true, busy := [0] } (.shed 0) == ({ closed := true, busy := [0] }, [])
        && (Pool.run cfg {} [.checkout 0, .opened 3, .checkin 3 true, .shed 3, .checkout 1]).2
          == [.connect, .give 0 3, .close 3, .connect]),
    ("pool: close refuses who waits and closes the idle; then a checkout is refused, a deadline says nothing more, and a connection opened or handed back is closed",
      let closed : Pool.State := { closed := true, busy := [0], opening := 1 }
      Pool.step cfg { busy := [0], opening := 1, waiting := [5, 6] } .close
          == (closed, [.refuse 5 .unavailable, .refuse 6 .unavailable])
        && Pool.step cfg { idle := [1, 2], busy := [0] } .close
          == ({ closed := true, busy := [0] }, [.close 1, .close 2])
        && Pool.step cfg closed (.checkout 7) == (closed, [.refuse 7 .unavailable])
        && Pool.step cfg closed (.expire 5) == (closed, [])
        && Pool.step cfg closed (.opened 3) == ({ closed with opening := 0 }, [.close 3])
        && Pool.step cfg closed .failed == ({ closed with opening := 0 }, [])
        && Pool.step cfg closed (.checkin 0 true) == ({ closed with busy := [] }, [.close 0])
        && Pool.step cfg closed .close == (closed, [])),
    ("pool: a connection still being opened when the pool closes is closed when it opens, and neither given nor kept idle",
      let (p, acts) := Pool.run cfg {} [.checkout 0, .close, .opened 9]
      acts == [.connect, .refuse 0 .unavailable, .close 9] && p == { closed := true })]

/-- Whether a timer started where another timer's promise resolves, on the event loop's thread,
ends: the client starts its read where its send ends (`Postgres.readAfter`), which needs the
loop's thread to take the loop's lock while it holds it. `false` after a second. -/
def loopLockAgain : IO Bool := do
  let ended ← IO.Promise.new
  let first ← (← Std.Internal.UV.Timer.mk 10 false).next
  BaseIO.chainTask first.result? (sync := true) fun _ => do
    match ← (do (← Std.Internal.UV.Timer.mk 10 false).next : IO _).toBaseIO with
    | .ok second => BaseIO.chainTask second.result? (sync := true) fun _ => ended.resolve ()
    | .error _ => pure ()
  for _ in [0:100] do
    if ← ended.isResolved then return true
    IO.sleep 10
  return false

open Std.Async in
def live : Async (List (String × Bool)) := do
  let again ← loopLockAgain
  let (server, port) ← Checks.Fake.serve fun _ => pure none
  let cfg : Postgres.Client.Config := { host := "127.0.0.1", port, sslmode := .disable, timeout_ms := 3000,
                                         conn := { user := "lanes", database := "lanes_test" } }
  let one := Postgres.Script.statement { sql := "SELECT 1" }
  let pool ← Postgres.Pool.new cfg
  let db ← Postgres.Database.open { pool, checkout_ms := 200, attempts_max := 1 }
  let start ← IO.monoMsNow
  let got ← db.script one
  let took := (← IO.monoMsNow) - start
  db.close
  let closed ← pool.openConnections
  let closedStart ← IO.monoMsNow
  let afterClose ← db.script one
  let afterTook := (← IO.monoMsNow) - closedStart
  let dialling ← Postgres.Database.open
    { pool := ← Postgres.Pool.new { cfg with connectTimeout_ms := some 200 }, attempts_max := 1 }
  let dialStart ← IO.monoMsNow
  let dialled ← dialling.script one
  let dialTook := (← IO.monoMsNow) - dialStart
  let dialWhy ← dialling.lastFailure
  dialling.close
  server.close
  -- Generic closeable Pool.Runner: closes idle and returned connections, refuses new checkouts.
  let closedIds ← IO.mkRef ([] : List Nat)
  let seq ← IO.mkRef 0
  let runner ← Lanes.Pool.Runner.new { max := 2, waiting_max := 2 }
    (do let n ← seq.modifyGet fun k => (k + 1, k + 1); return some n)
    (fun _ => pure true)
    (fun id => closedIds.modify (· ++ [id]))
  let c1 ← runner.checkout 500
  let c2 ← runner.checkout 500
  let mut runnerOk := false
  if let (.ok (k1, s1), .ok (k2, s2)) := (c1, c2) then
    runner.checkin k1 s1
    runner.close
    let closedIdle ← closedIds.get
    runner.checkin k2 s2
    Std.Async.sleep 30
    let closedAll ← closedIds.get
    let refused ← runner.checkout 50
    runnerOk := closedIdle == [s1] && closedAll.contains s1 && closedAll.contains s2
      && (match refused with | .error .unavailable => true | _ => false)
  let lone ← Lanes.Pool.Runner.new { max := 1, waiting_max := 2 }
    (pure (some 7)) (fun _ => pure true) (fun _ => pure ())
  let held ← lone.checkout 500
  let late ← Lanes.Async.within 2000 (lone.checkout 50)
  let lateOk := (match held with | .ok _ => true | .error _ => false)
    && (match late with | some (.error .timeout) => true | _ => false)
  let openStarted ← IO.Promise.new
  let openGate ← IO.Promise.new
  let raceClosed ← IO.mkRef ([] : List Nat)
  let raceRunner ← Lanes.Pool.Runner.new { max := 1, waiting_max := 2 }
    (do
      openStarted.resolve ()
      discard <| Std.Async.await openGate.result?
      return some 99)
    (fun _ => pure true)
    (fun id => raceClosed.modify (· ++ [id]))
  let waitCheckout ← (raceRunner.checkout 500).asTask
  discard <| Std.Async.await openStarted.result?
  let closing ← raceRunner.close.asTask
  for _ in [0:2000] do
    if (← raceRunner.state.get).closed then break
    Std.Async.sleep 1
  openGate.resolve ()
  let checkoutRes ← Std.Async.await waitCheckout
  discard <| Std.Async.await closing
  let raceClosedIds ← raceClosed.get
  let raceIdle := (← raceRunner.state.get).idle
  let raceOk := (match checkoutRes with | .error .unavailable => true | _ => false)
    && raceClosedIds == [99] && raceIdle.isEmpty
  let v4 ← Net.resolve "127.0.0.1" 5432
  let v6 ← Net.resolve "::1" 5432
  let loc ← Net.resolve "localhost" 5432
  let resolveOk := (v4.any fun a => a matches .v4 _) && (v6.any fun a => a matches .v6 _)
    && (loc.any fun a => a matches .v4 _)
  return [("postgres client: the event loop's thread takes the loop's lock again", again),
    ("postgres pool: a client whose deadline passes waiting is refused at it",
      (got matches .failed _) && 200 ≤ took && took < 1500),
    ("postgres pool: close closes the pool and drops the connection still being opened",
      closed == 0),
    ("postgres pool: a call after close is refused immediately",
      afterClose == .failed .unavailable && afterTook < 100),
    ("postgres client: a dial the server never answers fails at its deadline, and says so",
      (dialled matches .failed _) && dialWhy == some .deadline && 200 ≤ dialTook && dialTook < 1500),
    ("pool runner: close shuts idle sessions, closes checked-out sessions on checkin, refuses new checkouts",
      runnerOk),
    ("pool runner: a client waiting past its deadline for the one connection is refused at it",
      lateOk),
    ("pool runner: in-flight openConn completing after close is closed immediately and never idled",
      raceOk),
    ("net resolve: parses IPv4, IPv6, and localhost without DNS", resolveOk)]

end LanesTests.PostgresPool
