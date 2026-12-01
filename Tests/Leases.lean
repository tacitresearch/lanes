/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing
import Lanes.Proofs
import Lanes.Services.Postgres
import Tests.PostgresLive

/-! Leases and semaphores (`Lanes/Db/Leases.lean`): model checks, the search for a counterexample, and two instances on one store. -/

namespace Tests.Leases

open Lanes Lanes.Db Lanes.Db.Leases

def cfg : Leases.Config := { ttl_min_ms := 1, ttl_max_ms := 1000 }

/-- `lease` has one slot, `pair` two, every other key three. -/
def slots (k : String) : Nat := if k = "lease" then 1 else if k = "pair" then 2 else 3

def ttl : Nat := 10

def holdsIn (db : Db) : List Hold := (db.rows holds.table.name).filterMap holds.ofRow

def waitsIn (db : Db) : List Wait := (db.rows waits.table.name).filterMap waits.ofRow

/-! ## The model check: the store's model, with failures, lost commits, a restart and clocks that move both ways -/

structure Client where
  toSend : List (Nat × Req)
  answered : List (Nat × Ans) := []
  deriving DecidableEq, Hashable

instance : BEq Client := instBEqOfDecidableEq

def client (requests : List (Nat × Req)) : Outside (Relay.sig Req Ans) Client where
  init := { toSend := requests }
  allow d
    | .request n r => if (n, r) ∈ d.toSend then some { d with toSend := d.toSend.erase (n, r) } else none
    | .store _ => none
  observe d
    | .answered n a => { d with answered := d.answered ++ [(n, a)] }
    | _ => d

/-- Each call may run at 0 ms or at 20 ms: two calls see the clock go forward, or back, and a
hold of 10 ms taken at 0 ms has expired at 20 ms. -/
def ctxs (_ : Call Req) : List (Handler.Ctx 0) := [{ now_ms := 0 }, { now_ms := 20 }]

abbrev D := Client × Db.State Req Ans

def world (requests : List (Nat × Req)) :=
  (client requests).both (Db.outside {} (handler cfg slots) (Db.empty tables) (Relay.port Req Ans) ctxs)
    fun x => x matches .request ..

def samples (d : D) : List (Relay.In Req Ans) :=
  d.1.toSend.map (fun (n, r) => .request n r)
    ++ Db.samples (handler cfg slots) (Relay.port Req Ans) true true d.2 ctxs

def answeredGrant (n : Nat) (d : D) : Bool :=
  d.1.answered.any fun
    | (m, .acquired (.granted _)) => m == n
    | _ => false

def answeredWaiting (d : D) : Bool :=
  d.1.answered.any fun
    | (_, .acquired (.waiting _)) => true
    | _ => false

/-- Two holders of the lease, the second queued behind the first and asking again under its ticket. -/
def leaseRequests : List (Nat × Req) :=
  [(1, .acquire "lease" "a" ttl .now), (2, .acquire "lease" "b" ttl .queue),
   (3, .acquire "lease" "b" ttl (.poll 2))]

def check (requests : List (Nat × Req)) :=
  Check.system (Relay.system Req Ans)
    { env := { mayRestart := true }, driver := (world requests).driver samples, maxRestarts := 1 }
    [ .always "every database the store may hold keeps the invariant" fun w =>
        w.driver.2.worlds.all fun world => decide (Leases.Inv slots world.db),
      .always "the lease has at most one holder, in every database the store may hold" fun w =>
        w.driver.2.worlds.all fun world => ((holdsIn world.db).filter (·.key == "lease")).length ≤ 1,
      .always "every hold's token is below every waiter's ticket of its key" fun w =>
        w.driver.2.worlds.all fun world => (holdsIn world.db).all fun h =>
          (waitsIn world.db).all fun x => x.key != h.key || h.token < x.ticket,
      .sometimes "the first acquire is granted" fun w => answeredGrant 1 w.driver,
      .sometimes "the second holder waits in the queue" fun w => answeredWaiting w.driver,
      .sometimes "the waiter is granted from the queue" fun w => answeredGrant 3 w.driver,
      .sometimes "a hold that expired is taken by another holder" fun w =>
        w.driver.2.worlds.any fun world => (holdsIn world.db).any fun h => h.holder == "b" && h.token == 2,
      .sometimes "an answer is lost" fun w => w.driver.2.worlds.any fun world => !world.lost.isEmpty ]
    {}

/-! ## Liveness at small bounds: a waiter is granted once the holds and the waiters ahead of it have expired -/

/-- The databases reachable in `depth` requests, each at a time no earlier than the one before. -/
def reach (requests : List Req) (times : List Nat) : Nat → List (Db × Nat) → List (Db × Nat)
  | 0, states => states
  | depth + 1, states =>
    let next := states.flatMap fun (db, t) => times.filter (t ≤ ·) |>.flatMap fun now =>
      requests.filterMap fun q => match ((handler cfg slots).txnAt { now_ms := now } q).run db with
        | .ok (_, db') => some (db', now)
        | .error _ => none
    Find.dedup (states ++ reach requests times depth (Find.dedup next))

/-- Each waiter, asking under its ticket once every hold of its key and every waiter ahead of it
has expired, is granted. -/
def eventually (db : Db) (t : Nat) : Bool :=
  (waitsIn db).all fun w =>
    let ahead := (waitsIn db).filter fun x => x.key == w.key && x.ticket < w.ticket
    let held := (holdsIn db).filter (·.key == w.key)
    let late := (held.map (·.expires_ms.toInt.toNat) ++ ahead.map (·.expires_ms.toInt.toNat)).foldl max t
    match ((handler cfg slots).txnAt { now_ms := late } (.acquire w.key w.holder ttl (.poll w.ticket))).run db with
      | .ok (.acquired (.granted _), _) => true
      | _ => false

/-- Some waiter is behind a hold of its key live at the state's moment, and behind another waiter. -/
def blocked (db : Db) (t : Nat) : Bool :=
  (waitsIn db).any fun w =>
    ((holdsIn db).any fun h => h.key == w.key && t < h.expires_ms.toInt.toNat)
      && (waitsIn db).any fun x => x.key == w.key && x.ticket < w.ticket

def liveRequests : List Req :=
  [.acquire "lease" "a" ttl .queue, .acquire "lease" "b" ttl .queue, .acquire "lease" "c" ttl .queue,
   .acquire "lease" "c" ttl (.poll 3), .release ⟨"lease", 0, 1⟩,
   .acquire "pair" "p" ttl .queue, .acquire "pair" "q" ttl .queue, .acquire "pair" "r" ttl .queue,
   .acquire "pair" "s" ttl .queue]

def liveStates (_ : Unit) : List (Db × Nat) := reach liveRequests [0, 5, 20] 4 [(Db.empty tables, 0)]

/-! ## The search for a counterexample -/

def clauses : List (Find.Clause Db) :=
  [{ name := "every hold is in one of its key's slots", holds := Bounded slots },
   { name := "every hold's token is at most its key's served", holds := HoldsServed },
   { name := "every waiter's ticket is after its key's served and at most its last", holds := WaitsQueued },
   { name := "every counter's served is at most its last", holds := Ordered },
   { name := "no two holds are of one slot of one key, nor two waiters of one ticket", holds := Distinct }]

def problem (_ : Unit) : Find.Problem Req Ans :=
  let time := [Value.int 10, .int 30]
  let only : List (String × List (String × List Value)) :=
    [(holds.table.name, [("key", [.text "lease", .text "x"]), ("slot", [.int 0, .int 1]),
        ("token", [.int 1, .int 2]), ("holder", [.text "x"]), ("expires_ms", time)]),
     (waits.table.name, [("key", [.text "lease", .text "x"]), ("ticket", [.int 2, .int 3]), ("expires_ms", time)]),
     (counters.table.name, [("key", [.text "lease", .text "x"]), ("last", [.int 1, .int 2, .int 3]),
        ("served", [.int 0, .int 1, .int 2])])]
  let pools : Pools := { ints := [0, 1, 2], texts := ["lease", "x"] }
  let groups := tables.map fun t => Find.Group.ofTable pools t ((only.lookup t.name).getD [])
  Find.Problem.of (handler cfg slots) clauses tables (tables := groups) (now_ms := [0, 20]) (pools := pools)

/-- An acquire for 1 ms: one for 0 ms aborts, and one for 2 ms decides as one for 1 ms does. -/
def isAcquire : Req → Bool
  | .acquire _ _ ttl_ms _ => ttl_ms == 1
  | _ => false

def isOther : Req → Bool
  | .acquire .. => false
  | _ => true

def searches (_ : Unit) : List Find.Search :=
  let p := problem ()
  [{ p with requests := p.requests.filter isAcquire, kinds := ["acquire"], work_max := 1000000 }.toSearch
      "every acquire keeps the invariant",
   { p with requests := p.requests.filter isOther, kinds := ["renew", "release"] }.toSearch
      "every renewal and release keeps the invariant"]

/-! ## Two instances on one store: a singleton task, and a semaphore of three exports -/

lanes_data structure Export where
  name : String
  token : Int64
  deriving DecidableEq, Repr, Hashable
  table exports "lanes_test_exports" key name

inductive Ask where
  | lease (r : Req)
  /-- Record work under a grant, fenced by it. -/
  | work (g : Grant) (name : String)
  deriving DecidableEq, Repr, Hashable

inductive Done where
  | lease (a : Ans)
  | work (ran : Bool)
  deriving DecidableEq, Repr, Hashable

def app : Handler Ask Done where
  txnAt c
    | .lease r => .lease <$> (handler cfg slots).txnAt c r
    | .work g name => do
      let ran ← fenced g (Int64.ofNat c.now_ms) (exports.upsert { name, token := g.token })
      return .work ran.isSome

def program : Program Ask Done := { schema := tables ++ [exports.table], handler := app }

def grantOf : Result Done → Option Grant
  | .committed (.lease (.acquired (.granted g))) => some g
  | .committed (.lease (.acquired (.held g))) => some g
  | _ => none

def isFull : Result Done → Bool
  | .committed (.lease (.acquired .full)) => true
  | _ => false

def ticketOf : Result Done → Option Int64
  | .committed (.lease (.acquired (.waiting t))) => some t
  | _ => none

def ran : Result Done → Bool
  | .committed (.work b) => b
  | _ => false

/-- The two uses, on two instances of one store, with holds of `ttl_ms`; `pass` lets more than
`ttl_ms` go by. -/
def scenario (one two : Calls program) (ttl_ms : Nat) (pass : IO Unit) : IO (List (String × Bool)) := do
  let call (c : Calls program) (q : Ask) : IO (Result Done) := (c.call q).block
  let acquire (key holder : String) (mode : Mode := .now) : Ask := .lease (.acquire key holder ttl_ms mode)
  let a ← call one (acquire "lease" "a")
  let b ← call two (acquire "lease" "b")
  let ga := grantOf a
  let wroteA ← match ga with
    | some g => call one (.work g "nightly-a")
    | none => pure (.committed (.work false))
  pass
  let b' ← call two (acquire "lease" "b")
  let staleA ← match ga with
    | some g => call one (.work g "nightly-a-late")
    | none => pure (.committed (.work true))
  let gb := grantOf b'
  let releasedB ← match gb with
    | some g => call two (.lease (.release g))
    | none => pure (.committed (.lease (.released false)))
  let a' ← call one (acquire "lease" "a")
  let firsts ← ["p", "q", "r"].mapM fun h => call (if h == "q" then two else one) (acquire "exports" h .queue)
  let s ← call two (acquire "exports" "s" .queue)
  let t ← call one (acquire "exports" "t" .queue)
  let given := firsts.filterMap grantOf
  let returned ← match given.head? with
    | some g => call one (.lease (.release g))
    | none => pure (.committed (.lease (.released false)))
  let tFirst ← match ticketOf t with
    | some k => call one (acquire "exports" "t" (.poll k))
    | none => pure t
  let stolen ← match ticketOf s with
    | some k => call one (acquire "exports" "z" (.poll k))
    | none => pure s
  let sTurn ← match ticketOf s with
    | some k => call two (acquire "exports" "s" (.poll k))
    | none => pure s
  return [
    ("leases: a singleton task across two instances: one holds the lease and the other is refused",
      ga.isSome && isFull b),
    ("leases: the holder's work, fenced by its grant, runs", ran wroteA),
    ("leases: once the hold expires the other instance takes the lease under a greater token, without a release",
      match ga, gb with
      | some g, some g' => g.token < g'.token
      | _, _ => false),
    ("leases: the first holder's work under its expired grant is refused", !ran staleA),
    ("leases: a lease given back is taken again",
      releasedB == .committed (.lease (.released true)) && (grantOf a').isSome),
    ("leases: a semaphore of three exports grants three and queues two, in order",
      given.length == 3 && ticketOf s != none && ticketOf t != none
        && (match ticketOf s, ticketOf t with
          | some x, some y => x < y
          | _, _ => false)),
    ("leases: a slot given back is kept for the first in the queue: the second, asking first, waits, and the first is granted",
      returned == .committed (.lease (.released true)) && ticketOf tFirst == ticketOf t && (grantOf sTurn).isSome),
    ("leases: another holder asking under a waiter's ticket is told it is lost",
      stolen == .committed (.lease (.acquired .lost))) ]

def memory : IO (List (String × Bool)) := do
  let clock ← IO.mkRef 0
  let store ← Memory.Database.new (moment := do return { now_ms := ← clock.get })
  let .ok one ← (Db.Store.start store program).block | return [("leases: the program starts on memory", false)]
  let .ok two ← (Db.Store.start store program).block | return [("leases: a second instance starts on memory", false)]
  return (← scenario one two ttl (clock.modify (· + 2 * ttl))).map fun (name, ok) =>
    (name ++ ", on the store in memory", ok)

def migration : String × String :=
  ("0001_lanes_leases.sql", String.join (program.schema.flatMap Postgres.Sql.create |>.map (·.sql ++ ";\n")))

def postgres : IO (List (String × Bool)) := do
  let some (host, port) ← Tests.PostgresLive.server | Lanes.Testing.skip "leases on PostgreSQL" .postgres
  let pg := Tests.PostgresLive.config host port "lanes_trust" none
  let dropped ← (Postgres.Typed.reset pg program.schema [migration.1]).block
  unless dropped.isEmpty do return [(s!"leases on PostgreSQL: the tables are dropped: {dropped}", false)]
  let database (_ : Unit) : IO Postgres.Database := do
    return { pool := ← Postgres.Pool.new pg { max := 2 }, migrations := [migration] }
  let .ok one ← (Db.Store.start (← database ()) program).block | return [("leases: the program starts on PostgreSQL", false)]
  let .ok two ← (Db.Store.start (← database ()) program).block | return [("leases: a second instance starts on PostgreSQL", false)]
  return (← scenario one two 300 (IO.sleep 400)).map fun (name, ok) => (name ++ ", on PostgreSQL", ok)

def live : IO (List (String × Bool)) := return (← memory) ++ (← postgres)

/-! ## Results -/

def leaseCheck (_ : Unit) := check leaseRequests

/-! ## The bounds: an acquire of `holders_max` slots and of one more, a queue at `waiters_max` and past it -/

def bounded : Leases.Config := { cfg with holders_max := 2, waiters_max := 1 }

def answers (c : Leases.Config) (requests : List Req) : List (Option Ans) :=
  (requests.foldl (fun (db, out) q => match ((handler c slots).txnAt { now_ms := 0 } q).run db with
    | .ok (a, db') => (db', out ++ [some a])
    | .error _ => (db, out ++ [none])) (Db.empty tables, [])).2

def boundTests : List (String × Bool) :=
  [ ("leases: an acquire of a key of holders_max slots is granted",
      answers bounded [.acquire "pair" "p" ttl .now] matches [some (.acquired (.granted _))]),
    ("leases: an acquire of a key of one slot past holders_max aborts",
      answers bounded [.acquire "triple" "t" ttl .now] == [none]),
    ("leases: a queue of waiters_max tickets takes no more: the next answers full",
      answers bounded [.acquire "lease" "a" ttl .now, .acquire "lease" "b" ttl .queue, .acquire "lease" "c" ttl .queue]
        matches [some (.acquired (.granted _)), some (.acquired (.waiting _)), some (.acquired .full)]) ]

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) :=
  let states := liveStates ()
  [ ("leases: the model check passes, with failures, lost commits, a restart and clocks both ways",
      (leaseCheck ()).ok),
    ("leases: a waiter is granted once every hold and waiter ahead of it expired, from every state of four requests, of a lease and of a semaphore of two",
      states.all fun (db, t) => eventually db t),
    ("leases: some state of the liveness check has a waiter behind a live hold and another waiter, of each key",
      ["lease", "pair"].all fun k => states.any fun (db, t) =>
        blocked db t && (waitsIn db).any (·.key == k)),
    ("leases: the searches for a counterexample to the invariant find none", (searches ()).all (·.result.status == .passed)) ]
    ++ boundTests

end Tests.Leases
