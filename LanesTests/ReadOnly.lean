/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import Lanes.Db.Model
import Lanes.Services.Postgres

/-!
Queries (`Lanes/Db/ReadOnly.lean`) without a server: what a query answers and that its
transaction leaves the database, on small tables; the statement a query's attempt begins with;
the runs the store's model allows of a handler one of whose requests is a query; and the model
check of the relay beside that model. `LanesTests/PostgresStore.lean` runs a query on PostgreSQL.
-/

namespace LanesTests.ReadOnly

open Lanes Lanes.Db

lanes_data structure Tally where
  name : String
  count : Int64
  deriving DecidableEq, Repr, Hashable
  table tallies key name
    index byCount on count

def stored : Db :=
  (Db.empty [tallies.table]).setRows "tallies"
    [[.text "a", .int 1], [.text "b", .int 2], [.text "c", .int 2], [.text "d", .text "not a count"]]

/-- A query's answer, and whether its transaction answers the same and leaves `db`. -/
def agrees {α : Type} [DecidableEq α] (q : Query α) (db : Db) : Option α × Bool :=
  match q.run db, q.txn.run db with
  | .ok a, .ok (b, db') => (some a, a = b ∧ db' = db)
  | .error e, .error e' => (none, e == e')
  | _, _ => (none, false)

def typeTests : List (String × Bool) :=
  [ ("query: a get answers the row of a key, or none, as its transaction does, which leaves the database",
      agrees (tallies.query.get [.text "b"]) stored == (some (some ⟨"b", 2⟩), true)
        && agrees (tallies.query.get [.text "z"]) stored == (some none, true)),
    ("query: a scan answers the rows in key order up to its limit",
      agrees (tallies.query.scan { table := tallies.table, limit := 2 }) stored
        == (some [⟨"a", 1⟩, ⟨"b", 2⟩], true)),
    ("query: a lookup answers the rows of an index's values",
      agrees (tallies.query.lookup tallies.byCount [.int 2] 10) stored == (some [⟨"b", 2⟩, ⟨"c", 2⟩], true)),
    ("query: a row that does not decode, an abort, and an operation the schema does not admit have no answer",
      agrees (tallies.query.get [.text "d"]) stored == (none, true)
        && agrees (Query.abort "no" : Query Nat) stored == (none, true)
        && agrees (tallies.query.get [.int 1]) stored == (none, true)),
    ("query: a later read may depend on an earlier answer",
      agrees (do
        let some t ← tallies.query.get [.text "a"] | return 0
        return (← tallies.query.lookup tallies.byCount [.int (t.count + 1)] 10).length) stored == (some 2, true)),
    ("query: the typed reads embed as the typed reads of a transaction",
      (agrees (tallies.query.get [.text "b"]) stored).1
          == (((tallies.get [.text "b"]).run stored).toOption.map (·.1))
        && (agrees (tallies.query.lookup tallies.byCount [.int 2] 10) stored).1
          == (((tallies.lookup tallies.byCount [.int 2] 10).run stored).toOption.map (·.1))),
    ("query: its attempt begins a transaction that is serializable and read only, a transaction's one that is not",
      Postgres.Conn.Request.messages (.begin (Postgres.Sql.isolation true))
          == [Postgres.Frontend.query "BEGIN ISOLATION LEVEL SERIALIZABLE READ ONLY"]
        && Postgres.Conn.Request.messages (.begin (Postgres.Sql.isolation false))
          == [Postgres.Frontend.query "BEGIN ISOLATION LEVEL SERIALIZABLE"]) ]

/-! ## The model -/

def counter : Table :=
  { name := "counter", key := 1, columns := [{ name := "k", ty := .int }, { name := "n", ty := .int }] }

inductive Ask where
  | add
  | read
  deriving DecidableEq, Repr, Hashable

def count : Query Int64 := do
  match ← Query.get counter [.int 0] with
  | some [_, .int n] => pure n
  | _ => pure 0

/-- `add` answers the count it left, `read` the count. -/
def handler : Handler Ask Int64 where
  txn
    | .add => do
      let n ← count.txn
      discard <| Txn.upsert counter [.int 0, .int (n + 1)]
      pure (n + 1)
    | .read => count.txn

def queries : Queries handler
  | .read => some ⟨count, fun _ => rfl⟩
  | .add => none

abbrev Event := Call Ask ⊕ Reply Int64

def call (id : Nat) (request : Ask) : Event := .inl { id, request }
def reply (id : Nat) (r : Result Int64) : Event := .inr { id, result := r }

def start : Db := Db.empty [counter]

def allows (events : List Event) : Bool :=
  (({ worlds := [{ db := start }] } : State Ask Int64).run {} handler (fun _ => [{}]) events).isSome

def modelTests : List (String × Bool) :=
  [ ("query: an application's queries and a worker's listing are queries beside each other, and a claim is none",
      let outbox : Jobs.Queue String := { name := "outbox", payload := Jobs.Payload.text }
      let beside := Jobs.besideQueries queries (outbox.queries {})
      (beside (.inl .read)).isSome && (beside (.inl .add)).isNone && (beside (.inr (.due 0 1))).isSome
        && (beside (.inr (.claim 0 0))).isNone && (beside (.inr (.finish 0 []))).isNone),
    ("query model: a query sent after a write was answered reads it",
      allows [call 0 .add, reply 0 (.committed 1), call 1 .read, reply 1 (.committed 1)]
        && !allows [call 0 .add, reply 0 (.committed 1), call 1 .read, reply 1 (.committed 0)]),
    ("query model: a query at once with a write reads the database before it or after it",
      allows [call 0 .add, call 1 .read, reply 1 (.committed 0), reply 0 (.committed 1)]
        && allows [call 0 .add, call 1 .read, reply 1 (.committed 1), reply 0 (.committed 1)]
        && !allows [call 0 .add, call 1 .read, reply 1 (.committed 2), reply 0 (.committed 1)]),
    ("query model: a query answered before a write was sent did not read it",
      !allows [call 0 .read, reply 0 (.committed 1), call 1 .add, reply 1 (.committed 1)]),
    ("query model: a query changes nothing, answered, failed or lost",
      allows [call 0 .read, reply 0 (.committed 0), call 1 .read, reply 1 .unknown,
          call 2 .read, reply 2 (.failed .conflict), call 3 .add, reply 3 (.committed 1)]
        && !allows [call 0 .read, reply 0 (.committed 0), call 1 .read, reply 1 .unknown,
          call 2 .read, reply 2 (.failed .conflict), call 3 .add, reply 3 (.committed 2)]) ]

/-! ## A relay process beside the model -/

inductive RIn where
  | request (id : Nat) (q : Ask)
  | store (reply : Db.Reply Int64)
  deriving DecidableEq, Repr, Hashable

inductive ROut where
  | call (c : Db.Call Ask)
  | answered (id : Nat) (a : Int64)
  deriving DecidableEq, Repr, Hashable

structure RState where
  open_ : List (Nat × Nat) := []
  next : Nat := 0
  deriving DecidableEq, Repr, Hashable

def relayProcess : Lanes.Model.Process RState RIn ROut where
  init := {}
  step s
    | .request id q =>
      ({ open_ := (s.next, id) :: s.open_, next := s.next + 1 }, [.call { id := s.next, request := q }])
    | .store r =>
      match s.open_.find? (·.1 == r.id) with
      | none => (s, [])
      | some p =>
        let s := { s with open_ := s.open_.erase p }
        match r.result with
        | .committed a => (s, [.answered p.2 a])
        | _ => (s, [])

def relayPort : Db.Port RIn ROut Ask Int64 where
  call
    | .call c => some c
    | _ => none
  reply r := .store r
  replied
    | .store r => some r
    | _ => none

def requests : List (Nat × Ask) := [(1, .add), (2, .read)]

structure Seen where
  toSend : List (Nat × Ask) := requests
  answered : List (Nat × Int64) := []
  deriving DecidableEq, Hashable

instance : BEq Seen := instBEqOfDecidableEq

abbrev D := Seen × Db.State Ask Int64

def store := Db.outside {} handler start relayPort

def world : Lanes.Model.Outside RIn ROut D where
  init := ({}, store.init)
  allow d
    | .request id q =>
      if (id, q) ∈ d.1.toSend then some ({ d.1 with toSend := d.1.toSend.erase (id, q) }, d.2)
      else none
    | .store r => (store.allow d.2 (.store r)).map fun s => (d.1, s)
  observe d out :=
    (match out with
      | .answered id a => { d.1 with answered := d.1.answered ++ [(id, a)] }
      | _ => d.1,
     store.observe d.2 out)

def samples (d : D) : List RIn :=
  d.1.toSend.map (fun (id, q) => .request id q)
    ++ Db.samples handler relayPort true true d.2

/-- The count a world's database holds. -/
def held (w : World Ask Int64) : Option Int64 := (count.run w.db).toOption

def report :=
  let fcfg : Lanes.Model.Process.FaultConfig := { mayCrash := true, mayReorder := false }
  Check.search (relayProcess.withOutsideModel world fcfg samples)
    [ .always "no database holds more than the one write left, whatever the query did" fun w =>
        w.2.2.worlds.all fun v => held v == some 0 || held v == some 1,
      .always "the query is answered a count a database held" fun w =>
        w.2.1.answered.all fun (id, a) => id != 2 || a == 0 || a == 1,
      .sometimes "the query reads the database before the write" fun w =>
        w.2.1.answered.contains (2, 0),
      .sometimes "the query reads the database after the write" fun w =>
        w.2.1.answered.contains (2, 1),
      .sometimes "the query was sent, and lost, and the write still commits" fun w =>
        w.2.2.worlds.any (fun v => v.lost.any (·.request == .read)) && w.2.1.answered.contains (1, 1) ]
    {}

def checkTests : List (String × Bool) :=
  [ ("query model: beside the relay, a query reads one database the store held and changes none",
      report.ok),
    ("query model: the check is not vacuous: a read before the write, one after it, and a lost query are reached",
      report.witnesses.length == 3) ]

def tests : List (String × Bool) := typeTests ++ modelTests ++ checkTests

end LanesTests.ReadOnly
