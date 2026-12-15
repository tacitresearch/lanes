/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.IO.Client
public import Lanes.Web.CoresTypes
public import Lanes.Db.Lease
public import Lanes.Lib.Net.IO.Hint

/-! The lease worker (`Lanes/Db/Lease.lean`) on a store: it performs each step of a round's or an attempt's program, and an attempt over HTTP. -/

public section

namespace Lanes.Db.Jobs

open Std Std.Async

/-- The call with `key` in `header`, in place of any value it has there. -/
private def replaceKey (header key : String) (call : Http.Client.Call) : Http.Client.Call :=
  { call with request := { call.request with
    headers := call.request.headers.filter (·.1.toLower != header.toLower) ++ [(header, key)] } }

/-- Make the call under its run's key (`Run.sentKey`), cut off at the attempt's deadline or the
client's timeout, whichever is shorter. `name` makes the key unique beyond the table. `named`
gives a key the application chose, from the work, for a job whose calls it also makes itself. -/
def http (config : Http.Client.Config) (name : KeyName) (header : String := "Idempotency-Key")
    (named : Http.Client.Call → Option KeyName := fun _ => none) :
    Lease.Call Http.Client.Call → Nat → Async (Rpc.Reply Http.Response) :=
  fun call deadline_ms => do
    let response ← Http.Client.exchange
      (replaceKey header (call.run.sentKey name (named call.work)) call.work)
      { config with timeout_ms := min config.timeout_ms deadline_ms }
    return Http.Client.Failure.toReply response

end Lanes.Db.Jobs

namespace Lanes.Db

open Std Std.Async Lanes.Db.Jobs

/-- What a task's program asks, answered: its transactions and queries on `store`, each at the
moment `moment` reads and counted under `kind`, and each outside call by `call`, under its
deadline. A step that throws is answered `unknown`. -/
private def Worker.answer {S E Q A γ : Type} [DbState S] (store : Store S E) (moment : IO Moment)
    (call : Q → Nat → Async (Rpc.Reply A)) (kind : String) :
    Workflow.Ask (QueryM S E) (TxnM S E) NoOp E Q A γ → Async γ
  | .query q => do
    match ← observing (do store.query kind (← moment) q) with
    | .ok o => pure o
    | .error e => pure (.unknown (toString e))
  | .txn t => do
    match ← observing (do store.txn kind (← moment) t) with
    | .ok o => pure o
    | .error e => pure (.unknown (toString e))
  | .watch q => do
    match ← observing (do store.watch kind (← moment) q) with
    | .ok o => pure o
    | .error e => pure (.unknown (toString e))
  | .call request deadline_ms => do
    match ← observing (call request deadline_ms) with
    | .ok r => pure r
    | .error _ => pure .unknown
  | .offload op => nomatch op

structure Worker where
  private stopping : IO.Ref Bool
  private wake : Lanes.Hint
  private ticker : Task (Except IO.Error Unit)

def Lease.Start.kind {W : Type} : Lease.Start W → String
  | .round _ => "jobs.claim"
  | .attempt _ => "jobs.finish"

/-- Claim up to `limit` due jobs from `q` at `moment`. On PostgreSQL (when `q` is not a live
table), uses `FOR UPDATE SKIP LOCKED` in `READ COMMITTED` for unspent pending rows (eliminating
`SERIALIZABLE` claim contention) and falls back to `SERIALIZABLE` `Queue.claim` for any spent
or unreadable rows so `onEnd` always runs inside `SERIALIZABLE`. On Memory and SQLite stores,
runs `Lease.claimDue` directly. -/
def Store.claimDue {S E W : Type} [DbState S] (store : Store S E) (kind : String) (moment : Moment)
    (q : Jobs.Queue S W) (cfg : Jobs.Config) (onEnd : Jobs.Ending W → TxnM S E Unit)
    (limit : Nat) : Async (Outcome E (List (Jobs.Job W))) := do
  let effLimit := min limit cfg.batch_max
  let now_ms := Int64.ofNat moment.now_ms
  let maxAttempts := Jobs.Config.clampMs cfg.attemptsLimit
  let nextDue := Jobs.Config.addMsSat now_ms (Jobs.Config.clampMs cfg.lease_ms)
  if q.table.columns != (Jobs.JobRow.table q.name).columns then
    return ← store.txn kind moment (Lease.claimDue q cfg onEnd limit)
  match store.claimSkipLocked kind moment q.table maxAttempts nextDue effLimit with
  | none => store.txn kind moment (Lease.claimDue q cfg onEnd limit)
  | some fast =>
    match ← fast with
    | .ok (leasedRows, spentIds) =>
      let mut claimed : List (Jobs.Job W) := []
      let mut poisonRows : List Jobs.JobRow := []
      for row in leasedRows do
        if let some raw := q.ref.codec.ofRow row then
          match q.decodeJobRow raw with
          | some j => claimed := claimed ++ [j]
          | none => poisonRows := poisonRows ++ [raw]
      let mut fallbackErr : Option (Outcome E (List (Jobs.Job W))) := none
      for raw in poisonRows do
        match ← store.txn kind moment (q.deadLetterUnreadable cfg onEnd raw.id raw.lease) with
        | .ok _ => pure ()
        | .aborted e => if fallbackErr.isNone then fallbackErr := some (.aborted e)
        | .failed why => if fallbackErr.isNone then fallbackErr := some (.failed why)
        | .unknown why => if fallbackErr.isNone then fallbackErr := some (.unknown why)
      if !spentIds.isEmpty then
        match ← store.txn kind moment (Lease.claimEach q cfg onEnd now_ms spentIds) with
        | .ok extra => claimed := claimed ++ extra
        | .aborted e => if fallbackErr.isNone then fallbackErr := some (.aborted e)
        | .failed why => if fallbackErr.isNone then fallbackErr := some (.failed why)
        | .unknown why => if fallbackErr.isNone then fallbackErr := some (.unknown why)
      if !claimed.isEmpty then
        return .ok claimed
      else
        match fallbackErr with
        | some err => return err
        | none => return .ok []
    | .aborted e => return .aborted e
    | .failed why => return .failed why
    | .unknown why => return .unknown why

/-- Start a worker of `program` (`Lease.workflow`) on `store`: a round whenever `Lease.next` allows one, at
most every `poll_ms` while rounds find nothing, and a task for each start `Lease.follow` gives;
each call at the moment `moment` reads. When `claimStep` is given (as `App.start` passes
`Store.claimDue`), `.round` tasks run it instead of the workflow's `SERIALIZABLE` `claimDue`
transaction (enabling PostgreSQL `FOR UPDATE SKIP LOCKED` claiming). -/
def Worker.start {S E W A : Type} [DbState S] (cfg : Jobs.Config)
    (program : Lease.Start W → Workflow S E (Lease.Call W) A (Lease.Result W))
    (store : Store S E) (call : Lease.Call W → Nat → Async (Rpc.Reply A)) (poll_ms : Nat := 1000)
    (moment : IO Moment := Moment.read)
    (claimStep : Option (Moment → Nat → Async (Outcome E (List (Job W)))) := none) : Async Worker := do
  let stopping ← IO.mkRef false
  let wake ← Lanes.Hint.new
  let inFlight ← IO.mkRef ([] : List (Nat × Lease.Start W))
  let ready ← IO.mkRef ([] : List (Nat × Lease.Start W))
  let nextId ← IO.mkRef 0
  -- Entered in `inFlight` before the ended task leaves it, so `Lease.next` counts every attempt.
  let ended (id : Option Nat) (starts : List (Lease.Start W)) : BaseIO Unit := do
    let base ← nextId.modifyGet fun n => (n, n + starts.length)
    let entries := starts.zipIdx.map fun (start, i) => (base + i, start)
    inFlight.modify fun l => l.filter (some ·.1 != id) ++ entries
    ready.modify (· ++ entries)
  let ticker ← IO.asTask (prio := .dedicated) do
    repeat
      if ← stopping.get then break
      if let some round := Lease.next cfg ((← inFlight.get).map (·.2)) then ended none [round]
      for (id, start) in ← ready.modifyGet fun l => (l, []) do
        let work : Async Unit := do
          let followers ← match start, claimStep with
            | .round limit, some doClaim =>
              match ← observing (do doClaim (← moment) limit) with
              | .ok (.ok jobs) => pure (Lease.follow (.claimed jobs))
              | .ok (.aborted _) | .ok (.failed _) | .ok (.unknown _) | .error _ => pure []
            | .round _, none | .attempt _, _ =>
              match ← observing ((program start).fold pure fun ask k => do
                  k (← Worker.answer store moment call start.kind ask)) with
                | .ok result => pure (Lease.follow result)
                | .error _ => pure []
          ended (some id) followers
          if !followers.isEmpty || start matches .attempt _ then wake.give
        discard <| work.asTask
      let waitWork : Async Bool := wake.wait poll_ms
      discard <| IO.wait (← waitWork.asTask)
  return { stopping, wake, ticker }

/-- Stop starting rounds and attempts. Those in flight are left: a job whose attempt is not
recorded is due again when its lease runs out. -/
def Worker.stop (w : Worker) : Async Unit := do
  w.stopping.set true
  w.wake.give
  discard <| await w.ticker

end Lanes.Db
