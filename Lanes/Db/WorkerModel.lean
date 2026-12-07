/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Worker
public import Lanes.Db.DbMModel
public import Lanes.Outside.Idempotent

/-!
Process and `Outside` verification model for the jobs worker (`Lanes/Db/Worker.lean`): `process`,
parallel composition with an application submitter (`withApp`), ports into `DbM.Store.outside`,
and `world`. Kept separate from `Lanes/Db/Worker.lean` so serving binaries need no `Lanes.Model`
or `Lanes.Outside` imports.
-/

@[expose] public section

namespace Lanes.Db.Worker

open Jobs Lanes.Model

variable {W R : Type}
variable (cfg : Config R)

/-- The worker as a pure crash-only `Lanes.Model.Process`. -/
def process : Process State (In W R) (Out W) where
  init := {}
  step := step cfg
  -- A crash keeps the count of calls, the salt, and the clock, so that a reply to a call before it
  -- answers no call after it and a flush before the next tick never stamps time 0.
  recover s := ({ now_ms := s.now_ms, nextCall := s.nextCall, salt := s.salt }, [])

/-! ## Attempt numbering and standalone ports -/

/-- The number of an attempt, as the adapter's model counts calls: one for each job and lease,
whatever the worker's own counters were when it was made. -/
def attemptNumber (id lease : Int64) : Nat := id.toBitVec.toNat * 2 ^ 64 + lease.toBitVec.toNat

/-- The job and lease of an attempt's number. -/
def attemptOf (call : Nat) : Int64 × Int64 :=
  (Int64.ofNat (call / 2 ^ 64), Int64.ofNat (call % 2 ^ 64))

theorem attemptOf_attemptNumber (id lease : Int64) :
    attemptOf (attemptNumber id lease) = (id, lease) := by
  have h := lease.toBitVec.isLt
  have hd : (id.toBitVec.toNat * 2 ^ 64 + lease.toBitVec.toNat) / 2 ^ 64 = id.toBitVec.toNat := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt h, Nat.zero_add]
  have hm : (id.toBitVec.toNat * 2 ^ 64 + lease.toBitVec.toNat) % 2 ^ 64 = lease.toBitVec.toNat := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  simp [attemptOf, attemptNumber, hd, hm]

/-- Convert a `Db.Outcome` from `DbM.Store.outside` into a worker `Db.Result`. -/
def outcomeToResult {A : Type} : Db.Outcome String A → Db.Result A
  | .ok a => .committed a
  | .aborted why => .failed (.aborted why)
  | .failed _ => .failed .unavailable
  | .unknown _ => .unknown

/-- Convert a worker `Db.Result` into a `Db.Outcome` for `DbM.Store.outside`. -/
def resultToOutcome {A : Type} : Db.Result A → Db.Outcome String A
  | .committed a => .ok a
  | .failed (.aborted why) => .aborted why
  | .failed why => .failed why.describe
  | .unknown => .unknown "commit outcome unknown"

/-- Standalone `DbM` store port for a worker without application transactions. -/
def standaloneStorePort : DbM.Store.Port (In W R) (Out W) String Req (Ans W) where
  call
    | .store c => some c
    | .run .. => none
  reply r := .store ⟨r.id, outcomeToResult r.outcome⟩
  replied
    | .store r => some ⟨r.id, resultToOutcome r.result⟩
    | .tick .. | .ran .. => none

/-- Standalone RPC port for a worker's attempts. -/
def standaloneRunPort {E : Type} : Rpc.Port (In W R) (Out W) (Idempotent.Keyed Jobs.Run W) R E where
  called
    | .run run lease deadline_ms work => some ⟨attemptNumber run.job lease, deadline_ms, ⟨some run, work⟩⟩
    | .store _ => none
  replied
    | .ran id lease reply => some (attemptNumber id lease, reply)
    | .tick .. | .store _ => none

/-! ## Composing a worker with an application via `Process.par` -/

/-- A stateless application submitter: turns each application request `q : Q` into a numbered
`Db.Call Q` to the shared database, ignoring store replies. -/
def appProcess (Q A : Type) : Process Nat (Q ⊕ Db.Reply A) (Db.Call Q) where
  init := 0
  step n
    | .inl q => (n + 1, [⟨n, q⟩])
    | .inr _ => (n, [])
  recover n := (n, [])

/-- Combined input of a worker running alongside an application on the same database. -/
abbrev AppIn (Q A W R : Type) := In W R ⊕ (Q ⊕ Db.Reply A)

/-- Combined output of a worker running alongside an application on the same database. -/
abbrev AppOut (Q W : Type) := Out W ⊕ Db.Call Q

/-- Worker composed in parallel with an application submitter via `Process.par`. -/
def withApp (Q A : Type) : Process (State × Nat) (AppIn Q A W R) (AppOut Q W) :=
  (process cfg).par (appProcess Q A)

/-- Combine an application `DbM` transaction handler and a worker `Req` handler into one
sum-typed `TxnM` handler for `DbM.Store.outside`. -/
def besideM {S Q A : Type} [Tables S] (app : Q → TxnM S A) (worker : Req → TxnM S (Ans W)) :
    Q ⊕ Req → TxnM S (A ⊕ Ans W)
  | .inl q => .inl <$> app q
  | .inr r => .inr <$> worker r

/-- How the shared `DbM` store sees `withApp`: worker calls take even ids (`2 * id`) and
application calls take odd ids (`2 * id + 1`). -/
def storePort {Q A : Type} :
    DbM.Store.Port (AppIn Q A W R) (AppOut Q W) String (Q ⊕ Req) (A ⊕ Ans W) where
  call
    | .inl (.store c) => some ⟨2 * c.id, .inr c.request⟩
    | .inl (.run ..) => none
    | .inr c => some ⟨2 * c.id + 1, .inl c.request⟩
  reply r :=
    match r.outcome with
    | .ok (.inl a) => .inr (.inr ⟨r.id / 2, .committed a⟩)
    | .ok (.inr a) => .inl (.store ⟨r.id / 2, .committed a⟩)
    | .aborted why =>
      if r.id % 2 == 0 then .inl (.store ⟨r.id / 2, .failed (.aborted why)⟩)
      else .inr (.inr ⟨r.id / 2, .failed (.aborted why)⟩)
    | .failed _ =>
      if r.id % 2 == 0 then .inl (.store ⟨r.id / 2, .failed .unavailable⟩)
      else .inr (.inr ⟨r.id / 2, .failed .unavailable⟩)
    | .unknown _ =>
      if r.id % 2 == 0 then .inl (.store ⟨r.id / 2, .unknown⟩)
      else .inr (.inr ⟨r.id / 2, .unknown⟩)
  replied
    | .inl (.store r) => some ⟨2 * r.id, (resultToOutcome r.result).map .inr⟩
    | .inr (.inr r) => some ⟨2 * r.id + 1, (resultToOutcome r.result).map .inl⟩
    | .inl (.tick ..) | .inl (.ran ..) | .inr (.inl _) => none

/-- How the external adapter sees `withApp`: worker attempts are calls under their run key, and
application requests may carry unsolicited service events (`event`). -/
def runPort {Q A E : Type} (event : Q → Option E := fun _ => none) :
    Rpc.Port (AppIn Q A W R) (AppOut Q W) (Idempotent.Keyed Jobs.Run W) R E where
  called
    | .inl (.run run lease deadline_ms work) =>
      some ⟨attemptNumber run.job lease, deadline_ms, ⟨some run, work⟩⟩
    | .inl (.store _) | .inr _ => none
  replied
    | .inl (.ran id lease reply) => some (attemptNumber id lease, reply)
    | .inl (.tick ..) | .inl (.store _) | .inr _ => none
  notified
    | .inr (.inl q) => event q
    | .inl _ | .inr (.inr _) => none

/-- Inputs sent by clients (clock ticks and application transactions). -/
def isClient {Q A : Type} : AppIn Q A W R → Bool
  | .inl (.tick ..) | .inr (.inl _) => true
  | .inl (.store _) | .inl (.ran ..) | .inr (.inr _) => false

/-- Inputs not sent by the external service (all except attempt replies and webhook events). -/
def isStored {Q A E : Type} (event : Q → Option E) : AppIn Q A W R → Bool
  | .inl (.ran ..) => false
  | .inr (.inl q) => (event q).isNone
  | .inl (.tick ..) | .inl (.store _) | .inr (.inr _) => true

/-- The composed outside of `withApp`: clients (clock + application), the shared `DbM` store
with the application's transactions beside the worker's, and the external service. -/
def world {S' Q A D S E : Type} [Tables S'] [DecidableEq S'] [DecidableEq Q] [DecidableEq A] [DecidableEq W]
    (clients : Outside (AppIn Q A W R) (AppOut Q W) D) (dbcfg : DbM.Store.Config)
    (exec : Q ⊕ Req → TxnM S' (A ⊕ Ans W)) (start : S')
    (svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E)
    (event : Q → Option E := fun _ => none)
    (ctxs : Db.Call (Q ⊕ Req) → List DbM.Store.CallCtx := DbM.Store.ownCtx) :
    Outside (AppIn Q A W R) (AppOut Q W)
      ((D × DbM.Store.State S' String (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S) :=
  (clients.combine (DbM.Store.outside dbcfg exec start storePort ctxs) isClient).combine
    (Rpc.outside (runPort event) svc) (isStored event)

end Lanes.Db.Worker
