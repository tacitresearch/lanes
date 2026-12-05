/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Dst
public import Lanes.Check.Bridge
public import Lanes.Db.Ids
public import Lanes.Db.WorkerModel

/-! # Model checking and DST wrappers for database handlers and workers -/

@[expose] public section

namespace Lanes.Db

open Lanes.Model

/-- Typed rows of `t` currently present in `db`. -/
def TableOf.rowsOf {α : Type} (t : TableOf α) (db : Db) : List α :=
  (db.rows t.table.name).filterMap t.ofRow

/-- Inputs of the direct handler checking process (`checkProcess`). -/
inductive CheckIn (Q A : Type) where
  | request (id : Nat) (q : Q)
  | store (reply : Db.Reply A)
  deriving DecidableEq, Repr, Hashable

/-- Outputs of the direct handler checking process (`checkProcess`). -/
inductive CheckOut (Q A : Type) where
  | call (c : Db.Call Q)
  | answered (id : Nat) (a : A)
  | failed (id : Nat)
  | unknown (id : Nat)
  deriving DecidableEq, Repr, Hashable

/-- Stateless forwarding process connecting clients directly to `Db.outside` for `Db.checkModel`
and `Db.fuzzModel`. -/
def checkProcess (Q A : Type) : Process Unit (CheckIn Q A) (CheckOut Q A) where
  init := ()
  step _
    | .request id q => ((), [.call ⟨id, q⟩])
    | .store r =>
      let out := match r.result with
        | .committed a => .answered r.id a
        | .failed _ => .failed r.id
        | .unknown => .unknown r.id
      ((), [out])
  recover _ := ((), [])

/-- Store port for `checkProcess`. -/
def checkStorePort (Q A : Type) : Db.Port (CheckIn Q A) (CheckOut Q A) Q A where
  call
    | .call c => some c
    | .answered .. | .failed _ | .unknown _ => none
  reply r := .store r
  replied
    | .store r => some r
    | .request .. => none

/-- The clients driving a handler in `Db.checkModel` / `Db.fuzzModel`: requests still to send,
and answers observed. -/
structure Clients (Q A : Type) where
  toSend : List (Nat × Q)
  answered : List (Nat × A) := []
  deriving DecidableEq, Repr, Hashable

instance {Q A : Type} [DecidableEq Q] [DecidableEq A] : BEq (Clients Q A) :=
  instBEqOfDecidableEq

/-- `Outside` for a finite list of client requests sent in any order to `checkProcess`. -/
def Clients.outside {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (requests : List (Nat × Q)) : Outside (CheckIn Q A) (CheckOut Q A) (Clients Q A) where
  init := { toSend := requests }
  allow c
    | .request n q =>
      if (n, q) ∈ c.toSend then some { c with toSend := c.toSend.erase (n, q) } else none
    | .store _ => none
  observe c
    | .answered n a => { c with answered := c.answered ++ [(n, a)] }
    | .failed _ | .unknown _ | .call _ => c

/-- Explicit options for model checking or DST of a database `Handler`. -/
structure CheckConfig where
  db : Db.Config := {}
  fault : Process.FaultConfig := {}
  storeFails : Bool := true
  storeUnknown : Bool := true

/-- Outside state carried by `Db.checkModel` and `Db.fuzzModel`. -/
abbrev CheckDriver (Q A : Type) := Clients Q A × Db.State Q A

/-- World state for properties checked by `Db.checkModel` and `Db.fuzzModel`. -/
abbrev CheckWorld (Q A : Type) :=
  Process.World Unit (CheckIn Q A) (CheckOut Q A) × CheckDriver Q A

/-- Every database the store's model currently considers possible in `w`. -/
def CheckWorld.dbs {Q A : Type} (w : CheckWorld Q A) : List Db :=
  w.2.2.worlds.map (·.db)

/-- The client observations in `w`. -/
def CheckWorld.clients {Q A : Type} (w : CheckWorld Q A) : Clients Q A :=
  w.2.1

/-- Build the executable `Check.Model` for running `h` via `checkProcess` beside `Db.outside`. -/
def checkExecModel {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (h : Handler Q A) (start : Db) (requests : List (Nat × Q))
    (cfg : CheckConfig := {})
    (ctxs : Call Q → List (Handler.Ctx h.ids) := ownIds h) :
    Check.Model (CheckWorld Q A) (Process.Event (CheckIn Q A) (CheckOut Q A)) :=
  let outside :=
    (Clients.outside requests).combine
      (Db.outside cfg.db h start (checkStorePort Q A) ctxs)
      (fun x => x matches .request ..)
  let samples : CheckDriver Q A → List (CheckIn Q A) := fun d =>
    d.1.toSend.map (fun (n, q) => .request n q)
      ++ Db.samples h (checkStorePort Q A) cfg.storeFails cfg.storeUnknown d.2 ctxs
  (checkProcess Q A).withOutsideModel outside cfg.fault samples

/-- Exhaustively model-check a `Handler` beside the store's model. -/
def checkModel {Q A : Type} [DecidableEq Q] [DecidableEq A] [Hashable Q] [Hashable A]
    (h : Handler Q A) (start : Db) (requests : List (Nat × Q))
    (props : List (Check.Property (CheckWorld Q A)))
    (cfg : CheckConfig := {})
    (opts : Check.Options (CheckWorld Q A) := {})
    (ctxs : Call Q → List (Handler.Ctx h.ids) := ownIds h) :
    Check.Report (CheckWorld Q A) (Process.Event (CheckIn Q A) (CheckOut Q A)) :=
  letI : BEq (CheckWorld Q A) := instBEqOfDecidableEq
  Check.search (checkExecModel h start requests cfg ctxs) props opts

/-- Run `runs` DST walks over the exact same `Handler` + store transition model via
`Check.dstWithRole`. -/
def fuzzModel {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (h : Handler Q A) (start : Db) (requests : List (Nat × Q))
    (props : List (Check.Property (CheckWorld Q A)))
    (cfg : CheckConfig := {})
    (runs : Nat := 1000) (maxSteps : Nat := 200) (firstSeed : Nat := 0)
    (ctxs : Call Q → List (Handler.Ctx h.ids) := ownIds h) :
    Check.DstReport (CheckWorld Q A) (Process.Event (CheckIn Q A) (CheckOut Q A)) :=
  Check.dstWithRole (checkExecModel h start requests cfg ctxs) props Process.Event.role
    { runs, maxSteps, firstSeed }

namespace Worker

/-- Clock ticks, application transactions still to submit, and job attempts observed by the
worker model driver. -/
structure CheckDriver (Q : Type) where
  ticks : List Int64
  toSubmit : List Q
  attempts : List (Int64 × Int64) := []
  deriving DecidableEq, Repr, Hashable

instance {Q : Type} [DecidableEq Q] : BEq (CheckDriver Q) := instBEqOfDecidableEq

def CheckDriver.outside {Q A W R : Type} [DecidableEq Q]
    (ticks : List Int64) (toSubmit : List Q) :
    Outside (AppIn Q A W R) (AppOut Q W) (CheckDriver Q) where
  init := { ticks, toSubmit }
  allow d
    | .inl (.tick t _) => if d.ticks.head? = some t then some { d with ticks := d.ticks.tail } else none
    | .inr (.inl q) => if q ∈ d.toSubmit then some { d with toSubmit := d.toSubmit.erase q } else none
    | .inl (.store _) | .inl (.ran ..) | .inr (.inr _) => none
  observe d
    | .inl (.run run lease _ _) =>
      if (run.job, lease) ∈ d.attempts then d else { d with attempts := d.attempts ++ [(run.job, lease)] }
    | .inl (.store _) | .inr _ => d

/-- Explicit options for model checking or DST of a `Worker`. -/
structure CheckConfig where
  db : Db.Config := {}
  fault : Process.FaultConfig := {}
  storeFails : Bool := true
  storeUnknown : Bool := true

/-- Outside state carried by `Worker.checkModel` and `Worker.fuzzModel`. -/
abbrev CheckState (Q A W S : Type) :=
  (CheckDriver Q × Db.State (Q ⊕ Jobs.Req) (A ⊕ Jobs.Ans W)) × Rpc.State S

/-- World state for properties checked by `Worker.checkModel` and `Worker.fuzzModel`. -/
abbrev CheckWorld (Q A W R S : Type) :=
  Process.World (Worker.State × Nat) (AppIn Q A W R) (AppOut Q W) × CheckState Q A W S

def CheckWorld.workerState {Q A W R S : Type} (w : CheckWorld Q A W R S) : Worker.State :=
  w.1.state.1

def CheckWorld.driver {Q A W R S : Type} (w : CheckWorld Q A W R S) : CheckDriver Q :=
  w.2.1.1

def CheckWorld.store {Q A W R S : Type} (w : CheckWorld Q A W R S) :
    Db.State (Q ⊕ Jobs.Req) (A ⊕ Jobs.Ans W) :=
  w.2.1.2

def CheckWorld.service {Q A W R S : Type} (w : CheckWorld Q A W R S) : Rpc.State S :=
  w.2.2

def CheckWorld.dbs {Q A W R S : Type} (w : CheckWorld Q A W R S) : List Db :=
  w.2.1.2.worlds.map (·.db)

/-- Build the executable `Check.Model` for running `Worker.withApp` beside an application handler,
a jobs queue, and an external RPC server model. -/
def checkExecModel {Q A W R S E : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W]
    [DecidableEq R]
    (wcfg : Worker.Config R) (h : Handler (Q ⊕ Jobs.Req) (A ⊕ Jobs.Ans W)) (start : Db)
    (svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E)
    (ticks : List Int64) (toSubmit : List Q)
    (serviceSamples : CheckState Q A W S → List (AppIn Q A W R))
    (cfg : CheckConfig := {})
    (event : Q → Option E := fun _ => none)
    (ctxs : Db.Call (Q ⊕ Jobs.Req) → List (Handler.Ctx h.ids) := ownIds h) :
    Check.Model (CheckWorld Q A W R S) (Process.Event (AppIn Q A W R) (AppOut Q W)) :=
  let w := Worker.world (CheckDriver.outside ticks toSubmit) cfg.db h start svc event ctxs
  let samples : CheckState Q A W S → List (AppIn Q A W R) := fun d =>
    d.1.1.ticks.head?.toList.map (fun t => .inl (.tick t 1))
      ++ d.1.1.toSubmit.map (fun q => .inr (.inl q))
      ++ Db.samples h Worker.storePort cfg.storeFails cfg.storeUnknown d.1.2 ctxs
      ++ serviceSamples d
  (Worker.withApp wcfg Q A).withOutsideModel w cfg.fault samples

/-- Semantic DST role for `Worker.withApp` events: clock ticks are `.clock`, crashes/restarts are
`.fault`, deliveries/outputs are `.progress`, and other inputs are `.input`. -/
def eventRole {Q A W R : Type} : Process.Event (AppIn Q A W R) (AppOut Q W) → Check.Dst.Role
  | .input (.inl (.tick ..)) => .clock
  | ev => Process.Event.role ev

/-- Exhaustively model-check a `Worker` beside an application handler, the store's model, and
an external RPC service model. -/
def checkModel {Q A W R S E : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W]
    [DecidableEq R] [Hashable Q] [Hashable A] [Hashable W] [Hashable R]
    [BEq S] [Hashable S] [BEq (Rpc.State S)] [Hashable (Rpc.State S)]
    (wcfg : Worker.Config R) (h : Handler (Q ⊕ Jobs.Req) (A ⊕ Jobs.Ans W)) (start : Db)
    (svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E)
    (ticks : List Int64) (toSubmit : List Q)
    (serviceSamples : CheckState Q A W S → List (AppIn Q A W R))
    (props : List (Check.Property (CheckWorld Q A W R S)))
    (cfg : CheckConfig := {})
    (opts : Check.Options (CheckWorld Q A W R S) := {})
    (event : Q → Option E := fun _ => none)
    (ctxs : Db.Call (Q ⊕ Jobs.Req) → List (Handler.Ctx h.ids) := ownIds h) :
    Check.Report (CheckWorld Q A W R S) (Process.Event (AppIn Q A W R) (AppOut Q W)) :=
  letI : BEq (Process.World (Worker.State × Nat) (AppIn Q A W R) (AppOut Q W)) := instBEqOfDecidableEq
  letI : BEq (Db.State (Q ⊕ Jobs.Req) (A ⊕ Jobs.Ans W)) := instBEqOfDecidableEq
  Check.search (checkExecModel wcfg h start svc ticks toSubmit serviceSamples cfg event ctxs) props opts

/-- Run `runs` DST walks over the exact same `Worker` + store + service transition model via
`Check.dstWithRole`. -/
def fuzzModel {Q A W R S E : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W]
    [DecidableEq R]
    (wcfg : Worker.Config R) (h : Handler (Q ⊕ Jobs.Req) (A ⊕ Jobs.Ans W)) (start : Db)
    (svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E)
    (ticks : List Int64) (toSubmit : List Q)
    (serviceSamples : CheckState Q A W S → List (AppIn Q A W R))
    (props : List (Check.Property (CheckWorld Q A W R S)))
    (cfg : CheckConfig := {})
    (runs : Nat := 1000) (maxSteps : Nat := 200) (firstSeed : Nat := 0)
    (event : Q → Option E := fun _ => none)
    (ctxs : Db.Call (Q ⊕ Jobs.Req) → List (Handler.Ctx h.ids) := ownIds h) :
    Check.DstReport (CheckWorld Q A W R S) (Process.Event (AppIn Q A W R) (AppOut Q W)) :=
  Check.dstWithRole
    (checkExecModel wcfg h start svc ticks toSubmit serviceSamples cfg event ctxs)
    props eventRole { runs, maxSteps, firstSeed }

end Worker

end Lanes.Db
