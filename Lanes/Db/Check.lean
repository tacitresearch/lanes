/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.FuzzModel
public import Lanes.Check.System
public import Lanes.Db.Ids
public import Lanes.Db.Relay
public import Lanes.Db.Worker

/-! # Model checking and seeded fuzzing wrappers for database handlers and workers -/

@[expose] public section

namespace Lanes.Db

/-- Typed rows of `t` currently present in `db`. -/
def TableOf.rowsOf {α : Type} (t : TableOf α) (db : Db) : List α :=
  (db.rows t.table.name).filterMap t.ofRow

/-- The clients driving a handler in `Db.checkModel` / `Db.fuzzModel`: requests still to send,
and answers observed from the relay. -/
structure Clients (Q A : Type) where
  toSend : List (Nat × Q)
  answered : List (Nat × A) := []
  deriving DecidableEq, Repr, Hashable

instance {Q A : Type} [DecidableEq Q] [DecidableEq A] : BEq (Clients Q A) :=
  instBEqOfDecidableEq

/-- `Outside` for a finite list of client requests sent in any order to `Relay.system`. -/
def Clients.outside {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (requests : List (Nat × Q)) : Outside (Relay.sig Q A) (Clients Q A) where
  init := { toSend := requests }
  allow c
    | .request n q =>
      if (n, q) ∈ c.toSend then some { c with toSend := c.toSend.erase (n, q) } else none
    | .store _ => none
  observe c
    | .answered n a => { c with answered := c.answered ++ [(n, a)] }
    | .failed _ | .unknown _ | .call _ => c

/-- Explicit options for model checking or fuzzing a database `Handler` (rule 2.5). -/
structure CheckConfig (Q A : Type) [DecidableEq Q] [DecidableEq A] where
  db : Db.Config := {}
  env : EnvModel (Relay.sig Q A) := { mayRestart := true }
  maxRestarts : Nat := 1
  maxCrashes : Nat := 0
  storeFails : Bool := true
  storeUnknown : Bool := true

/-- State carried by the driver of `Db.checkModel` and `Db.fuzzModel`. -/
abbrev CheckDriver (Q A : Type) := Clients Q A × Db.State Q A

/-- World type for properties checked by `Db.checkModel` and `Db.fuzzModel`. -/
abbrev CheckWorld (Q A : Type) [DecidableEq Q] [DecidableEq A] :=
  Lanes.World (Relay.system Q A) (CheckDriver Q A)

/-- Every database the store's model currently considers possible in `w`. -/
def CheckWorld.dbs {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (w : CheckWorld Q A) : List Db :=
  w.driver.2.worlds.map (·.db)

/-- The client observations in `w`. -/
def CheckWorld.clients {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (w : CheckWorld Q A) : Clients Q A :=
  w.driver.1

/-- Build the `Lanes.Scenario` for running `h` behind `Relay.system` beside `Db.outside`. -/
def checkScenario {Q A : Type} [DecidableEq Q] [DecidableEq A] [Hashable Q] [Hashable A]
    (h : Handler Q A) (start : Db) (requests : List (Nat × Q))
    (cfg : CheckConfig Q A := {})
    (ctxs : Call Q → List (Handler.Ctx h.ids) := ownIds h) :
    Lanes.Scenario (Relay.sig Q A) (CheckDriver Q A) :=
  let world :=
    (Clients.outside requests).both
      (Db.outside cfg.db h start (Relay.port Q A) ctxs)
      (fun x => x matches .request ..)
  let samples : CheckDriver Q A → List (Relay.In Q A) := fun d =>
    d.1.toSend.map (fun (n, q) => .request n q)
      ++ Db.samples h (Relay.port Q A) cfg.storeFails cfg.storeUnknown d.2 ctxs
  { env := cfg.env
    driver := world.driver samples
    maxCrashes := cfg.maxCrashes
    maxRestarts := cfg.maxRestarts }

/-- Exhaustively model-check a `Handler` behind `Relay.system` beside the store's model. -/
def checkModel {Q A : Type} [DecidableEq Q] [DecidableEq A] [Repr Q] [Repr A]
    [Hashable Q] [Hashable A]
    (h : Handler Q A) (start : Db) (requests : List (Nat × Q))
    (props : List (Check.Property (CheckWorld Q A)))
    (cfg : CheckConfig Q A := {})
    (opts : Check.Options (CheckWorld Q A) := {})
    (ctxs : Call Q → List (Handler.Ctx h.ids) := ownIds h) :
    Check.Report (CheckWorld Q A) (Event (Relay.sig Q A)) :=
  Check.system (Relay.system Q A) (checkScenario h start requests cfg ctxs) props opts

/-- Run `runs` seeded random walks over the exact same `Handler` + store transition model. -/
def fuzzModel {Q A : Type} [DecidableEq Q] [DecidableEq A] [Repr Q] [Repr A]
    [Hashable Q] [Hashable A]
    (h : Handler Q A) (start : Db) (requests : List (Nat × Q))
    (props : List (Check.Property (CheckWorld Q A)))
    (cfg : CheckConfig Q A := {})
    (runs : Nat := 1000) (maxSteps : Nat := 200) (firstSeed : Nat := 0)
    (ctxs : Call Q → List (Handler.Ctx h.ids) := ownIds h) :
    Check.FuzzReport (CheckWorld Q A) (Event (Relay.sig Q A)) :=
  let sc := checkScenario h start requests cfg ctxs
  let props' : List (Check.Property (Check.Node (Relay.system Q A) sc.env (CheckDriver Q A))) :=
    props.map fun
      | .always name p => .always name fun n => p n.world
      | .sometimes name p => .sometimes name fun n => p n.world
  (Check.fuzzModel (Check.model (Relay.system Q A) sc) props' runs maxSteps firstSeed).map (·.world)

namespace Worker

/-- Clock ticks, application transactions still to submit, and job attempts observed by the
worker model driver. -/
structure CheckDriver (Q : Type) where
  ticks : List Int64
  toSubmit : List Q
  attempts : List (Int64 × Int64) := []
  deriving DecidableEq, Repr, Hashable

instance {Q : Type} [DecidableEq Q] : BEq (CheckDriver Q) := instBEqOfDecidableEq

def CheckDriver.outside {Q A W R : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W]
    [DecidableEq R] (ticks : List Int64) (toSubmit : List Q) :
    Outside (Worker.sig Q A W R) (CheckDriver Q) where
  init := { ticks, toSubmit }
  allow d
    | .tick t _ => if d.ticks.head? = some t then some { d with ticks := d.ticks.tail } else none
    | .submit q => if q ∈ d.toSubmit then some { d with toSubmit := d.toSubmit.erase q } else none
    | _ => none
  observe d
    | .run run lease _ _ =>
      if (run.job, lease) ∈ d.attempts then d else { d with attempts := d.attempts ++ [(run.job, lease)] }
    | _ => d

/-- Explicit options for model checking or fuzzing a `Worker` (rule 2.5). -/
structure CheckConfig (Q A W R : Type) [DecidableEq Q] [DecidableEq A] [DecidableEq W]
    [DecidableEq R] where
  db : Db.Config := {}
  env : EnvModel (Worker.sig Q A W R) := {}
  maxRestarts : Nat := 0
  maxCrashes : Nat := 0
  storeFails : Bool := false
  storeUnknown : Bool := false

/-- State carried by the driver of `Worker.checkModel` and `Worker.fuzzModel`. -/
abbrev CheckState (Q A W S : Type) :=
  (CheckDriver Q × Db.State (Q ⊕ Jobs.Req) (A ⊕ Jobs.Ans W)) × Rpc.State S

/-- World type for properties checked by `Worker.checkModel` and `Worker.fuzzModel`. -/
abbrev CheckWorld (Q A W R S : Type) [DecidableEq Q] [DecidableEq A] [DecidableEq W]
    [DecidableEq R] (wcfg : Worker.Config R) :=
  Lanes.World (Worker.system (Q := Q) (A := A) (W := W) (R := R) wcfg) (CheckState Q A W S)

/-- Build the `Lanes.Scenario` for running a `Worker` beside an application handler, a jobs
queue, and an external RPC server model. -/
def checkScenario {Q A W R S E : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W]
    [DecidableEq R] [Hashable Q] [Hashable A] [Hashable W]
    (h : Handler (Q ⊕ Jobs.Req) (A ⊕ Jobs.Ans W)) (start : Db)
    (svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E)
    (ticks : List Int64) (toSubmit : List Q)
    (serviceSamples : CheckState Q A W S → List (Worker.In Q A W R))
    (cfg : CheckConfig Q A W R := {})
    (event : Q → Option E := fun _ => none)
    (ctxs : Db.Call (Q ⊕ Jobs.Req) → List (Handler.Ctx h.ids) := ownIds h) :
    Lanes.Scenario (Worker.sig Q A W R) (CheckState Q A W S) :=
  let w := Worker.world (CheckDriver.outside ticks toSubmit) cfg.db h start svc event ctxs
  let samples : CheckState Q A W S → List (Worker.In Q A W R) := fun d =>
    d.1.1.ticks.head?.toList.map (.tick · 0)
      ++ d.1.1.toSubmit.map .submit
      ++ Db.samples h Worker.storePort cfg.storeFails cfg.storeUnknown d.1.2 ctxs
      ++ serviceSamples d
  { env := cfg.env
    driver := w.driver samples
    maxCrashes := cfg.maxCrashes
    maxRestarts := cfg.maxRestarts }

/-- Exhaustively model-check a `Worker` beside an application handler, the store's model, and
an external RPC service model. -/
def checkModel {Q A W R S E : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W]
    [DecidableEq R] [Repr Q] [Repr A] [Repr W] [Repr R]
    [Hashable Q] [Hashable A] [Hashable W] [Hashable R]
    [BEq S] [Hashable S] [BEq (Rpc.State S)] [Hashable (Rpc.State S)]
    (wcfg : Worker.Config R) (h : Handler (Q ⊕ Jobs.Req) (A ⊕ Jobs.Ans W)) (start : Db)
    (svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E)
    (ticks : List Int64) (toSubmit : List Q)
    (serviceSamples : CheckState Q A W S → List (Worker.In Q A W R))
    (props : List (Check.Property (CheckWorld Q A W R S wcfg)))
    (cfg : CheckConfig Q A W R := {})
    (opts : Check.Options (CheckWorld Q A W R S wcfg) := {})
    (event : Q → Option E := fun _ => none)
    (ctxs : Db.Call (Q ⊕ Jobs.Req) → List (Handler.Ctx h.ids) := ownIds h) :
    Check.Report (CheckWorld Q A W R S wcfg) (Event (Worker.sig Q A W R)) :=
  letI : (Worker.sig Q A W R).Inspect := {}
  letI : (Worker.system (Q := Q) (A := A) (W := W) (R := R) wcfg).Inspect := {}
  Check.system (Worker.system wcfg)
    (checkScenario h start svc ticks toSubmit serviceSamples cfg event ctxs) props opts

/-- Run `runs` seeded random walks over the exact same `Worker` + store + service transition model. -/
def fuzzModel {Q A W R S E : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W]
    [DecidableEq R] [Repr Q] [Repr A] [Repr W] [Repr R]
    [Hashable Q] [Hashable A] [Hashable W] [Hashable R]
    [BEq S] [Hashable S] [BEq (Rpc.State S)] [Hashable (Rpc.State S)]
    (wcfg : Worker.Config R) (h : Handler (Q ⊕ Jobs.Req) (A ⊕ Jobs.Ans W)) (start : Db)
    (svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E)
    (ticks : List Int64) (toSubmit : List Q)
    (serviceSamples : CheckState Q A W S → List (Worker.In Q A W R))
    (props : List (Check.Property (CheckWorld Q A W R S wcfg)))
    (cfg : CheckConfig Q A W R := {})
    (runs : Nat := 1000) (maxSteps : Nat := 200) (firstSeed : Nat := 0)
    (event : Q → Option E := fun _ => none)
    (ctxs : Db.Call (Q ⊕ Jobs.Req) → List (Handler.Ctx h.ids) := ownIds h) :
    Check.FuzzReport (CheckWorld Q A W R S wcfg) (Event (Worker.sig Q A W R)) :=
  let sc := checkScenario h start svc ticks toSubmit serviceSamples cfg event ctxs
  let props' : List (Check.Property (Check.Node (Worker.system wcfg) sc.env (CheckState Q A W S))) :=
    props.map fun
      | .always name p => .always name fun n => p n.world
      | .sometimes name p => .sometimes name fun n => p n.world
  (Check.fuzzModel (Check.model (Worker.system wcfg) sc) props' runs maxSteps firstSeed).map (·.world)

end Worker

end Lanes.Db
