/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Bridge
public import Lanes.Check.Dst
public import Lanes.Db.DbMModel

/-!
# Model checking & reproducible DST (with shrinking) for `DbM` handlers

Provides:
- `DbM.checkModel`: exhaustive BFS model checking of a `DbM` handler beside `DbM.Store.outside`
  under configurable faults (`storeFails`, `storeUnknown`, `mayCrash`, `calls_max`).
- `DbM.dst`: reproducible deterministic simulation testing (`Check.dstWithRole`) with trace
  shrinking over a `DbM` handler.
- `DbM.checkWithOutside` and `DbM.dstWithOutside`: exhaustive model checking and reproducible DST
  with shrinking over a `DbM` handler composed with an external `Outside` service (e.g. Stripe /
  S3 / Redis).
-/

@[expose] public section

namespace Lanes.Db.DbM

open Lanes.Model

/-- Inputs to the direct `DbM` checking process (`checkProcess`). -/
inductive CheckIn (E Q A : Type) where
  | request (id : Nat) (q : Q)
  | store (reply : Store.Reply E A)
  deriving DecidableEq, Repr, Hashable

/-- Outputs from the direct `DbM` checking process (`checkProcess`). -/
inductive CheckOut (E Q A : Type) where
  | call (c : Call Q)
  | answered (id : Nat) (outcome : Outcome E A)
  deriving DecidableEq, Repr, Hashable

/-- Stateless forwarding process connecting clients directly to `DbM.Store.outside`. -/
def checkProcess (E Q A : Type) : Process Unit (CheckIn E Q A) (CheckOut E Q A) where
  init := ()
  step _
    | .request id q => ((), [.call ⟨id, q⟩])
    | .store r => ((), [.answered r.id r.outcome])
  recover _ := ((), [])

/-- Store port for `checkProcess`. -/
def checkStorePort (E Q A : Type) : Store.Port (CheckIn E Q A) (CheckOut E Q A) E Q A where
  call
    | .call c => some c
    | .answered .. => none
  reply r := .store r
  replied
    | .store r => some r
    | .request .. => none

/-- Finite client workload driving a `DbM` handler in `DbM.checkModel` / `DbM.dst`. -/
structure Clients (E Q A : Type) where
  toSend : List (Nat × Q)
  answered : List (Nat × Outcome E A) := []
  deriving DecidableEq, Repr, Hashable

instance {E Q A : Type} [DecidableEq E] [DecidableEq Q] [DecidableEq A] :
    BEq (Clients E Q A) := instBEqOfDecidableEq

def Clients.outside {E Q A : Type} [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    (requests : List (Nat × Q)) : Outside (CheckIn E Q A) (CheckOut E Q A) (Clients E Q A) where
  init := { toSend := requests }
  allow c
    | .request n q =>
      if (n, q) ∈ c.toSend then some { c with toSend := c.toSend.erase (n, q) } else none
    | .store _ => none
  observe c
    | .answered n out => { c with answered := c.answered ++ [(n, out)] }
    | .call _ => c

/-- Explicit options for `DbM.checkModel` and `DbM.dst`. -/
structure CheckConfig where
  store : Store.Config := {}
  fault : Process.FaultConfig := {}
  storeFails : Bool := true
  storeUnknown : Bool := true

abbrev CheckDriver (S E Q A : Type) := Clients E Q A × Store.State S E Q A

abbrev CheckWorld (S E Q A : Type) :=
  Process.World Unit (CheckIn E Q A) (CheckOut E Q A) × CheckDriver S E Q A

/-- Every typed database `S` the `DbM` store model currently considers possible in `w`. -/
def CheckWorld.dbs {S E Q A : Type} (w : CheckWorld S E Q A) : List S :=
  w.2.2.worlds.map (·.db)

/-- Client observations recorded in `w`. -/
def CheckWorld.clients {S E Q A : Type} (w : CheckWorld S E Q A) : Clients E Q A :=
  w.2.1

/-- Build the executable `Check.Model` for running `exec : Q → TxnME S E A` beside
`DbM.Store.outside`. -/
def checkExecModel {S E Q A : Type} [Tables S] [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    (exec : Q → TxnME S E A) (start : S) (requests : List (Nat × Q))
    (cfg : CheckConfig := {})
    (ctxs : Call Q → List Store.CallCtx := Store.ownCtx) :
    Check.Model (CheckWorld S E Q A) (Process.Event (CheckIn E Q A) (CheckOut E Q A)) :=
  let outside :=
    (Clients.outside requests).combine
      (Store.outside cfg.store exec start (checkStorePort E Q A) ctxs)
      (fun x => x matches .request ..)
  let samples : CheckDriver S E Q A → List (CheckIn E Q A) := fun d =>
    d.1.toSend.map (fun (n, q) => .request n q)
      ++ Store.samples exec (checkStorePort E Q A) cfg.storeFails cfg.storeUnknown d.2 ctxs
  (checkProcess E Q A).withOutsideModel outside cfg.fault samples

/-- Exhaustively model-check a `DbM` handler beside `DbM.Store.outside` under faults (retries,
aborts, lost commits, crashes). -/
def checkModel {S E Q A : Type} [Tables S]
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    [Hashable S] [Hashable E] [Hashable Q] [Hashable A]
    (exec : Q → TxnME S E A) (start : S) (requests : List (Nat × Q))
    (props : List (Check.Property (CheckWorld S E Q A)))
    (cfg : CheckConfig := {})
    (opts : Check.Options (CheckWorld S E Q A) := {})
    (ctxs : Call Q → List Store.CallCtx := Store.ownCtx) :
    Check.Report (CheckWorld S E Q A) (Process.Event (CheckIn E Q A) (CheckOut E Q A)) :=
  letI : BEq (CheckWorld S E Q A) := instBEqOfDecidableEq
  Check.search (checkExecModel exec start requests cfg ctxs) props opts

/-- Run reproducible DST with automatic trace shrinking (`Check.dstWithRole`) over a `DbM`
handler beside `DbM.Store.outside`. -/
def dst {S E Q A : Type} [Tables S] [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    (exec : Q → TxnME S E A) (start : S) (requests : List (Nat × Q))
    (props : List (Check.Property (CheckWorld S E Q A)))
    (cfg : CheckConfig := {})
    (opts : Check.Dst.Config := {})
    (ctxs : Call Q → List Store.CallCtx := Store.ownCtx) :
    Check.DstReport (CheckWorld S E Q A) (Process.Event (CheckIn E Q A) (CheckOut E Q A)) :=
  Check.dstWithRole (checkExecModel exec start requests cfg ctxs) props Process.Event.role opts

/-! ## Composing a `DbM` process with an external `Outside` service (e.g. Stripe / S3 / Redis) -/

/-- Combined driver state for a `Process` talking to both a `DbM` store (`Store.State`) and an
external `Outside` service of state `D` (such as `Rpc.State Stripe.State`). -/
abbrev OutsideDriver (S E Q A D : Type) := Store.State S E Q A × D

abbrev OutsideWorld (P In Out S E Q A D : Type) :=
  Process.World P In Out × OutsideDriver S E Q A D

def OutsideWorld.dbs {P In Out S E Q A D : Type} (w : OutsideWorld P In Out S E Q A D) : List S :=
  w.2.1.worlds.map (·.db)

def OutsideWorld.service {P In Out S E Q A D : Type} (w : OutsideWorld P In Out S E Q A D) : D :=
  w.2.2

/-- Build the executable `Check.Model` for any `Process P In Out` interacting with both a `DbM`
store (`Store.outside`) and an external `Outside In Out D` service. -/
def execModelWithOutside {P In Out S E Q A D : Type} [Tables S]
    [DecidableEq In] [DecidableEq Out] [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    (proc : Process P In Out) (exec : Q → TxnME S E A) (start : S)
    (storePort : Store.Port In Out E Q A)
    (ext : Outside In Out D)
    (extSamples : OutsideDriver S E Q A D → List In)
    (cfg : CheckConfig := {})
    (ctxs : Call Q → List Store.CallCtx := Store.ownCtx) :
    Check.Model (OutsideWorld P In Out S E Q A D) (Process.Event In Out) :=
  let storeOut := Store.outside cfg.store exec start storePort ctxs
  let combined := storeOut.combine ext (fun x => (storePort.replied x).isSome)
  let samples : OutsideDriver S E Q A D → List In := fun d =>
    Store.samples exec storePort cfg.storeFails cfg.storeUnknown d.1 ctxs ++ extSamples d
  proc.withOutsideModel combined cfg.fault samples

/-- Exhaustive model checking of a `Process` talking to a `DbM` store and an external `Outside`
service. -/
def checkWithOutside {P In Out S E Q A D : Type} [Tables S]
    [DecidableEq P] [DecidableEq In] [DecidableEq Out]
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A] [DecidableEq D]
    [Hashable P] [Hashable In] [Hashable Out]
    [Hashable S] [Hashable E] [Hashable Q] [Hashable A] [Hashable D]
    (proc : Process P In Out) (exec : Q → TxnME S E A) (start : S)
    (storePort : Store.Port In Out E Q A)
    (ext : Outside In Out D)
    (extSamples : OutsideDriver S E Q A D → List In)
    (props : List (Check.Property (OutsideWorld P In Out S E Q A D)))
    (cfg : CheckConfig := {})
    (opts : Check.Options (OutsideWorld P In Out S E Q A D) := {})
    (ctxs : Call Q → List Store.CallCtx := Store.ownCtx) :
    Check.Report (OutsideWorld P In Out S E Q A D) (Process.Event In Out) :=
  letI : BEq (OutsideWorld P In Out S E Q A D) := instBEqOfDecidableEq
  Check.search (execModelWithOutside proc exec start storePort ext extSamples cfg ctxs) props opts

/-- Reproducible DST with automatic trace shrinking (`Check.dstWithRole`) over a `Process`
interacting with both a `DbM` store and an external `Outside` service (e.g. Stripe). -/
def dstWithOutside {P In Out S E Q A D : Type} [Tables S]
    [DecidableEq In] [DecidableEq Out] [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    (proc : Process P In Out) (exec : Q → TxnME S E A) (start : S)
    (storePort : Store.Port In Out E Q A)
    (ext : Outside In Out D)
    (extSamples : OutsideDriver S E Q A D → List In)
    (props : List (Check.Property (OutsideWorld P In Out S E Q A D)))
    (cfg : CheckConfig := {})
    (role : Process.Event In Out → Check.Dst.Role := Process.Event.role)
    (opts : Check.Dst.Config := {})
    (ctxs : Call Q → List Store.CallCtx := Store.ownCtx) :
    Check.DstReport (OutsideWorld P In Out S E Q A D) (Process.Event In Out) :=
  Check.dstWithRole
    (execModelWithOutside proc exec start storePort ext extSamples cfg ctxs)
    props role opts

end Lanes.Db.DbM
