/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
The model check of the relay (`Lanes/Db/Relay.lean`) beside the store's model: two requests in
either order, one of them a transaction that aborts. Messages are lost, the store fails calls
and loses answers, the actor crashes once and the process restarts once. The driver remembers
every reply the store gave and every output the relay handed over, so each claim of
`Lanes/Db/RelaySound.lean` is judged against them.
-/

namespace Tests.Relay

open Lanes Lanes.Db

abbrev Q := Bool
abbrev A := Nat

/-- `true` commits, `false` aborts. -/
def handler : Handler Q A where
  txn
    | true => pure 7
    | false => .abort "refused"

def requests : List (Nat × Q) := [(1, true), (2, false)]

structure Seen where
  toSend : List (Nat × Q) := requests
  replies : List (Reply A) := []
  calls : List (Call Q) := []
  answered : List (Nat × A) := []
  failed : List Nat := []
  unknown : List Nat := []
  deriving DecidableEq, Hashable

instance : BEq Seen := instBEqOfDecidableEq

abbrev D := Seen × Db.State Q A

def store := Db.outside {} handler (Db.Db.empty []) (Relay.port Q A)

/-- The client and the store, with what the relay was told and what it handed over. -/
def world : Outside (Relay.sig Q A) D where
  init := ({}, store.init)
  allow d
    | .request id q =>
      if (id, q) ∈ d.1.toSend then some ({ d.1 with toSend := d.1.toSend.erase (id, q) }, d.2)
      else none
    | .store r =>
      (store.allow d.2 (.store r)).map fun s => ({ d.1 with replies := d.1.replies ++ [r] }, s)
  observe d out :=
    (match out with
      | .call c => { d.1 with calls := d.1.calls ++ [c] }
      | .answered id a => { d.1 with answered := d.1.answered ++ [(id, a)] }
      | .failed id => { d.1 with failed := d.1.failed ++ [id] }
      | .unknown id => { d.1 with unknown := d.1.unknown ++ [id] },
     store.observe d.2 out)

def samples (d : D) : List (Relay.In Q A) :=
  d.1.toSend.map (fun (id, q) => .request id q) ++ Db.samples handler (Relay.port Q A) true true d.2

def env : EnvModel (Relay.sig Q A) where
  link _ _ := { ordered := false, lossy := true }
  mayCrash _ := true
  mayRestart := true

def report :=
  Check.system (Relay.system Q A)
    { env, driver := world.driver samples, maxCrashes := 1, maxRestarts := 1 }
    [ .always "a call is a request's, under its id" fun w =>
        w.driver.1.calls.all fun c => requests.contains (c.id, c.request),
      .always "an answer is a committed reply's, under its id" fun w =>
        w.driver.1.answered.all fun (id, a) => w.driver.1.replies.contains ⟨id, .committed a⟩,
      .always "a failure is of a reply that failed" fun w =>
        w.driver.1.failed.all fun id =>
          w.driver.1.replies.any fun r => r.id == id && r.result matches .failed _,
      .always "an unknown is of a reply whose result is not known" fun w =>
        w.driver.1.unknown.all fun id => w.driver.1.replies.contains ⟨id, .unknown⟩,
      .always "a request that aborts is never answered" fun w =>
        w.driver.1.answered.all (·.1 != 2),
      .sometimes "the request that commits is answered" fun w =>
        w.driver.1.answered.contains (1, 7),
      .sometimes "a request fails" fun w => w.driver.1.failed.contains 2,
      .sometimes "an answer the store lost is handed over as unknown" fun w =>
        w.driver.1.unknown.contains 1 ]
    {}

def tests : List (String × Bool) :=
  [ ("relay: beside the store's model, every output is the relay of an input", report.ok),
    ("relay: the check is not vacuous: an answer, a failure and a lost answer are reached",
      report.witnesses.length == 3) ]

end Tests.Relay
