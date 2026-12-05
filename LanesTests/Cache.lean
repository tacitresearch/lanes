/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import Lanes.Outside.Cache

/-!
The cache model (`Lanes/Outside/Cache.lean`) in front of a store, read through: a reader gets
the key from the cache, and on a miss reads the store and puts what it read in the cache. A
writer writes the store and then deletes the key. A reader that read the store before the write
and puts its value after the delete leaves the old value for every later reader: the checker
finds it (`lanesCheck`). With a lease the late fill is refused, and every read begun after the update gives
the new value, however the cache evicts. A cache that may answer stale values, as a lagging
replica or a failover does, breaks that too, and the checker finds it.
-/

namespace LanesTests.Cache

open Lanes Lanes.Model

abbrev Request := Lanes.Cache.Request Unit Nat

abbrev Answer := Lanes.Cache.Answer Nat

inductive In where
  | read (i : Fin 2)
  | update
  | reply (call : Nat) (reply : Rpc.Reply Answer)
  | dbReadDone (who : Fin 2) (value : Nat)
  | dbWriteDone
  deriving DecidableEq, Repr, Hashable

inductive Out where
  | cache (c : Rpc.Call Request)
  | dbRead (who : Fin 2)
  | dbWrite (value : Nat)
  | result (i : Fin 2) (v : Nat)
  | updated
  deriving DecidableEq, Repr, Hashable

abbrev TraceItem := Out ⊕ In

def ask (id : Nat) (request : Request) : Out := .cache ⟨id, 1000, request⟩

/-- Per-reader lease token (`Fin 2 → Option Nat`, stored as a pair). -/
structure Tokens where
  r0 : Option Nat := none
  r1 : Option Nat := none
  deriving DecidableEq, Repr, Hashable

def Tokens.get (t : Tokens) : Fin 2 → Option Nat
  | ⟨0, _⟩ => t.r0
  | ⟨1, _⟩ => t.r1

def Tokens.set (t : Tokens) (i : Fin 2) (v : Option Nat) : Tokens :=
  match i with
  | ⟨0, _⟩ => { t with r0 := v }
  | ⟨1, _⟩ => { t with r1 := v }

/-- `lease` off seeds the bug: on a miss the reader sets the key to what it read. -/
def proc (lease : Bool) : Process Tokens In Out where
  init := {}
  step t
    | .read i => (t, [ask (10 * i.val) (if lease then .lease () else .get ())])
    | .update => (t, [.dbWrite 1])
    | .reply call r =>
      if call < 10 then
        match r with
        | .answer (.hit v) => (t, [.result 0 v])
        | .answer (.miss tok) => (t.set 0 tok, [.dbRead 0])
        | _ => (t, [])
      else if call < 20 then
        match r with
        | .answer (.hit v) => (t, [.result 1 v])
        | .answer (.miss tok) => (t.set 1 tok, [.dbRead 1])
        | _ => (t, [])
      else
        match r with
        | .answer .deleted => (t, [.updated])
        | _ => (t, [])
    | .dbReadDone who v =>
      let tok := t.get who
      (t, .result who v ::
        if lease then tok.toList.map fun tk => ask (10 * who.val + 1) (.fill () tk v)
        else [ask (10 * who.val + 1) (.set () v)])
    | .dbWriteDone => (t, [ask 20 (.delete ())])
  recover t := (t, [])

def port : Rpc.Port In Out Request Answer Unit where
  called | .cache c => some c | _ => none
  replied | .reply id r => some (id, r) | _ => none

/-- Async backing store modeled as an `Outside`: reads and writes may interleave arbitrarily. -/
structure DbState where
  value : Nat := 0
  pendingReads : List (Fin 2) := []
  pendingWrites : List Nat := []
  deriving DecidableEq, Repr, Hashable

def dbOutside : Outside In Out DbState where
  init := {}
  allow d
    | .dbReadDone who v =>
      if who ∈ d.pendingReads && v == d.value then
        some { d with pendingReads := d.pendingReads.erase who }
      else none
    | .dbWriteDone =>
      match d.pendingWrites with
      | v :: rest => some { d with value := v, pendingWrites := rest }
      | [] => none
    | _ => none
  observe d
    | .dbRead who => { d with pendingReads := d.pendingReads ++ [who] }
    | .dbWrite v => { d with pendingWrites := d.pendingWrites ++ [v] }
    | _ => d

/-- Who has been asked to read, whether the update was asked for and has been done, the reads
begun after it was done, and whether one of those gave the old value. -/
structure Clients where
  asked : List (Fin 2) := []
  updating : Bool := false
  updated : Bool := false
  late : List (Fin 2) := []
  lateAnswered : Bool := false
  stale : Bool := false
  deriving DecidableEq, Repr, Hashable

def clients : Outside In Out Clients where
  init := {}
  allow d
    | .read i => if i ∈ d.asked then none
      else some { d with asked := i :: d.asked, late := if d.updated then i :: d.late else d.late }
    | .update => if d.updating then none else some { d with updating := true }
    | _ => none
  observe d
    | .updated => { d with updated := true }
    | .result i v =>
      if i ∈ d.late then { d with lateAnswered := true, stale := d.stale || v == 0 } else d
    | _ => d

abbrev Model := Rpc.State (Lanes.Cache.State Unit Nat)

def world (stale : Bool) :=
  (clients.combine dbOutside fun x => x matches .read _ | .update).combine
    (Rpc.outside port (Lanes.Cache.server { stale }))
    fun x => !(x matches .reply ..)

def answers (granted : List Nat) : Request → List Answer
  | .get _ => [.hit 0, .hit 1, .miss none]
  | .lease _ => [.hit 0, .hit 1, .miss none, .miss (some granted.length)]
  | .set .. => [.stored]
  | .fill .. => [.stored, .refused]
  | .delete _ => [.deleted]

def samples (d : (Clients × DbState) × Model) : List In :=
  [.read 0, .read 1, .update]
    ++ d.1.2.pendingReads.map (fun who => .dbReadDone who d.1.2.value)
    ++ (if d.1.2.pendingWrites.isEmpty then [] else [.dbWriteDone])
    ++ d.2.server.core.open_.flatMap fun p =>
      (answers d.2.server.core.granted p.request).map (.reply p.call ∘ .answer)

def check (lease stale : Bool) :=
  let fcfg : Process.FaultConfig := { mayCrash := false, mayReorder := true }
  Check.search ((proc lease).withOutsideModel (world stale) fcfg samples)
    [ .always "a read begun after the update gives the new value" fun w => !w.2.1.1.stale,
      .sometimes "a read begun after the update is answered" (·.2.1.1.lateAnswered) ]

def steps {S L : Type} : Option (Check.Failure S L) → Nat
  | some (.violated _ t) => t.steps.length
  | _ => 0

def call (id : Nat) (r : Request) : TraceItem := .inl (.cache ⟨id, 1000, r⟩)

def answer (id : Nat) (a : Answer) : TraceItem := .inr (.reply id (.answer a))

def model (stale : Bool := false) := Rpc.outside port (Lanes.Cache.server { stale })

/-- The model checks, run by `lanesCheck`. -/
def checks : IO (List (String × Bool)) := do
  let buggy := check false false
  let fixed := check true false
  let failover := check true true
  return [ (s!"cache model: a read-through fill that lands after the invalidation leaves the old value "
        ++ s!"({steps buggy.failure} steps)",
      match buggy.failure with
      | some (.violated "a read begun after the update gives the new value" _) => true
      | _ => false),
    (s!"cache model: with a lease the late fill is refused, whatever is evicted ({fixed.states} states)",
      fixed.ok),
    (s!"cache model: a cache that may answer stale values serves the old one even so "
        ++ s!"({steps failover.failure} steps)",
      match failover.failure with
      | some (.violated "a read begun after the update gives the new value" _) => true
      | _ => false) ]

def tests : List (String × Bool) :=
  [ ("cache model: a get may miss at any time, and hit only what was written",
      (model).allows [call 0 (.set () 3), answer 0 .stored, call 1 (.get ()), answer 1 (.miss none)]
        && (model).allows [call 0 (.set () 3), answer 0 .stored, call 1 (.get ()), answer 1 (.hit 3)]
        && !(model).allows [call 0 (.set () 3), answer 0 .stored, call 1 (.get ()), answer 1 (.hit 4)]),
    ("cache model: a get open while a write lands may see the value before it",
      (model).allows [call 0 (.set () 3), answer 0 .stored, call 1 (.get ()), call 2 (.set () 4),
        answer 2 .stored, answer 1 (.hit 3)]
        && !(model).allows [call 0 (.set () 3), answer 0 .stored, call 2 (.set () 4),
          answer 2 .stored, call 1 (.get ()), answer 1 (.hit 3)]),
    ("cache model: a get open while two writes land may see the first of them",
      (model).allows [call 1 (.get ()), call 0 (.set () 3), answer 0 .stored, call 2 (.set () 4),
        answer 2 .stored, answer 1 (.hit 3)]),
    ("cache model: a fill refused is over, and never lands",
      !(model).allows [call 0 (.lease ()), answer 0 (.miss (some 5)), call 1 (.fill () 5 7),
        answer 1 .refused, call 2 (.get ()), answer 2 (.hit 7)]),
    ("cache model: a get answered is no longer open: the model keeps no call it answered",
      let s := Lanes.Cache.server (K := Unit) (V := Nat) {}
      let get (d : Lanes.Cache.State Unit Nat) (a : Answer) : Option (Lanes.Cache.State Unit Nat) :=
        s.answer (s.receive d ⟨1, 0, .get ()⟩) 1 a
      let stored := s.answer (s.receive s.init ⟨0, 0, .set () 3⟩) 0 .stored
      (get s.init (.miss none)).any (·.core.open_.isEmpty)
        && (stored.bind (get · (.hit 3))).any (·.core.open_.isEmpty)),
    ("cache model: a write whose answer was lost may land later",
      (model).allows [call 0 (.set () 3), .inr (.reply 0 .unknown), call 1 (.get ()),
        answer 1 (.hit 3)]),
    ("cache model: a fill after a delete of its key is refused, and one before it is overwritten",
      !(model).allows [call 0 (.lease ()), answer 0 (.miss (some 5)), call 1 (.delete ()),
          answer 1 .deleted, call 2 (.fill () 5 7), answer 2 .stored]
        && (model).allows [call 0 (.lease ()), answer 0 (.miss (some 5)), call 1 (.delete ()),
          call 2 (.fill () 5 7), answer 2 .stored, answer 1 .deleted, call 3 (.get ()),
          answer 3 (.miss none)]
        && !(model).allows [call 0 (.lease ()), answer 0 (.miss (some 5)), call 1 (.delete ()),
          call 2 (.fill () 5 7), answer 2 .stored, answer 1 .deleted, call 3 (.get ()),
          answer 3 (.hit 7)]),
    ("cache model: each answer is taken only for the requests that give it, a fill's stored only "
        ++ "under its lease",
      let requests : List Request := [.get (), .lease (), .set () 3, .fill () 5 3, .delete ()]
      let answers : List Answer := [.hit 3, .miss none, .miss (some 5), .stored, .refused, .deleted]
      let taken (r : Request) (a : Answer) : Bool :=
        let d : Lanes.Cache.Core Unit Nat := ({} : Lanes.Cache.Core Unit Nat).receive ⟨0, 0, r⟩
        (d.open_.head?.bind (d.answer · a)).isSome
      let leased : Lanes.Cache.Core Unit Nat := { leases := [((), 5)] }
      let leasedFill := (leased.receive ⟨0, 0, .fill () 5 3⟩)
      requests.map (fun r => answers.map (taken r)) ==
          [ [true, true, false, false, false, false],
            [true, true, true, false, false, false],
            [false, false, false, true, false, false],
            [false, false, false, false, true, false],
            [false, false, false, false, false, true] ]
        && (leasedFill.open_.head?.bind (leasedFill.answer · .stored)).isSome),
    ("cache model: a stale cache may answer a value overwritten long ago",
      (model true).allows [call 0 (.set () 3), answer 0 .stored, call 1 (.set () 4),
        answer 1 .stored, call 2 (.get ()), answer 2 (.hit 3)]) ]

end LanesTests.Cache
