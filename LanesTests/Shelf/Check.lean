/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import Lanes.Db.Check
import LanesTests.Shelf.Files

/-!
The model check of the shelf beside the store's model, run on the shelf and on the shelf with a
seeded bug.
-/

namespace LanesTests.Shelf

open Lanes _root_.Shelf

/-- The members' browsers: the requests still to send, each with the requests whose answers it
waits for, and what the relay answered. -/
structure Browsers where
  toSend : List (Nat × Request × List Nat)
  answered : List (Nat × Answer) := []
  deriving DecidableEq, Hashable

instance : BEq Browsers := instBEqOfDecidableEq

def browsers (requests : List (Nat × Request × List Nat)) :
    Lanes.Model.Outside (Db.CheckIn Request Answer) (Db.CheckOut Request Answer) Browsers where
  init := { toSend := requests }
  allow d
    | .request n r => match d.toSend.find? (·.1 == n) with
      | some (_, r', waits) =>
        if r' == r && waits.all (fun w => d.answered.any (·.1 == w)) then
          some { d with toSend := d.toSend.filter (·.1 != n) }
        else none
      | none => none
    | .store _ => none
  observe d
    | .answered n a => { d with answered := d.answered ++ [(n, a)] }
    | _ => d

abbrev D := Browsers × Db.State Request Answer

def uploadsOf (db : Db.Db) : List Upload := (db.rows uploads.table.name).filterMap uploads.ofRow

def holds (db : Db.Db) (who : Member) (file : Int64) : Bool :=
  (uploadsOf db).any fun u => u.owner == who && u.id == file

/-- Whether the first upload was begun under the id the later requests name. -/
def begun (d : Browsers) : Bool := d.answered.contains (1, .form "alice" 0 0)

def requests : List (Nat × Request × List Nat) :=
  [(1, .begin "alice" 0, []), (2, .seen "alice" 0 (some 5), [1]), (3, .delete "bob" 0, [1]),
    (4, .delete "alice" 0, [2]), (5, .begin "alice" 0, [1])]

/-- The seeded bug: a delete takes the file off whoever asks. -/
def buggy (config : Config) : Db.Handler Request Answer where
  ids := 1
  txnAt c
    | .delete _ file => do
      match (← (onShelf config).txn).find? (·.id == file) with
      | some u =>
        let _ ← uploads.delete [.text u.owner, .int file]
        return .deleted file
      | none => return .refused file
    | r => (handler config).txnAt c r

/-- A call is given the id 0 or the id 1: two uploads may be given two ids, or the same one. -/
def report (handler : Config → Db.Handler Request Answer) :=
  let port := Db.checkStorePort Request Answer
  let ctxs := fun (_ : Db.Call Request) => [0, 1].map fun id => Db.Ids.context {} id (handler { maxFiles := 1 }).ids
  let world := (browsers requests).combine
    (Db.outside {} (handler { maxFiles := 1 }) (Db.Db.empty schema) port ctxs)
    fun x => x matches .request ..
  let samples := fun (d : D) =>
    d.1.toSend.map (fun (n, r, _) => Db.CheckIn.request n r)
      ++ Db.samples (handler { maxFiles := 1 }) port false false d.2 ctxs
  let fcfg : Lanes.Model.Process.FaultConfig := { mayCrash := false }
  Check.search ((Db.checkProcess Request Answer).withOutsideModel world fcfg samples)
    [ .always "the shelf holds at most one upload" fun w =>
        w.2.2.worlds.all fun world => (uploadsOf world.db).length ≤ 1,
      .sometimes "the shelf is full" fun w => w.2.1.answered.any (·.2 == .full),
      .sometimes "a file is listed" fun w =>
        w.2.2.worlds.any fun world => (uploadsOf world.db).any (·.size.isSome),
      .always "only its uploader deletes a file" fun w =>
        w.2.2.worlds.all fun world => holds world.db "alice" 0 || !begun w.2.1
          || !w.2.1.toSend.contains (4, .delete "alice" 0, [2]),
      .sometimes "a file is deleted" fun w =>
        w.2.2.worlds.any fun world => begun w.2.1 && !holds world.db "alice" 0 ]
    {}

end LanesTests.Shelf
