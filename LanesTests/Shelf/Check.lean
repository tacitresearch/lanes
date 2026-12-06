/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import Lanes.Db.DbMCheck
import LanesTests.Shelf.Files

/-!
The model check of the shelf beside `DbM.Store.outside` (`DbM.checkWithOutside`), run on the shelf
and on the shelf with a seeded bug.
-/

namespace LanesTests.Shelf

open Lanes Lanes.Db Lanes.Db.DbM _root_.Shelf

/-- The members' browsers: the requests still to send, each with the requests whose answers it
waits for, and what the relay answered. -/
structure Browsers where
  toSend : List (Nat × Request × List Nat)
  answered : List (Nat × Db.Outcome String Answer) := []
  deriving DecidableEq, Hashable

instance : BEq Browsers := instBEqOfDecidableEq

abbrev ShelfIn := DbM.CheckIn String Request Answer
abbrev ShelfOut := DbM.CheckOut String Request Answer

def browsers (requests : List (Nat × Request × List Nat)) :
    Lanes.Model.Outside ShelfIn ShelfOut Browsers where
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
    | .answered n out => { d with answered := d.answered ++ [(n, out)] }
    | .call _ => d

def holds (db : ShelfDb) (who : Member) (file : Int64) : Bool :=
  (db.uploads.get (who, file)).isSome

/-- Whether the first upload was begun under the id the later requests name. -/
def begun (d : Browsers) : Bool := d.answered.contains (1, .ok (.form "alice" 0 0))

def requests : List (Nat × Request × List Nat) :=
  [(1, .begin "alice" 0, []), (2, .seen "alice" 0 (some 5), [1]), (3, .delete "bob" 0, [1]),
    (4, .delete "alice" 0, [2]), (5, .begin "alice" 0, [1])]

/-- The seeded bug: a delete takes the file off whoever asks. -/
def buggy (config : Config) : Request → ShelfTxn Answer
  | .delete _ file => do
    match (← DbM.liftQuery (onShelf config)).find? (·.id == file) with
    | some u =>
      let _ ← ShelfDb.uploadsRef.delete (u.owner, file)
      return .deleted file
    | none => return .refused file
  | r => exec config r

/-- A call is given the base id 0 or 1: two uploads may be given two ids, or the same one. -/
def report (handler : Config → Request → ShelfTxn Answer) :=
  let cfg : DbM.CheckConfig :=
    { fault := { mayCrash := false }, storeFails := false, storeUnknown := false }
  let ctxs : Db.Call Request → List DbM.Store.CallCtx
    | ⟨_, .begin ..⟩ => ([0, 1] : List Int64).map fun id => { baseId := id }
    | _ => [{}]
  let extSamples : DbM.OutsideDriver ShelfDb String Request Answer Browsers → List ShelfIn :=
    fun d => d.2.toSend.map fun (n, r, _) => .request n r
  DbM.checkWithOutside (DbM.checkProcess String Request Answer)
    (handler { maxFiles := 1 }) ShelfDb.empty
    (DbM.checkStorePort String Request Answer) (browsers requests) extSamples
    [ .always "the shelf holds at most one upload" fun w =>
        w.dbs.all fun db => db.uploads.size ≤ 1,
      .sometimes "the shelf is full" fun w =>
        w.service.answered.any (·.2 == .ok .full),
      .sometimes "a file is listed" fun w =>
        w.dbs.any fun db => db.uploads.rows.any (·.size.isSome),
      .always "only its uploader deletes a file" fun w =>
        w.dbs.all fun db => holds db "alice" 0 || !begun w.service
          || !w.service.toSend.contains (4, .delete "alice" 0, [2]),
      .sometimes "a file is deleted" fun w =>
        w.dbs.any fun db => begun w.service && !holds db "alice" 0 ]
    cfg {} ctxs

end LanesTests.Shelf
