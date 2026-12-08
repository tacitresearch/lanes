/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import LanesTests.Shelf.Files

/-! The shelf in `Check.Service.model`, each request sent when the one it waits for is answered, and the shelf with a seeded bug. -/

namespace LanesTests.Shelf

open Lanes Lanes.Db Lanes.Check _root_.Shelf

abbrev St := Service.State (Nat × Request) ShelfDb Unit (Db.Outcome String Answer) Unit

instance : BEq St := instBEqOfDecidableEq

def holds (db : ShelfDb) (who : Member) (file : Int64) : Bool :=
  (db.uploads.get (who, file)).isSome

/-- Whether the first upload was begun under the id the later requests name. -/
def begun (s : St) : Bool := s.results.contains ((1, .begin "alice" 0), .ok (.form "alice" 0 0))

/-- The requests sent once request `n` is answered. -/
def after : Nat → List (Nat × Request)
  | 1 => [(2, .seen "alice" 0 (some 5)), (3, .delete "bob" 0), (5, .begin "alice" 0)]
  | 2 => [(4, .delete "alice" 0)]
  | _ => []

/-- The seeded bug: a delete takes the file off whoever asks. -/
def buggy (config : Config) : Request → ShelfTxn Answer
  | .delete _ file => do
    match (← DbM.liftQuery (onShelf config)).find? (·.id == file) with
    | some u =>
      let _ ← ShelfDb.uploadsRef.delete (u.owner, file)
      return .deleted file
    | none => return .refused file
  | r => exec config r

def report (handler : Config → Request → ShelfTxn Answer) :=
  let app : Service.Setup (Nat × Request) ShelfDb String Unit Unit (Db.Outcome String Answer) Unit Empty :=
    { Service.transactions (handler { maxFiles := 1 } ·.2) ShelfDb.empty [(1, .begin "alice" 0)] with
      follow := fun x _ => after x.1
      firstId := 0 }
  Check.search (Service.model app)
    [ .always "the shelf holds at most one upload" fun s => s.db.uploads.size ≤ 1,
      .sometimes "the shelf is full" fun s => s.results.any (·.2 == .ok .full),
      .sometimes "a file is listed" fun s => s.db.uploads.rows.any (·.size.isSome),
      .always "only its uploader deletes a file" fun s =>
        holds s.db "alice" 0 || !begun s || s.results.any (·.1.1 == 2),
      .sometimes "a file is deleted" fun s => begun s && !holds s.db "alice" 0 ]

end LanesTests.Shelf
