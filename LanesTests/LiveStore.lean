/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! The store's side of live routes on `Memory.Database`: a live `DbM` query answered with its
version and spans (`watchQuery`), a read of a table not named live refused, and each commit that
changed something announced to listeners in order, or `lost` to one left behind. -/

namespace LanesTests.LiveStore

open Lanes Lanes.Db Std.Async

lanes_data structure NoteRow where
  id : Int64
  body : String
  deriving DecidableEq, Repr
  table notes key id

lanes_data structure SecretRow where
  id : Int64
  body : String
  deriving DecidableEq, Repr
  table secrets key id

lanes_data schema LiveDb where
  notes
  secrets

def readQ (id : Int64) : QueryM LiveDb String (Option NoteRow) := LiveDb.notesRef.get id
def peekQ (id : Int64) : QueryM LiveDb String (Option SecretRow) := LiveDb.secretsRef.get id

def writeTxn (id : Int64) (body : String) : TxnM LiveDb String Unit :=
  discard <| LiveDb.notesRef.upsert { id, body }

def within (ms : Nat) (p : IO Bool) : IO Bool := do
  for _ in [0:ms / 10] do
    if ← p then return true
    IO.sleep 10
  p

def live : IO (List (String × Bool)) := do
  let store ← Memory.Database.new (begin := some ⟨0, by decide⟩) (listeners_max := 1)
  let .ok () ← store.declareSchema LiveDb.schema
    | return [("live store: declares schema", false)]
  let liveTables := [notes.table.name]
  let ann := store.announcements
  let heard ← IO.mkRef (#[] : Array Heard)
  let stop ← ann.listen fun h => heard.modify (·.push h)
  discard <| ((store.store _ _ liveTables).txn "write" (← Moment.read) (writeTxn 1 "a")).block
  let first ← ((store.store _ _ liveTables).watch "watch" (← Moment.read) (readQ 1)).block
  discard <| ((store.store _ _ liveTables).txn "write" (← Moment.read) (writeTxn 2 "b")).block
  discard <| ((store.store _ _ liveTables).txn "write" (← Moment.read) (writeTxn 2 "b")).block
  discard <| ((store.store _ _).query "read" (← Moment.read) (readQ 1)).block
  let second ← ((store.store _ _ liveTables).watch "watch" (← Moment.read) (readQ 1)).block
  let peeked ← ((store.store _ _ liveTables).watch "watch" (← Moment.read) (peekQ 1)).block
  let got ← within 2000 do return (← heard.get).size ≥ 4
  stop
  let hs ← heard.get
  let late ← IO.mkRef (#[] : Array Heard)
  for k in [0:store.heard_max + 2] do
    discard <| ((store.store _ _ liveTables).txn "write" (← Moment.read) (writeTxn 3 s!"{k}")).block
  let stop2 ← ann.listen fun h => late.modify (·.push h)
  stop2
  let slow ← IO.mkRef (#[] : Array Heard)
  let entered ← IO.Promise.new
  let release ← IO.Promise.new
  let stop3 ← ann.listen fun h => do
    slow.modify (·.push h)
    if (← slow.get).size == 2 then
      entered.resolve ()
      discard <| IO.wait release.result?
  discard <| ((store.store _ _ liveTables).txn "write" (← Moment.read) (writeTxn 4 "first")).block
  let entered ← within 5000 entered.isResolved
  for k in [0:store.heard_max + 10] do
    discard <| ((store.store _ _ liveTables).txn "write" (← Moment.read) (writeTxn 4 s!"{k}")).block
  release.resolve ()
  let behind ← within 5000 do return (← slow.get).toList.drop 1 |>.any (· matches .lost _)
  let past ← (ann.listen fun _ => pure ()).toBaseIO
  stop3
  let base ← store.liveBase
  return [
    ("live store: a live query is answered with the version of the commits before it and the spans it read",
      match first, second with
      | .ok (a, v, spans), .ok (b, w, _) =>
        a == some { id := 1, body := "a" } && b == a && v == Version.ofCount (base + 1) && w == Version.ofCount (base + 3)
          && spans == [.key "notes" [.int 1]]
      | _, _ => false),
    ("live store: a live query that reads a table not named live fails",
      peeked matches .failed _),
    ("live store: a listener hears lost with the version now, then each commit that changed something, "
      ++ "in order with its changes, and no query",
      got && hs.toList.take 4 ==
        [.lost (Version.ofCount (base + 0)),
         .commit (Version.ofCount (base + 1)) [Change.ofRow notes.table [.int 1, .text "a"], Change.ofKey notes.table [.int 1]],
         .commit (Version.ofCount (base + 2)) [Change.ofRow notes.table [.int 2, .text "b"], Change.ofKey notes.table [.int 2]],
         .commit (Version.ofCount (base + 3)) [Change.ofRow notes.table [.int 2, .text "b"], Change.ofRow notes.table [.int 2, .text "b"]]]),
    ("live store: a listener starts from the version now",
      (← late.get).toList.take 1 == [.lost (Version.ofCount (base + 3 + store.heard_max + 2))]),
    ("live store: a listener hears a commit within 5 s of it", entered),
    ("live store: a listener left more than heard_max commits behind hears lost", behind),
    ("live store: a listener stopped makes room for another, and one past listeners_max is refused",
      match past with | .error _ => true | .ok _ => false)]

end LanesTests.LiveStore
