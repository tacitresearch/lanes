/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! The store's side of live routes on the store in memory: a live query answered with its version and spans, a read of a table not named live refused, and each commit that changed something announced to listeners in order, or `lost` to one left behind. -/

namespace LanesTests.LiveStore

open Lanes Lanes.Db Std.Async

def notes : TableOf (Int64 × String) where
  table := { name := "notes", key := 1, columns := [{ name := "id", ty := .int }, { name := "body", ty := .text }] }
  toRow p := [.int p.1, .text p.2]
  ofRow | [.int i, .text b] => some (i, b) | _ => none
  ofRow_toRow _ := rfl

def secrets : TableOf (Int64 × String) := { notes with table := { notes.table with name := "secrets" } }

inductive Req where
  | write (id : Int64) (body : String)
  | hide (id : Int64)
  | read (id : Int64)
  | peek (id : Int64)
  | look (id : Int64)

def readQ (id : Int64) : Query (Option (Int64 × String)) := notes.query.get [.int id]

def peekQ (id : Int64) : Query (Option (Int64 × String)) := secrets.query.get [.int id]

def handler : Handler Req (Option (Int64 × String)) where
  txn
    | .write id body => do discard <| notes.upsert (id, body); return none
    | .hide id => do discard <| secrets.upsert (id, "x"); return none
    | .read id => (readQ id).txn
    | .peek id => (peekQ id).txn
    | .look id => (readQ id).txn

def program : Program Req (Option (Int64 × String)) :=
  { schema := [notes.table, secrets.table], handler
    queries := fun
      | .read id => some ⟨readQ id, fun _ => rfl⟩
      | .peek id => some ⟨peekQ id, fun _ => rfl⟩
      | .look id => some ⟨readQ id, fun _ => rfl⟩
      | .write .. | .hide _ => none
    live := fun | .read _ | .peek _ => true | .write .. | .hide _ | .look _ => false
    liveTables := ["notes"] }

def within (ms : Nat) (p : IO Bool) : IO Bool := do
  for _ in [0:ms / 10] do
    if ← p then return true
    IO.sleep 10
  p

def live : IO (List (String × Bool)) := do
  let store ← Memory.Database.new (begin := some ⟨0, by decide⟩) (listeners_max := 1)
  let .ok calls ← (Store.start store program).block | return [("live store: the program starts", false)]
  let some watch := calls.watch | return [("live store: the store in memory watches", false)]
  let some ann := Store.announcements store | return [("live store: the store in memory announces", false)]
  let heard ← IO.mkRef (#[] : Array Heard)
  let stop ← ann.listen fun h => heard.modify (·.push h)
  discard <| (calls.call (.write 1 "a")).block
  let first ← (watch (.read 1)).block
  discard <| (calls.call (.write 2 "b")).block
  discard <| (calls.call (.write 2 "b")).block
  discard <| (calls.call (.read 1)).block
  let second ← (watch (.read 1)).block
  let peeked ← (watch (.peek 1)).block
  let got ← within 2000 do return (← heard.get).size ≥ 4
  stop
  let hs ← heard.get
  let late ← IO.mkRef (#[] : Array Heard)
  for k in [0:store.heard_max + 2] do discard <| (calls.call (.write 3 s!"{k}")).block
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
  discard <| (calls.call (.write 4 "first")).block
  discard <| IO.wait entered.result?
  for k in [0:store.heard_max + 10] do discard <| (calls.call (.write 4 s!"{k}")).block
  release.resolve ()
  let behind ← within 5000 do return (← slow.get).toList.drop 1 |>.any (· matches .lost _)
  let past ← (ann.listen fun _ => pure ()).toBaseIO
  stop3
  let unwatched ← (watch (.look 1)).block
  return [
    ("live store: a live query is answered with the version of the commits before it and the spans it read",
      match first, second with
      | .committed (a, v, spans), .committed (b, w, _) =>
        a == some (1, "a") && b == a && v == Version.ofCount 1 && w == Version.ofCount 3
          && spans == [.key "notes" [.int 1]]
      | _, _ => false),
    ("live store: a live query that reads a table the program does not name live fails",
      match peeked with | .failed (.aborted _) => true | _ => false),
    ("live store: a listener hears lost with the version now, then each commit that changed something, "
      ++ "in order with its changes, and no query",
      got && hs.toList.take 4 ==
        [.lost (Version.ofCount 0), .commit (Version.ofCount 1) [Change.ofRow notes.table [.int 1, .text "a"], Change.ofKey notes.table [.int 1]],
         .commit (Version.ofCount 2) [Change.ofRow notes.table [.int 2, .text "b"], Change.ofKey notes.table [.int 2]],
         .commit (Version.ofCount 3) [Change.ofRow notes.table [.int 2, .text "b"], Change.ofRow notes.table [.int 2, .text "b"]]]),
    ("live store: a listener starts from the version now",
      (← late.get).toList.take 1 == [.lost (Version.ofCount (3 + store.heard_max + 2))]),
    ("live store: a listener left more than heard_max commits behind hears lost", behind),
    ("live store: a listener stopped makes room for another, and one past listeners_max is refused",
      match past with | .error _ => true | .ok _ => false),
    ("live store: a query its program does not name live is not watched",
      match unwatched with | .failed (.aborted _) => true | _ => false)]

end LanesTests.LiveStore
