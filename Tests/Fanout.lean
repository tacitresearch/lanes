/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! The hub run over a feed in the store in memory (`Db.Fanout`): events written by the application's calls reach the connections in order, woken by the store's hint, behind ones from the rows, a slow one closed and one too far behind told to start again. -/

namespace Tests.Fanout

open Lanes Lanes.Db Std.Async

def feed : Feed String := { name := "events", payload := Jobs.Payload.text }

def app : Handler String Unit := { ids := 1, txnAt := fun c body => feed.publish (c.id 0) body }

def program : Program (String ⊕ Feed.Op) (Unit ⊕ Feed.Answer String) :=
  { schema := feed.tables, handler := Jobs.beside app feed.handler
    queries := Jobs.besideQueries (fun _ => none) feed.queries }

def cfg : Hub.Config := { batch_max := 2, queue_max := 2, replay_max := 6, patience_wakes := 2 }

/-- Until `p` holds, at most `ms`; how long it took, or none. -/
def within (ms : Nat) (p : IO Bool) : IO (Option Nat) := do
  let t ← IO.monoMsNow
  for _ in [0:ms / 10] do
    if ← p then return some ((← IO.monoMsNow) - t)
    IO.sleep 10
  return none

def live : IO (List (String × Bool)) := do
  let db ← Memory.Database.new
  let .ok calls ← (db.start program).block | return [("fanout: the program starts", false)]
  let sent ← IO.mkRef ([] : List (Nat × Nat))
  let closed ← IO.mkRef ([] : List Nat)
  let resynced ← IO.mkRef ([] : List Nat)
  let fanout ← IO.mkRef (none : Option (Fanout Nat String))
  let reads ← IO.mkRef 0
  let read := fun (a : Feed.Ask) => do reads.modify (· + 1); Fanout.reads feed calls rfl (fun _ => rfl) a
  let sequence := Fanout.sequencer feed calls rfl (fun _ => rfl) 2
  let transport : Delivery Nat String := {
    send := fun c i => do
      if c == 9 then throw (IO.userError "the transport of 9 is gone")
      sent.modify (· ++ [(c, i.seq)])
      unless c == 3 do
        if let some fo ← fanout.get then discard <| fo.pull c
    close := fun c => closed.modify (· ++ [c])
    resync := fun c => resynced.modify (· ++ [c]) }
  let fo ← Fanout.start cfg 64 read sequence transport db.written.wait 2000
  fanout.set (some fo)
  let got := fun (c : Nat) => do return (← sent.get).filterMap fun (d, s) => if d == c then some s else none
  discard <| fo.connect 0 0
  discard <| fo.connect 1 0
  let headBefore ← fo.head
  for body in ["a", "b", "c"] do discard <| (calls.call (.inl body)).block
  let woken ← within 1500 do return (← got 0) == [1, 2, 3] && (← got 1) == [1, 2, 3]
  let headAfter ← fo.head
  for body in ["d", "e"] do discard <| (calls.call (.inl body)).block
  discard <| fo.connect 2 2
  let caught ← within 3000 do return (← got 2) == [3, 4, 5]
  discard <| fo.connect 3 5
  for body in ["f", "g", "h", "i"] do discard <| (calls.call (.inl body)).block
  let slow ← within 3000 do return (← closed.get).contains 3
  discard <| fo.connect 4 0
  let far ← within 3000 do return (← resynced.get).contains 4
  closed.set []
  discard <| fo.connect 5 8
  let live5 ← within 3000 do return (← got 5).contains 9
  discard <| fo.connect 9 8
  let thrown ← within 3000 do return [0, 1, 2, 5].all (← closed.get).contains
  discard <| fo.connect 6 9
  discard <| (calls.call (.inl "j")).block
  let afterThrow ← within 3000 do return (← got 6) == [10]
  let forgotten := !(← got 0).contains 10 && (← got 5) == [9]
  IO.sleep 300
  let before ← reads.get
  IO.sleep 1000
  let idle := (← reads.get) - before
  fo.stop
  return [
    ("fanout: events written reach every connection in order, woken by the store's hint before "
      ++ "the timer", woken.isSome),
    (s!"fanout: its head is 0 with nothing written, and the last sequence its hub read once three events are delivered ({headBefore}, {headAfter})",
      headBefore == 0 && headAfter == 3),
    ("fanout: a connection behind is given what it lacks from the rows, then the rest",
      caught.isSome),
    ("fanout: a connection whose transport takes nothing is closed past queue_max", slow.isSome),
    ("fanout: a client more than replay_max behind is told to start again", far.isSome),
    ("fanout: a delivery that throws closes every connection, and the hub serves again from empty",
      live5.isSome && thrown.isSome && afterThrow.isSome && forgotten),
    (s!"fanout: with nothing written the hub reads only at its timer ({idle} reads in a second)",
      idle ≤ 2) ]

/-- Live connections 0 to 3, of which 2 takes nothing: a read hands one event to all four, the
transport of 1 throws, and the step has yet to close 2, now past `queue_max`, and send to 3. -/
def throwMidStep : IO (List (String × Bool)) := do
  let db ← Memory.Database.new
  let .ok calls ← (db.start program).block | return [("fanout: the program starts", false)]
  let sent ← IO.mkRef ([] : List (Nat × Nat))
  let closed ← IO.mkRef ([] : List Nat)
  let failing ← IO.mkRef false
  let fanout ← IO.mkRef (none : Option (Fanout Nat String))
  let transport : Delivery Nat String := {
    send := fun c i => do
      if c == 1 && (← failing.get) then throw (IO.userError "the transport of 1 is gone")
      -- Pulled before it is recorded, so the pull is queued before the hint of the next write.
      unless c == 2 do
        if let some fo ← fanout.get then discard <| fo.pull c
      sent.modify (· ++ [(c, i.seq)])
    close := fun c => closed.modify (· ++ [c])
    resync := fun _ => pure () }
  let fo ← Fanout.start cfg 64 (Fanout.reads feed calls rfl (fun _ => rfl))
    (Fanout.sequencer feed calls rfl (fun _ => rfl) 2) transport db.written.wait 2000
  fanout.set (some fo)
  let got := fun (c : Nat) => do return (← sent.get).filterMap fun (d, s) => if d == c then some s else none
  discard <| (calls.call (.inl "z")).block
  let headed ← within 3000 do return (← fo.head) == 1
  for c in [0, 1, 2, 3] do discard <| fo.connect c 1
  let mut fed := headed.isSome
  for (body, n) in [("a", 2), ("b", 3), ("c", 4)] do
    discard <| (calls.call (.inl body)).block
    fed := fed && (← within 3000 do return (← got 3).contains n).isSome
  failing.set true
  discard <| (calls.call (.inl "d")).block
  let thrown ← within 3000 do return [0, 1, 2, 3].all (← closed.get).contains
  discard <| fo.connect 4 5
  discard <| (calls.call (.inl "e")).block
  let past ← within 3000 do return (← got 4) == [6]
  let zero ← got 0
  let two ← got 2
  let three ← got 3
  fo.stop
  return [
    ("fanout: once a delivery throws, the rest of that step's sends are not made to the "
      ++ "connections just closed", fed && thrown.isSome && past.isSome && zero == [2, 3, 4, 5]
      && three == [2, 3, 4]),
    ("fanout: once a delivery throws, a connection the step let go of and had yet to close is "
      ++ "closed", thrown.isSome && two == [2])]

end Tests.Fanout
