/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Lib.Net.Deadline
import Lanes.Check.Search

/-!
The deadline of a connection's request (`Lanes/Lib/Net/Deadline.lean`) against a connection
that does what it may: a request starts whenever none is in flight, is answered at any moment,
and the clock moves a millisecond at a time. The watcher is the IO's
(`Lanes/Lib/Net/IO/Deadline.lean`): started when `start` asks, awake when its sleep ends, and
doing what `wake` answers. The search checks that no request is in flight past its deadline and
that there is one watcher exactly when the `Watch` says so, beside the proofs
(`Deadline.Watch.wake_sleep`, `Deadline.Watch.wake_close`).
-/

namespace LanesTests.Deadline

open Lanes Lanes.Check Lanes.Deadline

def timeout_ms : Nat := 3

def horizon_ms : Nat := 9

structure World where
  now : Nat := 0
  watch : Watch := .idle false
  /-- When the watcher wakes, if there is one. -/
  wakeAt : Option Nat := none
  /-- When the request in flight started, if one is. -/
  started : Option Nat := none
  closed : Bool := false
  /-- The connection was closed at another moment than the deadline of a request in flight. -/
  early : Bool := false
  /-- A watcher was started beside another. -/
  two : Bool := false
  left : Bool := false
  /-- A request was started while the watcher slept towards an earlier one's deadline. -/
  joined : Bool := false
  refused : Bool := false
  deriving DecidableEq, Hashable

def wake (w : World) : World :=
  match w.watch.wake w.now with
  | (watch, .sleep ms) => { w with watch, wakeAt := some (w.now + ms) }
  | (watch, .close) =>
    { w with watch, wakeAt := none, closed := true,
             early := !w.started.any (· + timeout_ms == w.now) }
  | (watch, .leave) => { w with watch, wakeAt := none, left := true }

def start (w : World) : World :=
  match w.watch.start w.now timeout_ms with
  | (watch, .go true) =>
    wake { w with watch, started := some w.now, two := w.two || w.wakeAt.isSome }
  | (watch, .go false) =>
    { w with watch, started := some w.now, joined := w.joined || w.wakeAt.any (w.now < ·) }
  | (watch, .late) => { w with watch, refused := true }

def next (w : World) : List (String × World) :=
  let due := w.wakeAt.any (· ≤ w.now)
  (if due then [("the watcher wakes", wake w)] else [])
    ++ (if !due && w.now < horizon_ms then [("a millisecond passes", { w with now := w.now + 1 })] else [])
    ++ (if w.started.isNone then [("a request starts", start w)] else [])
    ++ (if w.started.isSome then
          [("the request is answered", { w with watch := w.watch.finish.1, started := none })]
        else [])

def model : Machine World String where
  init := [{}]
  next := next

def properties : List (Property World) :=
  [ .always "a request in flight is not past its deadline, unless the connection is closed" fun w =>
      w.closed || w.started.all (w.now ≤ · + timeout_ms),
    .always "the connection is closed only at the deadline of the request in flight" (!·.early),
    .always "there is a watcher exactly when the watch says so, and never two" fun w =>
      !w.two && w.wakeAt.isSome == (match w.watch with
        | .idle watched | .busy _ watched => watched
        | .late => false),
    .always "a request in flight has a watcher that wakes by its deadline" fun w =>
      w.closed || w.started.all fun at_ms => w.wakeAt.any (· ≤ at_ms + timeout_ms),
    .sometimes "a request passes its deadline and the connection is closed" (·.closed),
    .sometimes "a closed connection takes no request" (·.refused),
    .sometimes "a request started while the watcher sleeps is closed at its own deadline" fun w =>
      w.joined && w.closed,
    .sometimes "the watcher leaves a connection with no request, and a later request has one" fun w =>
      w.left && w.started.isSome && w.wakeAt.isSome ]

@[never_extract] def report := search model properties {} id

def checks : IO (List (String × Bool)) := do
  let r := report
  return [("deadline: no request is in flight past its deadline, with one watcher a connection",
    r.complete && r.ok)]

end LanesTests.Deadline
