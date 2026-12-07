/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import Lanes.Outside.Effects.Basic

/-!
The models of external systems (`Lanes/Outside/`), checked beside a payer that pays each order
with a call under the order's key and retries once after `unknown`. Every answer, timeout,
refusal, late, repeated and stale webhook the payment model allows is explored, with crashes;
paying again without the key is caught. Simulated HTTP/Stripe traces covering idempotency-key
replays, 409/400 refusals, unknown timeouts, and out-of-order/duplicate webhooks are replayed
against `Effects`/`Idempotent`/`Events` via `Outside.allows`.
-/

namespace LanesTests.Outside

open Lanes Lanes.Model

lanes_data inductive Status where
  | processing
  | succeeded
  | canceled
  deriving DecidableEq, Repr, Hashable, Enum

abbrev PayAnswer := Effects.Answer Nat Status
abbrev Hook := Effects.Report Nat Status Nat

def paySpec : Effects.Lifecycle Status where
  first st := st != .canceled
  next
    | .processing, .succeeded | .processing, .canceled => true
    | _, _ => false
  phase
    | .processing => .pending
    | .succeeded => .succeeded
    | .canceled => .canceled
  reported _ := true

abbrev Keyed := Idempotent.Keyed Nat Nat

inductive In where
  | pay (order : Nat)
  | reply (call : Nat) (reply : Rpc.Reply PayAnswer)
  | hook (e : Hook)
  deriving DecidableEq, Repr, Hashable

inductive Out where
  | call (c : Rpc.Call Keyed)
  | told (order : Nat) (status : Status)
  deriving DecidableEq, Repr, Hashable

abbrev TraceItem := Out ⊕ In

/-- The next call id, and each call made with its order and attempt. -/
structure Payer where
  next : Nat
  calls : List (Nat × Nat × Nat)
  deriving DecidableEq, Repr, Hashable

def Payer.call (s : Payer) (order attempt : Nat) (key : Option Nat) : Payer × List Out :=
  ({ next := s.next + 1, calls := (s.next, order, attempt) :: s.calls },
    [.call ⟨s.next, 1000, ⟨key, order⟩⟩])

/-- `keyed` off seeds the bug: a retry without the key. -/
def payerStep (keyed : Bool) (s : Payer) : In → Payer × List Out
  | .pay order => s.call order 1 (some order)
  | .reply id reply =>
    match s.calls.find? (·.1 == id), reply with
    | some (_, order, _), .answer (.made _ st) => (s, [.told order st])
    | some (_, order, attempt), _ =>
      if attempt < 2 then s.call order (attempt + 1) (if keyed then some order else none)
      else (s, [])
    | none, _ => (s, [])
  | .hook e => (s, [.told e.params e.state])

def port : Rpc.Port In Out Keyed PayAnswer Hook where
  called
    | .call c => some c
    | .told .. => none
  replied
    | .reply id r => some (id, r)
    | _ => none
  notified
    | .hook e => some e
    | _ => none

/-- Orders still to pay, each once; whether the payer was told a payment succeeded, and whether
it was told `processing` after that. -/
structure Told where
  toPay : List Nat
  succeeded : Bool := false
  stale : Bool := false
  deriving DecidableEq, Hashable

instance : BEq Told := instBEqOfDecidableEq

def customer (orders : List Nat) : Outside In Out Told where
  init := { toPay := orders }
  allow d
    | .pay order => if order ∈ d.toPay then some { d with toPay := d.toPay.erase order } else none
    | _ => none
  observe d
    | .told _ .succeeded => { d with succeeded := true }
    | .told _ .processing => { d with stale := d.stale || d.succeeded }
    | _ => d

abbrev Model := Rpc.State (Effects.Model Nat Nat Status Nat)

def payOutside (maxDeliveries : Nat) := Effects.outside port paySpec maxDeliveries

def world (orders : List Nat) := (customer orders).combine (payOutside 2) (· matches .pay _)

abbrev PayState := Payer × (Told × Model)

def statuses : List Status := [.processing, .succeeded]

def samples (d : Told × Model) : List In :=
  let model := d.2.server
  let things := model.inner.inner.things
  let fresh := things.length + 7
  d.1.toPay.map .pay
    ++ d.2.pending.flatMap (fun id =>
      .reply id .unknown :: .reply id (.answer .refused) ::
        ((fresh :: things.map (·.id)).flatMap fun r =>
          statuses.map fun st => .reply id (.answer (.made r st))))
    ++ things.flatMap (fun t => statuses.map fun st => .hook ⟨t.id, st, t.params⟩)
    ++ model.inner.inner.unseen.flatMap fun (_, p) => statuses.map fun st => .hook ⟨fresh, st, p⟩

def keysDistinct (w : PayState) : Bool :=
  let keys := w.2.2.server.slots.filterMap (·.key)
  keys.eraseDups.length == keys.length

def onceEach (w : PayState) : Bool :=
  [0, 1].all fun o => (w.2.2.server.slots.filter (·.request == o)).length ≤ 1

def deliveriesBounded (w : PayState) : Bool :=
  w.2.2.server.inner.delivered.all (·.2 ≤ 2)

def check (keyed : Bool) (orders : List Nat) (mayCrash : Bool := false) :=
  let o := world orders
  let m : Check.Model PayState (Option In) := {
    init := [(⟨0, []⟩, o.init)]
    next := fun (s, d) =>
      let ins := (samples d).filterMap fun x =>
        (o.allow d x).map fun d' =>
          let (s', outs) := payerStep keyed s x
          (some x, (s', outs.foldl o.observe d'))
      let crash := if mayCrash then [(none, (s, d))] else []
      ins ++ crash }
  Check.search m
    [ .always "no two effects share a key" keysDistinct,
      .always "each order has at most one effect" onceEach,
      .always "each webhook is delivered at most twice" deliveriesBounded,
      .sometimes "a payment is first seen through a webhook" fun w =>
        w.2.2.server.inner.inner.things.any fun t =>
          (w.2.2.server.slots[t.slot]?).any (·.result.isNone),
      .sometimes "a retry is answered as the first was" fun w =>
        w.2.2.server.routes.length > w.2.2.server.slots.length
          && w.2.2.server.slots.any (·.result.isSome),
      .sometimes "a webhook is delivered twice" fun w =>
        w.2.2.server.inner.delivered.any (·.2 == 2),
      .sometimes "a stale webhook comes after the payment succeeded" (·.2.1.stale) ]
    { maxStates := 400000 }

/-! Simulated HTTP/Stripe trace-replay oracle for `Effects`, `Idempotent`, and `Events`. -/

def outPay (id : Nat) (key : Option Nat) (order : Nat := 0) : TraceItem :=
  .inl (.call ⟨id, 1000, ⟨key, order⟩⟩)

def inReply (id : Nat) (r : Rpc.Reply PayAnswer) : TraceItem := .inr (.reply id r)

def inHook (st : Status) (intent : Nat := 7) (order : Nat := 0) : TraceItem :=
  .inr (.hook ⟨intent, st, order⟩)

/-- A timeout, a retry under the same key answered with the payment its webhook named first, a
webhook repeated and one about an earlier status after a later one. -/
def recorded : List TraceItem :=
  [outPay 0 (some 0), inReply 0 .unknown, outPay 1 (some 0), inHook .processing,
    inReply 1 (.answer (.made 7 .processing)), inHook .succeeded, inHook .processing,
    inHook .succeeded]

/-- Simulated Stripe 409 lock contention refusal on concurrent retry, followed by a clean replay
returning the exact same payment intent and out-of-order webhooks. -/
def stripeContentionTrace : List TraceItem :=
  [ outPay 0 (some 10) 10,
    outPay 1 (some 10) 10,
    inReply 1 (.answer .refused),
    inReply 0 (.answer (.made 42 .processing)),
    outPay 2 (some 10) 10,
    inReply 2 (.answer (.made 42 .processing)),
    inHook .succeeded 42 10,
    inHook .processing 42 10 ]

/-- Simulated Stripe 400 idempotency parameter-mismatch refusal: reusing an idempotency key for a
different order must be refused, never creating a second payment under that key. -/
def stripeKeyMismatchRefused : List TraceItem :=
  [ outPay 0 (some 10) 10,
    inReply 0 (.answer (.made 42 .processing)),
    outPay 1 (some 10) 11,
    inReply 1 (.answer .refused) ]

def stripeKeyMismatchInvalid : List TraceItem :=
  [ outPay 0 (some 10) 10,
    inReply 0 (.answer (.made 42 .processing)),
    outPay 1 (some 10) 11,
    inReply 1 (.answer (.made 43 .processing)) ]

/-- Simulated Stripe canceled payment: `processing → canceled` is valid, `canceled → succeeded` is not. -/
def stripeCancelTrace : List TraceItem :=
  [ outPay 0 (some 20) 20,
    inReply 0 .unknown,
    inHook .canceled 99 20,
    inHook .processing 99 20 ]

def model := payOutside 2

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) :=
  let keyed := check true [0]
  let crashing := check true [0] (mayCrash := true)
  let unkeyed := check false [0]
  [ (s!"payments model: one effect per order under every answer, timeout and webhook "
        ++ s!"({keyed.states} states)",
      keyed.ok && keyed.witnesses.length == 4),
    (s!"payments model: the same with a crash ({crashing.states} states)",
      crashing.ok),
    ("payments model: a retry without the key is a second effect",
      match unkeyed.failure with
      | some (.violated "each order has at most one effect" _) => true
      | _ => false),
    ("payments model: a recorded run with a timeout, a retry and late webhooks is allowed",
      model.allows recorded),
    ("payments model: simulated Stripe 409 contention refusal + idempotent replay + out-of-order webhooks",
      model.allows stripeContentionTrace),
    ("payments model: simulated Stripe 400 parameter mismatch under same idempotency key is refused, never creates new effect",
      model.allows stripeKeyMismatchRefused && !model.allows stripeKeyMismatchInvalid),
    ("payments model: simulated Stripe unknown timeout resolved by canceled webhook (and late processing webhook)",
      model.allows stripeCancelTrace
        && !model.allows (stripeCancelTrace ++ [inHook .succeeded 99 20])),
    ("payments model: a retry answered with another payment is not",
      !model.allows [outPay 0 (some 0), inReply 0 (.answer (.made 7 .processing)),
        outPay 1 (some 0), inReply 1 (.answer (.made 8 .processing))]),
    ("payments model: a third delivery of one webhook is not",
      !model.allows (recorded ++ [inHook .succeeded])),
    ("payments model: a canceled webhook after success is not",
      !model.allows (recorded ++ [inHook .canceled])),
    ("payments model: a webhook for a payment nobody asked for is not",
      !model.allows [inHook .succeeded]) ]

end LanesTests.Outside
