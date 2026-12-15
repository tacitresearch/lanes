/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import Lanes.Model
import Lanes.Outside.Effects.Basic

/-!
The models of external systems (`Lanes/Outside/`), checked beside a payer that pays each order
with a call under the order's key and retries once after `unknown`. Every answer, timeout,
refusal, late, repeated and stale webhook the payment model allows is explored, with crashes;
paying again without the key is caught. Simulated HTTP/Stripe traces covering idempotency-key
replays, 409/400 refusals, unknown timeouts, and out-of-order/duplicate webhooks are replayed
against `Outside.Resource.keyedServer` (`Idempotent`, `Events`) via `Rpc.Server.allows`.
-/

namespace LanesTests.Outside

open Lanes Lanes.Model

lanes_data inductive Status where
  | processing
  | succeeded
  | canceled
  deriving DecidableEq, Repr, Hashable, Enum

abbrev PayAnswer := Outside.Resource.Answer Nat Status
abbrev Hook := Outside.Resource.Event Nat Status Nat

def paySpec : Outside.Resource.Lifecycle Status where
  first st := st != .canceled
  next
    | .processing, .succeeded | .processing, .canceled => true
    | _, _ => false
  phase
    | .processing => .pending
    | .succeeded => .succeeded
    | .canceled => .canceled
  reported _ := true

abbrev Keyed := Outside.Idempotent.Keyed Nat Nat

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

/-- What the payment service sees of a run: the calls, their replies, and the webhooks. -/
def toStep : TraceItem → Option (Rpc.Step Keyed PayAnswer Hook)
  | .inl (.call c) => some (.call c)
  | .inr (.reply id r) => some (.reply id r)
  | .inr (.hook e) => some (.event e)
  | _ => none

/-- Orders still to pay, each once; whether the payer was told a payment succeeded, and whether
it was told `processing` after that. -/
structure Told where
  toPay : List Nat
  succeeded : Bool := false
  stale : Bool := false
  deriving DecidableEq, Hashable

instance : BEq Told := instBEqOfDecidableEq

abbrev Model := Rpc.State (Outside.Resource.ComposedState Nat Nat Status Nat)

def payModel (maxDeliveries : Nat) := Outside.Resource.keyedServer (K := Nat) (R := Nat) (P := Nat) paySpec maxDeliveries

abbrev PayState := Payer × (Told × Model)

/-- The customer pays each order once; the payment service takes the payer's calls, replies and
webhooks. -/
def allow (d : Told × Model) (x : In) : Option (Told × Model) :=
  match x with
  | .pay order => if order ∈ d.1.toPay then some ({ d.1 with toPay := d.1.toPay.erase order }, d.2) else none
  | _ => ((toStep (.inr x)).bind ((payModel 2).step d.2)).map (d.1, ·)

def observe (d : Told × Model) (out : Out) : Told × Model :=
  let told := match out with
    | .told _ .succeeded => { d.1 with succeeded := true }
    | .told _ .processing => { d.1 with stale := d.1.stale || d.1.succeeded }
    | _ => d.1
  (told, ((toStep (.inl out)).bind ((payModel 2).step d.2)).getD d.2)

def statuses : List Status := [.processing, .succeeded]

def samples (d : Told × Model) : List In :=
  let model := d.2.server
  let resources := model.inner.inner.resources
  let fresh := resources.length + 7
  d.1.toPay.map .pay
    ++ d.2.pending.flatMap (fun id =>
      .reply id .unknown :: .reply id (.answer .refused) ::
        ((fresh :: resources.map (·.id)).flatMap fun r =>
          statuses.map fun st => .reply id (.answer (.made r st))))
    ++ resources.flatMap (fun t => statuses.map fun st => .hook ⟨t.id, st, t.params⟩)
    ++ model.inner.inner.unseen.flatMap fun (_, p) => statuses.map fun st => .hook ⟨fresh, st, p⟩

def keysDistinct (w : PayState) : Bool :=
  let keys := w.2.2.server.slots.filterMap (·.key)
  keys.eraseDups.length == keys.length

def onceEach (w : PayState) : Bool :=
  [0, 1].all fun o => (w.2.2.server.slots.filter (·.request == o)).length ≤ 1

def deliveriesBounded (w : PayState) : Bool :=
  w.2.2.server.inner.delivered.all (·.2 ≤ 2)

def check (keyed : Bool) (orders : List Nat) (mayCrash : Bool := false) :=
  let m : Check.Machine PayState (Option In) := {
    init := [(⟨0, []⟩, ({ toPay := orders }, (payModel 2).start))]
    next := fun (s, d) =>
      let ins := (samples d).filterMap fun x =>
        (allow d x).map fun d' =>
          let (s', outs) := payerStep keyed s x
          (some x, (s', outs.foldl observe d'))
      let crash := if mayCrash then [(none, (s, d))] else []
      ins ++ crash }
  Check.search m
    [ .always "no two effects share a key" keysDistinct,
      .always "each order has at most one effect" onceEach,
      .always "each webhook is delivered at most twice" deliveriesBounded,
      .sometimes "a payment is first seen through a webhook" fun w =>
        w.2.2.server.inner.inner.resources.any fun t =>
          (w.2.2.server.slots[t.slot]?).any (·.result.isNone),
      .sometimes "a retry is answered as the first was" fun w =>
        w.2.2.server.routes.length > w.2.2.server.slots.length
          && w.2.2.server.slots.any (·.result.isSome),
      .sometimes "a webhook is delivered twice" fun w =>
        w.2.2.server.inner.delivered.any (·.2 == 2),
      .sometimes "a stale webhook comes after the payment succeeded" (·.2.1.stale) ]
    { states_max := 400000 }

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

def model : List TraceItem → Bool := fun tr => (payModel 2).allows (tr.filterMap toStep)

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
      model recorded),
    ("payments model: simulated Stripe 409 contention refusal + idempotent replay + out-of-order webhooks",
      model stripeContentionTrace),
    ("payments model: simulated Stripe 400 parameter mismatch under same idempotency key is refused, never creates new effect",
      model stripeKeyMismatchRefused && !model stripeKeyMismatchInvalid),
    ("payments model: simulated Stripe unknown timeout resolved by canceled webhook (and late processing webhook)",
      model stripeCancelTrace
        && !model (stripeCancelTrace ++ [inHook .succeeded 99 20])),
    ("payments model: a retry answered with another payment is not",
      !model [outPay 0 (some 0), inReply 0 (.answer (.made 7 .processing)),
        outPay 1 (some 0), inReply 1 (.answer (.made 8 .processing))]),
    ("payments model: a third delivery of one webhook is not",
      !model (recorded ++ [inHook .succeeded])),
    ("payments model: a canceled webhook after success is not",
      !model (recorded ++ [inHook .canceled])),
    ("payments model: a webhook for a payment nobody asked for is not",
      !model [inHook .succeeded]),
    ("payments model: serverWithExpiry deduplicates before .expire and duplicates after .expire",
      let srv := Outside.Idempotent.serverWithExpiry (K := Nat)
        (Outside.Resource.server (R := Nat) (P := Nat) paySpec) Outside.Resource.Answer.isRefused
      let s0 := srv.init
      let s1 := srv.receive s0 ⟨0, 1000, ⟨some 7, 7⟩⟩
      let s2 := srv.receive s1 ⟨1, 1000, ⟨some 7, 7⟩⟩
      let s3 := Outside.Idempotent.expire s2 7
      let s4 := srv.receive s3 ⟨2, 1000, ⟨some 7, 7⟩⟩
      (s2.slots.filter (·.key == some 7)).length == 1 &&
        (s4.slots.filter (·.key == some 7)).length == 2),
    ("outside timed expiry: at most once at sendWindow + 2 * skew = keyLifetime",
      let p (skew : Nat) : Outside.Idempotent.Timed.Params (Nat × Nat) Nat :=
        { id := (·.1), placed_ms := (·.2), keyLifetime_ms := 24, skew }
      let times : List Nat := [6, 12, 17, 18, 19, 23, 24, 25, 30, 36]
      let readings (skew now_ms : Nat) : List Nat := [now_ms - skew, now_ms, now_ms + skew].eraseDups
      let offer (skew : Nat) (ids : List Nat) (s : Outside.Idempotent.Timed.World Nat (Nat × Nat) Nat) :=
        times.map .tick
          ++ ids.flatMap (fun i => (readings skew s.now_ms).map fun r => .place (i, r))
          ++ s.placed.flatMap (fun w => (readings skew s.now_ms).map fun r => .attempt w r)
          ++ s.keys.map (.forget ·.key)
      let twice (s : Outside.Idempotent.Timed.World Nat (Nat × Nat) Nat) : Bool :=
        s.placed.any fun w => (Outside.Idempotent.Timed.effects (·.1) s w.1).length ≥ 2
      let send := Outside.Idempotent.Timed.guard (·.2) (·.1) 12
      let safe := Check.search { init := [{}], next := Outside.Idempotent.Timed.next (p 6) send (offer 6 [0]) }
        [ .always "at most once" (fun s => !twice s),
          .sometimes "executed once" (fun s => s.keys.length ≥ 1),
          .sometimes "key forgotten while still executed once" (fun s => s.keys.any (!·.kept) && !twice s),
          .sometimes "past-window attempt given up" (fun s => !s.unsent.isEmpty) ]
        { states_max := 200_000 }
      safe.ok && safe.witnesses.length == 3),
    ("outside timed expiry: double execution reachable when sendWindow + 2 * skew > keyLifetime or without guard",
      let p (skew : Nat) : Outside.Idempotent.Timed.Params (Nat × Nat) Nat :=
        { id := (·.1), placed_ms := (·.2), keyLifetime_ms := 24, skew }
      let times : List Nat := [6, 12, 17, 18, 19, 23, 24, 25, 30, 36]
      let readings (skew now_ms : Nat) : List Nat := [now_ms - skew, now_ms, now_ms + skew].eraseDups
      let offer (skew : Nat) (ids : List Nat) (s : Outside.Idempotent.Timed.World Nat (Nat × Nat) Nat) :=
        times.map .tick
          ++ ids.flatMap (fun i => (readings skew s.now_ms).map fun r => .place (i, r))
          ++ s.placed.flatMap (fun w => (readings skew s.now_ms).map fun r => .attempt w r)
          ++ s.keys.map (.forget ·.key)
      let twice (s : Outside.Idempotent.Timed.World Nat (Nat × Nat) Nat) : Bool :=
        s.placed.any fun w => (Outside.Idempotent.Timed.effects (·.1) s w.1).length ≥ 2
      let guarded := Outside.Idempotent.Timed.guard (·.2) (·.1) 12
      let unguarded : (Nat × Nat) → Nat → Option Nat := fun w _ => some w.1
      let skewed := Check.search { init := [{}], next := Outside.Idempotent.Timed.next (p 7) guarded (offer 7 [0]) }
        [.sometimes "executed twice" twice] { states_max := 200_000 }
      let bare := Check.search { init := [{}], next := Outside.Idempotent.Timed.next (p 0) unguarded (offer 0 [0]) }
        [.sometimes "executed twice" twice] { states_max := 200_000 }
      skewed.ok && bare.ok) ]

end LanesTests.Outside
