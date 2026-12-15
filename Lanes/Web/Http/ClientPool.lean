/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Client

/-!
Pure state machines for the HTTP/1.1 keep-alive connection pool (`Lanes.Web.IO.Client`):

- `Origins`: bounded per-origin LRU directory (`Origins.State`, `Origins.step`) replacing the
  racy multi-ref map/order/closed tracking with one atomic transition.
- `Attempt`: per-call attempt policy (`Attempt.State`, `Attempt.step`) deciding deadline budget
  enforcement, idle connection expiry and bounded idle-skip loops, and safe-only single
  stale-connection retries.

Use it through `Lanes.Web.IO.Client` (`Http.Client.Pool`), or directly in proofs and model checks.
Instead of: embedding pool eviction, expiry, or retry policy in IO.
-/

@[expose] public section

namespace Lanes.Http.ClientPool

/-! ## Bounded LRU origin directory -/

namespace Origins

/-- Active origin directory ordered from least-recently-used (head) to most-recently-used (tail),
together with whether the pool has been closed. -/
structure State (K V : Type) where
  entries : List (K × V) := []
  closed : Bool := false
  deriving DecidableEq, Repr, Hashable

/-- Inputs to the origin directory state machine. -/
inductive Event (K V : Type) where
  /-- Fast-path lookup: if present, promote `key` to MRU and reuse its runner without allocating. -/
  | touch (key : K)
  /-- Insert a newly allocated runner for `key` (or reuse an existing one if a concurrent task
  inserted `key` first), evicting LRU origin(s) if at capacity `hosts_max`. -/
  | acquire (key : K) (fresh : V)
  /-- Close the pool, draining all active origins and rejecting all future acquires. -/
  | close
  deriving DecidableEq, Repr, Hashable

/-- Actions returned to the IO shell by `Origins.step`. -/
inductive Action (K V : Type) where
  /-- Pool is closed (or `hosts_max = 0`): reject the request and close `unused` if supplied. -/
  | rejected (unused : Option V := none)
  /-- `key` was not found on a `touch`: caller should allocate a fresh runner and send `acquire`. -/
  | miss
  /-- Use `value` for the call, closing any LRU-`evicted` entries and any `unused` duplicate
  runner lost in a concurrent race. -/
  | use (value : V) (evicted : List (K × V) := []) (unused : Option V := none)
  /-- Pool closed: close all previously active origin runners. -/
  | closedAll (evicted : List (K × V))
  deriving DecidableEq, Repr, Hashable

/-- Remove the first entry matching `key`, returning `(found?, remaining)` in original order. -/
def takeKey {K V : Type} [DecidableEq K] (key : K) :
    List (K × V) → Option (K × V) × List (K × V)
  | [] => (none, [])
  | (k, v) :: rest =>
    if k = key then (some (k, v), rest)
    else
      let (found, rest') := takeKey key rest
      (found, (k, v) :: rest')

/-- Pure transition for the bounded LRU origin directory.
Enforces `entries.length ≤ hosts_max`, true LRU eviction of the oldest origin when full,
and permanent rejection once closed. -/
def step {K V : Type} [DecidableEq K] (hosts_max : Nat) (s : State K V) :
    Event K V → State K V × Action K V
  | .close =>
    ({ entries := [], closed := true }, .closedAll s.entries)
  | .touch key =>
    if s.closed || hosts_max == 0 then
      (s, .rejected none)
    else
      match takeKey key s.entries with
      | (some (k, v), rest) =>
        ({ s with entries := rest ++ [(k, v)] }, .use v [] none)
      | (none, _) =>
        (s, .miss)
  | .acquire key fresh =>
    if s.closed || hosts_max == 0 then
      (s, .rejected (some fresh))
    else
      match takeKey key s.entries with
      | (some (k, existing), rest) =>
        ({ s with entries := rest ++ [(k, existing)] }, .use existing [] (some fresh))
      | (none, _) =>
        if s.entries.length < hosts_max then
          ({ s with entries := s.entries ++ [(key, fresh)] }, .use fresh [] none)
        else
          let dropCount := s.entries.length + 1 - hosts_max
          let evicted := s.entries.take dropCount
          let kept := s.entries.drop dropCount
          ({ s with entries := kept ++ [(key, fresh)] }, .use fresh evicted none)

end Origins

/-! ## Per-call attempt policy -/

namespace Attempt

/-- Whether an idle connection last used at `lastUsed_ms` has expired by `now_ms`. -/
def isIdleExpired (idle_ms lastUsed_ms now_ms : Nat) : Bool :=
  decide (idle_ms ≤ now_ms - lastUsed_ms)

/-- Outcome of sending/receiving on one checked-out connection. -/
inductive ExchangeOutcome where
  | ok
  | stale
  | err (why : Client.Failure)
  deriving DecidableEq, Repr, Hashable

/-- Pure per-call attempt state tracking bounded idle skips, safe-only single stale retry,
and one total monotonic deadline budget. -/
structure State where
  /-- Whether the HTTP method is safe to retry once on a stale pooled connection. -/
  isSafe : Bool
  /-- Absolute monotonic deadline in milliseconds (`start_ms + budget_ms`). -/
  deadline_ms : Nat
  /-- Idle connection lifetime in milliseconds (`now - lastUsed ≥ idle_ms` expires). -/
  idle_ms : Nat
  /-- Maximum expired-idle connections skipped per attempt pass (`max 1 perHostMax`). -/
  skip_max : Nat
  /-- Expired-idle connections skipped in the current pass. -/
  idleSkips : Nat := 0
  /-- Stale-connection retries performed so far (0 or 1). -/
  staleRetries : Nat := 0
  /-- Whether this attempt has reached a terminal decision. -/
  done : Bool := false
  deriving DecidableEq, Repr, Hashable

/-- Initial attempt state for one call. -/
def init (isSafe : Bool) (start_ms budget_ms idle_ms perHostMax : Nat) : State :=
  { isSafe
    deadline_ms := start_ms + budget_ms
    idle_ms
    skip_max := max 1 perHostMax }

/-- Remaining deadline budget in milliseconds at `now_ms`. -/
def remaining (s : State) (now_ms : Nat) : Nat :=
  s.deadline_ms - now_ms

/-- Inputs to the per-call attempt state machine. -/
inductive Event where
  /-- Start the attempt at `now_ms`. -/
  | begin (now_ms : Nat)
  /-- The per-origin pool refused checkout. -/
  | poolRefused (why : Lanes.Pool.Refusal)
  /-- A connection was checked out with its `reusable` flag and `lastUsed_ms` at `now_ms`. -/
  | checkedOut (reusable : Bool) (lastUsed_ms : Nat) (now_ms : Nat)
  /-- Exchange on the checked-out connection finished with `outcome` at `now_ms`. -/
  | exchangeResult (outcome : ExchangeOutcome) (now_ms : Nat)
  deriving DecidableEq, Repr, Hashable

/-- Actions returned to the IO shell by `Attempt.step`. -/
inductive Action where
  /-- Check out a connection with `timeout_ms` remaining in the budget. -/
  | checkout (timeout_ms : Nat)
  /-- Discard the checked-out connection (mark non-reusable) and check out another with `timeout_ms`. -/
  | discardAndCheckout (timeout_ms : Nat)
  /-- Discard the checked-out connection and terminate with `why`. -/
  | discardAndFail (why : Client.Failure)
  /-- Send the request on the checked-out connection with `timeout_ms` remaining in the budget. -/
  | send (timeout_ms : Nat)
  /-- Terminate with success. -/
  | succeed
  /-- Terminate with failure `why`. -/
  | fail (why : Client.Failure)
  /-- Already terminated; no-op. -/
  | noop
  deriving DecidableEq, Repr, Hashable

/-- Map a per-origin pool refusal to a `Client.Failure`. -/
def mapRefusal : Lanes.Pool.Refusal → Client.Failure
  | .full => .poolFull
  | .timeout => .timedOut
  | .unavailable => .noConnection

/-- Pure transition for one pooled HTTP call attempt. -/
def step (s : State) (ev : Event) : State × Action :=
  if s.done then
    (s, .noop)
  else
    match ev with
    | .begin now_ms =>
      if s.deadline_ms ≤ now_ms then
        ({ s with done := true }, .fail .timedOut)
      else
        (s, .checkout (s.deadline_ms - now_ms))
    | .poolRefused why =>
      ({ s with done := true }, .fail (mapRefusal why))
    | .checkedOut reusable lastUsed_ms now_ms =>
      if !reusable || isIdleExpired s.idle_ms lastUsed_ms now_ms then
        if s.idleSkips < s.skip_max then
          let s' := { s with idleSkips := s.idleSkips + 1 }
          if s.deadline_ms ≤ now_ms then
            ({ s' with done := true }, .discardAndFail .timedOut)
          else
            (s', .discardAndCheckout (s.deadline_ms - now_ms))
        else
          ({ s with done := true }, .discardAndFail .noConnection)
      else if s.deadline_ms ≤ now_ms then
        ({ s with done := true }, .fail .timedOut)
      else
        (s, .send (s.deadline_ms - now_ms))
    | .exchangeResult outcome now_ms =>
      match outcome with
      | .ok =>
        if s.deadline_ms ≤ now_ms then
          ({ s with done := true }, .fail .timedOut)
        else
          ({ s with done := true }, .succeed)
      | .err why =>
        ({ s with done := true }, .fail why)
      | .stale =>
        if s.isSafe && s.staleRetries == 0 then
          if s.deadline_ms ≤ now_ms then
            ({ s with done := true }, .fail .timedOut)
          else
            ({ s with staleRetries := s.staleRetries + 1, idleSkips := 0 },
             .checkout (s.deadline_ms - now_ms))
        else
          ({ s with done := true }, .fail .incomplete)

end Attempt

end Lanes.Http.ClientPool
