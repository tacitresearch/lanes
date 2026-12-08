/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Check
import Lanes.Model
import Lanes.Services.S3

/-!
The refresh policy model-checked as a machine against a model of the metadata
service (`Rpc.Server`): each fetch answered once with credentials it issues, `unknown`, late or
never, and a clock that reads any time from the last on, up to a horizon. The edge's loop is
lock-step: it tells the machine one thing, then waits for what it says (a fetch, and when to
wake), so the clock's model sends nothing while an answer is pending. The machine may crash and
start empty, as a process does.

Against every such outside: only credentials the service gave are held, none is handed out
within `skew_ms` of its expiry, the wait after failures stays within `maxBackoff_ms`, and the
next fetch after a failure is within it. Against a service that always answers within the
deadline with credentials longer than the margin, and a clock that never passes the wake the
machine asked for: once credentials are held, some are handed out at every moment. With the
margin shorter than the deadline and the skew, the checker finds a moment without credentials.
-/

namespace Checks.Refresh

open Lanes Lanes.Model Lanes.S3.Refresh

inductive In where
  | tick (now : Nat)
  | reply (now call : Nat) (reply : Rpc.Reply (Held Nat)) (jitter : Nat)
  deriving DecidableEq, Repr, Hashable

/-- What a step says: the fetch to make, if any, and when to tick next. One output, so the
clock's model sees both at once. -/
inductive Out where
  | step (fetch : Option (Rpc.Call Unit)) (wake_ms : Nat)
  deriving DecidableEq, Repr, Hashable

def In.msg : In → Msg Nat
  | .tick now => .tick now
  | .reply now call r jitter => .reply now call r jitter

def In.time : In → Nat
  | .tick now | .reply now .. => now

def refresherStep (cfg : Config) (s : State Nat) (x : In) : State Nat × List Out :=
  let (s', call) := step cfg s x.msg
  (s', [.step call s'.wake])

/-- The service issues credentials numbered in order, each good for at least `minLife_ms` from
when it answers. -/
def metadata (minLife_ms : Nat) : Rpc.Server (List (Held Nat)) Unit (Nat × Held Nat) Empty where
  init := []
  receive s _ := s
  answer s _ | (now, h) => if h.creds = s.length ∧ now + minLife_ms ≤ h.expires_ms then some (s ++ [h]) else none

structure Clock where
  now : Nat := 0
  wake : Nat := 0
  busy : Bool := false
  /-- When each call still open was made. -/
  sent : List (Nat × Nat) := []
  service : Rpc.State (List (Held Nat))
  deriving DecidableEq, Hashable

instance : BEq Clock := instBEqOfDecidableEq

/-- What the clock and the service may tell next. `onTime`: the clock never passes the wake asked
for, and the service answers every call by its deadline, never `unknown`, before the clock
reaches it. -/
def allow (cfg : Config) (minLife_ms : Nat) (onTime : Bool) (d : Clock) (x : In) : Option Clock :=
  let t := x.time
  if d.busy || t < d.now then none
  else match x with
    | .tick _ =>
      if onTime && (d.wake < t || (!d.service.pending.isEmpty && d.wake ≤ t)) then none
      else some { d with now := t, busy := true }
    | .reply _ call r _ =>
      let late := ((d.sent.lookup call).map fun s => decide (s + cfg.deadline_ms < t)).getD true
      let reply := match r with
        | .answer h => .answer (t, h)
        | .unknown => .unknown
      if onTime && (late || r == .unknown) then none
      else ((metadata minLife_ms).step d.service (.reply call reply)).map fun s =>
        { d with now := t, busy := true, service := s, sent := d.sent.filter (·.1 ∈ s.pending) }

/-- What the clock and the service see of a step: the fetch it makes, and when it wakes. -/
def observe (minLife_ms : Nat) (d : Clock) : Out → Clock
  | .step call w =>
    let service := match call with
      | some c => ((metadata minLife_ms).step d.service (.call c)).getD d.service
      | none => d.service
    { d with wake := w, busy := false, service
             sent := (call.map fun c => (c.id, d.now)).toList ++ d.sent }

/-- The machine beside the clock and the service, told each input they allow. -/
def take (cfg : Config) (minLife_ms : Nat) (onTime : Bool) (s : State Nat) (d : Clock) (x : In) :
    Option (State Nat × Clock) :=
  (allow cfg minLife_ms onTime d x).map fun d' =>
    let (s', outs) := refresherStep cfg s x
    (s', outs.foldl (observe minLife_ms) d')

def samples (cfg : Config) (horizon : Nat) (lifetimes jitters : List Nat) (d : Clock) : List In :=
  let times := ([d.now + 1, d.wake, d.wake + 1].filter (· ≤ horizon)).eraseDups
  let issued := d.service.server.length
  let replies := d.service.pending.eraseDups.flatMap fun call =>
    let sentAt := (d.sent.lookup call).getD d.now
    let at_ := ([d.now, sentAt + cfg.deadline_ms].filter (· ≤ horizon)).eraseDups
    at_.flatMap fun t => In.reply t call .unknown 0 ::
      lifetimes.flatMap fun life => jitters.map fun j => In.reply t call (.answer ⟨issued, t + life⟩) j
  times.map .tick ++ replies

def small : Config :=
  { margin_ms := 5, jitter_ms := 1, skew_ms := 1, deadline_ms := 2, backoff_ms := 1, maxBackoff_ms := 4 }

abbrev W := State Nat × Clock

def held (w : W) : Option (Held Nat) := w.1.held

def faults (cfg : Config := small) (horizon : Nat := 9) :=
  let m : Check.Model (W × Nat) (Option In) := {
    init := [(({}, { service := (metadata 0).start }), 0)]
    next := fun ((s, d), crashes) =>
      let ins := (samples cfg horizon [3, 9] [1] d).filterMap fun x =>
        (take cfg 0 false s d x).map fun w => (some x, (w, crashes))
      let crash := if crashes < 1 then [(none, (({}, d), crashes + 1))] else []
      ins ++ crash }
  (Check.search m
    [ .always "only credentials the service gave are held" fun w =>
        (held w.1).all (· ∈ w.1.2.service.server),
      .always "nothing within skew_ms of its expiry is handed out" fun w =>
        match current cfg w.1.1 w.1.2.now with
        | some c => w.1.2.service.server.any fun h =>
            h.creds == c && w.1.2.now + cfg.skew_ms < h.expires_ms
        | none => true,
      .always "the wait after failures stays within maxBackoff_ms" fun w =>
        w.1.1.backoff_ms ≤ cfg.maxBackoff_ms,
      .always "after a failure the next fetch is within maxBackoff_ms" fun w =>
        w.1.2.busy || w.1.1.backoff_ms == 0 ||
          match w.1.1.phase with
          | .waiting wake => wake ≤ w.1.2.now + cfg.maxBackoff_ms
          | .fetching .. => true,
      .sometimes "credentials are refreshed" fun w => (held w.1).any (·.creds ≥ 1),
      .sometimes "a fetch fails while credentials held are handed out" fun w =>
        w.1.1.backoff_ms > 0 && (current cfg w.1.1 w.1.2.now).isSome,
      .sometimes "the wait reaches maxBackoff_ms" fun w =>
        w.1.1.backoff_ms == cfg.maxBackoff_ms ]).map Prod.fst

def answering (cfg : Config := small) (horizon : Nat := 22) :=
  Check.search
    { init := [({}, { service := (metadata 9).start })]
      next := fun (s, d) => (samples cfg horizon [9, 12] [0, 1] d).filterMap fun x =>
        (take cfg 9 true s d x).map (x, ·) : Check.Model W In }
    [ .always "once credentials are held, some are handed out at every moment" fun w =>
        w.2.busy || w.2.service.server.isEmpty ||
          (current cfg w.1 w.2.now).isSome,
      .sometimes "credentials are refreshed twice" fun w => (held w).any (·.creds ≥ 2) ]

/-- The margin shorter than the deadline and the skew: a configuration `Config.Valid` refuses. -/
def tight : Config := { small with margin_ms := 2 }

set_option compiler.extract_closed false in
def pureTasks : List (Unit → List (String × Bool)) :=
  [ fun _ =>
      let f := faults
      [("refresh: under faults, only fresh credentials the service gave are handed out, and the backoff is bounded",
        f.ok && f.witnesses.length == 3)],
    fun _ =>
      let a := answering
      [("refresh: answered in time, credentials are never missing once held",
        a.ok && a.witnesses.length == 1)],
    fun _ =>
      let gap := match (answering tight).failure with
        | some (.violated "once credentials are held, some are handed out at every moment" _) => true
        | _ => false
      [("refresh: with the margin shorter than the deadline, the checker finds a moment without them",
        gap && decide small.Valid && !decide tight.Valid)],
    fun _ =>
      let waiting (wake_ms : Nat) : State Nat := { phase := .waiting wake_ms }
      let fetching (giveUp_ms : Nat) : State Nat := { phase := .fetching 0 giveUp_ms }
      [("refresh: the edge waits until the wake or the fetch's end, a millisecond at least and a second at most",
        (waiting 5300).wait_ms 5000 == 300 && (fetching 5300).wait_ms 5000 == 300
          && (waiting 5000).wait_ms 5000 == 1 && (waiting 4000).wait_ms 5000 == 1
          && (waiting 6000).wait_ms 5000 == 1000 && (waiting 6001).wait_ms 5000 == 1000
          && (waiting 3600000).wait_ms 5000 == poll_max_ms)] ]

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) :=
  (pureTasks.map Task.spawn).flatMap Task.get

set_option compiler.extract_closed false in
def report (_ : Unit) : String :=
  faults.renderModel (fun _ => "") reprStr ++ "\n" ++ answering.renderModel (fun _ => "") reprStr

end Checks.Refresh
