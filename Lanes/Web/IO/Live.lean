/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Live
public import Lanes.Db.Store
public import Lanes.Web.Http.LiveWire
public import Lanes.Web.Http.Stream
public import Std.Sync.Channel
public import Std.Data.HashMap
public import Lanes.Db.Relay
public import Lanes.Web.Http.Gate
public import Lanes.Runtime.IO.Log

/-! # Live routes served: the live machine (`Db.Live`) on a thread of its own, fed by the store's announcements, a timer and the streams' pulls, its outputs handed to each stream's next pull -/

@[expose] public section

namespace Lanes.Http.Live

open Lanes.Db

structure Options where
  /-- The first signs tokens, and any verifies the tokens that name its id, so keys rotate
  without breaking a client mid-roll. A program with live routes and no key is refused. -/
  keys : List Auth.Signer := []
  cfg : Db.Live.Config := {}
  /-- Each tick waits `tick_ms` and up to `jitter_ms` more. -/
  tick_ms : Nat := 50
  jitter_ms : Nat := 25
  /-- Every watch is told within `cfg.interval` re-checks of this, whatever the store announced
  (`docs/LIVE.md`, "Timing"). -/
  recheck_ms : Nat := 30000
  /-- A stream not pulled for this long is gone. -/
  lease_ms : Nat := 30000
  /-- How long a token is good for. -/
  token_s : Nat := 86400
  /-- Inputs waiting for the machine; a pull or a tick past it is refused. -/
  inbox_max : Nat := 4096

def Options.signing (o : Options) : Option Auth.Keys :=
  match o.keys with
  | [] => none
  | current :: previous => some { current, previous }

abbrev In := Db.Live.In Nat Nat Nat Version (List Change) (List Span)

abbrev Out := Db.Live.Out Nat Nat

abbrev State := Db.Live.State Nat Nat Nat Version (List Change) (List Span)

def footprint : Db.Live.Footprint Nat Version (List Change) (List Span) :=
  { touches := Change.touches, sees := Version.sees, atLeast := Version.atLeast }

/-- What a stream's next pull is answered with, of the outputs for it since the last. -/
def render (outs : List Out) : Option (String × String) :=
  if outs.any (· matches .full _) then some ("full", "watches_max")
  else if outs.any (· matches .resync _) then some ("resync", "all")
  else
    let changed := outs.flatMap fun | .changed _ qs => qs | .resync _ | .refused .. | .full _ => []
    let refused := outs.flatMap fun | .refused _ q => [q] | .changed .. | .resync _ | .full _ => []
    if !refused.isEmpty then some ("refused", " ".intercalate (refused.map toString))
    else if !changed.isEmpty then some ("changed", " ".intercalate (changed.eraseDups.map toString))
    else none

/-- The client: `lanesLive.watch(url, render)` fetches `url`, calls `render` with each body it
takes, and fetches it again when the server says it may have changed (`docs/LIVE.md`). -/
def script : String := include_str "live.js"

structure Runner where
  inbox : Std.CloseableChannel In
  /-- The outputs for each stream since its last pull. -/
  pending : IO.Ref (Std.HashMap Nat (List Out))
  /-- When each stream was last pulled, and the number of its last event. -/
  streams : IO.Ref (Std.HashMap Nat (Nat × Nat))
  nextConn : IO.Ref Nat
  stopping : IO.Ref Bool
  stopListening : IO.Ref (BaseIO Unit)
  opts : Options
  keys : Auth.Keys

namespace Runner

def take (r : Runner) (out : Out) : BaseIO Unit :=
  let c := match out with | .changed c _ | .resync c | .refused c _ | .full c => c
  r.pending.modify fun m => m.insert c ((m.getD c []) ++ [out])

/-- Start the machine, its timer, and a listener of `announcements`. -/
def start (opts : Options) (keys : Auth.Keys) (announcements : Announcements) : IO Runner := do
  let inbox ← Std.CloseableChannel.new (some (max 1 opts.inbox_max))
  let r : Runner := { inbox, pending := ← IO.mkRef {}, streams := ← IO.mkRef {}
                      nextConn := ← IO.mkRef (((← IO.getRandomBytes 4).foldl (fun n b => 256 * n + b.toNat) 0) + 1)
                      stopping := ← IO.mkRef false, stopListening := ← IO.mkRef (pure ()), opts, keys }
  let machine : IO Unit := do
    let mut s : State := {}
    repeat
      let some x ← inbox.sync.recv | break
      let (s', outs) := Db.Live.step opts.cfg footprint s x
      s := s'
      for o in outs do r.take o
  discard <| IO.asTask machine (prio := .dedicated)
  let timer : IO Unit := do
    let mut rechecked_ms ← IO.monoMsNow
    while !(← r.stopping.get) do
      let jitter := ((← IO.getRandomBytes 2).foldl (fun n b => 256 * n + b.toNat) 0) % (opts.jitter_ms + 1)
      IO.sleep (opts.tick_ms + jitter).toUInt32
      let now ← IO.monoMsNow
      if rechecked_ms + opts.recheck_ms ≤ now then
        rechecked_ms := now
        discard <| inbox.trySend .recheck
      discard <| inbox.trySend .tick
      let stale ← r.streams.modifyGet fun m =>
        let old := m.toList.filter fun (_, (at_, _)) => at_ + opts.lease_ms < now
        (old.map (·.1), old.foldl (fun m (c, _) => m.erase c) m)
      for c in stale do
        r.pending.modify (·.erase c)
        discard <| inbox.sync.send (.gone c)
  discard <| IO.asTask timer (prio := .dedicated)
  -- Sent blocking: an announcement is never dropped for a full inbox; the store holds the rest.
  let stop ← announcements.listen fun
    | .commit k cs => discard (inbox.sync.send (.commit k cs)).toBaseIO
    | .lost v => discard (inbox.sync.send (.lost v)).toBaseIO
  r.stopListening.set stop
  return r

def stop (r : Runner) : BaseIO Unit := do
  r.stopping.set true
  (← r.stopListening.get)
  discard <| r.inbox.close.toBaseIO

/-- A stream's first pull: its watches, from the tokens of its request; or why it is refused. -/
def opened (r : Runner) (head : Request) : BaseIO Response := do
  let now_s := (← Log.wallMs) / 1000
  match tokens head with
  | .error why => return event 0 0 "denied" why
  | .ok ts =>
    let watches := ts.map (Watch.ofToken? r.keys now_s)
    if watches.any (·.isNone) then return event 0 0 "denied" "a token does not verify"
    let c ← r.nextConn.modifyGet fun n => (n, n + 1)
    r.streams.modify (·.insert c (← IO.monoMsNow, 1))
    unless ← r.inbox.trySend (.opened c) do return event 0 0 "busy" "inbox_max"
    for (w, i) in watches.zipIdx do
      if let some w := w then
        unless ← r.inbox.trySend (.watch c i w.spans w.version) do
          r.pending.modify fun m => m.insert c ((m.getD c []) ++ [.resync c])
    return event c 1 "watching" (toString watches.length)

/-- A stream's later pull: what was given for it since the last, or nothing yet; a stream the
runner does not hold ends, so that its client opens another and fetches again. -/
def pulled (r : Runner) (after : Option String) : BaseIO Response := do
  match after.bind eventId? with
  | some (c, _) =>
    let now ← IO.monoMsNow
    let held ← r.streams.modifyGet fun m => match m.get? c with
      | some (_, n) => (some n, m.insert c (now, n))
      | none => (none, m)
    match held with
    | none => return Response.finished
    | some n =>
      let outs ← r.pending.modifyGet fun m => (m.getD c [], m.erase c)
      match render outs with
      | none => return Response.nothing
      | some (name, data) =>
        r.streams.modify (·.insert c (now, n + 1))
        return event c (n + 1) name data
  | none => return Response.finished

/-- Answer a pull of a live stream: the first opens it. -/
def pull (r : Runner) (request : Request) : BaseIO (Option Response) := do
  match Stream.msg? request with
  | some (.pull _ index after) =>
    if request.path != streamPath then return none
    if index == 0 then return some (← r.opened request) else return some (← r.pulled after)
  | some (.piece ..) | none => return none

/-- A route as its client fetches it again: its path and query. -/
def route (r : Request) : String :=
  "/" ++ "/".intercalate r.path ++
    if r.query.isEmpty then "" else "?" ++ "&".intercalate (r.query.map fun (k, v) => k ++ "=" ++ v)

/-- Whether `answer` answers a request: the script, or a live route. -/
def arrives {Q A : Type} [DecidableEq Q] [DecidableEq A] (live : Q → Bool) (bridge : Bridge (Relay.sig Q A))
    (request : Request) : Bool :=
  request.path == scriptPath ||
    match bridge.decode 0 (bridge.prepare request) with
    | .ok (Relay.In.request _ q) => live q
    | .ok (Relay.In.store _) | .error _ => false

/-- A live route's response, with its token, its version, and whether its client must watch it
again; or `none` for a request that is no live route. -/
def answer {Q A : Type} [DecidableEq Q] [DecidableEq A] (r : Runner) (live : Q → Bool) (watch : Q → Std.Async.Async (Result (A × Version × List Span)))
    (bridge : Bridge (Relay.sig Q A)) (request : Request) : IO (Option Response) := do
  if request.path == scriptPath then return some (Response.withHeader { body := script.toUTF8 } "content-type" "text/javascript")
  match bridge.decode 0 (bridge.prepare request) with
  | .ok (Relay.In.request _ q) =>
    if !live q then return none
    let encoded := fun (o : Relay.Out Q A) => (bridge.encode o).map (·.2)
    match ← IO.wait (← (watch q).asTask) with
    | .error _ => return encoded (.unknown 0)
    | .ok (.failed _) => return encoded (.failed 0)
    | .ok .unknown => return encoded (.unknown 0)
    | .ok (.committed (a, v, spans)) =>
      let some base := encoded (.answered 0 a) | return none
      let now_s := (← Log.wallMs) / 1000
      let w : Watch := { route := route request, version := v, spans }
      let fresh := match (request.header? watchingHeader).bind (Watch.ofToken? r.keys now_s) with
        | some old => !(old.route == w.route && covered old.spans spans)
        | none => true
      let headers := [("lanes-version", Live.version v), (rewatchHeader, if fresh then "1" else "0")]
        ++ ((w.token r.keys (now_s + r.opts.token_s)).map (tokenHeader, ·)).toList
      return some { base with headers := base.headers ++ headers }
  | .ok (Relay.In.store _) | .error _ => return none

end Runner

end Lanes.Http.Live
