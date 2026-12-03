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
public import Lanes.Web.IO.Cores
public import Lanes.Lib.Net.Percent

/-! # Live routes served: the live machine (`Db.Live`) on a thread of its own, fed by the store's announcements, a timer and the streams' pulls, its outputs handed to each stream's next pull -/

@[expose] public section

namespace Lanes.Http.Live

open Lanes.Db

structure Options where
  /-- The first signs tokens, and any verifies the tokens that name its id, so keys rotate
  without breaking a client mid-roll. A program with live routes and no key is refused. -/
  keys : List Auth.Signer := []
  cfg : Db.Live.Config := { watches_per_conn_max := tokens_max }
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

abbrev In := Db.Live.In Nat Nat Version Version (List Change) (List Span)

abbrev Out := Db.Live.Out Nat Nat

abbrev State := Db.Live.State Nat Nat Version Version (List Change) (List Span)

def footprint : Db.Live.Footprint Version Version (List Change) (List Span) :=
  { touches := Change.touches, sees := Version.atLeast, atLeast := Version.atLeast }

/-- The client: `lanesLive.watch(url, render)` fetches `url`, calls `render` with each body it
takes, and fetches it again when the server says it may have changed (`docs/LIVE.md`). -/
def script : String := include_str "live.js"

structure Runner where
  inbox : Std.CloseableChannel In
  /-- What waits for each stream's next pull. -/
  pending : IO.Ref (Std.HashMap Nat Pending)
  /-- When each stream was last pulled, and the number of its last event. -/
  streams : IO.Ref (Std.HashMap Nat (Nat × Nat))
  /-- Connections whose `.gone` could not enter a full inbox from a core's thread. -/
  gone : IO.Ref (List Nat)
  nextConn : IO.Ref Nat
  stopping : IO.Ref Bool
  stopListening : IO.Ref (BaseIO Unit)
  opts : Options
  keys : Auth.Keys

namespace Runner

/-- Keep an output for its stream's next pull; one for a stream let go of is dropped. -/
def take (r : Runner) (out : Out) : BaseIO Unit := do
  let c := match out with | .changed c _ | .resync c | .refused c _ | .full c => c
  if (← r.streams.get).contains c then r.pending.modify fun m => m.insert c ((m.getD c {}).add out)

/-- Start the machine, its timer, and a listener of `announcements`. -/
def start (opts : Options) (keys : Auth.Keys) (announcements : Announcements) : IO Runner := do
  let inbox ← Std.CloseableChannel.new (some (max 1 opts.inbox_max))
  let r : Runner := { inbox, pending := ← IO.mkRef {}, streams := ← IO.mkRef {}, gone := ← IO.mkRef []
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
      let deferred ← r.gone.modifyGet fun cs => (cs, [])
      for c in deferred do discard <| (inbox.sync.send (.gone c)).toBaseIO
      let now ← IO.monoMsNow
      if rechecked_ms + opts.recheck_ms ≤ now then
        if ← inbox.trySend .recheck then rechecked_ms := now
      discard <| inbox.trySend .tick
      let stale ← r.streams.modifyGet fun m =>
        let old := m.toList.filter fun (_, (at_, _)) => at_ + opts.lease_ms < now
        (old.map (·.1), old.foldl (fun m (c, _) => m.erase c) m)
      for c in stale do
        discard <| (inbox.sync.send (.gone c)).toBaseIO
        r.pending.modify (·.erase c)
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
    let now ← IO.monoMsNow
    -- Held before the machine hears of it, so that its first outputs are kept, bounded by conns_max.
    let taken ← r.streams.modifyGet fun m =>
      if m.size < r.opts.cfg.conns_max then (true, m.insert c (now, 1)) else (false, m)
    unless taken do return event 0 0 "full" "conns_max"
    unless ← r.inbox.trySend (.opened c) do
      r.streams.modify (·.erase c)
      return event 0 0 "busy" "inbox_max"
    for (w, i) in watches.zipIdx do
      if let some w := w then
        unless ← r.inbox.trySend (.watch c i w.spans w.version) do
          -- Let go of before `gone` is sent, so that no output for it is kept. Never block the core.
          r.streams.modify (·.erase c)
          r.pending.modify (·.erase c)
          unless ← r.inbox.trySend (.gone c) do r.gone.modify (c :: ·)
          return event 0 0 "busy" "inbox_max"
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
      let told ← r.pending.modifyGet fun m => match (m.getD c {}).next with
        | some (e, rest) => (some e, m.insert c rest)
        | none => (none, m)
      match told with
      | none => return Response.nothing
      | some (name, data) =>
        let still ← r.streams.modifyGet fun m =>
          if m.contains c then (true, m.insert c (now, n + 1)) else (false, m)
        if !still then return Response.finished
        return event c (n + 1) name data
  | none => return Response.finished

/-- Answer a pull of a live stream: the first opens it. -/
def pull (r : Runner) (request : Request) : BaseIO (Option Response) := do
  match Stream.msg? request with
  | some (.pull _ index after) =>
    if request.path != streamPath then return none
    if index == 0 then return some (← r.opened request) else return some (← r.pulled after)
  | some (.piece ..) | some (.abort _) | none => return none

/-- A route as its client fetches it again: its path and query, percent-encoded. -/
def route (r : Request) : String :=
  "/" ++ "/".intercalate (r.path.map percentEncode) ++
    if r.query.isEmpty then ""
    else "?" ++ "&".intercalate (r.query.map fun (k, v) => percentEncode k ++ "=" ++ percentEncode v)

/-- How the relay serves live routes (`Cores.Watching`): the script, and each request that
decodes as a live query once prepared, on the core's driver. Its response carries its token, its
version, and whether its client must watch it again. -/
def watching {Q A : Type} [DecidableEq Q] [DecidableEq A] (r : Runner) (live : Q → Bool)
    (bridge : Bridge (Relay.sig Q A)) : Cores.Watching Q A where
  query request :=
    if request.path == scriptPath then
      some (.inr (Response.withHeader { body := script.toUTF8 } "content-type" "text/javascript"))
    else match bridge.decode 0 request with
      | .ok (Relay.In.request _ q) => if live q then some (.inl q) else none
      | .ok (Relay.In.store _) | .error _ => none
  respond request result := do
    let encoded := fun (o : Relay.Out Q A) => ((bridge.encode o).map (·.2)).getD Cores.Core.unprepared
    match result with
    | .failed _ => return encoded (.failed 0)
    | .unknown => return encoded (.unknown 0)
    | .committed (a, v, spans) =>
      let base := encoded (.answered 0 a)
      let now_s := (← Log.wallMs) / 1000
      let w : Watch := { route := route request, version := v, spans }
      let old := (request.header? watchingHeader).bind (Watch.ofToken? r.keys now_s)
      let added := headers v (w.token r.keys (now_s + r.opts.token_s)) (rewatch old w)
      return { base with headers := base.headers ++ added }

end Runner

end Lanes.Http.Live
