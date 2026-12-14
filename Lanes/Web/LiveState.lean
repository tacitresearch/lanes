/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Live
public import Lanes.Db.Store
public import Lanes.Web.Http.LiveWire
public import Lanes.Web.Http.Gate
public import Lanes.Web.Http.Router
public import Lanes.Web.Http.TrustedProxy
public import Lanes.Web.Http.Ops
public import Std.Data.HashMap
public import Std.Data.HashSet

/-! Pure live-route subscription table state machine, lease min-heap, token/watch verification,
expiry/revocation transitions, and pull/disconnect decisions (`Lanes/Web/IO/Live.lean`). -/

@[expose] public section

namespace Lanes.Http.Live

open Lanes.Db
open Lanes.Runtime (ReqId)

/-- How a request that an unlisted proxy passed on (`unlistedProxy`) is counted. -/
inductive Forwarded where
  /-- As of no known client: only the instance's limits hold it. Behind a proxy left out of
  `Router.proxy`, whose address every client would share, live updates keep working; a client
  reaching the server directly may also say it was forwarded, and so hold more than a share. -/
  | unknown
  /-- By its peer's address: a client reaching the server directly is held to its share whatever
  it says; behind a proxy left out of `Router.proxy`, every client shares the proxy's. -/
  | peer
  deriving DecidableEq, Repr

/-- The key live tokens are signed with, as a server starts. -/
inductive StartKey where
  /-- The keys given: by the operator (`LANES_LIVE_KEY`) or by the application. -/
  | given
  /-- A key made at start: only this process serves the store, so no other instance verifies its
  tokens. -/
  | fresh
  /-- Not started: why. -/
  | refused (why : String)
  deriving DecidableEq, Repr

/-- The key a server on the store `choice` signs live tokens with: those given (`keyed`), else a
fresh one, unless the store is the database, which other instances share, and some table is
watched (`watched`), so that a token one instance signed would fail on the next. -/
def startKey (choice : Db.Choice) (watched keyed : Bool) : StartKey :=
  match keyed, choice with
  | true, _ => .given
  | false, .none | false, .memory | false, .sqlite _ => .fresh
  | false, .postgres =>
    if watched then
      .refused "LANES_LIVE_KEY is not set: instances that share the database must sign live tokens with one key; set it to the same secret on every instance"
    else .fresh

structure Options where
  /-- The first signs tokens, and any verifies the tokens that name its id, so keys rotate
  without breaking a client mid-roll. A program with live routes and no key is refused. -/
  keys : List Auth.Signer := []
  cfg : Db.Live.Config := { watches_per_conn_max := subWatches_max }
  /-- Each tick waits `tick_ms` and up to `jitter_ms` more. -/
  tick_ms : Nat := 50
  jitter_ms : Nat := 25
  /-- Every watch is told within `cfg.interval` re-checks of this, whatever the store announced
  (`docs/LIVE.md`, "Timing"). -/
  recheck_ms : Nat := 30000
  /-- How a request an unlisted proxy passed on is counted (`clientOf`): `.peer` for a server
  clients reach directly, with no proxy in front. -/
  forwarded : Forwarded := .unknown
  /-- A POST subscription whose stream closed keeps its handle this long, detached (`Detached`):
  what it held in the live machine is let go at once, and a stream that opens on the handle
  meanwhile takes up its watches again. It counts against its client and `conns_max` meanwhile. -/
  grace_ms : Nat := 5000
  /-- A stream not pulled for this long is gone. -/
  lease_ms : Nat := 30000
  /-- How long a token is good for. -/
  token_s : Nat := 86400
  /-- Maximum byte size of emitted watch tokens (default `Live.token_max`; raise up to
  `Live.subToken_max` for POST-only subscriptions to avoid coarsening wide spans). -/
  token_max : Nat := Live.token_max
  /-- Inputs waiting for the machine; a pull or a tick past it is refused. -/
  inbox_max : Nat := 4096
  /-- Extracts the authenticated session binding for watch tokens from a request (`none` when
  unauthenticated). -/
  sessionOf : Request → Option String := fun _ => none
  /-- How often the background timer polls `Router.liveCheckSession` for active sessions. -/
  revocationCheck_ms : Nat := 1000
  /-- Whether to set the `Secure` attribute on the `Path=/_lanes/live` stateless subscription cookie. -/
  cookieSecure : Bool := false
  /-- Public origin enforced via `Request.sameOrigin` on `POST /_lanes/live` when set
  (`App.run` populates this automatically from the resolved public origin). -/
  origin : Option String := none

def Options.signing (o : Options) : Option Auth.Keys :=
  match o.keys with
  | [] => none
  | current :: previous => some { current, previous }

export Lanes.Db.Live (In Out State IndexedState Client)

/-- The address a client's share of live connections is counted under: an IPv4 address as it is,
also one a dual-stack listener reads as IPv4-mapped (`::ffff:a.b.c.d`), and any other IPv6 address
by its `/64`, which one client is commonly given whole. -/
def peerKey : Ip.Addr → Ip.Addr
  | .v4 n => .v4 n
  | .v6 n =>
    if n.val / 2 ^ 32 = 0xffff then .v4 ⟨n.val % 2 ^ 32, Nat.mod_lt _ (by decide)⟩
    else .v6 ⟨n.val / 2 ^ 64 * 2 ^ 64, Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) n.isLt⟩

/-- Whether the request says it was passed on (`Ops.relayed`: `X-Forwarded-For`, `Forwarded`,
`X-Real-IP` or `Via`) by a peer `proxy` does not list: a proxy left out of `Router.proxy`, or a
client that says so of itself. -/
def unlistedProxy (proxy : TrustedProxyConfig) (req : Request) : Bool :=
  req.peerAddr.any (!proxy.isTrusted ·) && Ops.relayed req

/-- Whom a request's live connection is counted against (`Db.Live.Client`): its session where
`sessionOf` finds one, else the address it came from, through `proxy`'s trusted proxies. A request
with no address is `unknown`, which only the instance's limits hold; so is one an unlisted proxy
passed on (`unlistedProxy`), unless `Options.forwarded` counts it by its peer. -/
def clientOf (opts : Options) (proxy : TrustedProxyConfig) (req : Request) : Client :=
  match opts.sessionOf req with
  | some session => .session session
  | none =>
    match unlistedProxy proxy req, opts.forwarded, (proxy.resolveClient req).clientIp with
    | true, .unknown, _ => .unknown
    | true, .peer, some ip | false, _, some ip => .peer (peerKey ip)
    | _, _, none => .unknown

def footprint : Db.Live.Matcher :=
  { touches := Change.touches, sees := Version.atLeast, atLeast := Version.atLeast }

/-- Bucket index spec tying `Db.Live.Indexed` to `Span.buckets` and `Change.buckets`. -/
def indexSpec : Db.Live.IndexSpec where
  fp := footprint
  readBuckets spans := (spans.flatMap Span.buckets).eraseDups
  writeBuckets cs := (cs.flatMap Change.buckets).eraseDups

/-- Per-stream lease timestamp, event counter, session binding, watch expiry, revocation flag,
optional POST subscription handle, watch table `(watchId → (Watch, expires_s))`, and pending events
stored atomically together so eviction, auth re-check, and delivery cannot race. -/
structure StreamSlot where
  lastPulled_ms : Nat
  lastEvent : Nat
  /-- Whom it is counted against (`Db.Live.Config.conns_per_client_max`). -/
  client : Client
  session : Option String := none
  expires_s : Nat := 0
  pending : Pending := {}
  revoked : Bool := false
  handle : Option String := none
  watches : Std.HashMap Nat (Watch × Nat) := {}
  /-- Owning HTTP stream `headId` on its core loop, used for <1ms push wake-pipe delivery (#647). -/
  headId : Option ReqId := none

/-- A POST subscription whose stream closed, held under its handle for `Options.grace_ms` with no
connection: the live machine holds nothing of it, and a stream that opens on the handle meanwhile
takes its watches up again on a new connection. It still counts against its client. -/
structure Detached where
  client : Client
  session : Option String
  expires_s : Nat
  watches : Std.HashMap Nat (Watch × Nat)
  /-- When `.gone` was sent for its connection; its grace runs from then. -/
  at_ms : Nat := 0

/-- Active streams, POST handle index, HTTP headId reverse index, and connections awaiting `.gone`
delivery to `Db.Live`, held in one reference so `active.size + gone.size ≤ conns_max` and handles
never leak. -/
structure StreamTable where
  active : Std.HashMap Nat StreamSlot := {}
  handles : Std.HashMap String Nat := {}
  byHead : Std.HashMap ReqId Nat := {}
  /-- Connections let go of whose `.gone` is not yet sent. -/
  gone : Std.HashSet Nat := ∅
  /-- Each connection the live machine may still hold, with its client: those `active` and those
  `gone`. The machine hears `.gone` before any later opening, so it never holds more of a client's
  connections than these. -/
  owners : Std.HashMap Nat Client := {}
  /-- Connections `gone` whose POST handle is kept detached once `.gone` is sent (`told`). -/
  parked : Std.HashMap Nat (String × Detached) := {}
  /-- POST subscriptions kept detached, by handle (`Detached`). -/
  detached : Std.HashMap String Detached := {}
  /-- Each client's streams: its `owners` and its `detached`, for clients with one. -/
  held : Std.HashMap Client Nat := {}

namespace Shell

def heapPush (h : Array (Nat × Nat)) (item : Nat × Nat) : Array (Nat × Nat) :=
  -- The size is read before the push, so the push does not copy a still-referenced heap.
  let n := h.size
  siftUp n (h.push item) n
where
  siftUp : Nat → Array (Nat × Nat) → Nat → Array (Nat × Nat)
    | 0, a, _ => a
    | fuel + 1, a, i =>
      if i == 0 then a
      else
        let p := (i - 1) / 2
        if a[i]!.1 < a[p]!.1 then siftUp fuel (a.swapIfInBounds i p) p
        else a

private def heapPop (h : Array (Nat × Nat)) : Option ((Nat × Nat) × Array (Nat × Nat)) :=
  if h.isEmpty then none
  else
    let top := h[0]!
    let last := h[h.size - 1]!
    let rest := h.pop
    if rest.isEmpty then some (top, rest)
    else some (top, siftDown rest.size (rest.set! 0 last) 0)
where
  siftDown : Nat → Array (Nat × Nat) → Nat → Array (Nat × Nat)
    | 0, a, _ => a
    | fuel + 1, a, i =>
      let l := 2 * i + 1
      let r := l + 1
      if l < a.size then
        let best := if r < a.size && a[r]!.1 < a[l]!.1 then r else l
        if a[best]!.1 < a[i]!.1 then siftDown fuel (a.swapIfInBounds i best) best
        else a
      else a

/-- Drain every `(dueAt, connId)` entry with `dueAt < now` from the lease min-heap. -/
@[no_expose] def popDueLeases (leases : Array (Nat × Nat)) (now : Nat) :
    Array Nat × Array (Nat × Nat) :=
  go leases.size leases #[]
where
  go : Nat → Array (Nat × Nat) → Array Nat → Array Nat × Array (Nat × Nat)
    | 0, h, acc => (acc, h)
    | fuel + 1, h, acc =>
      match h[0]? with
      | some (dueAt, _) =>
        if dueAt < now then
          -- `h` is not mentioned past `heapPop`, so the pop updates the heap in place. A heap with
          -- a first entry always pops.
          match heapPop h with
          | some ((_, c), rest) => go fuel rest (acc.push c)
          | none => (acc, #[])
        else (acc, h)
      | none => (acc, h)

/-- Compute the earliest expiry timestamp across a watch map, or `fallback` if empty. -/
def minExpiry (ws : Std.HashMap Nat (Watch × Nat)) (fallback : Nat) : Nat :=
  match ws.fold (init := (none : Option Nat)) fun acc _ (_, exp) =>
    match acc with
    | none => some exp
    | some cur => some (min cur exp) with
  | some m => m
  | none => fallback

/-- Verify all POST subscription watch tokens against `keys`, `now_s`, `session`, and `maxTokBytes`. -/
def verifySubWatches (keys : Auth.Keys) (now_s : Nat) (session : Option String) (maxTokBytes : Nat)
    (ws : List SubWatch) : Option (List (Nat × Watch × Nat)) :=
  ws.mapM fun sw =>
    (Watch.ofTokenWithExpiryMax? keys now_s sw.token session maxTokBytes).map fun (w, exp) =>
      (sw.id, w, exp)

/-- Build the `watchId → (Watch, expires_s)` map from verified POST watch entries. -/
def watchExpiryMap (verified : List (Nat × Watch × Nat)) : Std.HashMap Nat (Watch × Nat) :=
  verified.foldl (init := ({} : Std.HashMap Nat (Watch × Nat))) fun m (id, w, exp) =>
    m.insert id (w, exp)

/-- Build a `StatelessSub` snapshot from a handle and its validated watch map. -/
def statelessSubOf (handle : String) (ws : Std.HashMap Nat (Watch × Nat)) : StatelessSub :=
  { handle
    watches := ws.toList.map fun (id, (watch, expires_s)) => { id, watch, expires_s } }

/-- Whether an input to `Db.Live.Indexed.step` should trigger immediate coalescing and `.tick` flush. -/
def needsFlush (x : In) (s : IndexedState) : Bool :=
  match x with
  | .commit .. | .lost _ => !s.dirtySet.isEmpty || s.lost
  | .opened .. | .watch .. | .unwatch .. | .gone _ | .tick | .recheck => false

/-- Whether a stream is let in, or why not. -/
inductive Admit where
  | ok
  /-- The instance holds `conns_max` streams. -/
  | full
  /-- The client holds `conns_per_client_max` streams. -/
  | share
  /-- The handle drawn is in use. -/
  | taken
  deriving DecidableEq, Repr

inductive SubLookup where
  | missing
  | revoked (c : Nat)
  | mismatch
  | limit
  /-- Done; `c` is the connection to tell the live machine, none for a detached handle. -/
  | ok (c : Option Nat) (count : Nat)

/-- Partition a `SubLookup` into either an HTTP error response (plus optional evicted conn id) or
the accepted `(connId, watchCount)` pair. -/
def SubLookup.asExcept : SubLookup → Except (Option Nat × Response) (Option Nat × Nat)
  | .missing => .error (none, SubResponse.toHttpResponse 404 (.err "not_found" "unknown subscription handle"))
  | .revoked c => .error (some c, SubResponse.toHttpResponse 401 (.err "expired" "session revoked"))
  | .mismatch => .error (none, SubResponse.toHttpResponse 403 (.err "denied" "session mismatch"))
  | .limit => .error (none, SubResponse.toHttpResponse 400 (.err "limit" "watches_per_conn_max"))
  | .ok c count => .ok (c, count)

/-- What one `upsertSub` wrote on connection `c`: each watch id it set, with the entry before and
the entry it wrote. -/
structure UpsertUndo where
  c : Nat
  touched : List (Nat × Option (Watch × Nat) × Option (Watch × Nat))
  fallback_s : Nat

inductive AttachOutcome where
  | missing
  | revoked (c : Nat)
  | denied (c : Nat)
  | ok (c : Nat) (evId : Nat) (count : Nat)
  /-- A detached handle opened again on connection `c`, with these watches, which the live
  machine is to be told of. -/
  | reopened (c : Nat) (k : Client) (watches : List (Nat × Watch))
  /-- A detached handle with no room to open again: it is kept, as it was. -/
  | refused (why : Admit)

/-- The answer and the connection evicted, for every outcome but `reopened`, which opens a
stream. -/
def AttachOutcome.response : AttachOutcome → Option Nat × Stream.Part
  | .missing | .reopened .. => (none, event 0 0 "denied" "unknown subscription handle")
  | .refused .share => (none, event 0 0 "full" "conns_per_client_max")
  | .refused _ => (none, event 0 0 "full" "conns_max")
  | .revoked c => (some c, event 0 0 "expired" "session revoked")
  | .denied c => (some c, event 0 0 "denied" "session or token expired")
  | .ok c evId count => (none, event c evId "watching" (toString count))

inductive PullOutcome where
  | finished
  | denied
  | expired
  | nothing
  | emit (evId : Nat) (name data : String)

def PullOutcome.response (c : Nat) : PullOutcome → Bool × Stream.Part
  | .finished => (false, .finish)
  | .expired => (true, event 0 0 "expired" "session revoked")
  | .denied => (true, event 0 0 "denied" "session or token expired")
  | .nothing => (false, .nothing)
  | .emit evId name data => (false, event c evId name data)

/-- What a live query that read `spans` at `v` gives `route` (the request's own,
`Request.target`) at `now_s`: a token of the route, the version and the spans under the first
key, and whether the token the request watches under must be replaced. -/
def mint (opts : Options) (keys : Auth.Keys) (now_s : Nat) (req : Request) (route : String)
    (v : Version) (spans : List Span) : LiveToken :=
  let session := opts.sessionOf req
  let w : Watch := { route, version := v, spans }
  let old? := (req.header? watchingHeader).bind fun t =>
    Watch.ofTokenWithMax? keys now_s t session opts.token_max
  { route, version := v.xmax
    token := w.tokenWithMax keys (now_s + opts.token_s) session opts.token_max
    versionHeader := some (version v), rewatch := rewatch old? w }

end Shell

namespace StreamTable

open Shell

/-- The streams client `k` holds on this instance: connections the live machine may still hold,
and handles kept detached. -/
def clientConns (st : StreamTable) (k : Client) : Nat := st.held.getD k 0

/-- The streams the instance holds: active, let go and not yet told the machine, and detached. -/
def size (st : StreamTable) : Nat := st.active.size + st.gone.size + st.detached.size

/-- Whether a new stream of client `k` is let in: under `conns_max` streams (`size`), and, for a
client whose shares are applied, under its share (`clientConns`). -/
def room (st : StreamTable) (cfg : Db.Live.Config) (k : Client) : Admit :=
  if cfg.conns_max ≤ st.size then .full
  else if k.shared && cfg.conns_per_client_max ≤ st.clientConns k then .share
  else .ok

/-- One stream more of client `k`. -/
def hold (st : StreamTable) (k : Client) : StreamTable :=
  { st with held := st.held.insert k (st.held.getD k 0 + 1) }

/-- One stream fewer of client `k`. -/
def release (st : StreamTable) (k : Client) : StreamTable :=
  let n := st.held.getD k 0
  { st with held := if n ≤ 1 then st.held.erase k else st.held.insert k (n - 1) }

/-- Connection `c` of client `k` let in: the machine may hold it from now. -/
def own (st : StreamTable) (c : Nat) (k : Client) : StreamTable :=
  ({ st with owners := st.owners.insert c k }).hold k

/-- `.gone c` sent to the machine at `now`: `c` is not waited on, and the machine holds it no more.
A POST handle parked with it is kept detached from now, still counted against its client;
otherwise `c` counts against its client no more. -/
def told (st : StreamTable) (c now : Nat) : StreamTable :=
  let st := { st with gone := st.gone.erase c }
  match st.owners[c]? with
  | none => st
  | some k =>
    let st := { st with owners := st.owners.erase c }
    match st.parked[c]? with
    | some (h, d) =>
      let st := { st with parked := st.parked.erase c }
      -- A stream that opened on the handle from its cookie meanwhile holds it: nothing to keep.
      if st.handles.contains h || st.detached.contains h then st.release k
      else { st with detached := st.detached.insert h { d with at_ms := now } }
    | none => st.release k

/-- Let go of active connection `c`: it waits in `gone` for `.gone` to be sent. A connection not
active is left as it is, so `.gone` is sent for each at most once. -/
def evict (st : StreamTable) (c : Nat) : StreamTable :=
  match st.active.get? c with
  | none => st
  | some slot =>
    let hs := match slot.handle with
      | some h => st.handles.erase h
      | none => st.handles
    let bh := match slot.headId with
      | some hid => st.byHead.erase hid
      | none => st.byHead
    { st with active := st.active.erase c, handles := hs, byHead := bh, gone := st.gone.insert c }

/-- Forget detached handle `h`, which counts against its client no more. -/
def dropDetached (st : StreamTable) (h : String) : StreamTable :=
  match st.detached[h]? with
  | none => st
  | some d => ({ st with detached := st.detached.erase h }).release d.client

/-- Forget detached handles whose grace has ended by `now`. -/
def expireDetached (st : StreamTable) (grace_ms now : Nat) : StreamTable :=
  st.detached.fold (init := st) fun acc h d =>
    if d.at_ms + grace_ms < now then acc.dropDetached h else acc

/-- Each stream is counted once, against one client: no connection both active and gone; the
machine may hold exactly the connections active or gone (`owners`); a parked handle waits on a
connection gone; a detached handle names no active stream; and each client's count is its
connections the machine may hold and its detached handles. -/
def accounted (st : StreamTable) : Bool :=
  let expected : Std.HashMap Client Nat :=
    let fromOwners := st.owners.fold (init := ({} : Std.HashMap Client Nat)) fun m _ k =>
      m.insert k (m.getD k 0 + 1)
    st.detached.fold (init := fromOwners) fun m _ d => m.insert d.client (m.getD d.client 0 + 1)
  st.active.keys.all (!st.gone.contains ·)
    && st.owners.keys.all (fun c => st.active.contains c || st.gone.contains c)
    && st.active.keys.all st.owners.contains && st.gone.toList.all st.owners.contains
    && st.parked.keys.all st.gone.contains
    && st.detached.keys.all (!st.handles.contains ·)
    && expected.toList.all (fun (k, n) => st.held.getD k 0 == n)
    && st.held.toList.all (fun (k, n) => expected.getD k 0 == n)

/-- Enqueue a `Db.Live.Out` onto its stream slot and return its owning `headId` to wake, if active. -/
def takeOut (st : StreamTable) (out : Out) : Option ReqId × StreamTable :=
  let c := out.conn
  match st.active.get? c with
  | some slot =>
    if slot.revoked then (none, st)
    else (slot.headId, { st with active := st.active.insert c { slot with pending := slot.pending.add out } })
  | none => (none, st)

/-- Mark every non-revoked stream belonging to `session` as revoked, returning `(count, wakeHeadIds)`. -/
def revokeSession (st : StreamTable) (session : String) : (Nat × Array ReqId) × StreamTable :=
  let (count, wakeIds, active') := st.active.fold (init := (0, (#[] : Array ReqId), st.active))
    fun (n, ws, m) c slot =>
      if slot.session == some session && !slot.revoked then
        let ws' := match slot.headId with | some hid => ws.push hid | none => ws
        (n + 1, ws', m.insert c { slot with revoked := true, pending := {} })
      else (n, ws, m)
  -- A detached handle of the session is forgotten: it has no stream to tell.
  let st := { st with active := active', parked := st.parked.filter fun _ (_, d) => d.session != some session }
  let st := st.detached.fold (init := st) fun acc h d =>
    if d.session == some session then acc.dropDetached h else acc
  ((count, wakeIds), st)

/-- Distinct non-revoked authenticated session strings currently active in `st` (anonymous
`none` streams are excluded so revocation polling never queries the database for them). -/
def activeSessions (st : StreamTable) : List String :=
  (st.active.fold (init := (∅ : Std.HashSet String)) fun acc _ slot =>
    match slot.revoked, slot.session with
    | false, some s => acc.insert s
    | _, _ => acc).toList

/-- Partition candidate lease expirations into `(staleConns, renewedLeases)` and evict stale streams. -/
def expireCandidates (st : StreamTable) (candidates : Array Nat) (lease_ms now : Nat) :
    (Array Nat × Array (Nat × Nat)) × StreamTable :=
  let (stale, renew, st') := candidates.foldl (init := (#[], #[], st))
    fun (stale, renew, tbl) c =>
      match tbl.active.get? c with
      | none => (stale, renew, tbl)
      | some slot =>
        if slot.lastPulled_ms + lease_ms < now then
          (stale.push c, renew, tbl.evict c)
        else
          (stale, renew.push (slot.lastPulled_ms + lease_ms, c), tbl)
  ((stale, renew), st')

/-- Reserve a POST subscription slot for client `k` if there is `room` and `handle` is unused (a
handle in use is answered `taken`). -/
def createSub (st : StreamTable) (cfg : Db.Live.Config) (c : Nat) (handle : String)
    (session : Option String) (k : Client) (now expires_s : Nat)
    (watchMap : Std.HashMap Nat (Watch × Nat)) : Admit × StreamTable :=
  match st.room cfg k with
  | .ok =>
    if st.handles.contains handle || st.detached.contains handle then (.taken, st)
    else
      let slot : StreamSlot := {
        lastPulled_ms := now, lastEvent := 0, client := k, session, expires_s,
        handle := some handle, watches := watchMap }
      (.ok, ({ st with active := st.active.insert c slot, handles := st.handles.insert handle c }).own c k)
  | refused => (refused, st)

/-- Undo a `createSub` whose opening the machine did not take: it never held `c`. -/
def rollbackSub (st : StreamTable) (c : Nat) (handle : String) : StreamTable :=
  let st := { st with active := st.active.erase c, handles := st.handles.erase handle }
  match st.owners[c]? with
  | none => st
  | some k => ({ st with owners := st.owners.erase c }).release k

/-- Hydrate a verified stateless subscription of client `k` onto this instance if there is
`room` (zero shared RAM across replicas). -/
def hydrateStateless (st : StreamTable) (cfg : Db.Live.Config) (c : Nat) (sub : StatelessSub)
    (session : Option String) (k : Client) (now now_s token_s : Nat) (headId : Option ReqId)
    (registerHandle : Bool := true) : Admit × StreamTable :=
  match st.room cfg k with
  | .ok =>
    let watchMap := sub.watches.foldl (init := ({} : Std.HashMap Nat (Watch × Nat)))
      fun m sw => m.insert sw.id (sw.watch, sw.expires_s)
    let expires_s := minExpiry watchMap (now_s + token_s)
    let byHead' := match headId with
      | some hid => st.byHead.insert hid c
      | none => st.byHead
    let lastEvent := if headId.isSome then 1 else 0
    let claimHandle := registerHandle && !st.handles.contains sub.handle && !st.detached.contains sub.handle
    let slot : StreamSlot := {
      lastPulled_ms := now, lastEvent, client := k, session, expires_s,
      handle := if claimHandle then some sub.handle else none, watches := watchMap, headId }
    let handles' := if claimHandle then st.handles.insert sub.handle c else st.handles
    (.ok, ({ st with active := st.active.insert c slot, handles := handles', byHead := byHead' }).own c k)
  | refused => (refused, st)

/-- Insert or update watches on an existing POST subscription handle, returning the updated
`(StatelessSub, expires_s)` snapshot on success for minting a fresh stateless cookie. -/
def upsertSub (st : StreamTable) (watches_max token_s now now_s : Nat)
    (handle : String) (session : Option String) (verified : List (Nat × Watch × Nat)) :
    (SubLookup × Option (StatelessSub × Nat × UpsertUndo)) × StreamTable :=
  match st.handles.get? handle with
  | none =>
    -- A detached handle keeps the watches for its stream to take up; the machine hears nothing.
    match st.detached[handle]? with
    | none => ((.missing, none), st)
    | some d =>
      if d.session != session then ((.mismatch, none), st)
      else
        let watches' := verified.foldl (init := d.watches) fun m (id, w, exp) => m.insert id (w, exp)
        if watches'.size > watches_max then ((.limit, none), st)
        else
          let expires_s := minExpiry watches' (now_s + token_s)
          let undo : UpsertUndo := { c := 0, fallback_s := now_s + token_s, touched := [] }
          ((.ok none watches'.size, some (statelessSubOf handle watches', expires_s, undo)),
            { st with detached := st.detached.insert handle { d with watches := watches', expires_s } })
  | some c =>
    match st.active.get? c with
    | none => ((.missing, none), { st with handles := st.handles.erase handle })
    | some slot =>
      if slot.revoked then ((.revoked c, none), st.evict c)
      else if slot.session != session then ((.mismatch, none), st)
      else
        let watches' := verified.foldl (init := slot.watches) fun m (id, w, exp) => m.insert id (w, exp)
        if watches'.size > watches_max then ((.limit, none), st)
        else
          let expires_s := minExpiry watches' (now_s + token_s)
          let slot' := { slot with lastPulled_ms := now, watches := watches', expires_s }
          let undo : UpsertUndo := {
            c, fallback_s := now_s + token_s
            touched := verified.map fun (id, _, _) => (id, slot.watches.get? id, watches'.get? id) }
          ((.ok (some c) watches'.size, some (statelessSubOf handle watches', expires_s, undo)),
            { st with active := st.active.insert c slot' })

/-- Undo what one `upsertSub` wrote on `u.c`, leaving every other connection as it is: an id in
`sent` (unwatched in `Db.Live`) is erased, any other id it set goes back to its entry before, and
an id written since by someone else is left alone. -/
def undoUpsert (st : StreamTable) (u : UpsertUndo) (sent : List Nat) : StreamTable :=
  match st.active.get? u.c with
  | none => st
  | some slot =>
    let watches' := u.touched.foldl (init := slot.watches) fun m (id, before, wrote) =>
      if m.get? id != wrote then m
      else if id ∈ sent then m.erase id
      else match before with
        | some e => m.insert id e
        | none => m.erase id
    let slot' := { slot with watches := watches', expires_s := minExpiry watches' u.fallback_s }
    { st with active := st.active.insert u.c slot' }

/-- Remove watch ids from an existing POST subscription handle, returning the updated
`(StatelessSub, expires_s)` snapshot on success for minting a fresh stateless cookie. -/
def removeSub (st : StreamTable) (token_s now now_s : Nat)
    (handle : String) (session : Option String) (ids : List Nat) :
    (SubLookup × Option (StatelessSub × Nat)) × StreamTable :=
  match st.handles.get? handle with
  | none =>
    match st.detached[handle]? with
    | none => ((.missing, none), st)
    | some d =>
      if d.session != session then ((.mismatch, none), st)
      else
        let watches' := ids.foldl (init := d.watches) fun m id => m.erase id
        let expires_s := minExpiry watches' (now_s + token_s)
        ((.ok none watches'.size, some (statelessSubOf handle watches', expires_s)),
          { st with detached := st.detached.insert handle { d with watches := watches', expires_s } })
  | some c =>
    match st.active.get? c with
    | none => ((.missing, none), { st with handles := st.handles.erase handle })
    | some slot =>
      if slot.revoked then ((.revoked c, none), st.evict c)
      else if slot.session != session then ((.mismatch, none), st)
      else
        let watches' := ids.foldl (init := slot.watches) fun m id => m.erase id
        let expires_s := minExpiry watches' (now_s + token_s)
        let slot' := { slot with lastPulled_ms := now, watches := watches', expires_s }
        ((.ok (some c) watches'.size, some (statelessSubOf handle watches', expires_s)),
          { st with active := st.active.insert c slot' })

/-- Close a POST subscription handle if owned by `session` or already revoked: its connection is
returned, to be sent `.gone`; a detached handle is forgotten. -/
def closeSub (st : StreamTable) (handle : String) (session : Option String) : Option Nat × StreamTable :=
  match st.handles.get? handle with
  | none =>
    match st.detached[handle]? with
    | some d => if d.session == session then (none, st.dropDetached handle) else (none, st)
    | none => (none, st)
  | some c =>
    match st.active.get? c with
    | none => (none, { st with handles := st.handles.erase handle })
    | some slot =>
      if slot.session == session || slot.revoked then (some c, st.evict c)
      else (none, st)

/-- Open detached handle `handle` again on new connection `c` of client `k`, at its first pull
from `headId`: if there is `room` once its own stream is taken from its client's count, it is
active again with the watches it kept; else it is kept, as it was. -/
def reopen (st : StreamTable) (cfg : Db.Live.Config) (handle : String) (d : Detached) (c : Nat) (k : Client)
    (now : Nat) (headId : Option ReqId) : AttachOutcome × StreamTable :=
  let st' := st.dropDetached handle
  match st'.room cfg k with
  | .ok =>
    let slot : StreamSlot := {
      lastPulled_ms := now, lastEvent := 1, client := k, session := d.session, expires_s := d.expires_s,
      handle := some handle, watches := d.watches, headId }
    let byHead := match headId with
      | some hid => st'.byHead.insert hid c
      | none => st'.byHead
    (.reopened c k (d.watches.toList.map fun (id, (w, _)) => (id, w)),
      ({ st' with active := st'.active.insert c slot, handles := st'.handles.insert handle c, byHead }).own c k)
  | why => (.refused why, st)

/-- Attach an SSE stream (`headId`) to a POST subscription handle on its first pull; a detached
handle opens again on connection `fresh` of client `k` (`reopen`). -/
def attachSub (st : StreamTable) (cfg : Db.Live.Config) (handle : String) (session : Option String)
    (k : Client) (fresh now now_s : Nat) (headId : Option ReqId) : AttachOutcome × StreamTable :=
  match st.handles.get? handle with
  | none =>
    match st.detached[handle]? with
    | none => (.missing, st)
    | some d =>
      if session != d.session || (!d.watches.isEmpty && !(now_s < d.expires_s)) then
        (.missing, st.dropDetached handle)
      else st.reopen cfg handle d fresh k now headId
  | some c =>
    match st.active.get? c with
    | none => (.missing, { st with handles := st.handles.erase handle })
    | some slot =>
      if slot.revoked then (.revoked c, st.evict c)
      else if session != slot.session || (!slot.watches.isEmpty && !(now_s < slot.expires_s)) then
        (.denied c, st.evict c)
      else
        let nextEv := slot.lastEvent + 1
        let byHead0 := match slot.headId with
          | some old => st.byHead.erase old
          | none => st.byHead
        let byHead' := match headId with
          | some hid => byHead0.insert hid c
          | none => byHead0
        let slot' := { slot with lastPulled_ms := now, lastEvent := nextEv, headId }
        (.ok c nextEv slot.watches.size,
          { st with active := st.active.insert c slot', byHead := byHead' })

/-- Process a subsequent SSE pull on connection `c`: validate revocation/expiry/session, refresh
the lease, and dequeue the next pending event if any. The client names `c` (in
`Last-Event-ID`), so a pull from a stream `headId` that is not the one attached to `c` is
answered `finished` and changes nothing: it may neither read nor evict another's connection. -/
def pull (st : StreamTable) (c now : Nat) (now_s? : Option Nat) (session : Option String)
    (headId : Option ReqId) : PullOutcome × StreamTable :=
  match st.active.get? c with
  | none => (.finished, st)
  | some slot =>
    if slot.headId != headId then (.finished, st)
    else if slot.revoked then
      (.expired, st.evict c)
    else
      let validTime := match now_s? with
        | some now_s => slot.watches.isEmpty && slot.handle.isSome || now_s < slot.expires_s
        | none => false
      if !validTime || session != slot.session then
        (.denied, st.evict c)
      else
        match slot.pending.next with
        | none =>
          (.nothing, { st with active := st.active.insert c { slot with lastPulled_ms := now } })
        | some (e, rest) =>
          let nextEv := slot.lastEvent + 1
          (.emit nextEv e.1 e.2,
            { st with
              active := st.active.insert c { slot with lastPulled_ms := now, lastEvent := nextEv,
                                                       pending := rest } })

/-- Handle SSE socket disconnect for `headId`: its connection is let go at once (returned, to be
sent `.gone`), and a POST subscription's handle parked, to be kept detached for
`Options.grace_ms` once `.gone` is sent (`told`), still counted against its client. -/
def disconnect (st : StreamTable) (headId : ReqId) : Option Nat × StreamTable :=
  match st.byHead.get? headId with
  | none => (none, st)
  | some c =>
    let st := { st with byHead := st.byHead.erase headId }
    match st.active.get? c with
    | none => (none, st)
    | some slot =>
      let st' := st.evict c
      match slot.handle, slot.revoked with
      | some h, false =>
        (some c, { st' with parked := st'.parked.insert c (h, {
          client := slot.client, session := slot.session, expires_s := slot.expires_s,
          watches := slot.watches }) })
      | _, _ => (some c, st')

end StreamTable

end Lanes.Http.Live
