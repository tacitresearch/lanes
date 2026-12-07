/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Lanes.Lib.Encoding.Digits
public import Lanes.Lib.Net.Dial
public import Lanes.Lib.Net.Ip
public import Lanes.Lib.Pool
public import Lanes.Services.Postgres.Conn
public import Lanes.Services.Postgres.Probe
public import Lanes.Services.Postgres.Settings

/-! Pure state machines and helpers for the unified `Loop`-backed PostgreSQL engine
(`Lanes/Services/Postgres/IO/Engine.lean`): process-wide `BudgetState`, refcounted `ResolverMap`,
`Wire` line/failover/handshake transitions, and `BgLoop` session/pool/listener/timeout/parking
decisions. -/

@[expose] public section

namespace Lanes.Postgres

/-- Clamp a millisecond duration for `Loop.wait` (`epoll_wait`/`kevent`/`wepoll` signed 32-bit ms). -/
def clampWaitMs (ms : Nat) : UInt32 :=
  (min ms 2147483647).toUInt32

/-- Read-round cap per socket readiness wakeup (matches `Http.Cores.pump`) so large query results
never starve HTTP connections sharing the same `Loop`. -/
def readRoundsMax : Nat := 16

/-- Timeout in milliseconds for an out-of-band `CancelRequest` socket. -/
private def cancelTimeout_ms : Nat := 2000

/-- Idle grace period in milliseconds before `BgLoop` parks its dedicated worker thread. -/
def bgParkIdle_ms : Nat := 150

/-- Maximum buffered asynchronous notifications per standalone session. -/
private def maxBufferedNotifications : Nat := 64

/-- Maximum queued wake callbacks waiting on a saturated `Budget`. -/
private def maxBudgetWaiters : Nat := 128

/-- Literal address bytes for an IPv4/IPv6 host, or `none` for a DNS hostname. -/
def literalAddress? (host : String) : Option ByteArray :=
  match Address.of host with
  | .ip (.v4 n) => some ⟨((Digits.split 256 4 n.val).map Nat.toUInt8).toArray⟩
  | .ip (.v6 n) => some ⟨((Digits.split 256 16 n.val).map Nat.toUInt8).toArray⟩
  | .name _ => none

/-! ## Pure process-wide connection budget state -/

/-- Pure accounting state for `Budget`: tracks open+opening count, shedding demand, and bounded
waiter wake callbacks. -/
structure BudgetState (W : Type) where
  openCount : Nat := 0
  wantShed : Nat := 0
  waiters : Array W := #[]

namespace BudgetState

variable {W : Type}

/-- Reserve a connection slot if below `cap`; otherwise record shedding demand (capped at `cap`,
only when `requestShed` is true so periodic retry ticks do not inflate `wantShed`) and queue `wake`. -/
@[no_expose] def tryAcquire (cap : Nat) (wake : Option W) (st : BudgetState W) (requestShed : Bool := true) :
    Bool × BudgetState W :=
  if st.openCount < cap then
    (true, { st with openCount := st.openCount + 1, wantShed := st.wantShed - 1 })
  else
    let waiters := match wake with
      | some w => if st.waiters.size < maxBudgetWaiters then st.waiters.push w else st.waiters
      | none => st.waiters
    let wantShed := if requestShed then min cap (st.wantShed + 1) else min cap st.wantShed
    (false, { st with wantShed, waiters })

/-- Release one connection slot and drain waiting callbacks when count drops below `cap`. -/
def release (cap : Nat) (st : BudgetState W) : Array W × BudgetState W :=
  let openCount := st.openCount - 1
  let ws := if openCount < cap then st.waiters else #[]
  let waiters := if openCount < cap then #[] else st.waiters
  let wantShed := if openCount < cap then st.wantShed - 1 else st.wantShed
  (ws, { st with openCount, wantShed, waiters })

/-- Claim one pending shed request if another core/pool is waiting for a connection slot. -/
def takeShed (st : BudgetState W) : Bool × BudgetState W :=
  if st.wantShed > 0 then (true, { st with wantShed := st.wantShed - 1 })
  else (false, st)

end BudgetState

/-! ## Pure refcounted DNS resolver map -/

abbrev ResolverMap (R : Type) := Nat × Std.HashMap String (R × Nat)

namespace ResolverMap

variable {R : Type}

def lookupAndInc (name : String) (st : ResolverMap R) : Option R × ResolverMap R :=
  let (next, m) := st
  match m[name]? with
  | some (r, refs) => (some r, (next, m.insert name (r, refs + 1)))
  | none => (none, (next, m))

def insertOrInc (name : String) (mkFresh : Nat → R) (st : ResolverMap R) :
    (R × Bool) × ResolverMap R :=
  let (next, m) := st
  match m[name]? with
  | some (r, refs) => ((r, true), (next, m.insert name (r, refs + 1)))
  | none =>
    let fresh := mkFresh next
    ((fresh, false), (next + 1, m.insert name (fresh, 1)))

def decAndCheckLast (name : String) (idOf : R → Nat) (targetId : Nat) (st : ResolverMap R) :
    Bool × ResolverMap R :=
  let (next, m) := st
  match m[name]? with
  | some (cur, refs) =>
    if idOf cur == targetId then
      if refs ≤ 1 then (true, (next, m.erase name))
      else (false, (next, m.insert name (cur, refs - 1)))
    else (false, (next, m))
  | none => (false, (next, m))

end ResolverMap

/-! ## Pure `Wire` data types and state transitions -/

namespace Wire

/-- An out-of-band non-blocking TCP `CancelRequest` socket on the same `Loop`. -/
structure Cancel where
  socket : UInt32
  bytes : ByteArray
  sent : Nat := 0
  connected : Bool := false
  since_ms : Nat

@[no_expose] def Cancel.timedOut (c : Cancel) (now : Nat) : Bool :=
  c.since_ms + cancelTimeout_ms ≤ now

/-- One non-blocking PostgreSQL connection on a `Loop`, carrying its HA failover `dialRest`. -/
structure LineOf (S : Type) where
  socket : UInt32
  peerAddr : ByteArray
  peerPort : UInt16
  target : Target
  want : TargetSessionAttrs
  dialRest : List (TargetSessionAttrs × Target)
  cfg : Conn.Config
  conn : Conn
  phase : Dial.Phase := .clear
  session : Option S := none
  connected : Bool := false
  /-- `true` once authenticated AND (if `want != .any`) `ServerState` probe passed. -/
  opened : Bool := false
  /-- Request id of the in-flight `ServerState.query` probe, if any. -/
  probing : Option Nat := none
  closed : Bool := false
  next : Nat := 0
  since_ms : Nat
  out : ByteArray := .empty
  sent : Nat := 0
  budgetHeld : Bool := false
  lastClosing : Option Closing := none

/-- High-level outcomes emitted by `Wire.run` to its owner (`Core`, `BgLoop`, or `Listen`). -/
inductive Signal where
  | opened
  | reply (id : Nat) (reply : Reply)
  | notified (channel payload : String)
  | failed (why : Option Closing)
  | closed (why : Closing)
  /-- Socket was swapped during HA failover: `(oldSocket, newSocket)`. -/
  | redialed (oldSocket newSocket : UInt32)

variable {S : Type}

def markClosed (line : LineOf S) : LineOf S :=
  { line with closed := true, out := .empty, sent := 0 }

def startLine (socket : UInt32) (addr : ByteArray) (target : Target) (want : TargetSessionAttrs)
    (dialRest : List (TargetSessionAttrs × Target)) (clientCfg : Client.Config) (nonce : String)
    (now_ms : Nat) (budgetHeld : Bool) (lastClosing : Option Closing) :
    LineOf S × List Conn.Action :=
  let connCfg := { clientCfg.conn with nonce, encryption := clientCfg.encryption,
                                       password := target.password }
  let (conn, actions) := Conn.start connCfg
  ({ socket, peerAddr := addr, peerPort := target.port, target, want, dialRest,
     cfg := connCfg, conn, since_ms := now_ms, budgetHeld, lastClosing }, actions)

def stepConn (line : LineOf S) (event : Conn.Event) : LineOf S × List Conn.Action :=
  let conn := line.conn
  let line := { line with conn := {} }
  let (conn, actions) := Conn.step line.cfg conn event
  ({ line with conn }, actions)

def submitStep (line : LineOf S) (request : Request) (now_ms : Nat) :
    LineOf S × Nat × List Conn.Action :=
  let number := line.next
  let (line, actions) := stepConn line (.submit number request)
  ({ line with next := number + 1, since_ms := now_ms }, number, actions)

/-- Handle `Conn.Action.opened`: either immediately ready (`.any`) or start `ServerState.query`. -/
def stepOpened (line : LineOf S) (now_ms : Nat) :
    LineOf S × List Conn.Action × Option Signal :=
  if line.want == .any then
    ({ line with opened := true }, [], some .opened)
  else
    let (line, reqId, more) := submitStep line (.statement { sql := ServerState.query }) now_ms
    ({ line with probing := some reqId }, more, none)

inductive ReplyDecision (S : Type) where
  | opened (line : LineOf S)
  | redial (line : LineOf S) (stopSends : List ByteArray)
  | deliver (line : LineOf S) (replied : Nat) (reply : Reply)

/-- Handle `Conn.Action.reply`: check HA `ServerState` probe acceptance or forward normal replies. -/
def stepReply (line : LineOf S) (replied : Nat) (reply : Reply) : ReplyDecision S :=
  match line.probing with
  | some probeId =>
    if replied == probeId then
      let line := { line with probing := none }
      if (ServerState.ofReply reply).any line.want.accepts then
        .opened { line with opened := true }
      else
        let (line, stopActs) := stepConn line .stop
        let stopSends := stopActs.filterMap fun
          | .send b => some b
          | .query .. | .startTls | .opened | .reply .. | .notified .. | .close _ => none
        .redial line stopSends
    else
      .deliver line replied reply
  | none =>
    .deliver line replied reply

inductive CloseDecision where
  | closed (why : Closing)
  | redial (dialRest : List (TargetSessionAttrs × Target)) (why : Closing)
  | failed (why : Closing)

def stepClose (line : LineOf S) (why : Closing) : CloseDecision :=
  if line.opened then .closed why
  else if !line.dialRest.isEmpty then .redial line.dialRest why
  else .failed why

/-- Advance `line.phase` after one TLS handshake step (already flushed). -/
def classifyShake (line : LineOf S) (phase : Dial.Phase) (err? : Option String) :
    LineOf S × Option Conn.Event :=
  let line := { line with phase }
  match phase, err? with
  | .failed, some e => (line, some (.insecure e))
  | .failed, none => (line, some (.insecure "the handshake failed"))
  | .up, _ | .shaking, _ | .clear, _ => (line, none)

def allowedTimeoutMs (cfg : Client.Config) (opened : Bool) : Nat :=
  if opened then cfg.timeout_ms else cfg.connectTimeout_ms.getD cfg.timeout_ms

end Wire

/-! ## Pure `BgLoop` state machine & transition helpers -/

inductive BgOwner where
  | session (sid : Nat)
  | poolConn (pid connId : Nat)
  | listener (lid : Nat)
  | cancel (cid : Nat)

structure BgSessionOf (S ConnRef PConn PReply PNotify Trust Hosts : Type) where
  cfg : Client.Config
  trusted : Trust
  hosts : Hosts
  line : Wire.LineOf S
  connRef : ConnRef
  connectPromise : Option PConn := none
  inflight : Option (Nat × PReply) := none
  notifications : Array (String × String) := #[]
  notifyWaiter : Option PNotify := none
  poolOwner : Option (Nat × Nat) := none
  standalone : Bool := false

structure BgPoolOf (PCheck BudgetH Trust Hosts PoolRef : Type) where
  pid : Nat
  cfg : Client.Config
  policy : Lanes.Pool.Config
  budget : BudgetH
  trusted : Trust
  hosts : Hosts
  stateRef : PoolRef
  /-- Pool connId → BgSession sid. -/
  conns : Std.HashMap Nat Nat := {}
  /-- Waiting checkout clientId → (promise, deadline_ms). -/
  waiters : Std.HashMap Nat (PCheck × Nat) := {}
  /-- Connections deferred because global `Budget` was full (waiting for idle shed). -/
  deferredOpens : Nat := 0

inductive BgListenPhaseOf (S : Type) where
  | idle (retryAt_ms : Nat)
  | connecting (line : Wire.LineOf S)
  | subscribing (line : Wire.LineOf S) (reqId : Nat)
  | active (line : Wire.LineOf S) (probe : Listen.Probe) (probeReq : Option Nat)

def BgListenPhaseOf.withLine {S : Type} (phase : BgListenPhaseOf S) (line : Wire.LineOf S) :
    BgListenPhaseOf S :=
  match phase with
  | .connecting _ => .connecting line
  | .subscribing _ reqId => .subscribing line reqId
  | .active _ pr probeReq => .active line pr probeReq
  | .idle t => .idle t

structure BgListenerOf (S LSpec Trust Hosts : Type) where
  lid : Nat
  spec : LSpec
  trusted : Trust
  hosts : Hosts
  phase : BgListenPhaseOf S

structure BgStateOf (S ConnRef PConn PReply PNotify PCheck BudgetH Trust Hosts PoolRef LSpec : Type) where
  loopFd : UInt32
  pipeRead : UInt32
  pipeWrite : UInt32
  nextId : Nat := 1
  sockets : Std.HashMap UInt32 BgOwner := {}
  sessions : Std.HashMap Nat (BgSessionOf S ConnRef PConn PReply PNotify Trust Hosts) := {}
  pools : Std.HashMap Nat (BgPoolOf PCheck BudgetH Trust Hosts PoolRef) := {}
  listeners : Std.HashMap Nat (BgListenerOf S LSpec Trust Hosts) := {}
  cancels : Std.HashMap Nat Wire.Cancel := {}
  moreReadable : Array (UInt32 × UInt64) := #[]
  stopping : Bool := false

structure BgManagerOf (Rt : Type) where
  runtime : Option Rt := none
  refs : Nat := 0
  nextId : Nat := 1
  deriving Inhabited

namespace BgManagerOf

variable {Rt : Type}

def release (st : BgManagerOf Rt) : Option Rt × BgManagerOf Rt :=
  let refs := st.refs - 1
  if refs == 0 then
    (st.runtime, { st with runtime := none, refs := 0 })
  else
    (none, { st with refs })

end BgManagerOf

inductive SessionTimeoutAction (S : Type) where
  | failDirect (sid : Nat) (poolOwner : Option (Nat × Nat)) (line' : Wire.LineOf S)
  | cancelAndBreak (sid : Nat) (poolOwner : Option (Nat × Nat)) (hasInflight : Bool)

inductive ListenReplyOutcome (S : Type) where
  | subscribed (phase : BgListenPhaseOf S)
  | activeUpdated (phase : BgListenPhaseOf S)
  | failed (msg : String)
  | ignored

def BgListenPhaseOf.onReply {S : Type} (phase : BgListenPhaseOf S) (line : Wire.LineOf S)
    (replied : Nat) (reply : Reply) (now : Nat) : ListenReplyOutcome S :=
  match phase with
  | .subscribing _ reqId =>
    if replied == reqId then
      match reply with
      | .rows _ => .subscribed (.active line (Listen.Probe.quiet now) none)
      | .error fields => .failed s!"LISTEN refused: {repr fields}"
      | .batchRows _ | .committed | .rolledBack | .tooLarge | .refused _ | .stale _ | .unknown =>
        .failed s!"LISTEN failed: {repr reply}"
    else .ignored
  | .active _ pr probeReq =>
    let pr' := pr.heard now
    let nextReq := if probeReq == some replied then none else probeReq
    .activeUpdated (.active line pr' nextReq)
  | .connecting _ | .idle _ => .ignored

def BgListenPhaseOf.onNotified {S : Type} (phase : BgListenPhaseOf S) (line : Wire.LineOf S)
    (now : Nat) : BgListenPhaseOf S :=
  match phase with
  | .active _ pr probeReq => .active line (pr.heard now) probeReq
  | .connecting _ | .subscribing _ _ | .idle _ => phase

inductive ListenerTickAction (S : Type) where
  | noop
  | dial
  | breakLine (line : Wire.LineOf S)
  | probeDead (line : Wire.LineOf S) (retryAt : Nat)
  | probeAsk (line : Wire.LineOf S) (probe : Listen.Probe)
  | probeSleep (phase : BgListenPhaseOf S)

/-- Pure per-tick decision for a `BgListener` (reconnect, connect/subscribe timeout, or liveness probe). -/
def BgListenPhaseOf.tick {S : Type} (phase : BgListenPhaseOf S) (client : Client.Config)
    (retry_ms quiet_ms answer_ms now : Nat) : ListenerTickAction S :=
  match phase with
  | .idle retryAt => if retryAt ≤ now then .dial else .noop
  | .connecting line =>
    if !line.closed && line.since_ms + Wire.allowedTimeoutMs client false ≤ now then .breakLine line
    else .noop
  | .subscribing line _ =>
    if !line.closed && line.since_ms + client.timeout_ms ≤ now then .breakLine line
    else .noop
  | .active line pr probeReq =>
    let (pr', decided) := pr.wake quiet_ms answer_ms now
    match decided with
    | .dead => .probeDead line (now + retry_ms)
    | .ask => .probeAsk line pr'
    | .sleep _ => .probeSleep (.active line pr' probeReq)

/-- Extract `(payloads, lostMsg?)` from signals emitted right after `Wire.submit` of `LISTEN`. -/
def classifyListenSubmitSigs (sigs : Array Wire.Signal) : Array String × Option String :=
  sigs.foldl (init := (#[], none)) fun (payloads, lost) sig =>
    match sig with
    | .notified _ payload => (payloads.push payload, lost)
    | .closed why => (payloads, some s!"closed: {repr why}")
    | .failed why => (payloads, some s!"no session: {repr why}")
    | .redialed .. | .opened | .reply .. => (payloads, lost)

structure PoolSignalStep (S ConnRef PConn PReply PNotify Trust Hosts BudgetH : Type) where
  replies : Array (ConnRef × PReply × Reply) := #[]
  died : Bool := false
  openedNow : Bool := false
  deadSession : Option (BgSessionOf S ConnRef PConn PReply PNotify Trust Hosts) := none
  deadBudget : Option BudgetH := none
  openedConnRef : Option ConnRef := none

structure StandaloneSignalStep (S ConnRef PConn PReply PNotify Trust Hosts : Type) where
  openedConnect : Option (ConnRef × PConn) := none
  replies : Array (ConnRef × PReply × Reply) := #[]
  notifies : Array (PNotify × String × String) := #[]
  ended : Option (Option Closing) := none
  endedSession : Option (BgSessionOf S ConnRef PConn PReply PNotify Trust Hosts) := none

namespace BgStateOf

variable {S ConnRef PConn PReply PNotify PCheck BudgetH Trust Hosts PoolRef LSpec : Type}

abbrev St := BgStateOf S ConnRef PConn PReply PNotify PCheck BudgetH Trust Hosts PoolRef LSpec

/-- Pure fold of `Wire.Signal`s for a pooled session against `BgStateOf`. -/
def applyPoolSignals (pid connId sid : Nat) (line : Wire.LineOf S) (sigs : Array Wire.Signal)
    (st : St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
      (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
      (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec)) :
    PoolSignalStep S ConnRef PConn PReply PNotify Trust Hosts BudgetH ×
      St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
        (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
        (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec) := Id.run do
  let mut st := st
  let mut replies : Array (ConnRef × PReply × Reply) := #[]
  let mut died := false
  let mut openedNow := false
  for sig in sigs do
    match sig with
    | .redialed oldSock newSock =>
      st := { st with sockets := (st.sockets.erase oldSock).insert newSock (.poolConn pid connId) }
    | .opened =>
      openedNow := true
    | .reply replied r =>
      match st.sessions[sid]? with
      | some bs =>
        match bs.inflight with
        | some (wantId, prom) =>
          if wantId == replied then
            st := { st with sessions := st.sessions.insert sid { bs with line, inflight := none } }
            replies := replies.push (bs.connRef, prom, r)
        | none => pure ()
      | none => pure ()
    | .notified .. => pure ()
    | .failed _ | .closed _ =>
      died := true
  if died then
    let bs? := st.sessions[sid]?
    let budget? := st.pools[pid]?.map (·.budget)
    let pools := match st.pools[pid]? with
      | some p => st.pools.insert pid { p with conns := p.conns.erase connId }
      | none => st.pools
    st := { st with pools, sessions := st.sessions.erase sid }
    return ({ replies, died := true, openedNow, deadSession := bs?, deadBudget := budget? }, st)
  else
    st := match st.sessions[sid]? with
      | some bs => { st with sessions := st.sessions.insert sid { bs with line } }
      | none => st
    let openedConnRef := if openedNow then st.sessions[sid]?.map (·.connRef) else none
    return ({ replies, died := false, openedNow, openedConnRef }, st)

/-- Pure fold of `Wire.Signal`s for a standalone session against `BgStateOf`. -/
@[no_expose] def applyStandaloneSignals (sid : Nat) (line : Wire.LineOf S) (sigs : Array Wire.Signal)
    (st : St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
      (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
      (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec)) :
    StandaloneSignalStep S ConnRef PConn PReply PNotify Trust Hosts ×
      St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
        (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
        (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec) := Id.run do
  let mut st := st
  let mut openedConnect : Option (ConnRef × PConn) := none
  let mut replies : Array (ConnRef × PReply × Reply) := #[]
  let mut notifies : Array (PNotify × String × String) := #[]
  let mut ended : Option (Option Closing) := none
  for sig in sigs do
    match sig with
    | .redialed oldSock newSock =>
      st := { st with sockets := (st.sockets.erase oldSock).insert newSock (.session sid) }
    | .opened =>
      match st.sessions[sid]? with
      | some bs =>
        if let some prom := bs.connectPromise then
          openedConnect := some (bs.connRef, prom)
        st := { st with sessions := st.sessions.insert sid { bs with line, connectPromise := none } }
      | none => pure ()
    | .reply replied r =>
      match st.sessions[sid]? with
      | some bs =>
        match bs.inflight with
        | some (wantId, prom) =>
          if wantId == replied then
            st := { st with sessions := st.sessions.insert sid { bs with line, inflight := none } }
            replies := replies.push (bs.connRef, prom, r)
        | none => pure ()
      | none => pure ()
    | .notified channel payload =>
      match st.sessions[sid]? with
      | some bs =>
        match bs.notifyWaiter with
        | some p =>
          st := { st with sessions := st.sessions.insert sid { bs with notifyWaiter := none } }
          notifies := notifies.push (p, channel, payload)
        | none =>
          let notes := if bs.notifications.size < maxBufferedNotifications
            then bs.notifications.push (channel, payload) else bs.notifications
          st := { st with sessions := st.sessions.insert sid { bs with notifications := notes } }
      | none => pure ()
    | .failed why => ended := some why
    | .closed why => ended := some (some why)
  match ended with
  | some why =>
    let bs? := st.sessions[sid]?
    st := { st with sessions := st.sessions.erase sid }
    return ({ openedConnect, replies, notifies, ended := some why, endedSession := bs? }, st)
  | none =>
    st := match st.sessions[sid]? with
      | some bs => { st with sessions := st.sessions.insert sid { bs with line } }
      | none => st
    return ({ openedConnect, replies, notifies, ended := none }, st)

def takePoolWaiter (pid client connId : Nat)
    (st : St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
      (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
      (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec)) :
    Option (PCheck × Option Nat) ×
      St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
        (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
        (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec) :=
  match st.pools[pid]? with
  | some p =>
    match p.waiters[client]? with
    | some (prom, _) =>
      let p' := { p with waiters := p.waiters.erase client }
      (some (prom, p.conns[connId]?), { st with pools := st.pools.insert pid p' })
    | none => (none, st)
  | none => (none, st)

def takeRefusedWaiter (pid client : Nat)
    (st : St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
      (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
      (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec)) :
    Option PCheck ×
      St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
        (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
        (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec) :=
  match st.pools[pid]? with
  | some p =>
    match p.waiters[client]? with
    | some (prom, _) =>
      (some prom, { st with pools := st.pools.insert pid { p with waiters := p.waiters.erase client } })
    | none => (none, st)
  | none => (none, st)

def takePoolConn (pid connId : Nat)
    (st : St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
      (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
      (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec)) :
    Option (BudgetH × Nat × Option (BgSessionOf S ConnRef PConn PReply PNotify Trust Hosts)) ×
      St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
        (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
        (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec) :=
  match st.pools[pid]? with
  | some p =>
    match p.conns[connId]? with
    | some sid =>
      let bs? := st.sessions[sid]?
      let p' := { p with conns := p.conns.erase connId }
      (some (p.budget, sid, bs?), { st with pools := st.pools.insert pid p', sessions := st.sessions.erase sid })
    | none => (none, st)
  | none => (none, st)

def popNotification (sid : Nat) (prom : PNotify)
    (st : St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
      (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
      (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec)) :
    Option (Option (String × String)) ×
      St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
        (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
        (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec) :=
  match st.sessions[sid]? with
  | some bs =>
    if h : 0 < bs.notifications.size then
      let head := bs.notifications[0]
      let rest := bs.notifications.extract 1 bs.notifications.size
      (some (some head), { st with sessions := st.sessions.insert sid { bs with notifications := rest } })
    else if bs.line.closed then
      (some none, st)
    else
      (none, { st with sessions := st.sessions.insert sid { bs with notifyWaiter := some prom } })
  | none => (some none, st)

def takeDeferredOpens (pid : Nat)
    (st : St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
      (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
      (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec)) :
    Nat ×
      St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
        (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
        (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec) :=
  match st.pools[pid]? with
  | some p =>
    if p.deferredOpens > 0 then
      (p.deferredOpens, { st with pools := st.pools.insert pid { p with deferredOpens := 0 } })
    else (0, st)
  | none => (0, st)

def deferPoolOpen (pid : Nat)
    (st : St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
      (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
      (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec)) :
    St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
      (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
      (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec) :=
  match st.pools[pid]? with
  | some p => { st with pools := st.pools.insert pid { p with deferredOpens := p.deferredOpens + 1 } }
  | none => st

/-- The pool's connections that are dialed and not yet open. -/
def openingPoolConns (pid : Nat)
    (st : St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
      (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
      (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec)) : List Nat :=
  match st.pools[pid]? with
  | some p =>
    p.conns.toList.filterMap fun (connId, sid) =>
      st.sessions[sid]?.bind fun bs => if bs.line.opened then none else some connId
  | none => []

def dueCancels (now : Nat)
    (st : St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
      (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
      (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec)) :
    List (Nat × UInt32) ×
      St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
        (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
        (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec) :=
  let expired := st.cancels.fold (init := ([] : List (Nat × UInt32))) fun acc cid c =>
    if c.timedOut now then (cid, c.socket) :: acc else acc
  let cancels := expired.foldl (fun m (cid, _) => m.erase cid) st.cancels
  (expired, { st with cancels })

def duePoolWaiters (pool : BgPoolOf PCheck BudgetH Trust Hosts PoolRef) (now : Nat) : List Nat :=
  pool.waiters.fold (init := []) fun acc cid (_, due) =>
    if due ≤ now then cid :: acc else acc

/-- Collect all sessions whose connect or query deadline has passed at `now`. -/
def dueSessionTimeouts (now : Nat)
    (st : St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
      (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
      (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec)) :
    List (SessionTimeoutAction S) := Id.run do
  let mut out : List (SessionTimeoutAction S) := []
  for (sid, bs) in st.sessions.toList do
    let allowed := Wire.allowedTimeoutMs bs.cfg bs.line.opened
    let waits := !bs.line.opened || bs.inflight.isSome
    if !bs.line.closed && waits && bs.line.since_ms + allowed ≤ now then
      if !bs.line.opened && bs.line.dialRest.isEmpty then
        out := out ++ [.failDirect sid bs.poolOwner (Wire.stepConn bs.line .broken).1]
      else
        out := out ++ [.cancelAndBreak sid bs.poolOwner bs.inflight.isSome]
  return out

/-- Pure `Loop.wait` timeout computation across pools, sessions, listeners, and `moreReadable`. -/
def nextTimeoutMs (listenerTiming : LSpec → Client.Config × Nat × Nat) (now : Nat)
    (st : St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
      (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
      (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec)) : UInt32 := Id.run do
  if !st.moreReadable.isEmpty then return 0
  let mut best : Nat := 100
  let bump := fun (target : Nat) (cur : Nat) =>
    if target ≤ now then 0 else min cur (target - now)
  for (_, pool) in st.pools.toList do
    for (_, (_, due)) in pool.waiters.toList do best := bump due best
  for (_, bs) in st.sessions.toList do
    let allowed := Wire.allowedTimeoutMs bs.cfg bs.line.opened
    if !bs.line.closed && (!bs.line.opened || bs.inflight.isSome) then
      best := bump (bs.line.since_ms + allowed) best
  for (_, ls) in st.listeners.toList do
    let (client, quiet_ms, answer_ms) := listenerTiming ls.spec
    match ls.phase with
    | .idle retryAt => best := bump retryAt best
    | .connecting line =>
      best := bump (line.since_ms + Wire.allowedTimeoutMs client false) best
    | .subscribing line _ => best := bump (line.since_ms + client.timeout_ms) best
    | .active _ pr _ =>
      match (pr.wake quiet_ms answer_ms now).2 with
      | .dead | .ask => best := 0
      | .sleep ms => best := min best ms
  return clampWaitMs best

/-- Whether `BgLoop` has no active work, open sessions, or pending timers and may park its worker
thread. Holding any open session prevents parking so idle pool connections can still shed on budget
pressure and detect server disconnects promptly. -/
def canPark
    (st : St (S := S) (ConnRef := ConnRef) (PConn := PConn) (PReply := PReply)
      (PNotify := PNotify) (PCheck := PCheck) (BudgetH := BudgetH) (Trust := Trust)
      (Hosts := Hosts) (PoolRef := PoolRef) (LSpec := LSpec)) : Bool :=
  st.cancels.isEmpty
    && st.listeners.isEmpty
    && st.moreReadable.isEmpty
    && st.sessions.isEmpty
    && st.pools.toList.all (fun (_, p) => p.waiters.isEmpty && p.deferredOpens == 0)

end BgStateOf

end Lanes.Postgres
