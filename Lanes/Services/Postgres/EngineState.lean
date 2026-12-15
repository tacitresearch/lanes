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
public import Lanes.Services.Postgres.Settings

/-! Pure state machines and helpers for the unified `Loop`-backed PostgreSQL engine
(`Lanes/Services/Postgres/IO/Engine.lean`): refcounted `ResolverMap` and `Wire` line/failover/handshake transitions. -/

@[expose] public section

namespace Lanes.Postgres

/-- Clamp a millisecond duration for `Loop.wait` (`epoll_wait`/`kevent`/`wepoll` signed 32-bit ms). -/
def clampWaitMs (ms : Nat) : UInt32 :=
  (min ms 2147483647).toUInt32

/-- Read-round cap per socket readiness wakeup (matches `Http.Cores.pump`) so large query results
never starve HTTP connections sharing the same `Loop`. -/
def readRoundsMax : Nat := 16

/-- Timeout in milliseconds for an out-of-band `CancelRequest` socket. -/
def cancelTimeout_ms : Nat := 2000

/-- Literal address bytes for an IPv4/IPv6 host, or `none` for a DNS hostname. -/
def literalAddress? (host : String) : Option ByteArray :=
  match Address.of host with
  | .ip (.v4 n) => some ⟨((Digits.split 256 4 n.val).map Nat.toUInt8).toArray⟩
  | .ip (.v6 n) => some ⟨((Digits.split 256 16 n.val).map Nat.toUInt8).toArray⟩
  | .name _ => none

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

def Cancel.deadline (c : Cancel) : Nat :=
  c.since_ms + cancelTimeout_ms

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
  lastClosing : Option Closing := none

/-- High-level outcomes emitted by `Wire.run` to its owner (`Postgres.Core`). -/
inductive Signal where
  | opened
  | reply (id : Nat) (reply : Reply)
  | failed (why : Option Closing)
  | closed (why : Closing)
  /-- Socket was swapped during HA failover: `(oldSocket, newSocket)`. -/
  | redialed (oldSocket newSocket : UInt32)

variable {S : Type}

def markClosed (line : LineOf S) : LineOf S :=
  { line with closed := true, out := .empty, sent := 0 }

def startLine (socket : UInt32) (addr : ByteArray) (target : Target) (want : TargetSessionAttrs)
    (dialRest : List (TargetSessionAttrs × Target)) (clientCfg : Client.Config) (nonce : String)
    (now_ms : Nat) (lastClosing : Option Closing) :
    LineOf S × List Conn.Action :=
  let connCfg := { clientCfg.conn with nonce, encryption := clientCfg.encryption,
                                       password := target.password }
  let (conn, actions) := Conn.start connCfg
  ({ socket, peerAddr := addr, peerPort := target.port, target, want, dialRest,
     cfg := connCfg, conn, since_ms := now_ms, lastClosing }, actions)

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
  else
    match why with
    -- A line the client itself gives up is not dialled again at the next host.
    | .stopped => .failed .stopped
    | why => if !line.dialRest.isEmpty then .redial line.dialRest why else .failed why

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

end Lanes.Postgres
