/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Secret
public import Lanes.Services.Postgres.Message
public import Lanes.Services.Postgres.Scram

/-!
# A connection to PostgreSQL, as a pure function

The IO that runs a connection (`Lanes/Services/Postgres/IO/Engine.lean`) tells it what happened
(`Postgres.Conn.Event`) and does what it answers (`Postgres.Conn.Action`), asking `Conn.room`
how many bytes it accepts. Everything else is decided here: TLS negotiation (`SSLRequest`) and
direct TLS (ALPN), startup parameters (`client_encoding=UTF8`, `bytea_output=hex`), SCRAM/MD5/
cleartext authentication, `BackendKeyData` retention for `CancelRequest`, `NegotiateProtocolVersion`
and `ParameterStatus` during auth phases, `PortalSuspended`, LRU prepared-statement caching,
1-RTT extended-query `Request.batch` pipelining, and reply/commit semantics.

What it promises is proved in `Lanes/Services/Postgres/ConnSound.lean`.
-/

@[expose] public section

namespace Lanes.Postgres

inductive Isolation where
  | readCommitted
  | repeatableRead
  | serializable
  /-- Serializable, and the server refuses a write. -/
  | serializableReadOnly
  deriving DecidableEq, Repr, Hashable

private def Isolation.sql : Isolation → String
  | .readCommitted => "READ COMMITTED"
  | .repeatableRead => "REPEATABLE READ"
  | .serializable => "SERIALIZABLE"
  | .serializableReadOnly => "SERIALIZABLE READ ONLY"

/-- SQL with `$1`, `$2`, … and their values in text, `none` for `NULL`. -/
structure Statement where
  sql : String
  params : List (Option String) := []
  prepare : Bool := false
  deriving DecidableEq, Repr, Hashable

/-- Transaction boundary of a pipelined `Request.batch`, making opening and ending explicit at
every call site instead of a positional boolean flag. -/
inductive BatchTx where
  /-- Continue an open transaction (`inTx → inTx`). -/
  | continueTx
  /-- Open a transaction at `isolation` and keep it open (`idle → inTx`). -/
  | begin (isolation : Isolation)
  /-- Continue an open transaction and append `COMMIT` (`inTx → idle`). -/
  | commit
  /-- Open a transaction at `isolation`, run the statements, and append `COMMIT` (`idle → idle`). -/
  | beginCommit (isolation : Isolation)
  deriving DecidableEq, Repr, Hashable

namespace BatchTx

def isolation? : BatchTx → Option Isolation
  | .begin iso | .beginCommit iso => some iso
  | .continueTx | .commit => none

def commits : BatchTx → Bool
  | .commit | .beginCommit _ => true
  | .continueTx | .begin _ => false

def opens (tx : BatchTx) : Bool := tx.isolation?.isSome

end BatchTx

inductive Request where
  | begin (isolation : Isolation)
  | statement (s : Statement)
  /-- `BEGIN` and the transaction's first statement, in one batch. -/
  | beginThen (isolation : Isolation) (first : Statement)
  /-- One or more statements with explicit transaction boundary `tx`, ending with a single `Sync`
  (1-RTT extended-query pipeline). -/
  | batch (tx : BatchTx) (stmts : List Statement)
  | commit
  | rollback
  deriving DecidableEq, Repr, Hashable

/-- The rows of a reply, in text, and the server's tag (`SELECT 3`, `INSERT 0 1`, `BEGIN`). -/
structure Rows where
  columns : List String := []
  rows : List (List (Option String)) := []
  tag : String := ""
  deriving DecidableEq, Repr, Hashable

/-- Why a request was not sent. -/
inductive Refusal where
  /-- The connection is not open yet, or closed. -/
  | notReady
  /-- `inflight_max` requests are in flight. -/
  | busy
  /-- It cannot be written (NUL in SQL, too many parameters, > `message_max`) or violates the
  connection's transaction state (e.g. `Request.batch .commit` outside a transaction). -/
  | invalid
  deriving DecidableEq, Repr, Hashable

inductive Reply where
  | rows (rows : Rows)
  /-- One `Rows` per statement in a non-committing `Request.batch`, in submission order. -/
  | batchRows (results : List Rows)
  /-- One `Rows` per statement in a committing `Request.batch` that committed, in submission order. -/
  | batchCommitted (results : List Rows)
  /-- The server's `ErrorResponse`; the SQLSTATE is the field of code `C`. -/
  | error (fields : List Field)
  /-- The server committed the transaction. -/
  | committed
  /-- No transaction was committed: a `ROLLBACK`, or a `COMMIT` in a transaction that had failed
  or outside one. -/
  | rolledBack
  /-- More than `rows_max` rows, or than `replyBytes_max` bytes of them (or `PortalSuspended`);
  the rest were read and dropped. -/
  | tooLarge
  | refused (why : Refusal)
  /-- The server's error for a named statement that is not the one the connection holds
  (`staleName`). The statement did not run, and the connection closed. -/
  | stale (fields : List Field)
  /-- The connection ended before the reply: whether the request took effect is unknown. -/
  | unknown
  deriving DecidableEq, Repr, Hashable

/-- Why a connection closed. -/
inductive Closing where
  | ended
  | broken
  /-- Its dial, or a request of its, was not answered in the time allowed. -/
  | deadline
  | stopped
  /-- What the server sent is not what the protocol allows now. -/
  | protocol
  /-- The server refused, with its `ErrorResponse`. -/
  | server (fields : List Field)
  /-- The server asked for an authentication this client may not answer. -/
  | method
  /-- The server did not prove it knows the password. -/
  | signature
  /-- The server's named statements are not the ones the connection holds. -/
  | statements
  | scram (why : Scram.Refusal)
  /-- The configuration cannot be sent: a NUL in the user or password, an empty nonce. -/
  | invalid
  /-- The server answered `SSLRequest` with `N`, and TLS is required. -/
  | refusedTls
  /-- The TLS handshake failed, with OpenSSL's reason. -/
  | tls (why : String)
  /-- Direct TLS, and the server did not choose the ALPN protocol `postgresql`. -/
  | alpn
  deriving DecidableEq, Repr

namespace Conn

/-- How a connection is encrypted. There is no `prefer`: a connection that asked for TLS and is
answered `N` closes, rather than go on in the clear. -/
inductive Encryption where
  | plain
  /-- TLS after PostgreSQL's `SSLRequest` and the server's `S`. -/
  | negotiated
  /-- TLS from the first byte, with the ALPN protocol `postgresql`: PostgreSQL 17's
  `sslnegotiation=direct`. -/
  | direct
  deriving DecidableEq, Repr, Hashable

/-- Whether SCRAM binds the TLS channel (`SCRAM-SHA-256-PLUS`, `tls-server-end-point`). -/
inductive ChannelBinding where
  | require
  | prefer
  | disable
  deriving DecidableEq, Repr, Hashable

/-- Every limit is explicit. -/
structure Config where
  user : String
  database : String
  password : Option Secret := none
  /-- The SCRAM nonce: printable ASCII but `,`, drawn at random by the IO for each connection. -/
  nonce : String := ""
  /-- Whether the password may be sent as it is when the server asks so. -/
  allowCleartext : Bool := false
  /-- Whether an MD5 digest of the password may be sent when the server asks for one. -/
  allowMd5 : Bool := false
  /-- With a password, whether the server must prove it knows it by SCRAM before opening. -/
  requireScram : Bool := true
  /-- A message's length, counting its four bytes of length. -/
  message_max : Nat := 1048576
  rows_max : Nat := 100000
  /-- The bytes of one reply's rows (`rowBytes`). -/
  replyBytes_max : Nat := 67108864
  inflight_max : Nat := 16
  /-- Maximum prepared statements held per connection (LRU eviction when full). -/
  prepared_max : Nat := 128
  /-- SCRAM's iteration count, which the server chooses and the client pays for. -/
  iterations_max : Nat := 100000
  /-- Set by the IO from its TLS mode. -/
  encryption : Encryption := .plain
  channelBinding : ChannelBinding := .prefer
  /-- More parameters of the start-up, after `user`, `database`, `client_encoding`, and
  `bytea_output`: `application_name`, `options`. -/
  parameters : List (String × String) := []

structure Preparing where
  sql : String
  parsesBefore : Nat
  deriving DecidableEq, Repr, Hashable

/-- PostgreSQL's errors for a named statement that is not the one the connection holds:
`invalid_sql_statement_name`, `duplicate_prepared_statement`, and `feature_not_supported`. -/
def staleName (fields : List Field) : Bool :=
  fields.any fun f => f.code == 'C'.toNat.toUInt8 && (f.value == "26000" || f.value == "42P05" || f.value == "0A000")

inductive Kind where
  | begin
  | statement
  | batch
  | batchCommit
  | commit
  | rollback
  deriving DecidableEq, Repr, Hashable

def Request.kind : Request → Kind
  | .begin _ => .begin
  | .statement _ | .beginThen .. => .statement
  | .batch tx _ => if tx.commits then .batchCommit else .batch
  | .commit => .commit
  | .rollback => .rollback

/-- A request sent whose reply is being read. -/
structure Pending where
  id : Nat
  kind : Kind
  columns : List String := []
  /-- Newest first. -/
  rows : List (List (Option String)) := []
  count : Nat := 0
  /-- The bytes of `rows`, and of the row that passed `replyBytes_max` if one did. -/
  bytes : Nat := 0
  tag : Option String := none
  error : Option (List Field) := none
  preparing : Option Preparing := none
  /-- Prepared statement name being evicted via `Close` before parsing a new one. -/
  closing : Option String := none
  named : Bool := false
  /-- True if this `Request.batch` began a new transaction (`isolation.isSome`). -/
  began : Bool := false
  /-- True while waiting for the leading `BEGIN` `CommandComplete` in a `Request.batch`. -/
  skipBegin : Bool := false
  /-- Completed statements of a `Request.batch`, newest first. -/
  completed : List Rows := []
  /-- True if the server replied `PortalSuspended` (`'s'`). -/
  suspended : Bool := false
  deriving DecidableEq, Repr, Hashable

inductive Phase where
  | sslRequest
  | handshake
  | startup
  | password
  | sasl (binding : Scram.Binding)
  | saslFinal (signature : ByteArray)
  | saslDone
  | authed
  | ready
  | closed
  deriving DecidableEq

inductive Event where
  | received (bytes : ByteArray)
  | ended
  | broken
  /-- The dial, or the request in flight, is past its deadline. -/
  | deadline
  | submit (id : Nat) (request : Request)
  | secured (endPoint : Option ByteArray) (alpn : ByteArray)
  | insecure (why : String)
  | stop

inductive Action where
  | send (bytes : ByteArray)
  | query (id : Nat) (bytes : ByteArray)
  | startTls
  | opened
  | reply (id : Nat) (reply : Reply)
  | notified (channel payload : String)
  | close (why : Closing)
  deriving DecidableEq

end Conn

structure Conn where
  phase : Conn.Phase := .startup
  status : TxStatus := .idle
  buffer : ByteArray := .empty
  /-- Where the next message starts in `buffer`. -/
  pos : Nat := 0
  /-- The requests sent whose replies are not complete, oldest first. -/
  queue : List Conn.Pending := []
  /-- What the TLS handshake gave to bind SCRAM to. -/
  endPoint : Option ByteArray := none
  /-- Texts the server has parsed under a name, least-recently-used first. -/
  prepared : List (String × String) := []
  /-- Backend `(pid, secret)` from `BackendKeyData` (`'K'`), used for out-of-band `CancelRequest`. -/
  backendKey : Option (Nat × Nat) := none

namespace Conn

instance (s : String) : Decidable (Named s) := inferInstanceAs (Decidable (Plain s ∧ s ≠ ""))

instance : DecidablePred ValueOk
  | none => isTrue trivial
  | some v => inferInstanceAs (Decidable (v.size < 0x80000000))

instance : DecidablePred Frontend.Ok
  | .startup params => inferInstanceAs (Decidable (∀ p ∈ params, Named p.1 ∧ Plain p.2))
  | .password p => inferInstanceAs (Decidable (Plain p))
  | .saslInitial m d => inferInstanceAs (Decidable (Plain m ∧ d.size < 0x80000000))
  | .saslResponse _ => isTrue trivial
  | .query sql => inferInstanceAs (Decidable (Plain sql))
  | .parse st sql types =>
    inferInstanceAs (Decidable (Plain st ∧ Plain sql ∧ types.length < 65536 ∧ ∀ t ∈ types, t < 4294967296))
  | .bind portal st formats params results =>
    inferInstanceAs (Decidable (Plain portal ∧ Plain st ∧ (formats.length < 65536 ∧ ∀ f ∈ formats, f < 65536)
      ∧ (params.length < 65536 ∧ ∀ v ∈ params, ValueOk v)
      ∧ (results.length < 65536 ∧ ∀ f ∈ results, f < 65536)))
  | .describe _ name => inferInstanceAs (Decidable (Plain name))
  | .close _ name => inferInstanceAs (Decidable (Plain name))
  | .execute portal rows => inferInstanceAs (Decidable (Plain portal ∧ rows < 4294967296))
  | .sync => isTrue trivial
  | .terminate => isTrue trivial

/-- A message the server reads back as sent (`Frontend.decode_encode`) and within the bound. -/
def fits (cfg : Config) (m : Frontend) : Bool :=
  decide m.Ok && m.encodeBody.size + 4 ≤ cfg.message_max && m.encodeBody.size + 4 < 4294967296

@[no_expose] def beginSql (isolation : Isolation) : String := "BEGIN ISOLATION LEVEL " ++ isolation.sql

/-- 24 bytes of the text's SHA-256: PostgreSQL keeps 63 bytes of a name. -/
def statementName (sql : String) : String :=
  "lanes_" ++ Bytes.hex ((Sha256.hash sql.toUTF8).extract 0 24)

inductive Use where
  | once
  | prepare (name : String)
  /-- Evict the least-recently-used prepared statement (`evict`) via `Close`, then parse under `name`. -/
  | replace (evict name : String)
  | prepared (name : String)
  /-- Per-statement prepared names for a `Request.batch` (`none` = parse unnamed, `some name` = bind
  cached), plus an optional `(idx, name)` for one newly prepared statement when the queue is empty. -/
  | batch (names : List (Option String)) (prep : Option (Nat × String) := none)
  deriving DecidableEq, Repr, Hashable

def Use.name : Use → String
  | .once | .batch _ _ => ""
  | .prepare name | .replace _ name | .prepared name => name

def Use.evict? : Use → Option String
  | .replace evict _ => some evict
  | .once | .prepare _ | .prepared _ | .batch _ _ => none

def Use.parses : Use → Bool
  | .prepared _ => false
  | _ => true

def Use.usesNamed : Use → Bool
  | .once => false
  | .prepare _ | .replace .. | .prepared _ => true
  | .batch names prep => names.any Option.isSome || prep.isSome

/-- Move the first entry matching `sql` to the most-recently-used end of `prepared`. -/
def touchPrepared (sql : String) : List (String × String) → List (String × String)
  | [] => []
  | (k, v) :: rest =>
    if k == sql then rest ++ [(k, v)]
    else (k, v) :: touchPrepared sql rest

/-- A statement in the extended-query form, without the `Sync` that ends its batch. -/
def Statement.messages (s : Statement) (u : Use := .once) : List Frontend :=
  (match u.evict? with | some old => [.close false old] | none => [])
    ++ (if u.parses then [.parse u.name s.sql []] else [])
    ++ [.bind "" u.name [] (s.params.map (·.map String.toUTF8)) [], .describe true "", .execute "" 0]

def beginMessages (isolation : Isolation) : List Frontend :=
  [.parse "" (beginSql isolation) [], .bind "" "" [] [] [], .execute "" 0]

def commitMessages : List Frontend :=
  [.parse "" "COMMIT" [], .bind "" "" [] [] [], .execute "" 0]

def batchStmtUse (names : List (Option String)) (prep : Option (Nat × String)) (i : Nat) : Use :=
  match prep with
  | some (idx, name) =>
    if idx == i then .prepare name
    else match names[i]? with | some (some n) => .prepared n | _ => .once
  | none =>
    match names[i]? with | some (some n) => .prepared n | _ => .once

def Request.messagesBatch (tx : BatchTx) (stmts : List Statement)
    (names : List (Option String)) (prep : Option (Nat × String) := none) : List Frontend :=
  let body := (stmts.zipIdx).flatMap fun (s, i) => Statement.messages s (batchStmtUse names prep i)
  (match tx.isolation? with | some i => beginMessages i | none => [])
    ++ body
    ++ (if tx.commits then commitMessages else [])
    ++ [.sync]

def Request.messages (r : Request) (u : Use := .once) : List Frontend :=
  match r with
  | .begin isolation => [.query (beginSql isolation)]
  | .commit => [.query "COMMIT"]
  | .rollback => [.query "ROLLBACK"]
  | .statement s => Statement.messages s u ++ [.sync]
  | .beginThen isolation first => beginMessages isolation ++ Statement.messages first u ++ [.sync]
  | .batch tx stmts =>
    match u with
    | .batch names prep => Request.messagesBatch tx stmts names prep
    | _ => Request.messagesBatch tx stmts (stmts.map fun _ => none) none

def Request.statement? : Request → Option Statement
  | .statement s | .beginThen _ s => some s
  | _ => none

def parses (ms : List Frontend) : List (String × String) :=
  ms.filterMap fun
    | .parse name sql _ => some (name, sql)
    | _ => none

def Request.preparing (r : Request) (u : Use) : Option Preparing :=
  match r, u with
  | .batch _ _, .batch _ none => none
  | _, _ =>
    let ps := parses (Request.messages r u)
    (ps.findIdx? (·.1 != "")).bind fun n => ps[n]?.map fun p => { sql := p.2, parsesBefore := n }

def Request.closing (r : Request) (u : Use) : Option String :=
  match Request.statement? r with
  | some _ => u.evict?
  | none => none

/-- Whether the server answers the message with a `ReadyForQuery`: a simple query, or `Sync`. -/
def Frontend.ends : Frontend → Bool
  | .query _ | .sync => true
  | _ => false

def Request.encode (r : Request) (u : Use := .once) : ByteArray :=
  (Request.messages r u).foldl Frontend.pushWire .empty

/-- Out-of-band `CancelRequest` payload for this connection, if `BackendKeyData` was received. -/
def cancelBytes (c : Conn) : Option ByteArray :=
  c.backendKey.map fun (pid, secret) => cancelRequest pid secret

variable (cfg : Config)

def valid (r : Request) (u : Use := .once) : Bool :=
  (match r with | .batch _ stmts => !stmts.isEmpty | _ => true)
    && (Request.messages r u).all (fits cfg)

def use (c : Conn) (r : Request) : Use :=
  match r with
  | .batch _ stmts =>
    let names := stmts.map fun s =>
      if !s.prepare then none
      else match c.prepared.lookup s.sql with
        | some name => if c.queue.any (·.closing == some name) then none else some name
        | none => none
    let prep :=
      if c.queue.isEmpty && c.prepared.length < cfg.prepared_max then
        match stmts.zipIdx.find? fun (s, _) => s.prepare && (c.prepared.lookup s.sql).isNone with
        | some (s, idx) => some (idx, statementName s.sql)
        | none => none
      else none
    .batch names prep
  | _ =>
    match Request.statement? r with
    | some s =>
      if !s.prepare then .once
      else
        match c.prepared.lookup s.sql with
        | some name =>
          if c.queue.any (·.closing == some name) then .once else .prepared name
        | none =>
          if c.queue.isEmpty then
            if c.prepared.length < cfg.prepared_max then .prepare (statementName s.sql)
            else match c.prepared with
              | (_, old) :: _ => if cfg.prepared_max > 0 then .replace old (statementName s.sql) else .once
              | [] => .once
          else .once
    | none => .once

def room (c : Conn) : Nat := cfg.message_max + 1 - (c.buffer.size - c.pos)

/-- Every request in flight is answered `unknown`, and the connection closes. -/
def fail (c : Conn) (why : Closing) : Conn × List Action :=
  ({ c with phase := .closed, queue := [] },
    c.queue.map (fun p => .reply p.id .unknown) ++ [.close why])

/-- What a request's reply is, from what the server sent for it and the state of the
transaction before (`before`) and after it. -/
def outcome (p : Pending) (before after : TxStatus) : Reply :=
  match p.error with
  | some fields => .error fields
  | none =>
    match p.kind with
    | .commit =>
      if !p.suspended ∧ p.tag = some "COMMIT" ∧ before = .inTx ∧ after = .idle then .committed
      else .rolledBack
    | .rollback => .rolledBack
    | .batch =>
      if p.suspended ∨ cfg.rows_max < p.count ∨ cfg.replyBytes_max < p.bytes then .tooLarge
      else .batchRows p.completed.reverse
    | .batchCommit =>
      if p.suspended ∨ cfg.rows_max < p.count ∨ cfg.replyBytes_max < p.bytes then .tooLarge
      else
        match p.completed with
        | c :: rest =>
          if c.tag = "COMMIT" ∧ (p.began = true ∧ before = .idle ∨ p.began = false ∧ before = .inTx)
              ∧ after = .idle then .batchCommitted rest.reverse
          else if c.tag = "COMMIT" ∧ after = .idle then .unknown
          else .rolledBack
        | [] => .rolledBack
    | .begin | .statement =>
      if p.suspended ∨ cfg.rows_max < p.count ∨ cfg.replyBytes_max < p.bytes then .tooLarge
      else .rows { columns := p.columns, rows := p.rows.reverse, tag := p.tag.getD "" }

def texts : List (Option ByteArray) → Option (List (Option String))
  | [] => some []
  | none :: rest => (texts rest).map (none :: ·)
  | some v :: rest => do
    let s ← String.fromUTF8? v
    let rest ← texts rest
    pure (some s :: rest)

/-- The bytes of a row as the server sends it: each value's four bytes of length, and its
bytes. -/
def rowBytes (row : List (Option String)) : Nat :=
  (row.map fun v => 4 + (v.map (·.utf8ByteSize)).getD 0).sum

/-- A message that is a part of the reply at the head of the queue. -/
def onReply (c : Conn) (p : Pending) (rest : List Pending) : Backend → Conn × List Action
  | .parseComplete =>
    match p.preparing with
    | some { sql, parsesBefore := 0 } =>
      if p.closing.isSome then fail c .protocol
      else
        ({ c with prepared := c.prepared ++ [(sql, statementName sql)],
                  queue := { p with preparing := none } :: rest }, [])
    | some { sql, parsesBefore := n + 1 } =>
      ({ c with queue := { p with preparing := some { sql, parsesBefore := n } } :: rest }, [])
    | none => (c, [])
  | .closeComplete =>
    match p.closing with
    | some name =>
      let prepared := match c.prepared with
        | (_, n) :: tail => if n == name then tail else c.prepared
        | [] => []
      ({ c with prepared, queue := { p with closing := none } :: rest }, [])
    | none => (c, [])
  | .bindComplete | .noData | .parameterDescription _ | .emptyQuery
  | .noticeResponse _ | .parameterStatus .. => (c, [])
  | .backendKeyData pid secret => ({ c with backendKey := some (pid, secret) }, [])
  | .portalSuspended => ({ c with queue := { p with suspended := true } :: rest }, [])
  | .notificationResponse _ channel payload => (c, [.notified channel payload])
  | .rowDescription columns => ({ c with queue := { p with columns := columns.map (·.name) } :: rest }, [])
  | .dataRow values =>
    if cfg.rows_max ≤ p.count ∨ cfg.replyBytes_max < p.bytes then
      ({ c with queue := { p with count := p.count + 1 } :: rest }, [])
    else
      match texts values with
      | some row =>
        let bytes := p.bytes + rowBytes row
        let rows := if bytes ≤ cfg.replyBytes_max then row :: p.rows else p.rows
        ({ c with queue := { p with rows, count := p.count + 1, bytes } :: rest }, [])
      | none => fail c .protocol
  | .commandComplete tag =>
    let p' := match p.kind with
      | .batch | .batchCommit =>
        if p.skipBegin then
          { p with skipBegin := false, columns := [], rows := [], tag := none }
        else
          let done : Rows := { columns := p.columns, rows := p.rows.reverse, tag }
          { p with completed := done :: p.completed, columns := [], rows := [], tag := none }
      | .begin | .statement | .commit | .rollback => { p with tag := some tag }
    ({ c with queue := p' :: rest }, [])
  | .errorResponse fields => ({ c with queue := { p with error := some fields } :: rest }, [])
  | .readyForQuery status =>
    if p.named ∧ (p.error.any staleName) then
      ({ c with phase := .closed, queue := [], status },
        [.reply p.id (.stale (p.error.getD []))]
          ++ (rest.map (fun q => .reply q.id .unknown) ++ [.close .statements]))
    else ({ c with queue := rest, status }, [.reply p.id (outcome cfg p c.status status)])
  | _ => fail c .protocol

/-- Whether the nonce can be sent in SCRAM's first message. -/
def nonceOk (nonce : String) : Bool :=
  !nonce.isEmpty && nonce.toList.all fun ch => '!' ≤ ch && ch ≤ '~' && ch != ','

/-- Whether the server must prove it knows the password by SCRAM before the connection opens. -/
def Config.scramOnly (cfg : Config) : Bool := cfg.requireScram && cfg.password.isSome

/-- SCRAM without channel binding, if it may be: `y` with TLS when the server did not offer
binding, else `n`. -/
def unbound (mechanisms : List String) : Option Scram.Binding :=
  if cfg.channelBinding = .require ∨ Scram.mechanism ∉ mechanisms then none
  else if cfg.encryption ≠ .plain ∧ cfg.channelBinding = .prefer
      ∧ Scram.mechanismPlus ∉ mechanisms then some .unoffered
  else some .none

/-- The channel binding to answer the server's mechanisms with, if any may be. -/
def choose (c : Conn) (mechanisms : List String) : Option Scram.Binding :=
  match c.endPoint with
  | some hash =>
    if cfg.encryption ≠ .plain ∧ cfg.channelBinding ≠ .disable ∧ Scram.mechanismPlus ∈ mechanisms
    then some (.endPoint hash)
    else unbound cfg mechanisms
  | none => unbound cfg mechanisms

/-- The server asks how to authenticate. -/
def onAuth (c : Conn) : Backend → Conn × List Action
  | .authOk => if cfg.scramOnly then fail c .signature else ({ c with phase := .authed }, [])
  | .authCleartext =>
    match cfg.password with
    | some password =>
      if cfg.allowCleartext && !cfg.requireScram then
        let msg := Frontend.password password.reveal
        if fits cfg msg then ({ c with phase := .password }, [.send msg.encode])
        else fail c .invalid
      else fail c .method
    | none => fail c .method
  | .authMd5 salt =>
    match cfg.password with
    | some password =>
      if cfg.allowMd5 && !cfg.requireScram then
        let msg := Frontend.password (md5Answer cfg.user password.reveal salt)
        if fits cfg msg then ({ c with phase := .password }, [.send msg.encode])
        else fail c .invalid
      else fail c .method
    | none => fail c .method
  | .authSasl mechanisms =>
    match cfg.password with
    | some _ =>
      if !nonceOk cfg.nonce then fail c .invalid
      else
        match choose cfg c mechanisms with
        | some b =>
          ({ c with phase := .sasl b },
            [.send (Frontend.saslInitial b.mechanism (Scram.first b "" cfg.nonce).toUTF8).encode])
        | none => fail c .method
    | none => fail c .method
  | .errorResponse fields => fail c (.server fields)
  | .noticeResponse _ | .parameterStatus .. | .negotiateProtocolVersion .. => (c, [])
  | _ => fail c .protocol

def onSasl (c : Conn) (binding : Scram.Binding) : Backend → Conn × List Action
  | .authSaslContinue data =>
    match String.fromUTF8? data, cfg.password with
    | some serverFirst, some password =>
      match Scram.respond binding "" password.reveal cfg.nonce serverFirst cfg.iterations_max with
      | .ok (final, signature) =>
        ({ c with phase := .saslFinal signature }, [.send (Frontend.saslResponse final.toUTF8).encode])
      | .error why => fail c (.scram why)
    | _, _ => fail c .protocol
  | .errorResponse fields => fail c (.server fields)
  | .noticeResponse _ | .parameterStatus .. | .negotiateProtocolVersion .. => (c, [])
  | .authOk => fail c .signature
  | _ => fail c .protocol

def onSaslFinal (c : Conn) (signature : ByteArray) : Backend → Conn × List Action
  | .authSaslFinal data =>
    match String.fromUTF8? data with
    | some final => if Scram.verify signature final then ({ c with phase := .saslDone }, []) else fail c .signature
    | none => fail c .signature
  | .errorResponse fields => fail c (.server fields)
  | .noticeResponse _ | .parameterStatus .. | .negotiateProtocolVersion .. => (c, [])
  | .authOk => fail c .signature
  | _ => fail c .protocol

/-- What one message from the server does, in the phase the connection is in. -/
def onMessage (c : Conn) (m : Backend) : Conn × List Action :=
  match c.phase with
  | .startup => onAuth cfg c m
  | .password =>
    match m with
    | .authOk => ({ c with phase := .authed }, [])
    | .errorResponse fields => fail c (.server fields)
    | .noticeResponse _ | .parameterStatus .. | .negotiateProtocolVersion .. => (c, [])
    | _ => fail c .protocol
  | .sasl binding => onSasl cfg c binding m
  | .saslFinal signature => onSaslFinal c signature m
  | .saslDone =>
    match m with
    | .authOk => ({ c with phase := .authed }, [])
    | .errorResponse fields => fail c (.server fields)
    | .noticeResponse _ | .parameterStatus .. | .negotiateProtocolVersion .. => (c, [])
    | _ => fail c .protocol
  | .authed =>
    match m with
    | .backendKeyData pid secret => ({ c with backendKey := some (pid, secret) }, [])
    | .parameterStatus .. | .noticeResponse _ | .negotiateProtocolVersion .. => (c, [])
    | .readyForQuery status => ({ c with phase := .ready, status }, [.opened])
    | .errorResponse fields => fail c (.server fields)
    | _ => fail c .protocol
  | .ready =>
    match c.queue with
    | p :: rest => onReply cfg c p rest m
    | [] =>
      match m with
      | .backendKeyData pid secret => ({ c with backendKey := some (pid, secret) }, [])
      | .noticeResponse _ | .parameterStatus .. => (c, [])
      | .notificationResponse _ channel payload => (c, [.notified channel payload])
      | .errorResponse fields => fail c (.server fields)
      | _ => fail c .protocol
  | .closed => (c, [])
  | .sslRequest | .handshake => fail c .protocol

/-- Tail-recursive frame drainer avoiding `O(N²)` action list appends. -/
def drainAcc : Nat → Conn → List (List Action) → Conn × List Action
  | 0, c, acc => (c, acc.reverse.flatten)
  | fuel + 1, c, acc =>
    if c.phase = .closed then (c, acc.reverse.flatten)
    else
      match Frame.read cfg.message_max c.buffer c.pos with
      | .more => (c, acc.reverse.flatten)
      | .refuse =>
        let (c', last) := fail c .protocol
        (c', (last :: acc).reverse.flatten)
      | .done tag body next =>
        match Backend.decode tag body with
        | none =>
          let (c', last) := fail c .protocol
          (c', (last :: acc).reverse.flatten)
        | some m =>
          let (c', first) := onMessage cfg { c with pos := next } m
          drainAcc fuel c' (if first.isEmpty then acc else first :: acc)

/-- Every message whole in the buffer, in turn. Each takes at least five bytes, so `fuel` one
more than the bytes there is enough. -/
def drain (fuel : Nat) (c : Conn) : Conn × List Action :=
  drainAcc cfg fuel c []

/-- Append `bytes`, compacting the consumed prefix only once `pos * 2 ≥ buffer.size` (or all
consumed) to avoid repeated copies of pipelined tails. -/
def receive (bytes : ByteArray) (c : Conn) : Conn :=
  if c.buffer.size ≤ c.pos then { c with buffer := bytes, pos := 0 }
  else if c.buffer.size ≤ c.pos * 2 then
    { c with buffer := c.buffer.extract c.pos c.buffer.size ++ bytes, pos := 0 }
  else
    { c with buffer := c.buffer ++ bytes }

def touchFor (r : Request) (u : Use) (prepared : List (String × String)) : List (String × String) :=
  match r, u with
  | .batch _ stmts, .batch names _ =>
    (stmts.zip names).foldl (fun p (s, n) =>
      match n with | some _ => touchPrepared s.sql p | none => p) prepared
  | _, .prepared _ =>
    match Request.statement? r with
    | some s => touchPrepared s.sql prepared
    | none => prepared
  | _, _ => prepared

/-- Whether a committing `Request.batch` is compatible with the connection's transaction state
before sending any bytes to PostgreSQL: committing batches require an empty in-flight queue so
the server's `TxStatus` is known with certainty (`.inTx` for `.commit`, `.idle` for `.beginCommit`). -/
def txCompatible (c : Conn) (r : Request) : Bool :=
  match r with
  | .batch .commit _ => c.queue.isEmpty && c.status == .inTx
  | .batch (.beginCommit _) _ => c.queue.isEmpty && c.status == .idle
  | _ => true

def submit (id : Nat) (r : Request) (c : Conn) : Conn × List Action :=
  if c.phase ≠ .ready then (c, [.reply id (.refused .notReady)])
  else if cfg.inflight_max ≤ c.queue.length then (c, [.reply id (.refused .busy)])
  else
    let u := use cfg c r
    if !txCompatible c r || !valid cfg r u then (c, [.reply id (.refused .invalid)])
    else
      let began := match r with | .batch tx _ => tx.opens | _ => false
      ({ c with prepared := touchFor r u c.prepared
                queue := c.queue ++ [{ id, kind := Request.kind r, preparing := Request.preparing r u,
                                       closing := Request.closing r u, named := u.usesNamed,
                                       began, skipBegin := began }] },
        [.query id (Request.encode r u)])

/-- The start-up message, pinning `client_encoding=UTF8` and `bytea_output=hex`. -/
def startup : Frontend :=
  .startup ([("user", cfg.user), ("database", cfg.database),
             ("client_encoding", "UTF8"), ("bytea_output", "hex")]
    ++ cfg.parameters)

/-- `SSLRequest`: a length of 8 and the code 80877103. -/
def sslRequest : ByteArray := pushU32 (pushU32 (ByteArray.emptyWithCapacity 8) 8) 80877103

/-- The ALPN protocol of PostgreSQL. -/
private def alpn : ByteArray := "postgresql".toUTF8

/-- The connection as it starts: the start-up message, or first `SSLRequest`, or first TLS. -/
def start : Conn × List Action :=
  if !fits cfg (startup cfg) then ({ phase := .closed }, [.close .invalid])
  else
    match cfg.encryption with
    | .plain => ({}, [.send (startup cfg).encode])
    | .negotiated => ({ phase := .sslRequest }, [.send sslRequest])
    | .direct => ({ phase := .handshake }, [.startTls])

/-- Bytes before TLS: the server's answer to `SSLRequest`, one byte, `S` or `N`, and none during
the handshake. Bytes after an `S` were sent before the handshake, in the clear, and are not
taken as the server's (CVE-2021-23222). -/
def beforeTls (c : Conn) (bytes : ByteArray) : Conn × List Action :=
  if c.phase = .handshake then if bytes.isEmpty then (c, []) else fail c .protocol
  else if bytes.size == 0 then (c, [])
  else if bytes.size == 1 && bytes[0]? == some 83 then ({ c with phase := .handshake }, [.startTls])
  else if bytes[0]? == some 78 then fail c .refusedTls
  else fail c .protocol

/-- With direct TLS, the server must have chosen `postgresql`, so that a server of another
protocol that takes the certificate is not spoken to; otherwise it chose it or none. -/
@[no_expose] def alpnOk (selected : ByteArray) : Bool :=
  match cfg.encryption with
  | .direct => selected == alpn
  | _ => selected.isEmpty || selected == alpn

/-- The handshake is done: only now is the start-up sent. -/
def secure (c : Conn) (endPoint : Option ByteArray) (selected : ByteArray) : Conn × List Action :=
  if c.phase ≠ .handshake then fail c .protocol
  else if !alpnOk cfg selected then fail c .alpn
  else ({ c with phase := .startup, endPoint }, [.send (startup cfg).encode])

/-- Whether the connection is before TLS: nothing but `SSLRequest` has been sent. -/
def Phase.beforeTls : Phase → Bool
  | .sslRequest | .handshake => true
  | _ => false

/-- Whether a connection may be handed to another client: open, outside a transaction, and with
no request in flight. -/
def reusable (c : Conn) : Bool :=
  c.phase == .ready && c.status == .idle && c.queue.isEmpty

/-- What the connection does about one thing that happened. A closed connection refuses every
request and does nothing else. More bytes than `room` closes it. -/
def step (c : Conn) (e : Event) : Conn × List Action :=
  match e with
  | .submit id r => submit cfg id r c
  | .received bytes =>
    if c.phase = .closed then (c, [])
    else if c.phase.beforeTls then beforeTls c bytes
    else if room cfg c < bytes.size then fail c .protocol
    else
      let c := receive bytes c
      drain cfg (c.buffer.size - c.pos + 1) c
  | .ended => if c.phase = .closed then (c, []) else fail c .ended
  | .broken => if c.phase = .closed then (c, []) else fail c .broken
  | .deadline => if c.phase = .closed then (c, []) else fail c .deadline
  | .secured endPoint selected => if c.phase = .closed then (c, []) else secure cfg c endPoint selected
  | .insecure why => if c.phase = .closed then (c, []) else fail c (.tls why)
  | .stop =>
    if c.phase = .closed then (c, [])
    else if c.phase.beforeTls then fail c .stopped
    else
      let (c, actions) := fail c .stopped
      (c, .send Frontend.terminate.encode :: actions)

/-- The connection after `events`, and what it asked for. -/
def run (c : Conn) : List Event → Conn × List Action
  | [] => (c, [])
  | e :: rest =>
    let (c, first) := step cfg c e
    let (c, later) := run c rest
    (c, first ++ later)

end Conn

end Lanes.Postgres
