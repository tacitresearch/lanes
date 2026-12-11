/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import Lanes.Services.Postgres

/-!
A connection to PostgreSQL against a server that does what it may. The server is a model written
here: it reads what the client sends with `Frontend.decode`, authenticates it by trust, MD5 or
SCRAM (or answers SCRAM with a signature that is not the password's, or skips it to a client that
requires it), runs a transaction's statements (one returns rows, one fails, one succeeds) and
keeps which `COMMIT`s it committed. It runs the statements of a batch as their `Execute`s come,
refuses a `BEGIN` at one isolation level, and after an error skips every message up to the
`Sync`, as PostgreSQL does; it keeps which requests ran a statement inside a transaction. It
keeps a statement parsed under a name until the connection ends, refuses to parse under a name
it holds or to bind a name it does not, refuses a `Parse` in a failed transaction and the
`Parse` of one text, and refuses a `Bind` with parameters; each of these, in a transaction,
leaves it failed. Where the script says so, the session may lose its named statements, as
after `DISCARD ALL`, a column's type may change under their plans, and the session may hold a
name before the connection asks for it. Over TLS it answers `SSLRequest`, or refuses it, and the
handshake is done or fails at any moment after the client starts it; it offers
`SCRAM-SHA-256-PLUS` and checks the client's proof with the hash of its own certificate, so a
client that reached it through a relay with another certificate, or to which a relay hid the
offer, is refused.
What it writes reaches the client in pieces of one, seven or all the bytes, only while the
connection takes them; the server may leave at any moment, losing what it has not delivered; the
client submits its requests whenever it is open, pipelining up to the bound, and may stop. The
search explores every order of these and checks what the connection promises,
before and beside the proofs of `Lanes/Services/Postgres/ConnSound.lean`.
-/

namespace LanesTests.PostgresConn

open Lanes Lanes.Check Lanes.Postgres Lanes.Postgres.Conn

inductive Method where
  | trust
  | md5
  | scram
  /-- SCRAM, but the server's last message carries a signature that is not the password's. -/
  | forged
  /-- `AuthenticationOk` at once, as trust, to a client that requires SCRAM. -/
  | impostor
  /-- TLS, and SCRAM bound to the server's certificate. -/
  | tls
  /-- `N` to the client's `SSLRequest`. -/
  | refusing
  /-- TLS through a relay that holds another certificate, valid for the name. -/
  | relayed
  /-- TLS through a relay that hides `SCRAM-SHA-256-PLUS` from the client. -/
  | stripped
  deriving DecidableEq, Hashable, Repr

def Method.encrypted : Method → Bool
  | .tls | .refusing | .relayed | .stripped => true
  | _ => false

/-- The hash of the server's certificate. -/
def serverHash : ByteArray := ⟨#[1, 2, 3]⟩

/-- What the client's handshake gives as the certificate's hash. -/
def Method.endPoint : Method → ByteArray
  | .relayed => ⟨#[9, 9, 9]⟩
  | _ => serverHash

def password : String := "pw"

def nonce : String := "cn"

def salt : ByteArray := ⟨#[1, 2, 3, 4]⟩

def serverFirst : String := "r=" ++ nonce ++ "sv,s=" ++ Base64.encode .std salt ++ ",i=2"

def cfg : Config :=
  { user := "u", database := "d", password := some ⟨password⟩, nonce, message_max := 96,
    inflight_max := 2, iterations_max := 4, prepared_max := 2 }

/-- A server of trust or MD5 is reached only by a client that lets it skip SCRAM. -/
def cfgOf : Method → Config
  | .trust | .md5 => { cfg with requireScram := false, allowMd5 := true }
  | .scram | .forged | .impostor => cfg
  | .tls | .refusing | .relayed | .stripped => { cfg with encryption := .negotiated }

inductive ServerPhase where
  | sslRequest
  | startup
  | password
  | saslInitial
  | saslResponse
  | ready
  deriving DecidableEq, Hashable, Repr

structure Server where
  method : Method
  phase : ServerPhase := .startup
  status : TxStatus := .idle
  /-- The SQL of the statement parsed last, until the `Sync`. -/
  statement : Option String := none
  /-- A message of the batch failed: the rest is skipped up to the `Sync`. -/
  skipping : Bool := false
  /-- The numbers, in the order answered, of the requests whose statement ran inside a
  transaction. -/
  inTx : List Nat := []
  /-- How many requests it has answered. -/
  answered : Nat := 0
  /-- The numbers, in the order answered, of the requests that committed. -/
  commits : List Nat := []
  /-- The binding the client's first SCRAM message asked for, as the server checks it. -/
  binding : Scram.Binding := .none
  /-- The statements parsed under a name: the name and the SQL. -/
  named : List (String × String) := []
  /-- A `Parse` under a name the server held, or a `Bind` of a name it did not. -/
  misnamed : Bool := false
  /-- A `Parse` under a name failed. -/
  unparsed : Bool := false
  /-- A `Parse` under a name was refused in a failed transaction. -/
  unparsedFailed : Bool := false
  /-- The named statements are not what the connection was answered: they were discarded, or
  one was there before. -/
  meddled : Bool := false
  /-- A column's type changed: a `Bind` of a name is answered `0A000`. -/
  retyped : Bool := false
  /-- The numbers of the requests that ran a statement bound to a name with no `Parse`. -/
  bound : List Nat := []
  /-- The request being read parsed a statement under a name. -/
  namedNow : Bool := false
  deriving DecidableEq, Hashable

def frame (m : Backend) : ByteArray := m.encode

def ready (status : TxStatus) : ByteArray := frame (.readyForQuery status)

def errorWith (code : String) : ByteArray :=
  frame (.errorResponse [{ code := 83, value := "ERROR" }, { code := 67, value := code }])

def welcome : ByteArray :=
  frame .authOk ++ frame (.parameterStatus "server_version" "16") ++ frame (.backendKeyData 7 9)
    ++ ready .idle

/-- What the server makes of the GS2 header of SCRAM's first message: the binding it then checks
the proof with, its own certificate's hash for `p`; none if it refuses. A server that offers
binding refuses `y`, which says the client saw no offer. -/
def bindingOf (offers : Bool) (data : ByteArray) : Option Scram.Binding :=
  let text := (String.fromUTF8? data).getD ""
  if text.startsWith "p=tls-server-end-point,," then if offers then some (.endPoint serverHash) else none
  else if text.startsWith "y,," then if offers then none else some .unoffered
  else if text.startsWith "n,," then some .none
  else none

/-- The `BEGIN` the server refuses, as a standby refuses `SERIALIZABLE`. -/
def refusedBegin : String := beginSql .repeatableRead

/-- `BEGIN` from `status`, unless it is the one refused. -/
def begun (sql : String) (status : TxStatus) : Option TxStatus :=
  if sql == refusedBegin then none else some (if status == .idle then .inTx else status)

/-- The server runs the statement parsed last: `BEGIN`, or one that returns rows, fails or
succeeds. An error leaves a transaction failed, and the rest of the batch is skipped. -/
def execute (s : Server) : Server × ByteArray :=
  let sql := s.statement.getD ""
  if sql.startsWith "BEGIN" then
    match begun sql s.status with
    | some status => ({ s with status }, frame (.commandComplete "BEGIN"))
    | none => ({ s with skipping := true }, errorWith "25006")
  else if s.status == .failed then ({ s with skipping := true }, errorWith "25P02")
  else if sql == "boom" then
    ({ s with status := if s.status == .inTx then .failed else .idle, skipping := true },
      frame .noData ++ errorWith "22012")
  else
    let s := if s.status == .inTx then { s with inTx := s.inTx ++ [s.answered] } else s
    if sql == "rows" then
      (s, frame (.rowDescription [{ name := "v", type := 25, size := 65535, modifier := 4294967295 }])
        ++ frame (.dataRow [some "a".toUTF8]) ++ frame (.dataRow [none])
        ++ frame (.commandComplete "SELECT 2") ++ frame (.parameterStatus "TimeZone" "UTC"))
    else (s, frame .noData ++ frame (.commandComplete "OK"))

/-- What the server does with one message from the client: its new state and the bytes it
writes. -/
def serve (s : Server) (m : Frontend) : Server × ByteArray :=
  match s.phase, m with
  | .startup, .startup _ =>
    match s.method with
    | .trust | .impostor => ({ s with phase := .ready }, welcome)
    | .md5 => ({ s with phase := .password }, frame (.authMd5 salt))
    | .scram | .forged => ({ s with phase := .saslInitial }, frame (.authSasl ["SCRAM-SHA-256"]))
    | .tls | .refusing | .relayed =>
      ({ s with phase := .saslInitial }, frame (.authSasl ["SCRAM-SHA-256-PLUS", "SCRAM-SHA-256"]))
    | .stripped => ({ s with phase := .saslInitial }, frame (.authSasl ["SCRAM-SHA-256"]))
  | .password, .password p =>
    if p == md5Answer "u" password salt then ({ s with phase := .ready }, welcome)
    else ({ s with phase := .startup }, errorWith "28P01")
  | .saslInitial, .saslInitial _ data =>
    match bindingOf s.method.encrypted data with
    | some binding =>
      ({ s with phase := .saslResponse, binding }, frame (.authSaslContinue serverFirst.toUTF8))
    | none => ({ s with phase := .startup }, errorWith "28000")
  | .saslResponse, .saslResponse data =>
    match Scram.respond s.binding "" password nonce serverFirst 4 with
    | .ok (final, signature) =>
      if data != final.toUTF8 then ({ s with phase := .startup }, errorWith "28P01")
      else
        let signature := if s.method == .forged then Sha256.hash signature else signature
        ({ s with phase := .ready },
          frame (.authSaslFinal ("v=" ++ Base64.encode .std signature).toUTF8) ++ welcome)
    | .error _ => (s, .empty)
  | .ready, .query sql =>
    let s' := { s with answered := s.answered + 1 }
    if sql.startsWith "BEGIN" then
      match begun sql s.status with
      | some status => ({ s' with status }, frame (.commandComplete "BEGIN") ++ ready status)
      | none => (s', errorWith "25006" ++ ready s.status)
    else if sql == "COMMIT" then
      match s.status with
      | .inTx => ({ s' with status := .idle, commits := s.commits ++ [s.answered] },
          frame (.commandComplete "COMMIT") ++ ready .idle)
      | .failed => ({ s' with status := .idle }, frame (.commandComplete "ROLLBACK") ++ ready .idle)
      | .idle => (s', frame (.noticeResponse [{ code := 77, value := "no transaction" }])
          ++ frame (.notificationResponse 7 "events" "") ++ frame (.commandComplete "COMMIT") ++ ready .idle)
    else ({ s' with status := .idle }, frame (.commandComplete "ROLLBACK") ++ ready .idle)
  | .ready, .sync =>
    ({ s with answered := s.answered + 1, statement := none, skipping := false, namedNow := false },
      ready s.status ++ frame (.notificationResponse 7 "events" "a"))
  | .ready, .parse name sql _ =>
    let afterError := if s.status == .inTx then .failed else s.status
    if s.skipping then (s, .empty)
    else if s.status == .failed then
      ({ s with skipping := true, unparsed := s.unparsed || name != "",
                unparsedFailed := s.unparsedFailed || name != "" }, errorWith "25P02")
    else if sql == "bad" then
      ({ s with skipping := true, status := afterError, unparsed := s.unparsed || name != "" },
        errorWith "42601")
    else if name == "" then ({ s with statement := some sql }, frame .parseComplete)
    else if s.named.any (·.1 == name) then
      ({ s with skipping := true, status := afterError, misnamed := true }, errorWith "42P05")
    else ({ s with named := s.named ++ [(name, sql)], namedNow := true }, frame .parseComplete)
  | .ready, .bind _ name _ params _ =>
    let afterError := if s.status == .inTx then .failed else s.status
    if s.skipping then (s, .empty)
    else
      match if name == "" then s.statement else s.named.lookup name with
      | none => ({ s with skipping := true, status := afterError, misnamed := true }, errorWith "26000")
      | some sql =>
        if name != "" && s.retyped then ({ s with skipping := true, status := afterError }, errorWith "0A000")
        else if !params.isEmpty then ({ s with skipping := true, status := afterError }, errorWith "22P02")
        else
          ({ s with statement := some sql,
                    bound := if name != "" && !s.namedNow then s.bound ++ [s.answered] else s.bound },
            frame .bindComplete)
  | .ready, .describe .. => (s, .empty)
  | .ready, .close false name =>
    if s.skipping then (s, .empty)
    else ({ s with named := s.named.filter (·.1 != name) }, frame .closeComplete)
  | .ready, .execute .. => if s.skipping then (s, .empty) else execute s
  | _, .terminate => (s, .empty)
  | _, _ => (s, errorWith "08P01")

/-- The server's answer to `SSLRequest`. -/
def answerSsl (s : Server) : Server × ByteArray :=
  if s.method == .refusing then ({ s with phase := .startup }, ⟨#[78]⟩)
  else ({ s with phase := .startup }, ⟨#[83]⟩)

/-- What the server expects in its phase. -/
def expect : ServerPhase → Frontend.Expect
  | .sslRequest | .startup => .startup
  | .password => .password
  | .saslInitial => .saslInitial
  | .saslResponse => .saslResponse
  | .ready => .query

/-- The client's messages in one write, as the server reads them. -/
def messages (s : Server) (bytes : ByteArray) : List Frontend :=
  if s.phase == .startup || s.phase == .sslRequest then (Frontend.decode .startup bytes).toList
  else go bytes.size 0
where
  go : Nat → Nat → List Frontend
    | 0, _ => []
    | fuel + 1, pos =>
      match Frame.read 1048576 bytes pos with
      | .done _ _ next =>
        (Frontend.decode (expect s.phase) (bytes.extract pos next)).toList ++ go fuel next
      | _ => []

def serveAll (s : Server) (bytes : ByteArray) : Server × ByteArray :=
  if s.phase == .sslRequest then if bytes == Conn.sslRequest then answerSsl s else (s, .empty)
  else
    (messages s bytes).foldl (fun (s, out) m => let (s, more) := serve s m; (s, out ++ more)) (s, .empty)

structure World where
  conn : Conn
  server : Server
  /-- What the server wrote; `delivered` bytes of it have reached the client. -/
  wire : ByteArray := .empty
  delivered : Nat := 0
  /-- The requests still to submit. -/
  script : List Request
  submitted : List (Nat × Request) := []
  queried : List Nat := []
  replies : List (Nat × Reply) := []
  opened : Bool := false
  closes : Nat := 0
  gone : Bool := false
  stopped : Bool := false
  /-- An action came after the connection closed. -/
  stray : Bool := false
  /-- The connection told a notification. -/
  notified : Bool := false
  /-- The IO has said the handshake is done. -/
  secured : Bool := false
  /-- What was sent before. -/
  plain : List ByteArray := []
  pieced : Bool := false
  wasFull : Bool := false
  /-- A statement to keep was submitted with a request in flight and room left, and is parsed at
  its use. -/
  keptOnce : Bool := false
  /-- The session's named statements may be discarded, and a column's type may change. -/
  meddles : Bool := false

def phaseCode : Phase → Nat × ByteArray
  | .sslRequest => (8, .empty)
  | .handshake => (9, .empty)
  | .startup => (0, .empty)
  | .password => (1, .empty)
  | .sasl b => (2, b.data)
  | .saslFinal sig => (3, sig)
  | .saslDone => (4, .empty)
  | .authed => (5, .empty)
  | .ready => (6, .empty)
  | .closed => (7, .empty)

def key (w : World) :=
  ((phaseCode w.conn.phase, w.conn.status, w.conn.buffer, w.conn.pos, w.conn.queue, w.conn.prepared),
    (w.server, w.wire.size, w.delivered, w.script.length, w.queried, w.replies),
    (w.opened, w.closes, w.gone, w.stopped, w.stray, w.pieced, w.wasFull, w.secured, w.plain, w.keptOnce, w.meddles, w.notified))

instance : BEq World := ⟨fun a b => key a == key b⟩
instance : Hashable World := ⟨fun w => hash (key w)⟩

def perform (w : World) : Action → World
  | .send bytes =>
    let (server, out) := serveAll w.server bytes
    { w with server, wire := w.wire ++ out, plain := if w.secured then w.plain else w.plain ++ [bytes] }
  | .query id bytes =>
    let (server, out) := serveAll w.server bytes
    { w with server, wire := w.wire ++ out, queried := w.queried ++ [id] }
  | .opened => { w with opened := true }
  | .reply id r => { w with replies := w.replies ++ [(id, r)] }
  | .close _ => { w with closes := w.closes + 1 }
  | .startTls => w
  | .notified channel payload => { w with notified := w.notified || (channel == "events" && (payload == "" || payload == "a")) }

def tell (w : World) (e : Event) : World :=
  let closed := w.conn.phase == .closed
  let (conn, actions) := w.conn.step (cfgOf w.server.method) e
  let notRefusal := actions.any fun | .reply _ (.refused _) => false | _ => true
  let w := actions.foldl perform { w with conn, stray := w.stray || (closed && notRefusal) }
  { w with wasFull := w.wasFull || conn.queue.length == cfg.inflight_max }

def initial (method : Method) (script : List Request) : World :=
  let (conn, actions) := Conn.start (cfgOf method)
  let phase := if method.encrypted then .sslRequest else .startup
  actions.foldl perform { conn, server := { method, phase }, script }

def next (w : World) : List (String × World) :=
  if w.conn.phase == .closed then []
  else
    let left := w.wire.size - w.delivered
    let room := w.conn.room (cfgOf w.server.method)
    let deliveries := if w.gone then [] else
      [1, 7, 1000].filterMap fun piece =>
        let n := min piece (min room left)
        if n = 0 then none
        else
          let pieced := w.pieced || (w.conn.pos < w.conn.buffer.size && n < left)
          some ("deliver", tell { w with delivered := w.delivered + n, pieced }
            (.received (w.wire.extract w.delivered (w.delivered + n))))
    let submits := match w.script with
      | r :: rest =>
        if w.opened then
          let id := w.submitted.length
          let keptOnce := w.keptOnce || ((Request.statement? r).any (·.prepare) && !w.conn.queue.isEmpty
            && w.conn.prepared.length < cfg.prepared_max && w.conn.use (cfgOf w.server.method) r == .once)
          [("submit", tell { w with script := rest, submitted := w.submitted ++ [(id, r)], keptOnce }
            (.submit id r))]
        else []
      | [] => []
    let handshake :=
      if w.conn.phase == .handshake && !w.secured && !w.gone then
        [("the handshake is done",
            tell { w with secured := true } (.secured (some w.server.method.endPoint) .empty)),
          ("the handshake fails", tell w (.insecure "refused"))]
      else []
    let meddling :=
      if !w.meddles || w.gone then []
      else
        (if w.server.named.isEmpty then [] else
          [("the session's named statements are discarded",
            { w with server := { w.server with named := [], meddled := true } })])
        ++ (if w.server.retyped || w.server.named.isEmpty then [] else
          [("a column's type changes", { w with server := { w.server with retyped := true } })])
    deliveries ++ submits ++ handshake ++ meddling
      ++ (if w.gone then [] else [("the server leaves", tell { w with gone := true } .ended)])
      ++ (if w.stopped then [] else [("the client stops", tell { w with stopped := true } .stop)])

def model (method : Method) (script : List Request) : Machine World String where
  init := [initial method script]
  next := next

def answers (w : World) : List Nat :=
  w.replies.filterMap fun | (_, .refused _) => none | (id, _) => some id

/-- The number, among the requests the server answered, of the request numbered `id`. -/
def served (w : World) (id : Nat) : Option Nat := w.queried.idxOf? id

def committedByServer (w : World) (id : Nat) : Bool :=
  (served w id).any (w.server.commits.contains ·)

/-- The request numbered `id` was a `BEGIN` sent with a statement. -/
def batched (w : World) (id : Nat) : Bool :=
  w.submitted.any fun | (i, .beginThen ..) => i == id | _ => false

def ranInTx (w : World) (id : Nat) : Bool :=
  (served w id).any (w.server.inTx.contains ·)

def properties (method : Method) : List (Property World) :=
  [ .always "replies answer the requests sent, in the order they were sent" fun w =>
      answers w == w.queried.take (answers w).length,
    .always "each request is answered at most once" fun w =>
      (w.replies.map (·.1)).Nodup,
    .always "a request is sent only once the connection is open" fun w =>
      w.queried.isEmpty || w.opened,
    .always "committed only when the server committed it" fun w =>
      w.replies.all fun (id, r) => r != .committed || committedByServer w id,
    .always "a commit the server made and whose reply arrived is reported committed" fun w =>
      w.replies.all fun (id, r) => !committedByServer w id || r == .committed || r == .unknown,
    .always "rows answer a BEGIN sent with a statement only when the server ran the statement in a transaction" fun w =>
      w.replies.all fun
        | (id, .rows _) => !batched w id || ranInTx w id
        | _ => true,
    .always "a closed connection has answered every request submitted" fun w =>
      w.conn.phase != .closed || w.submitted.all fun (id, _) => w.replies.any (·.1 == id),
    .always "the connection closes once and does nothing after" fun w =>
      w.closes ≤ 1 && !w.stray,
    .always "the buffer stays within its bound" fun w =>
      w.conn.pos ≤ w.conn.buffer.size && w.conn.buffer.size - w.conn.pos ≤ cfg.message_max + 1,
    .always "no more requests are in flight than the bound" fun w =>
      w.conn.queue.length ≤ cfg.inflight_max,
    .always "the server has parsed every text an open connection holds (unless its Close is in flight), under the digest of the text" fun w =>
      w.conn.phase == .closed || w.server.meddled || w.conn.prepared.all fun (sql, name) =>
        name == statementName sql
          && (w.server.named.lookup name == some sql || w.conn.queue.any (·.closing == some name)),
    .always "the server holds every name bound and no name parsed, unless its statements were changed under the connection" fun w =>
      !w.server.misnamed || w.server.meddled,
    .always "a connection that answered stale is closed, and no error of a stale name is answered as another error" fun w =>
      w.replies.all fun
        | (_, .stale _) => w.conn.phase == .closed
        | (_, .error fields) => !staleName fields
        | _ => true,
    .always "no more statements are held than the bound" fun w =>
      w.conn.prepared.length ≤ cfg.prepared_max,
    .always "a server that does not prove the password is never trusted" fun w =>
      (method != .forged && method != .impostor) || !w.opened,
    .always "with TLS, nothing but SSLRequest is sent before the handshake is done" fun w =>
      !method.encrypted || w.plain.all (· == Conn.sslRequest),
    .always "with TLS, the connection opens only once the handshake is done" fun w =>
      !method.encrypted || !w.opened || w.secured,
    .always "a server that refuses TLS, or a relay, is never opened" fun w =>
      (method != .refusing && method != .relayed && method != .stripped) || !w.opened ]

def sometimes (method : Method) (failing : Bool) : List (Property World) :=
  if method == .forged || method == .impostor || method == .refusing || method == .relayed
      || method == .stripped then
    [.sometimes "the server that did not prove the password, or refused TLS, closes the connection" fun w =>
      w.conn.phase == .closed && !w.gone]
  else
    [ .sometimes "the connection opens" (·.opened),
      .sometimes "a reply is read from more than one piece" (·.pieced),
      .sometimes "a notification is told with its channel and payload, and the replies go on" (·.notified),
      .sometimes "a reply is lost: the connection ends with a request answered unknown" fun w =>
        w.replies.any (·.2 == .unknown) ] ++
    if failing then
      [ .sometimes "a commit in a failed transaction is answered rolled back" fun w =>
          w.replies.any (·.2 == .rolledBack),
        .sometimes "rows are read" fun w => w.replies.any fun | (_, .rows r) => r.rows.length == 2 | _ => false ]
    else
      [ .sometimes "a commit is answered committed" fun w => w.replies.any (·.2 == .committed),
        .sometimes "the server committed and the reply was lost" fun w =>
          w.replies.any fun (id, r) => r == .unknown && committedByServer w id,
        .sometimes "the requests in flight reach the bound" (·.wasFull) ]

/-- What a script whose transactions begin with their first statement must reach. -/
def sometimesBatched : List (Property World) :=
  [ .sometimes "a BEGIN sent with a statement is answered the statement's rows, in a transaction" fun w =>
      w.replies.any fun
        | (id, .rows r) => batched w id && r.rows.length == 2 && r.tag == "SELECT 2" && ranInTx w id
        | _ => false,
    .sometimes "a transaction begun with its first statement commits" fun w =>
      w.replies.any (·.2 == .committed),
    .sometimes "a statement that fails after its BEGIN leaves the transaction failed, and its COMMIT is answered rolled back" fun w =>
      w.replies.any (fun (id, r) => batched w id && r matches .error _)
        && w.replies.any (·.2 == .rolledBack),
    .sometimes "a BEGIN that fails is answered its error, its statement is not run, and no transaction is open" fun w =>
      w.server.answered == 1 && w.server.status == .idle && w.server.inTx.isEmpty
        && w.replies.any fun (id, r) => id == 0 && r matches .error _,
    .sometimes "a reply to a BEGIN sent with a statement is read from more than one piece" (·.pieced),
    .sometimes "the server leaves with a BEGIN and its statement in flight" fun w =>
      w.replies.any fun (id, r) => batched w id && r == .unknown ]

/-- What a script of statements the connection is to keep must reach. -/
def sometimesPrepared : List (Property World) :=
  [ .sometimes "a statement bound to a name, with no Parse, is answered its rows" fun w =>
      w.replies.any fun
        | (id, .rows r) => r.rows.length == 2 && (served w id).any (w.server.bound.contains ·)
        | _ => false,
    .sometimes "a Parse under a name that fails leaves the name free, and it is given to the next text" fun w =>
      w.server.unparsed && w.conn.prepared.map (·.1) == ["rows", "ok"],
    .sometimes "a statement whose Bind fails after its Parse is held" fun w =>
      w.conn.prepared.map (·.1) == ["rows", "ok"]
        && w.replies.any fun (_, r) => r matches .error [_, { code := 67, value := "22P02" }],
    .sometimes "with the bound held, another text evicts the least-recently-used via Close and is held" fun w =>
      w.conn.prepared.map (·.1) == ["rows", "more"]
        && w.replies.any fun | (id, .rows r) => id == 6 && r.tag == "OK" | _ => false,
    .sometimes "a statement submitted with a request in flight and room left is parsed at its use"
      (·.keptOnce) ]

def answered (w : World) (code : String) : Bool :=
  w.replies.any fun | (_, .error fields) | (_, .stale fields) => fields.any (·.value == code) | _ => false

/-- What a script must reach when the session's statements change under the connection. -/
def sometimesStale : List (Property World) :=
  [ .sometimes "a Parse under a name in a failed transaction is answered 25P02, and the text is not held" fun w =>
      w.server.unparsedFailed && answered w "25P02" && w.conn.prepared.isEmpty,
    .sometimes "a name the session discarded is answered 26000, and the connection closes" fun w =>
      answered w "26000" && w.conn.phase == .closed && w.closes == 1,
    .sometimes "a plan whose result type changed is answered 0A000, and the connection closes" fun w =>
      answered w "0A000" && w.conn.phase == .closed && w.closes == 1,
    .sometimes "a name the session held before is answered 42P05, and the connection closes" fun w =>
      answered w "42P05" && w.conn.phase == .closed && w.closes == 1,
    .sometimes "a request in flight behind one answered a stale name is answered unknown" fun w =>
      (answered w "26000" || answered w "0A000") && w.replies.any (·.2 == .unknown) && !w.gone
        && !w.stopped ]

def committing : List Request := [.begin .serializable, .statement { sql := "ok" }, .commit]

/-- A transaction that fails and its `COMMIT`, rows, and a `COMMIT` with no transaction, which the
server answers with the tag `COMMIT` and which commits nothing. -/
def failing : List Request := [.begin .readCommitted, .statement { sql := "boom" }, .commit,
  .statement { sql := "rows" }, .commit]

/-- Transactions that begin with their first statement: one's `BEGIN` is refused, so that its
statement must not run, one commits, and one's statement fails. -/
def batching : List Request := [.beginThen .repeatableRead { sql := "rows" },
  .beginThen .serializable { sql := "rows" }, .commit,
  .beginThen .serializableReadOnly { sql := "boom" }, .commit]

def kept (sql : String) (params : List (Option String) := []) : Statement :=
  { sql, params, prepare := true }

/-- Statements the connection is to keep: one parsed under a name and bound to it later, one
whose `BEGIN` is refused, one whose `Parse` fails, one whose `Bind` fails, and one past the
bound. -/
def preparing : List Request := [.beginThen .serializable (kept "rows"), .commit,
  .beginThen .repeatableRead (kept "ok"), .statement (kept "bad"), .statement (kept "ok" [some "x"]),
  .beginThen .serializable (kept "rows"), .statement (kept "more"), .commit]

@[never_extract] def reportPrepared (method : Method) :=
  search (model method preparing) (properties method ++ sometimesPrepared) {} id

/-- Evict the oldest prepared statement (`rows`) with `more`, then bind `more` directly (no Parse)
and re-run the evicted `rows` safely without stale errors. -/
def evicting : List Request :=
  [.statement (kept "rows"), .statement (kept "ok"), .statement (kept "more"),
   .statement (kept "more"), .statement (kept "rows")]

def sometimesEvict : List (Property World) :=
  [ .sometimes "after evicting the oldest prepared statement, the replacement binds by name without Parse" fun w =>
      w.replies.any fun
        | (id, .rows r) => id == 3 && r.tag == "OK" && (served w id).any (w.server.bound.contains ·)
        | _ => false,
    .sometimes "after eviction, re-running the evicted text evicts the next oldest and succeeds" fun w =>
      w.conn.prepared.map (·.1) == ["more", "rows"]
        && w.replies.any fun | (id, .rows r) => id == 4 && r.rows.length == 2 | _ => false ]

set_option compiler.extract_closed false in
def reportEvict (_ : Unit) :=
  search (model .trust evicting) (properties .trust ++ sometimesEvict) {} id

/-- A statement to keep sent in a failed transaction, then one held and bound again after the
session's statements may have changed. -/
def staling : List Request := [.beginThen .serializable { sql := "boom" }, .statement (kept "ok"),
  .commit, .beginThen .serializable (kept "rows"), .commit, .beginThen .serializable (kept "rows"),
  .commit]

/-- The session's statements may be discarded and a column's type may change; in a second
start, the session holds the name of `rows` before the connection asks for it. -/
def staleModel : Machine World String where
  init :=
    let w := { initial .trust staling with meddles := true }
    [w, { w with server := { w.server with named := [(statementName "rows", "other")], meddled := true } }]
  next := next

set_option compiler.extract_closed false in
def reportStale (_ : Unit) :=
  search staleModel (properties .trust ++ sometimesStale) {} id

@[never_extract] def report (method : Method) (script : List Request) (fails : Bool) :=
  search (model method script) (properties method ++ sometimes method fails) {} id

@[never_extract] def reportBatched (method : Method) :=
  search (model method batching) (properties method ++ sometimesBatched) {} id

def checks : IO (List (String × Bool)) := do
  let cases : List (String × Method × List Request × Bool) :=
    [ ("trust, a transaction that commits", .trust, committing, false),
      ("trust, a transaction that fails, then rows", .trust, failing, true),
      ("MD5, a transaction that commits", .md5, committing, false),
      ("SCRAM, a transaction that commits", .scram, committing, false),
      ("SCRAM with a forged signature", .forged, committing, false),
      ("trust to a client that requires SCRAM", .impostor, committing, false),
      ("TLS and SCRAM-SHA-256-PLUS, a transaction that commits", .tls, committing, false),
      ("TLS refused with N", .refusing, committing, false),
      ("TLS through a relay with another certificate", .relayed, committing, false),
      ("TLS through a relay that hides SCRAM-SHA-256-PLUS", .stripped, committing, false) ]
  let batchedTask := Task.spawn fun _ =>
    ("postgres conn: trust, transactions begun with their first statement: every promise holds against a server that may do anything",
      (reportBatched .trust).ok)
  let preparedTask := Task.spawn fun _ =>
    ("postgres conn: trust, statements kept parsed: every promise holds against a server that may do anything",
      (reportPrepared .trust).ok)
  let evictTask := Task.spawn fun _ =>
    ("postgres conn: trust, prepared statement cache evicts oldest via Close and caches replacements",
      (reportEvict ()).ok)
  let staleTask := Task.spawn fun _ =>
    ("postgres conn: trust, the session's statements change under the connection: every promise holds against a server that may do anything",
      (reportStale ()).ok)
  let caseTasks := cases.map fun (name, method, script, fails) =>
    Task.spawn fun _ =>
      let r := report method script fails
      (s!"postgres conn: {name}: every promise holds against a server that may do anything", r.ok)
  let unprepared :=
    ("postgres conn: with prepared_max 0 a statement to keep is parsed at its use, with room under its digest, and when full replaces oldest",
      Conn.use { cfg with prepared_max := 0 } { phase := .ready } (.statement (kept "rows")) == .once
        && Conn.use cfg { phase := .ready } (.statement (kept "rows")) == .prepare (statementName "rows")
        && Conn.use cfg { phase := .ready, prepared := [("rows", "n")] } (.beginThen .serializable (kept "rows"))
          == .prepared "n"
        && Conn.use cfg { phase := .ready, prepared := [("rows", "n1"), ("ok", "n2")] } (.statement (kept "more"))
          == .replace "n1" (statementName "more")
        && Conn.use cfg { phase := .ready, prepared := [("rows", "n1"), ("ok", "n2")],
                          queue := [{ id := 0, kind := .statement, closing := some "n1" }] }
            (.statement (kept "rows")) == .once
        && (statementName "rows").length == 54 && statementName "rows" != statementName "rowt")
  return batchedTask.get :: preparedTask.get :: evictTask.get :: staleTask.get :: unprepared
    :: caseTasks.map Task.get

end LanesTests.PostgresConn
