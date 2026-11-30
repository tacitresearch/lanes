/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Runtime.IO.Shell
public import Lanes.Services.Postgres.Settings
public import Lanes.Services.Postgres.Table
public import Lanes.Lib.Crypto.Certificate
public import Lanes.Lib.Net.IO.Deadline
public import Lanes.Lib.Net.IO.Tls

/-!
The IO of a connection to PostgreSQL. It opens a TCP socket, tells the connection (`Postgres.Conn.step`)
what happened, and does what it answers: send bytes, run the TLS handshake, report a reply. It
decides nothing (rule 3.9): whether to ask for TLS, what the server's answer means, which bytes
to send, with which channel binding, what the server's bytes mean, which reply answers which
request and what a reply to `COMMIT` means are `Conn.step`'s, proved in
`Lanes/Services/Postgres/ConnSound.lean`. It draws the SCRAM nonce from `randomBytes`, reads no more than
`Conn.room` bytes at a time, and tells the connection the socket broke when a send or a read
fails.

TLS is `Tls.Session` over the same socket: when the connection asks for it, the handshake runs
there, and from then on every byte goes through the session. The hash of the server's
certificate for channel binding is `Certificate.endPoint`, pure.

`Session` is a connection used by one task at a time. A request's round trip (`Session.exec`)
is one call into libuv from the task that asks, for the send, and one task after it, on which
the reply is told to the connection:

- The send is started and not waited for. The read is started where the send ends, on the
  event loop's thread (`readAfter`).
- What the read gives is told to the connection on the task the read woke (`Session.pump`),
  which reads again until the reply is whole.
- A request has `timeout_ms` from its start. `Deadline.Watch` (`Lanes/Lib/Net/Deadline.lean`)
  decides when it is late, and one watcher a session (`Deadline.watch`) then closes the
  socket: the read fails, the connection is told `broken`, and the reply is `unknown`. No
  timer is started for a request.

`Store.handler` runs the transactional
store of `Lanes/Outside/Store/Basic.lean` on a table (`Lanes/Services/Postgres/Table.lean`) as an
adapter: each transaction on a connection of its own, each request on a task of its own, its
answer handed back as an input.

`connect` resolves the host at each call, so that a new connection, the pool's too, follows a
name to a new address after a failover. With more hosts it tries each in order, as libpq does,
and, when the configuration asks for a kind of server (`TargetSessionAttrs`), asks each server
it reaches `ServerState.query` and keeps the first one `TargetSessionAttrs.accepts`.
`Client.fromEnv` reads the configuration from a connection string, the service file and the
environment through `Settings.read`, pure; the IO gives it a file's mode from `stat`'s output,
which Lean's `IO.FS.Metadata` leaves out.
-/

public section

namespace Lanes.Postgres

open Std Std.Async

structure Client.Config where
  /-- An IPv4 or IPv6 address, or a name, resolved at each connect to its first IPv4 address,
  or its first IPv6 address if it has none (`Address.of`, `Address.preferred`). -/
  host : String
  port : UInt16 := 5432
  conn : Conn.Config
  /-- How long connecting and authenticating, and each request, may take (rule 3.4). -/
  timeout_ms : Nat := 10000
  /-- No TLS to this machine, full verification elsewhere, unless given. -/
  sslmode : SslMode := SslMode.defaultFor host
  /-- The authorities the server's certificate must chain to: for RDS, its bundle. -/
  trust : Tls.Trust := .system
  /-- The name the certificate must be for, and the one sent as SNI: `host` if none. An IP
  address is checked as an address, and sent as no SNI, which RFC 6066 leaves to names. -/
  serverName : Option String := none
  /-- PostgreSQL 17's direct TLS: the handshake at once, with ALPN, without `SSLRequest`. -/
  direct : Bool := false
  /-- Hosts tried in order after `host`, each with its password, as libpq tries a list. -/
  moreHosts : List Target := []
  /-- How long connecting to one host and authenticating may take, if not `timeout_ms`. -/
  connectTimeout_ms : Option Nat := none
  /-- On a core's loop, how often a host given as a name is looked up again, off the loop. -/
  resolve_ms : Nat := 30000
  targetSessionAttrs : TargetSessionAttrs := .any

/-- The encryption `Conn.step` is told to use. -/
def Client.Config.encryption (cfg : Client.Config) : Conn.Encryption :=
  if cfg.sslmode = .disable then .plain else if cfg.direct then .direct else .negotiated

theorem Client.Config.sslmode_default (host : String) (conn : Conn.Config) :
    ({ host, conn } : Client.Config).sslmode = SslMode.defaultFor host := rfl

/-- The parameters of the start-up the settings add. -/
def Settings.parameters (s : Settings) : List (String × String) :=
  (s.applicationName.map ("application_name", ·)).toList ++ (s.options.map ("options", ·)).toList

/-- The configuration the settings give. -/
def Client.Config.ofSettings (s : Settings) : Client.Config :=
  { host := s.host, port := s.port, sslmode := s.sslmode, direct := s.direct,
    trust := s.rootCert.elim .system fun path => .file path,
    moreHosts := s.moreHosts, connectTimeout_ms := s.connectTimeout_ms,
    targetSessionAttrs := s.targetSessionAttrs,
    conn := { user := s.user, database := s.database, password := s.password,
              channelBinding := s.channelBinding, parameters := s.parameters,
              prepared_max := s.preparedMax.getD ({ user := "", database := "" } : Conn.Config).prepared_max } }

/-- `st_mode` as `stat` prints it: GNU's `%f` in hex, else BSD's `%p` in octal. -/
def statMode (path : String) : IO (Option UInt32) := do
  let run (args : Array String) : IO (Option String) := do
    try
      let out ← IO.Process.output { cmd := "stat", args := args.push path }
      return if out.exitCode == 0 then some out.stdout.trimAscii.toString else none
    catch _ => return none
  let parse (base : Nat) (text : String) : Option UInt32 :=
    if text.isEmpty then none
    else (Digits.values? base text.toList).map fun ds => (Digits.join base ds).toUInt32
  if let some n := (← run #["-L", "-c", "%f"]).bind (parse 16) then return some n
  return (← run #["-L", "-f", "%p"]).bind (parse 8)

/-- The process's environment and files. A file that is there and whose mode `stat` cannot
give has every permission bit, so a password file is refused rather than read unchecked. -/
def Env.io : Env IO where
  var name := IO.getEnv name
  file path := do try return some (← IO.FS.readFile path) catch _ => return none
  mode path := do
    let some info ← (try some <$> System.FilePath.metadata path catch _ => pure none) | return none
    if let some m ← statMode path then return some m
    return some (if info.type == .file then 0o100777 else 0o777)

/-- The configuration the connection string `conninfo` gives, a URI or `keyword=value` pairs,
then the service, then libpq's environment variables, then a deploy's (`Settings.read`), with TLS
as `SslMode.defaultForAll` the hosts unless the settings say; an error says what cannot be
done. -/
def Client.fromEnv (conninfo : String := "") : IO Client.Config := do
  match ← (Settings.read Env.io conninfo).run with
  | .ok s => return .ofSettings s
  | .error why => throw (IO.userError s!"lanes: PostgreSQL: {why}")

/-- Whether `conninfo`, the service or the environment names a database (`Settings.named`). -/
def Client.named (conninfo : String := "") : IO Bool := do
  match ← (Settings.named Env.io conninfo).run with
  | .ok named => return named
  | .error why => throw (IO.userError s!"lanes: PostgreSQL: {why}")

/-- How a database is named, for an application that says which stores it can be given. -/
def Client.naming : String := "a PostgreSQL database (DATABASE_URL, PGHOST or LANES_DB_HOST)"

abbrev ReadEnd := IO.Promise (Except IO.Error (Option ByteArray))
abbrev WriteEnd := IO.Promise (Except IO.Error Unit)

structure Session where
  socket : TCP.Socket.Client
  cfg : Conn.Config
  conn : IO.Ref Conn
  next : IO.Ref Nat
  timeout_ms : Nat
  /-- A new TLS session with the server, as the configuration says. -/
  startTls : IO Tls.Session
  /-- Once the handshake is done. -/
  tls : IO.Ref (Option Tls.Session)
  /-- The deadline of the request in flight. -/
  watch : IO.Ref Deadline.Watch

/-- Start reading at most `size` bytes once the send in progress has ended, and give what is
read, or the send's error. The read starts where the send ends: on the event loop's thread,
which takes the loop's lock again at no cost, where a start from a task would have to stop the
loop first. -/
def readAfter (socket : TCP.Socket.Client) (sending : Option WriteEnd) (size : UInt64) :
    BaseIO (Task (Except IO.Error (Option ByteArray))) := do
  let dropped := .error (.userError "lanes: PostgreSQL: the socket dropped a read or a send")
  let read : BaseIO (Task (Except IO.Error (Option ByteArray))) := do
    match ← (socket.native.recv? size).toBaseIO with
    | .ok r => return r.result?.map (sync := true) fun got => got.getD dropped
    | .error e => return .pure (.error e)
  match sending with
  | none => read
  | some w => BaseIO.bindTask w.result? (sync := true) fun
    | some (.ok ()) => read
    | some (.error e) => return .pure (.error e)
    | none => return .pure dropped

/-- The value of a promise, with no task when it is there already. -/
def resolved {α : Type} (p : IO.Promise α) : Async (Option α) := do
  if ← p.isResolved then return p.result?.get
  Async.ofAsyncTask (p.result?.map (sync := true) .ok)

namespace Session

/-- Start sending what the TLS session has to send, if anything. -/
def flush (s : Session) (t : Tls.Session) : IO (Option WriteEnd) := do
  let out ← t.take
  if out.isEmpty then return none
  some <$> s.socket.native.send #[out]

/-- Start sending bytes to the server: through TLS once it is up. -/
def transmit (s : Session) (bytes : ByteArray) : IO (Option WriteEnd) := do
  match ← s.tls.get with
  | some t => t.write bytes; s.flush t
  | none => some <$> s.socket.native.send #[bytes]

/-- The TLS handshake on the socket, and what it gave: the hash of the server's certificate for
channel binding and the ALPN protocol chosen, or why it failed. -/
def handshake (s : Session) : Async Conn.Event := do
  try
    let t ← s.startTls
    repeat
      let done ← t.handshake
      if let some w ← s.flush t then Async.ofPromise (pure w)
      if done then break
      let some bytes ← s.socket.recv? 65536 | return .insecure "the server closed the connection"
      if bytes.isEmpty then return .insecure "the server closed the connection"
      t.feed bytes
    s.tls.set (some t)
    return .secured (Certificate.endPoint (← t.peer)) (← t.alpn)
  catch e => return .insecure (toString e)

/-- Close the socket once the send in progress has ended. -/
def closeAfter (s : Session) (sending : Option WriteEnd) : BaseIO Unit :=
  match sending with
  | some w => BaseIO.chainTask w.result? fun _ => discard s.socket.close.toBaseIO
  | none => discard s.socket.close.toBaseIO

mutual
/-- Start what the connection answered, in order: its sends, and the socket's close after the
last of them. A send that cannot start is told as a broken socket. What it answered, with what
it answers then, and the last send started. -/
partial def perform (s : Session) (actions : List Conn.Action) (sending : Option WriteEnd := none) :
    BaseIO (List Conn.Action × Option WriteEnd) := do
  let mut sending := sending
  let mut failed := false
  for a in actions do
    match a with
    | .send bytes | .query _ bytes =>
      unless failed do
        match ← (s.transmit bytes).toBaseIO with
        | .ok w => sending := w <|> sending
        | .error _ => failed := true
    | .close _ => s.closeAfter sending
    | _ => pure ()
  if failed then
    let (more, last) ← s.tell .broken sending
    return (actions ++ more, last)
  return (actions, sending)

/-- Tell the connection `e` and start what it answers. -/
partial def tell (s : Session) (e : Conn.Event) (sending : Option WriteEnd := none) :
    BaseIO (List Conn.Action × Option WriteEnd) := do
  let actions ← s.conn.modifyGet fun c => let (c, actions) := c.step s.cfg e; (actions, c)
  s.perform actions sending
end

/-- What the socket read, told to the connection: through TLS once it is up, which is fed and
tells nothing yet. -/
def arrived (s : Session) (tls : Option Tls.Session) (sending : Option WriteEnd) :
    Except IO.Error (Option ByteArray) → BaseIO (List Conn.Action × Option WriteEnd)
  | .ok none => s.tell .ended sending
  | .error _ => s.tell .broken sending
  | .ok (some bytes) => do
    if bytes.isEmpty then return ← s.tell .broken sending
    let some t := tls | return ← s.tell (.received bytes) sending
    match ← (do t.feed bytes; s.flush t).toBaseIO with
    | .ok w => return ([], w <|> sending)
    | .error _ => s.tell .broken sending

/-- Read and tell until `found` picks something out of what the connection answers, from
`actions` on, and hand it to `done`; `none` once the connection has closed. The connection's
answers to one read are found on one task, the one the read woke. -/
partial def pump {α : Type} (s : Session) (found : List Conn.Action → Option α)
    (done : Option α → BaseIO Unit) (actions : List Conn.Action) (sending : Option WriteEnd) :
    BaseIO Unit := do
  if let some a := found actions then return ← done (some a)
  if actions.any (· matches .close _) then return ← done none
  if actions.any (· matches .startTls) then
    return ← BaseIO.chainTask (← s.handshake.toBaseIO) fun secured => do
      let (actions, sending) ← s.tell (secured.toOption.getD (.insecure "the handshake was dropped"))
      s.pump found done actions sending
  let room := min ((← s.conn.get).room s.cfg) 65536
  let tls ← s.tls.get
  if let some t := tls then
    match ← (t.read room.toUInt32).toBaseIO with
    | .ok got =>
      unless got.isEmpty do
        let (actions, sending) ← s.tell (.received got) sending
        return ← s.pump found done actions sending
    | .error _ => return ← done (found (← s.tell .broken sending).1)
  let read ← readAfter s.socket sending (if tls.isSome then 65536 else room.toUInt64)
  BaseIO.chainTask read fun got => do
    let (actions, sending) ← s.arrived tls none got
    if got matches .ok (some _) then s.pump found done actions sending
    else done (found actions)

/-- `pump`, awaited. -/
def await {α : Type} (s : Session) (found : List Conn.Action → Option α)
    (actions : List Conn.Action) (sending : Option WriteEnd) : Async (Option α) := do
  let into ← IO.Promise.new
  s.pump found into.resolve actions sending
  return (← resolved into).join

/-- Send `r` and wait for its reply. A deadline that passes closes the socket, which breaks the
connection, and the reply is then `unknown`. -/
def exec (s : Session) (r : Request) : Async Reply := do
  let id ← s.next.modifyGet fun n => (n, n + 1)
  let now ← IO.monoMsNow
  match ← s.watch.modifyGet fun w => let (w, start) := w.start now s.timeout_ms; (start, w) with
  | .go watcher => if watcher then Deadline.watch s.watch (discard s.socket.close.toBaseIO)
  | .late => discard <| s.tell .broken
  let (first, sending) ← s.tell (.submit id r)
  let into ← IO.Promise.new
  let pick := fun (actions : List Conn.Action) => actions.findSome? fun
    | .reply i reply => if i == id then some reply else none
    | _ => none
  s.pump pick (actions := first) (sending := sending) fun reply => do
    if (← s.watch.modifyGet fun w => let (w, late) := w.finish; (late, w)) then
      discard <| s.tell .broken
    into.resolve reply
  return (← resolved into).join.getD .unknown

/-- Tell the server the session is over, and close once that is sent. Over TLS, `Terminate`
goes through the session and the socket closes without `close_notify`, which PostgreSQL does
not need. -/
def close (s : Session) : Async Unit := do
  let (_, sending) ← s.tell .stop
  s.closeAfter sending

end Session

def socketAddress (a : Ip.Addr) (port : UInt16) : Option Std.Net.SocketAddress :=
  match a with
  | .v4 n =>
    match Digits.split 256 4 n.val with
    | [a, b, c, d] => some (.v4 ⟨.ofParts a.toUInt8 b.toUInt8 c.toUInt8 d.toUInt8, port⟩)
    | _ => none
  | .v6 n =>
    match (Digits.split 65536 8 n.val).map Nat.toUInt16 with
    | [a, b, c, d, e, f, g, h] => some (.v6 ⟨.ofParts a b c d e f g h, port⟩)
    | _ => none

/-- Where `host` is now: a name is resolved at each call, to the address `Address.preferred`
picks, so that a new connection follows it to a new address. -/
def resolve (host : String) (port : UInt16) : Async (Option Std.Net.SocketAddress) := do
  match Address.of host with
  | .ip a => return socketAddress a port
  | .name name =>
    let found ← DNS.getAddrInfo name ""
    return (Address.preferred (· matches .v4 _) found.toList).map fun
      | .v4 addr => .v4 ⟨addr, port⟩
      | .v6 addr => .v6 ⟨addr, port⟩

/-- Connect to one host and authenticate: a session open for requests, or why it closed. The
host is resolved again at each call. -/
def connectTo (cfg : Client.Config) (t : Target) : Async (Except (Option Closing) Session) := do
  let nonce := Base64.encode .std (← randomBytes 18)
  let conn := { cfg.conn with nonce, encryption := cfg.encryption, password := t.password }
  let name := cfg.serverName.getD t.host
  let startTls := match cfg.sslmode with
    | .verifyFull => Tls.Session.start cfg.trust name ["postgresql"]
    | _ => Tls.Session.startChain cfg.trust name ["postgresql"]
  let socket ← TCP.Socket.Client.mk
  let s : Session := { socket, cfg := conn, conn := ← IO.mkRef {}, next := ← IO.mkRef 0,
                       timeout_ms := cfg.timeout_ms, startTls, tls := ← IO.mkRef none,
                       watch := ← IO.mkRef (.idle false) }
  let opened := fun (actions : List Conn.Action) => actions.findSome? fun
    | .opened => some (Except.ok ())
    | .close why => some (.error why)
    | _ => none
  let attempt : Async (Option (Except Closing Unit)) := do
    let some addr ← resolve t.host t.port | return none
    socket.connect addr
    let (c, actions) := Conn.start conn
    s.conn.set c
    let (actions, sending) ← s.perform actions
    s.await opened actions sending
  match ← (try Option.join <$> Async.within (cfg.connectTimeout_ms.getD cfg.timeout_ms) attempt
      catch _ => pure none) with
  | some (.ok ()) => return .ok s
  | some (.error why) => socket.close; return .error (some why)
  | none => socket.close; return .error none

/-- Whether the session's server is of the kind `want` asks for: asked only when it matters. -/
def Session.suits (s : Session) (want : TargetSessionAttrs) : Async Bool := do
  if want == .any then return true
  let reply ← try s.exec (.statement { sql := ServerState.query }) catch _ => pure .unknown
  return (ServerState.ofReply reply).any want.accepts

/-- Connect to the first host, of `host` then `moreHosts`, that opens a session and is of the
kind `targetSessionAttrs` asks for, in the passes `TargetSessionAttrs.passes` gives. Otherwise
why the last host closed, or `none` when it did not answer or was not of that kind. -/
def connect (cfg : Client.Config) : Async (Except (Option Closing) Session) := do
  let targets := { host := cfg.host, port := cfg.port, password := cfg.conn.password : Target }
    :: cfg.moreHosts
  let mut last : Except (Option Closing) Session := .error none
  for want in cfg.targetSessionAttrs.passes do
    for t in targets do
      match ← connectTo cfg t with
      | .ok s =>
        if ← s.suits want then return .ok s
        try s.close catch _ => pure ()
        last := .error none
      | .error why => last := .error why
  return last

namespace Store

/-- The sessions of the transactions open. -/
abbrev Sessions := IO.Ref (List (Nat × Session))

/-- Perform one request on its transaction's session, opening one for `begin`, and closing it
once the transaction is over or its session failed. -/
def perform (cfg : Client.Config) (table : Table) (isolation : Lanes.Store.Isolation)
    (sessions : Sessions) (r : Lanes.Store.Request Nat String) : Async (Lanes.Store.Answer Nat String) := do
  let request := table.request isolation r.op
  let session ← match r.op with
    | .begin =>
      match ← connect cfg with
      | .ok s =>
        sessions.modify ((r.txn, s) :: ·)
        pure (some s)
      | .error _ => pure none
    | _ => pure ((← sessions.get).lookup r.txn)
  let some s := session | return .failed
  let reply ← try s.exec request catch _ => pure .unknown
  let answer := Table.answer r.op reply
  if Table.over r.op answer then
    sessions.modify (·.filter (·.1 != r.txn))
    try s.close catch _ => pure ()
  return answer

/-- The store as an adapter: each request on a task of its own, its answer handed back as an
input. An answer that finds the inbox full is dropped, which the model allows as a lost one. -/
def handler {σ : Signature} {sys : System σ} [Hashable σ.Id] (port : Lanes.Store.Port σ Nat String)
    (cfg : Client.Config) (table : Table) (isolation : Lanes.Store.Isolation) (sessions : Sessions)
    (rt : Runtime sys) (out : σ.Out) : Async Unit := do
  if let some r := port.request out then
    background do
      let answer ← try perform cfg table isolation sessions r catch _ => pure .unknown
      discard <| rt.tryInput (port.reply { id := r.id, answer })

end Store

end Lanes.Postgres
