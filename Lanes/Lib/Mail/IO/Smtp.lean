/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Std.Time
public import Lanes.Lib.Mail.Smtp
public import Lanes.Lib.Net.IO.Deadline
public import Lanes.Lib.Net.IO.Tls

/-!
The SMTP client's IO: a socket, TLS through `Tls.Session` over it when the session asks
(`Action.startTls`), and the session's state machine (`Smtp.Conn.step`) told what happened and
obeyed, deciding nothing here (rule 3.9). Implicit TLS on port 465, `STARTTLS` on 587, or none.
The whole session has one deadline; when it passes, the machine is told the connection ended,
and its answer says whether the message may have been sent. Nothing here prints or logs a
message, an address or a credential.
-/

public section

namespace Lanes.Smtp

open Std Std.Async

structure Server where
  /-- A name, resolved at each session, or an IP address. -/
  host : String
  port : UInt16 := 587
  security : Security := .startTls
  /-- What the server's certificate must chain to; it must also be for `host`. -/
  trust : Tls.Trust := .system
  deriving Repr

/-- Every limit is explicit (rule 2.6). -/
structure Client where
  server : Server
  helo : Helo
  credentials : Option Credentials := none
  limits : Limits := {}
  /-- The whole session, from connecting to the reply to the message's end. -/
  timeout_ms : Nat := 60000

def Client.config (c : Client) : Config :=
  { helo := c.helo, security := c.server.security, credentials := c.credentials, limits := c.limits }

private structure Session where
  socket : TCP.Socket.Client
  host : String
  trust : Tls.Trust
  cfg : Config
  env : Envelope
  body : Content
  conn : IO.Ref Conn
  tls : IO.Ref (Option Tls.Session)
  answer : IO.Ref (Option Answer)

namespace Session

private def flush (s : Session) (t : Tls.Session) : Async Unit := do
  let out ← t.take
  unless out.isEmpty do s.socket.send out

private def transmit (s : Session) (bytes : ByteArray) : Async Unit := do
  match ← s.tls.get with
  | some t => t.write bytes; s.flush t
  | none => s.socket.send bytes

/-- Bytes from the server, decrypted once TLS is up; `none` at the connection's end. -/
private partial def receive (s : Session) : Async (Option ByteArray) := do
  match ← s.tls.get with
  | none => s.socket.recv? 65536
  | some t =>
    let got ← t.readAll
    unless got.isEmpty do return some got
    let some bytes ← s.socket.recv? 65536 | return none
    if bytes.isEmpty then return none
    t.feed bytes
    s.flush t
    s.receive

/-- The handshake on the socket, for the host's name: `secured`, or why not. -/
private def handshake (s : Session) : Async Event := do
  try
    let t ← Tls.Session.start s.trust s.host
    repeat
      let done ← t.handshake
      s.flush t
      if done then break
      let some bytes ← s.socket.recv? 65536 | return .insecure "the server closed the connection"
      if bytes.isEmpty then return .insecure "the server closed the connection"
      t.feed bytes
    s.tls.set (some t)
    return .secured
  catch e => return .insecure (toString e)

mutual
/-- Do what the machine answered, in order. A send that fails is the connection's end. -/
private partial def perform (s : Session) (actions : List Action) : Async Unit := do
  for a in actions do
    match a with
    | .send cmd =>
      let ok ← try s.transmit ⟨cmd.wire.toArray⟩; pure true catch _ => pure false
      unless ok do s.tell .ended; return
    | .startTls => s.tell (← s.handshake); return
    | .answer x => s.answer.modify fun old => old.orElse fun _ => some x
    | .close => s.socket.close

/-- Tell the machine `e` and do what it answers. -/
private partial def tell (s : Session) (e : Event) : Async Unit := do
  let actions ← s.conn.modifyGet fun c =>
    let (c, actions) := c.step s.cfg s.env s.body e
    (actions, c)
  s.perform actions
end

/-- Read and tell until there is an answer. -/
private partial def loop (s : Session) : Async Unit := do
  if (← s.answer.get).isSome then return
  match ← (try s.receive catch _ => pure none) with
  | some bytes => s.tell (.received bytes.toList)
  | none => s.tell .ended
  s.loop

end Session

private def resolve (host : String) (port : UInt16) : Async (Option Std.Net.SocketAddress) := do
  if let some addr := Std.Net.IPv4Addr.ofString host then return some (.v4 ⟨addr, port⟩)
  let found ← DNS.getAddrInfo host ""
  return found.toList.head?.map fun
    | .v4 addr => .v4 ⟨addr, port⟩
    | .v6 addr => .v6 ⟨addr, port⟩

/-- Send `body` to `env`'s recipients through `client`'s server, in one session: the answer,
which says whether it was sent, was not, or may have been. -/
def send (client : Client) (env : Envelope) (body : Content) : Async Answer := do
  let socket ← TCP.Socket.Client.mk
  let conn ← IO.mkRef {}
  let tls ← IO.mkRef none
  let answer ← IO.mkRef none
  let s : Session :=
    { socket, host := client.server.host, trust := client.server.trust, cfg := client.config,
      env, body, conn, tls, answer }
  let attempt : Async Unit := do
    try
      let some addr ← resolve client.server.host client.server.port | s.tell .ended
      socket.connect addr
      let (c, actions) := Conn.start s.cfg
      s.conn.set c
      s.perform actions
      s.loop
    catch _ => s.tell .ended
  try discard <| Async.within client.timeout_ms attempt
  finally
    s.tell .ended
    discard <| socket.close.toBaseIO
  return (← s.answer.get).getD (.failed (.ended .greeting))

/-- Compose `m` and send it, dated now: the answer, or `failed` when it has no recipient or more
than 100, and nothing is sent. -/
def sendMessage (client : Client) (m : Mail.Message) : Async Answer := do
  let now := Civil.DateTime.ofUnix
    ((← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat / 1000)
  let m := { m with date := now }
  match envelope? m with
  | some env => send client env (Content.ofMessage m)
  | none => return .failed .recipients

/-- An attempt of a job of an outbox (`Postgres.Typed.Worker.start`'s `perform`): the message
`render` makes of the job's work, sent once within the attempt's deadline. SMTP has no
idempotency key, so the run is not sent; the job's id may be the message's id, which `render`
chooses (`Mail.Message.messageId`), so that a message sent twice carries one id. -/
def perform {Run W : Type} (render : W → Mail.Message) (client : Client) :
    Run → Nat → W → Async (Option Answer) :=
  fun _ deadline_ms work =>
    some <$> sendMessage { client with timeout_ms := min client.timeout_ms deadline_ms } (render work)

end Lanes.Smtp
