/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Mail.MessageSound
public import Lanes.Lib.Encoding.Base64

/-!
# An SMTP client, pure

The client's side of one SMTP session (RFC 5321) that sends one message, as a state machine: it
is told what happened (`Event`) and answers what to do (`Action`), and does no IO, so the same
code runs over a socket (`Lanes/Lib/Mail/IO/Smtp.lean`), in tests fed recorded sessions, and in
proofs. The session: the greeting, `EHLO`; `STARTTLS` (RFC 3207) and `EHLO` again, unless TLS
was there from the start (RFC 8314); `AUTH PLAIN` or `AUTH LOGIN` (RFC 4954) when there are
credentials; `MAIL FROM`, a `RCPT TO` for each recipient, `DATA` and the message, dot-stuffed;
`QUIT`. One command at a time, no pipelining.

What it decides:

- Nothing but `EHLO`, `STARTTLS` and `QUIT` goes before TLS, unless the configuration says there
  is none (`Security.none`); a server that does not offer `STARTTLS` is left, never written to
  in the clear (`Conn.step_private`). Credentials go only over TLS, whatever the configuration
  (`Conn.step_secret`).
- A reply is read whole, over as many lines as it has (§4.2.1), within `Limits`. A server that
  says more than the reply to the command it was sent is left (`malformed`): after `STARTTLS`,
  bytes that came in the clear before TLS are never read as a reply under it.
- Every recipient must be taken, or the message is not sent: a refused `RCPT` ends the session
  before `DATA`.
- The answer says whether the message was sent (`Answer`): `sent` with the reply to its end;
  `failed` when it was not, with why, a refusal (`4xx` transient, `5xx` permanent) or the
  connection; `uncertain` when the end of the message was sent and no reply understood came,
  so it may have been. Only then (`Conn.step_uncertain`), and never `failed` without the
  server's refusal once the message's end was sent (`Conn.step_failed_content`).
-/

@[expose] public section

namespace Lanes.Smtp

open Lanes.Mail

/-! ## Replies -/

/-- A reply: its code, and the text of each of its lines. -/
structure Reply where
  code : Nat
  lines : List String
  deriving DecidableEq, Repr, Hashable

def Reply.transient (r : Reply) : Bool := 400 ≤ r.code && r.code < 500

def Reply.text (r : Reply) : String := " ".intercalate r.lines

/-- Every limit is explicit (rule 2.6). -/
structure Limits where
  /-- Octets of a reply's line, without its line break. RFC 5321 §4.5.3.1.5 says 512; servers
  send longer. -/
  line_max : Nat := 4096
  /-- Lines of one reply. -/
  lines_max : Nat := 256
  deriving Repr

inductive Reading where
  | more
  | reply (r : Reply) (rest : List UInt8)
  | malformed
  deriving DecidableEq, Repr

/-- A line, up to its LF, and what follows. -/
def takeLine : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | 10 :: rest => some ([], rest)
  | b :: rest => (takeLine rest).map fun (l, r) => (b :: l, r)

/-- A line without the CR before its LF. -/
def dropCr (l : List UInt8) : List UInt8 := if l.getLast? = some 13 then l.dropLast else l

def digit? (b : UInt8) : Option Nat := if 48 ≤ b.toNat && b.toNat ≤ 57 then some (b.toNat - 48) else none

def latin1 (bytes : List UInt8) : String := String.ofList (bytes.map fun b => Char.ofNat b.toNat)

/-- A line of a reply: its code, whether it is the last line, and its text. -/
def replyLine? : List UInt8 → Option (Nat × Bool × String)
  | a :: b :: c :: rest => do
    let x ← digit? a
    let y ← digit? b
    let z ← digit? c
    unless 2 ≤ x && x ≤ 5 do none
    let code := 100 * x + 10 * y + z
    match rest with
    | [] => some (code, true, "")
    | 32 :: text => some (code, true, latin1 text)
    | 45 :: text => some (code, false, latin1 text)
    | _ => none
  | _ => none

/-- The first reply in `bytes`, once it is whole: lines of one code, the last without `-`. -/
def read (limits : Limits) (bytes : List UInt8) : Reading :=
  go limits.lines_max none [] bytes
where
  go : Nat → Option Nat → List String → List UInt8 → Reading
    | 0, _, _, _ => .malformed
    | n + 1, code, acc, bytes =>
      match takeLine bytes with
      | none => if bytes.length ≤ limits.line_max + 1 then .more else .malformed
      | some (raw, rest) =>
        let line := dropCr raw
        if limits.line_max < line.length then .malformed
        else match replyLine? line with
          | none => .malformed
          | some (c, last, text) =>
            if code.any (· != c) then .malformed
            else if last then .reply ⟨c, acc ++ [text]⟩ rest
            else go n (some c) (acc ++ [text]) rest

/-- What a server offers after `EHLO`: each line but the first, its keyword in uppercase, and
its parameters. `AUTH=LOGIN`, an old form, is read as `AUTH LOGIN`. -/
def Reply.extensions (r : Reply) : List (String × List String) :=
  r.lines.drop 1 |>.filterMap fun line =>
    match (line.splitOn " ").filter (· != "") with
    | [] => none
    | k :: params =>
      let k := k.toUpper
      if k.startsWith "AUTH=" then some ("AUTH", (k.drop 5).toString :: params.map (·.toUpper))
      else some (k, params.map (·.toUpper))

def offers (exts : List (String × List String)) (keyword : String) : Bool :=
  exts.any (·.1 == keyword)

def mechanisms (exts : List (String × List String)) : List String :=
  exts.flatMap fun (k, ps) => if k == "AUTH" then ps else []

/-! ## Commands -/

/-- The name the client gives in `EHLO`: a domain, or an address literal, at most 255
characters of letters, digits and `-.[]:`. -/
def Helo.valid (s : String) : Bool :=
  0 < s.length && s.length ≤ 255 && s.toList.all fun c =>
    c.isAlphanum || c == '-' || c == '.' || c == '[' || c == ']' || c == ':'

abbrev Helo := {s : String // Helo.valid s = true}

def Helo.of? (s : String) : Option Helo := if h : Helo.valid s = true then some ⟨s, h⟩ else none

structure Credentials where
  user : String
  password : String
  deriving DecidableEq, Hashable

instance : Repr Credentials := ⟨fun c _ => s!"\{ user := {c.user.quote}, password := <hidden> }"⟩

/-- A message's lines, without line breaks: none holds CR or LF. -/
abbrev Content := {lines : List (List UInt8) // ∀ l ∈ lines, 13 ∉ l ∧ 10 ∉ l}

/-- A message's lines, which hold no CR or LF (`Message.lines_fit`). -/
def Content.ofMessage (m : Message) : Content :=
  ⟨m.lines.map lineBytes, fun l hl => by
    simp only [List.mem_map] at hl
    obtain ⟨line, h, rfl⟩ := hl
    exact ⟨(lineBytes_of_fits (m.lines_fit line h)).1, (lineBytes_of_fits (m.lines_fit line h)).2.1⟩⟩

/-- What `DATA` sends: each line, a `.` before one that starts with `.` (§4.5.2), then CR LF,
and the line `.` that ends the message. -/
def stuff (lines : List (List UInt8)) : List UInt8 :=
  (lines.map fun l => (if l.head? = some 46 then 46 :: l else l) ++ [13, 10]).flatten ++ [46, 13, 10]

/-- The lines a server reads from what `DATA` sends, up to the line `.`, each without the `.`
put before it (§4.5.2); `none` if the line `.` does not come within `fuel` lines. -/
def dataLines : (fuel : Nat) → List UInt8 → Option (List (List UInt8))
  | 0, _ => none
  | n + 1, bytes =>
    match takeLine bytes with
    | none => none
    | some (raw, rest) =>
      let l := dropCr raw
      if l = [46] then some []
      else (dataLines n rest).map ((if l.head? = some 46 then l.tail else l) :: ·)

inductive Command where
  | ehlo (name : Helo)
  | startTls
  /-- RFC 4616's message, `NUL`, the user, `NUL`, the password, sent with the command. -/
  | authPlain (c : Credentials)
  | authLogin
  | user (c : Credentials)
  | password (c : Credentials)
  | mailFrom (a : Address)
  | rcptTo (a : Address)
  | data
  | content (c : Content)
  | quit

/-- Whether a command may be sent before TLS. -/
def Command.public : Command → Bool
  | .ehlo _ | .startTls | .quit => true
  | _ => false

/-- Whether a command carries a credential. -/
def Command.secret : Command → Bool
  | .authPlain _ | .user _ | .password _ => true
  | _ => false

def base64 (s : String) : String := Base64.encode .std s.toUTF8

def line (s : String) : List UInt8 := s.toUTF8.data.toList ++ [13, 10]

def Command.wire : Command → List UInt8
  | .ehlo name => line ("EHLO " ++ name.val)
  | .startTls => line "STARTTLS"
  | .authPlain c => line ("AUTH PLAIN " ++ base64 ("\x00" ++ c.user ++ "\x00" ++ c.password))
  | .authLogin => line "AUTH LOGIN"
  | .user c => line (base64 c.user)
  | .password c => line (base64 c.password)
  | .mailFrom a => line ("MAIL FROM:<" ++ a.val ++ ">")
  | .rcptTo a => line ("RCPT TO:<" ++ a.val ++ ">")
  | .data => line "DATA"
  | .content c => stuff c.val
  | .quit => line "QUIT"

/-! ## The session -/

inductive Security where
  /-- TLS from the first byte, as on port 465 (RFC 8314). -/
  | implicit
  /-- `STARTTLS` before anything else, as on port 587; a server that does not offer it is left. -/
  | startTls
  /-- No TLS: a relay on this machine, or in a test. Credentials are never sent. -/
  | none
  deriving DecidableEq, Repr, Hashable

structure Config where
  helo : Helo
  security : Security := .startTls
  credentials : Option Credentials := none
  limits : Limits := {}

/-- Who sends and to whom: at least one recipient, and at most 100, the fewest a server must take
(§4.5.3.1.8). -/
structure Envelope where
  sender : Address
  first : Address
  rest : List Address
  bound : rest.length < 100

def Envelope.recipients (e : Envelope) : List Address := e.first :: e.rest

def Envelope.of? (sender : Address) : List Address → Option Envelope
  | [] => none
  | first :: rest => if h : rest.length < 100 then some ⟨sender, first, rest, h⟩ else none

/-- Where a session was when it ended. -/
inductive Stage where
  | greeting | hello | startTls | auth | mail | rcpt | data | content
  deriving DecidableEq, Repr, Hashable

inductive Failure where
  /-- The server refused, with a `4xx` or `5xx`. -/
  | refused (stage : Stage) (reply : Reply)
  /-- A reply the command does not have, such as a `3xx` to `MAIL`. -/
  | unexpected (stage : Stage) (reply : Reply)
  /-- What the server sent is not a reply, or more than one. -/
  | malformed (stage : Stage)
  /-- The connection ended, broke or ran out of time. -/
  | ended (stage : Stage)
  /-- The TLS handshake failed, or the server's certificate is not trusted: why. -/
  | tls (why : String)
  /-- The server does not offer `STARTTLS`, which the configuration requires. -/
  | noStartTls
  /-- It offers neither `PLAIN` nor `LOGIN`. -/
  | noMechanism
  /-- Credentials without TLS, which are not sent. -/
  | insecure
  /-- A message with no recipient, or more than 100: no session is started. -/
  | recipients
  deriving DecidableEq, Repr, Hashable

/-- Whether another attempt may succeed: a `4xx`, the connection, TLS. -/
def Failure.transient : Failure → Bool
  | .refused _ r => r.transient
  | .ended _ | .malformed _ | .tls _ => true
  | _ => false

inductive Answer where
  /-- The server took the message: its reply to the message's end. -/
  | sent (reply : Reply)
  /-- Not sent. -/
  | failed (why : Failure)
  /-- The message's end was sent and no reply understood came: it may have been sent. -/
  | uncertain (why : String)
  deriving DecidableEq, Repr, Hashable

inductive Event where
  | received (bytes : List UInt8)
  /-- The TLS handshake the session asked for is done, the server's certificate verified. -/
  | secured
  | insecure (why : String)
  /-- The connection ended, broke, or the deadline passed. -/
  | ended

inductive Action where
  | send (c : Command)
  /-- Start the TLS handshake on the connection, and tell `secured` or `insecure`. -/
  | startTls
  | answer (a : Answer)
  | close

inductive Phase where
  /-- The TLS handshake: implicit, before the greeting, or after `STARTTLS`'s `220`. -/
  | handshake (implicit : Bool)
  | greeting
  | hello
  | startTls
  | authPlain
  | authLogin
  | loginUser
  | loginPassword
  | mail
  /-- `RCPT TO` sent; the recipients after it. -/
  | rcpt (rest : List Address)
  | data
  /-- The message and its end sent. -/
  | content
  | done
  deriving DecidableEq, Repr

def Phase.stage : Phase → Stage
  | .handshake _ | .startTls => .startTls
  | .greeting => .greeting
  | .hello => .hello
  | .authPlain | .authLogin | .loginUser | .loginPassword => .auth
  | .mail => .mail
  | .rcpt _ => .rcpt
  | .data => .data
  | .content | .done => .content

/-- A phase past `EHLO`, in which the commands sent are the message's. -/
def Phase.past : Phase → Bool
  | .authPlain | .authLogin | .loginUser | .loginPassword | .mail | .rcpt _ | .data | .content => true
  | _ => false

structure Conn where
  phase : Phase := .greeting
  /-- Whether TLS is up: only a `secured` event in a handshake sets it. -/
  secured : Bool := false
  /-- What arrived of a reply not yet whole. -/
  buffer : List UInt8 := []

namespace Conn

variable (cfg : Config) (env : Envelope) (body : Content)

/-- The session ends with `a`: `QUIT`, said even after a refusal (§3.8), and the connection
closed. -/
def finish (c : Conn) (a : Answer) : Conn × List Action :=
  ({ c with phase := .done, buffer := [] }, [.answer a, .send .quit, .close])

/-- The session ends without the server's word: `uncertain` once the message's end is sent,
`failed` before. -/
def abort (c : Conn) (f : Failure) (why : String) : Conn × List Action :=
  match c.phase with
  | .done => (c, [])
  | .content => ({ c with phase := .done, buffer := [] }, [.answer (.uncertain why), .close])
  | _ => ({ c with phase := .done, buffer := [] }, [.answer (.failed f), .close])

/-- A reply the command did not want: a refusal if it is one, else unexpected. -/
def refuse (c : Conn) (r : Reply) : Conn × List Action :=
  if 400 ≤ r.code then finish c (.failed (.refused c.phase.stage r))
  else finish c (.failed (.unexpected c.phase.stage r))

def go (c : Conn) (phase : Phase) (cmd : Command) : Conn × List Action :=
  ({ c with phase }, [.send cmd])

def mailFrom (c : Conn) : Conn × List Action := go c .mail (.mailFrom env.sender)

/-- After `EHLO`'s `250`: `STARTTLS` if TLS is wanted and not up, else authentication if there
are credentials, else the message. -/
def hello (c : Conn) (r : Reply) : Conn × List Action :=
  let exts := r.extensions
  if !c.secured && cfg.security != .none then
    if cfg.security == .startTls && offers exts "STARTTLS" then go c .startTls .startTls
    else finish c (.failed .noStartTls)
  else match cfg.credentials with
    | none => mailFrom env c
    | some cred =>
      if !c.secured then finish c (.failed .insecure)
      else if (mechanisms exts).contains "PLAIN" then go c .authPlain (.authPlain cred)
      else if (mechanisms exts).contains "LOGIN" then go c .authLogin .authLogin
      else finish c (.failed .noMechanism)

/-- A credential, only over TLS. -/
def secret (c : Conn) (phase : Phase) (cmd : Credentials → Command) : Conn × List Action :=
  match cfg.credentials with
  | some cred => if c.secured then go c phase (cmd cred) else finish c (.failed .insecure)
  | none => finish c (.failed .insecure)

/-- What a whole reply means in each phase. -/
def reply (c : Conn) (r : Reply) : Conn × List Action :=
  match c.phase with
  | .greeting => if r.code == 220 then go c .hello (.ehlo cfg.helo) else refuse c r
  | .hello => if r.code == 250 then hello cfg env c r else refuse c r
  | .startTls =>
    if r.code == 220 then ({ c with phase := .handshake false }, [.startTls]) else refuse c r
  | .authPlain | .loginPassword => if r.code == 235 then mailFrom env c else refuse c r
  | .authLogin => if r.code == 334 then secret cfg c .loginUser .user else refuse c r
  | .loginUser => if r.code == 334 then secret cfg c .loginPassword .password else refuse c r
  | .mail => if r.code == 250 then go c (.rcpt env.rest) (.rcptTo env.first) else refuse c r
  | .rcpt rest =>
    if r.code == 250 || r.code == 251 then
      match rest with
      | a :: more => go c (.rcpt more) (.rcptTo a)
      | [] => go c .data .data
    else refuse c r
  | .data => if r.code == 354 then go c .content (.content body) else refuse c r
  | .content =>
    if r.code == 250 then finish c (.sent r)
    else if 400 ≤ r.code then finish c (.failed (.refused .content r))
    else abort c (.malformed .content) s!"the reply to the message's end is {r.code}"
  | .handshake _ | .done => (c, [])

/-- The session's start: the handshake at once with implicit TLS, else the greeting awaited. -/
def start : Conn × List Action :=
  match cfg.security with
  | .implicit => ({ phase := .handshake true }, [.startTls])
  | _ => ({}, [])

/-- Bytes from the server are read as a reply when it is whole; anything after it, which the
server had no command to answer, ends the session. -/
def received (c : Conn) (bytes : List UInt8) : Conn × List Action :=
  match c.phase with
  | .done => (c, [])
  | .handshake _ => abort c (.malformed .startTls) "bytes in the clear during the handshake"
  | _ =>
    let all := c.buffer ++ bytes
    match read cfg.limits all with
    | .more => ({ c with buffer := all }, [])
    | .malformed => abort c (.malformed c.phase.stage) "a reply that is not one"
    | .reply r rest =>
      if rest.isEmpty then reply cfg env body { c with buffer := [] } r
      else abort c (.malformed c.phase.stage) "more than the reply to the command"

def step (c : Conn) : Event → Conn × List Action
  | .received bytes => received cfg env body c bytes
  | .secured =>
    match c.phase with
    | .handshake true => ({ c with phase := .greeting, secured := true }, [])
    | .handshake false => go { c with secured := true } .hello (.ehlo cfg.helo)
    | _ => abort c (.malformed c.phase.stage) "a handshake not asked for"
  | .insecure why => abort c (.tls why) why
  | .ended => abort c (.ended c.phase.stage) "the connection ended"

end Conn

/-! ## What the socket did, as events -/

/-- How a TLS handshake ended, when it threw nothing. -/
inductive Handshake where
  | done
  /-- The server closed the connection before it was done. -/
  | closed

/-- What a handshake tells the machine, from how it ended or what it threw. -/
def Handshake.event : Except IO.Error Handshake → Event
  | .ok .done => .secured
  | .ok .closed => .insecure "the server closed the connection"
  | .error e => .insecure (toString e)

/-- What a read tells the machine: the bytes, or the connection's end, when it ended or reading
failed. -/
def receivedEvent : Except IO.Error (Option ByteArray) → Event
  | .ok (some bytes) => .received bytes.toList
  | .ok none => .ended
  | .error _ => .ended

/-- What a send, or connecting, tells the machine: nothing, or the connection's end when it
failed. -/
def failedEvent : Except IO.Error Unit → Option Event
  | .ok () => none
  | .error _ => some .ended

/-- The envelope and lines of a message: its sender, and its recipients, To, Cc and Bcc, if it
has one to 100. -/
def envelope? (m : Message) : Option Envelope := Envelope.of? m.from_.address m.recipients

end Lanes.Smtp
