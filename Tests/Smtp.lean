/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Lib.Mail.Sound
import Lanes.Web.Http.Multipart
import Tests.Tls
import Tests.Live

/-!
Mail: messages as written, the SMTP client fed sessions, and the client against a server.

The sessions are transcripts, `S:` for a line the server sends, `C:` for one the client must
send, `TLS` where the handshake is done. The client is fed the server's lines a reply at a time,
and must send exactly the client's lines. Some are RFC 5321's, 3207's and 4954's examples, some
were recorded from aiosmtpd (`oracles/aiosmtpd/*.txt`, written by the live test with
`LANES_RECORD_SMTP=1`). The live test runs the client through its IO against aiosmtpd
(`oracles/aiosmtpd/live.py`), with STARTTLS, LOGIN, implicit TLS and a refused recipient, when
the oracle's environment is there.
-/

namespace Tests.Smtp

open Lanes Lanes.Mail Lanes.Smtp Std Std.Async

/-! ## Transcripts -/

inductive Line where
  | server (text : String)
  | client (text : String)
  | tls
  deriving DecidableEq, Repr

def parse (transcript : String) : List Line :=
  (transcript.splitOn "\n").filterMap fun l =>
    if l.startsWith "S: " then some (.server (l.drop 3).toString)
    else if l.startsWith "C: " then some (.client (l.drop 3).toString)
    else if l == "TLS" then some .tls
    else none

def Line.text : Line → String
  | .server t | .client t => t
  | .tls => "TLS"

structure Run where
  conn : Conn
  /-- What the client sent that no line matched yet. -/
  out : List UInt8 := []
  tlsAsked : Bool := false
  answer : Option Answer := none
  closed : Bool := false

def Run.perform (r : Run) (actions : List Action) : Run :=
  actions.foldl (init := r) fun r a => match a with
    | .send c => { r with out := r.out ++ c.wire }
    | .startTls => { r with tlsAsked := true }
    | .answer x => { r with answer := r.answer.orElse fun _ => some x }
    | .close => { r with closed := true }

def crlf : List UInt8 := [13, 10]

def lineBytes (s : String) : List UInt8 := s.toUTF8.data.toList ++ crlf

/-- The client fed the server's lines and checked against the client's: the run, or the first
line where they part. -/
def replay (cfg : Config) (env : Envelope) (body : Content) (script : List Line) :
    Except String Run :=
  let (conn, actions) := Conn.start cfg
  go script.length (({ conn } : Run).perform actions) script
where
  tell (r : Run) (e : Event) : Run :=
    let (conn, actions) := r.conn.step cfg env body e
    { r with conn }.perform actions
  go : Nat → Run → List Line → Except String Run
    | _, r, [] => if r.out.isEmpty then .ok r else .error s!"the client sent more: {latin1 r.out}"
    | 0, _, _ => .error "out of fuel"
    | n + 1, r, .client t :: rest =>
      let want := lineBytes t
      if r.out.take want.length == want then go n { r with out := r.out.drop want.length } rest
      else .error s!"expected C: {t}, the client sent {latin1 (r.out.take 80)}"
    | n + 1, r, .tls :: rest =>
      if r.tlsAsked && r.out.isEmpty then go n (tell { r with tlsAsked := false } .secured) rest
      else .error "TLS where the client did not ask for it"
    | n + 1, r, .server t :: rest =>
      let more := rest.takeWhile (· matches .server _)
      let bytes := ((Line.server t :: more).map fun l => lineBytes l.text).flatten
      if !r.out.isEmpty then .error s!"the server spoke while the client had more: {latin1 r.out}"
      else go n (tell r (.received bytes)) (rest.drop more.length)

def helo (s : String) : Helo := (Helo.of? s).getD ⟨"invalid.example", by decide⟩

section

-- What an address that is not one becomes: Lean cannot check an address while it compiles.
variable (fb : Address)

def addr (s : String) : Address := (Address.of? s).getD fb

def content (lines : List String) : Content :=
  let ls := lines.map fun l => l.toUTF8.data.toList
  if h : ∀ l ∈ ls, 13 ∉ l ∧ 10 ∉ l then ⟨ls, h⟩ else ⟨[], by simp⟩

def envelope (sender : String) (to : List String) : Envelope :=
  (Envelope.of? (addr fb sender) (to.map (addr fb))).getD ⟨fb, fb, [], by decide⟩

def answerOf (r : Except String Run) : Option Answer := match r with
  | .ok r => r.answer
  | .error _ => none

def replays (r : Except String Run) : Bool := r matches .ok _

/-! ## The RFCs' sessions -/

/-- RFC 5321 Appendix D.1, to the refused recipient: this client sends `QUIT` there, not the
next `RCPT`, since every recipient must be taken. -/
def rfc5321Refused : String := "
S: 220 foo.com Simple Mail Transfer Service Ready
C: EHLO bar.com
S: 250-foo.com greets bar.com
S: 250-8BITMIME
S: 250-SIZE
S: 250-DSN
S: 250 HELP
C: MAIL FROM:<Smith@bar.com>
S: 250 OK
C: RCPT TO:<Jones@foo.com>
S: 250 OK
C: RCPT TO:<Green@foo.com>
S: 550 No such user here
C: QUIT
S: 221 foo.com Service closing transmission channel"

/-- RFC 5321 Appendix D.1 without Green; the line `...etc.` goes with one more `.` (§4.5.2),
which the RFC's example leaves out. -/
def rfc5321Sent : String := "
S: 220 foo.com Simple Mail Transfer Service Ready
C: EHLO bar.com
S: 250-foo.com greets bar.com
S: 250-8BITMIME
S: 250-SIZE
S: 250-DSN
S: 250 HELP
C: MAIL FROM:<Smith@bar.com>
S: 250 OK
C: RCPT TO:<Jones@foo.com>
S: 250 OK
C: RCPT TO:<Brown@foo.com>
S: 250 OK
C: DATA
S: 354 Start mail input; end with <CRLF>.<CRLF>
C: Blah blah blah...
C: ....etc. etc. etc.
C: .
S: 250 OK
C: QUIT
S: 221 foo.com Service closing transmission channel"

/-- RFC 3207 §5's example, then the message's first command. -/
def rfc3207 : String := "
S: 220 mail.imc.org SMTP service ready
C: EHLO mail.example.com
S: 250-mail.imc.org offers a warm hug of welcome
S: 250-8BITMIME
S: 250-STARTTLS
S: 250 DSN
C: STARTTLS
S: 220 Go ahead
TLS
C: EHLO mail.example.com
S: 250-mail.imc.org touches your hand gently for a moment
S: 250-8BITMIME
S: 250 DSN
C: MAIL FROM:<a@mail.example.com>"

/-- RFC 4954 §4's example. Its greeting, `220-`, starts a reply whose end the example leaves
out, and its `AUTH PLAIN` names an authorization identity, which this client does not: the
user `test`, the password `1234`, and no identity. -/
def rfc4954 : String := "
S: 220 smtp.example.com ESMTP Server
C: EHLO client.example.com
S: 250-smtp.example.com Hello client.example.com
S: 250-AUTH GSSAPI DIGEST-MD5
S: 250-ENHANCEDSTATUSCODES
S: 250 STARTTLS
C: STARTTLS
S: 220 Ready to start TLS
TLS
C: EHLO client.example.com
S: 250-smtp.example.com Hello client.example.com
S: 250 AUTH GSSAPI DIGEST-MD5 PLAIN
C: AUTH PLAIN AHRlc3QAMTIzNA==
S: 235 2.7.0 Authentication successful
C: MAIL FROM:<test@client.example.com>"

def rfcTests : List (String × Bool) :=
  let plain : Config := { helo := helo "bar.com", security := .none }
  let refused := replay plain (envelope fb "Smith@bar.com" ["Jones@foo.com", "Green@foo.com", "Brown@foo.com"])
    (content []) (parse rfc5321Refused)
  let sent := replay plain (envelope fb "Smith@bar.com" ["Jones@foo.com", "Brown@foo.com"])
    (content ["Blah blah blah...", "...etc. etc. etc."]) (parse rfc5321Sent)
  let starttls := replay { helo := helo "mail.example.com" } (envelope fb "a@mail.example.com" ["b@mail.imc.org"])
    (content []) (parse rfc3207)
  let auth := replay { helo := helo "client.example.com", credentials := some ⟨"test", "1234"⟩ }
    (envelope fb "test@client.example.com" ["b@smtp.example.com"]) (content []) (parse rfc4954)
  [ ("smtp rfc 5321 D.1: a refused recipient ends the session before DATA, not sent",
      replays refused && match answerOf refused with
        | some (.failed (.refused .rcpt r)) => r.code == 550 && !(Failure.refused .rcpt r).transient
        | _ => false),
    ("smtp rfc 5321 D.1: the message, dot-stuffed, and its end taken with 250",
      replays sent && answerOf sent == some (.sent ⟨250, ["OK"]⟩)),
    ("smtp rfc 3207: STARTTLS, the handshake, EHLO again, then the message under TLS",
      replays starttls && match starttls with
        | .ok r => r.conn.secured && r.conn.phase == .mail
        | _ => false),
    ("smtp rfc 4954: AUTH PLAIN under TLS, the user and password in RFC 4616's message",
      replays auth) ]

/-! ## What the client decides -/

def greeting : String := "S: 220 relay.example ESMTP\n"

def decisionTests : List (String × Bool) :=
  let env := envelope fb "a@b.co" ["c@d.co"]
  let tls : Config := { helo := helo "client.example" }
  let creds : Config :=
    { helo := helo "client.example", security := .none, credentials := some ⟨"u", "p"⟩ }
  let stripped := replay tls env (content []) (parse (greeting ++
    "C: EHLO client.example\nS: 250-relay.example\nS: 250 AUTH PLAIN\nC: QUIT\n"))
  let clear := replay creds env (content []) (parse (greeting ++
    "C: EHLO client.example\nS: 250-relay.example\nS: 250 AUTH PLAIN LOGIN\nC: QUIT\n"))
  let injected := replay tls env (content []) (parse (greeting ++
    "C: EHLO client.example\nS: 250-relay.example\nS: 250 STARTTLS\nC: STARTTLS\n" ++
    "S: 220 go ahead\nS: 250 injected in the clear\n"))
  let toData := greeting ++ "C: EHLO client.example\nS: 250 relay.example\n" ++
    "C: MAIL FROM:<a@b.co>\nS: 250 ok\nC: RCPT TO:<c@d.co>\nS: 250 ok\nC: DATA\n"
  let plain : Config := { helo := helo "client.example", security := .none }
  let atData (extra : String) (end_ : Event) : Option Answer :=
    match replay plain env (content ["hi"]) (parse (toData ++ extra)) with
    | .ok r => r.answer.orElse fun _ => (r.conn.step plain env (content ["hi"]) end_).2.findSome? fun
        | .answer a => some a
        | _ => none
    | .error _ => none
  [ ("smtp: a server that does not offer STARTTLS is left; only EHLO and QUIT went in the clear",
      replays stripped && answerOf stripped == some (.failed .noStartTls)),
    ("smtp: credentials are never sent without TLS, whatever the configuration",
      replays clear && answerOf clear == some (.failed .insecure)),
    ("smtp: a reply after STARTTLS's 220, in the clear, is not read under TLS: the session ends",
      replays injected && match injected with
        | .ok r => r.answer == some (.failed (.malformed .startTls)) && !r.tlsAsked
        | _ => false),
    ("smtp: the connection lost before the message's end: not sent",
      atData "" .ended == some (.failed (.ended .data))),
    ("smtp: the connection lost after the message's end: it may have been sent",
      atData "S: 354 go\nC: hi\nC: .\n" .ended == some (.uncertain "the connection ended")),
    ("smtp: a 451 or a 554 to the message's end: refused, not sent; 451 is transient",
      atData "S: 354 go\nC: hi\nC: .\nS: 451 try later\nC: QUIT\n" .ended
          == some (.failed (.refused .content ⟨451, ["try later"]⟩))
        && atData "S: 354 go\nC: hi\nC: .\nS: 554 no\nC: QUIT\n" .ended
          == some (.failed (.refused .content ⟨554, ["no"]⟩))),
    ("smtp: the outbox attempts again what was not sent and may be, never what may have been",
      classify (.sent ⟨250, []⟩) == .ok
        && (classify (.failed (.refused .content ⟨451, []⟩)) matches .retry _)
        && (classify (.failed (.ended .greeting)) matches .retry _)
        && (classify (.failed (.refused .rcpt ⟨550, []⟩)) matches .fatal _)
        && (classify (.failed .noStartTls) matches .fatal _)
        && (classify (.uncertain "x") matches .fatal _)),
    ("smtp: as the email model reads it: sent is accepted, failed rejected, uncertain unknown",
      Smtp.Answer.modelled 4 (.sent ⟨250, []⟩) == .answer (.made 4 .accepted)
        && Smtp.Answer.modelled 4 (.failed .noMechanism) == .answer (.made 4 .rejected)
        && Smtp.Answer.modelled 4 (.uncertain "x") == .unknown),
    ("smtp: a 400 is a refusal, to the greeting and to the message's end",
      answerOf (replay plain env (content []) (parse "S: 400 busy\nC: QUIT\n"))
          == some (.failed (.refused .greeting ⟨400, ["busy"]⟩))
        && atData "S: 354 go\nC: hi\nC: .\nS: 400 busy\nC: QUIT\n" .ended
          == some (.failed (.refused .content ⟨400, ["busy"]⟩))),
    ("smtp: a session ended without the server's word answers once, before and after the end",
      let again (extra : String) : Bool :=
        match replay plain env (content ["hi"]) (parse (toData ++ extra)) with
        | .ok r =>
          let (c, first) := r.conn.step plain env (content ["hi"]) .ended
          !first.isEmpty && c.phase == .done && (c.step plain env (content ["hi"]) .ended).2.isEmpty
        | .error _ => false
      again "" && again "S: 354 go\nC: hi\nC: .\n"),
    ("smtp: a reply that comes in pieces is read when it is whole",
      let (c, _) := Conn.start plain
      let (c, first) := c.step plain env (content []) (.received "220 rel".toUTF8.data.toList)
      let (_, second) := c.step plain env (content []) (.received "ay\r\n".toUTF8.data.toList)
      first.isEmpty && second.any (· matches .send (.ehlo _))) ]

def readerTests : List (String × Bool) :=
  let r (s : String) := read {} s.toUTF8.data.toList
  [ ("smtp reply: one line, several, a bare LF, a code alone",
      r "250 ok\r\n" == .reply ⟨250, ["ok"]⟩ [] && r "250-a\r\n250-b\r\n250 c\r\n" == .reply ⟨250, ["a", "b", "c"]⟩ []
        && r "220 hi\n" == .reply ⟨220, ["hi"]⟩ [] && r "250\r\n" == .reply ⟨250, [""]⟩ []),
    ("smtp reply: not whole yet, and what follows it kept",
      r "250-a\r\n250 b" == .more && r "250 a\r\n354 b\r\n" == .reply ⟨250, ["a"]⟩ "354 b\r\n".toUTF8.data.toList),
    ("smtp reply: lines of two codes, a code of 1xx or 6xx, no code, a line too long, too many",
      r "250-a\r\n251 b\r\n" == .malformed && r "150 x\r\n" == .malformed && r "650 x\r\n" == .malformed
        && r "hello\r\n" == .malformed && r "2500\r\n" == .malformed
        && read { line_max := 8 } "250 123456789\r\n".toUTF8.data.toList == .malformed
        && read { line_max := 8 } "250 123456789".toUTF8.data.toList == .malformed
        && read { lines_max := 2 } "250-a\r\n250-b\r\n250 c\r\n".toUTF8.data.toList == .malformed),
    ("smtp reply: a line of `line_max` octets is read, and one waiting only for its LF",
      read { line_max := 8 } "250 1234\r\n".toUTF8.data.toList == .reply ⟨250, ["1234"]⟩ []
        && read { line_max := 8 } "250 1234\r".toUTF8.data.toList == .more),
    ("smtp ehlo: a name of 1 to 255 characters",
      !Helo.valid "" && Helo.valid "a" && Helo.valid (String.ofList (List.replicate 255 'a'))
        && !Helo.valid (String.ofList (List.replicate 256 'a'))),
    ("smtp ehlo: extensions in uppercase, and AUTH= read as AUTH",
      let e := Reply.extensions ⟨250, ["relay", "auth=login plain", "STARTTLS", "SIZE 1000"]⟩
      offers e "STARTTLS" && mechanisms e == ["LOGIN", "PLAIN"] && offers e "SIZE") ]

/-! ## Messages -/

def shop : Mailbox := { name := "Lanes Shop", address := addr fb "shop@example.com" }

def sample : Message := {
  from_ := shop fb
  to := [{ name := "Zoë Ångström", address := addr fb "zoe@example.org" }, { address := addr fb "bo@example.org" }]
  bcc := [addr fb "audit@example.com", addr fb "bo@example.org"]
  subject := "Your order"
  date := Civil.DateTime.ofUnix 1764320700
  messageId := addr fb "job-42@example.com"
  body := .both "Hello Zoë,\n.\nThanks" "<p>Hello</p>" }

def wireText (m : Message) : String := String.ofList (m.bytes.map fun b => Char.ofNat b.toNat)

def lines (m : Message) : List String := (wireText m).splitOn "\r\n"

def messageTests : List (String × Bool) :=
  let sample := sample fb
  let ls := lines sample
  let long :=
    { sample with subject := String.ofList (List.replicate 2000 'é'),
                  body := .text (String.ofList (List.replicate 5000 'x')) }
  let body := ((wireText sample).splitOn "\r\n\r\n").drop 1
  let parts := Multipart.parse {} "=_lanes_alternative" ("\r\n\r\n".intercalate body).toUTF8
  [ ("mail message: the header as written",
      ls.take 9 == ["From: Lanes Shop <shop@example.com>",
        "To: =?UTF-8?Q?Zo=C3=AB_=C3=85ngstr=C3=B6m?=", " <zoe@example.org>,", " <bo@example.org>",
        "Subject: Your order", "Date: Fri, 28 Nov 2025 09:05:00 +0000",
        "Message-ID: <job-42@example.com>", "MIME-Version: 1.0",
        "Content-Type: multipart/alternative; boundary=\"=_lanes_alternative\""]),
    ("mail message: Bcc is in no header; the recipients are To, Cc and Bcc, each once",
      !(ls.any (·.startsWith "Bcc")) && !((wireText sample).splitOn "audit@").length > 1
        && sample.recipients.map (·.val) == ["zoe@example.org", "bo@example.org", "audit@example.com"]),
    ("mail message: a subject and a body far over 998 octets stay within the limit, CR LF only",
      (lines long).all (·.utf8ByteSize ≤ 998) && (lines long).all fun l => !l.contains '\n' && !l.contains '\r'),
    ("mail message: the alternative's parts read back by the multipart reader",
      match parts with
      | .ok [p, q] => p.headers.lookup "content-type" == some "text/plain; charset=UTF-8"
          && q.headers.lookup "content-type" == some "text/html; charset=UTF-8"
          && String.fromUTF8? p.body == some "Hello Zo=C3=AB,\r\n.\r\nThanks"
      | _ => false),
    ("mail message: what DATA sends reads back as the message's lines",
      let c := Content.ofMessage sample
      dataLines 1000 (stuff c.val) == some c.val) ]

/-! ## Recorded from aiosmtpd -/

def liveMessage : Message := { sample fb with
  to := [{ name := "Zoë", address := addr fb "zoe@example.org" }]
  bcc := [addr fb "audit@example.org"] }

def liveCreds : Credentials := ⟨"lanes", "not-a-secret"⟩

def modes : List (String × Security × Bool × List String) :=
  [ ("starttls", .startTls, true, ["zoe@example.org", "audit@example.org"]),
    ("starttls-login", .startTls, true, ["zoe@example.org", "audit@example.org"]),
    ("implicit", .implicit, true, ["zoe@example.org", "audit@example.org"]),
    ("none", .none, false, ["zoe@example.org", "refused@example.org"]) ]

def modeConfig (security : Security) (auth : Bool) : Config :=
  { helo := helo "client.lanes.test", security, credentials := if auth then some liveCreds else none }

def modeEnvelope (to : List String) : Envelope := envelope fb "shop@example.com" to

/-- The recorded sessions, replayed: the client sends what it sent to aiosmtpd. -/
def recorded : IO (List (String × Bool)) :=
  modes.mapM fun (mode, security, auth, to) => do
    let path : System.FilePath := s!"oracles/aiosmtpd/{mode}.txt"
    let ok ← try
        let text ← IO.FS.readFile path
        let r := replay (modeConfig security auth) (modeEnvelope fb to) (Content.ofMessage (liveMessage fb))
          (parse text)
        if let .error why := r then IO.eprintln s!"smtp recorded {mode}: {why}"
        pure (replays r && (answerOf r).isSome)
      catch _ => pure false
    return (s!"smtp recorded from aiosmtpd ({mode}): the client says what it said", ok)

/-! ## Live, against aiosmtpd -/

def python : IO (Option System.FilePath) := do
  let cache := (← IO.getEnv "LANES_ORACLE_CACHE").getD ".lake/oracles"
  let exe : System.FilePath := s!"{cache}/venv/aiosmtpd/bin/python"
  return if ← exe.pathExists then some exe else none

def hex (bytes : List UInt8) : String := Bytes.hex ⟨bytes.toArray⟩

def session (exe : System.FilePath) (dir : System.FilePath) (mode : String) (security : Security)
    (auth : Bool) (to : List String) : IO Bool := do
  let port ← Tests.Tls.freePort
  let args := #["-I", "oracles/aiosmtpd/live.py", toString port, mode,
    (dir / "smtp.pem").toString, (dir / "smtp.key").toString]
  let child ← IO.Process.spawn
    { cmd := exe.toString, args, stdin := .null, stdout := .piped, stderr := .null }
  let ready ← child.stdout.getLine
  unless ready.trimAscii.toString == "ready" do return false
  let server : Server := { host := "127.0.0.1", port, security, trust := .file (dir / "ca.pem") }
  let credentials := if auth then some liveCreds else none
  let client : Client := { server, helo := helo "client.lanes.test", credentials, timeout_ms := 10000 }
  let c := Content.ofMessage (liveMessage fb)
  let answer ← (send client (modeEnvelope fb to) c).block
  let out ← child.stdout.getLine
  discard <| child.wait
  let some j := (Json.parse out).toOption | return false
  if (← IO.getEnv "LANES_RECORD_SMTP").isSome then
    if let .ok ls := (j.getObjValD "lines").getArr? then
      IO.FS.writeFile s!"oracles/aiosmtpd/{mode}.txt"
        ("\n".intercalate (ls.toList.filterMap (·.getStr?.toOption)) ++ "\n")
  if mode == "none" then
    return answer matches .failed (.refused .rcpt _)
  let wantContent := hex ((c.val.map fun l => l ++ [13, 10]).flatten)
  return (answer matches .sent _)
    && j.getObjValD "mail_from" == .str "shop@example.com"
    && j.getObjValD "rcpt_tos" == .arr ((to.map Json.str).toArray)
    && j.getObjValD "content" == .str wantContent

def live : IO (List (String × Bool)) := do
  let some exe ← python | return ← Lanes.Testing.skip "smtp: against aiosmtpd" .python
  unless ← Tests.Tls.hasOpenssl do return ← Lanes.Testing.skip "smtp: against aiosmtpd" .openssl
  let dir ← Tests.Live.scratch "smtp"
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "ca.cnf") Tests.Tls.config
  Tests.Tls.authority dir "ca"
  Tests.Tls.leaf dir "smtp" "ca" "IP:127.0.0.1"
  let results ← modes.mapM fun (mode, security, auth, to) => do
    let ok ← try session fb exe dir mode security auth to catch _ => pure false
    return (s!"smtp live against aiosmtpd ({mode}): " ++
      (if mode == "none" then "a refused recipient, and nothing sent" else "sent, the message read as written"), ok)
  IO.FS.removeDirAll dir
  return results

def all : List (String × Bool) := rfcTests fb ++ decisionTests fb ++ readerTests ++ messageTests fb

end

/-- What the socket did, as the event the machine is told. -/
def socketTests : List (String × Bool) :=
  let threw : IO.Error := .userError "the certificate is not trusted"
  [ ("smtp socket: a handshake done is secured",
      Handshake.event (.ok .done) matches .secured),
    ("smtp socket: a handshake the server closed is insecure, and says so",
      match Handshake.event (.ok .closed) with
      | .insecure why => why == "the server closed the connection" | _ => false),
    ("smtp socket: a handshake that threw is insecure, with what it threw",
      match Handshake.event (.error threw) with
      | .insecure why => why == toString threw | _ => false),
    ("smtp socket: bytes read are received",
      match receivedEvent (.ok (some ⟨#[50, 50, 48]⟩)) with
      | .received bytes => bytes == [50, 50, 48] | _ => false),
    ("smtp socket: the connection's end is ended",
      receivedEvent (.ok none) matches .ended),
    ("smtp socket: a read that threw is the connection's end",
      receivedEvent (.error threw) matches .ended),
    ("smtp socket: a send, or connecting, that worked tells nothing",
      (failedEvent (.ok ())).isNone),
    ("smtp socket: a send, or connecting, that threw is the connection's end",
      failedEvent (.error threw) matches some .ended) ]

def fallback? : Option Address := Address.of? "fallback@example.com"

def tests : List (String × Bool) :=
  match fallback? with
  | some fb => all fb ++ socketTests
  | none => [("smtp: an address to fall back on", false)] ++ socketTests

def recordedTests : IO (List (String × Bool)) :=
  match fallback? with
  | some fb => recorded fb
  | none => return []

def liveTests : IO (List (String × Bool)) :=
  match fallback? with
  | some fb => live fb
  | none => return []

end Tests.Smtp
