# D126. Mail through SMTP, and messages written for any relay

Status: Accepted

Issue #234 lists what people building software in Lean reach for and Lanes lacks; its SMTP line
is #215. SES's API (`Lanes/Services/Aws/Ses.lean`) sends mail only through SES. Most providers,
and every company relay, take SMTP: Postmark, Mailgun, SES's own SMTP endpoint, Microsoft's and
Google's. This decision adds an SMTP client and what it sends, a message written as RFC 5322
and MIME say, and records the choices that are not in the code.

## Where it goes

- The address check moves from SES to `Lanes/Lib/Mail/Basic.lean`, with the mailbox and the
  body. A service sits above the core and the core never imports one (`LanesCli/Layers.lean`),
  so a check that SES and SMTP share is the core's; SES uses it unchanged, and its oracle (Go's
  `net/mail`) moves with it.
- Writing a message (`Lanes/Lib/Mail/Message.lean`) and the SMTP client
  (`Lanes/Lib/Mail/Smtp.lean`, its IO in `Lanes/Lib/Mail/IO/Smtp.lean`) are protocols, so they
  are the core's, in the standard library, beside the TLS client they run over. They are a root
  of their own, `Lanes.Lib.Mail`, not in `import Lanes`, as CBOR and WebSockets are
  (`docs/decisions/D122-stdlib-wave-2.md`): a program that sends no mail builds and links none
  of it.
- What ties the client to the outbox and to the email model (`Lanes/Lib/Mail/Outbox.lean`) needs
  the jobs (`Lanes/Db/`) and the shapes of the outside, which the standard library may not
  import. It stays in the mail directory, its concern, and `LanesCli/Layers.lean` puts it, and
  the root that imports it, in the web package, the lowest that sees both.
- The multipart writer of `Lanes/Web/Http/Multipart.lean` is not reused: it is in the web
  package and writes bytes, where the message is written as lines, so that the theorems about
  lines are about the writer itself. A test reads the `multipart/alternative` body back with
  `Multipart.parse`.

## How a message is written

- In ASCII only, so that it needs no `8BITMIME` or `SMTPUTF8` and every relay takes it. Text in
  a header is written as it is when it is printable ASCII, holds no `=?`, does not start with a
  space and fits on its line; otherwise as encoded words (RFC 2047, `Q`, UTF-8), each whole
  characters and at most 75 characters. A name is written as it is only when it is atoms between
  single spaces, so that a reader of a phrase reads it as written.
- A field of several mailboxes is folded one mailbox to a line, so that no address list,
  however long, passes 998 octets. A body is quoted-printable, lines of at most 76.
- The boundary of `multipart/alternative` holds `=_`, which quoted-printable never writes.
- Bcc is the envelope's only. The date is the time of sending (`Smtp.sendMessage`). The
  Message-ID is the caller's: from an outbox, the job's id at the sender's domain, so that a
  message sent twice carries one id, which readers and filters may use to show it once.

Proved: the lines are CR LF ended, with no CR or LF in one and none over 998 octets
(`Mail.Message.wellformed`); the header's fields are exactly those the message's shape names
and none of its lines is empty, so no text given can add a field or end the header
(`Mail.Message.header_fields`, `Mail.Message.header_ne_nil`). Python's `email` package reads
the messages written as they were written (`Tests/Oracle/Message.lean`), with two known
differences: it makes each run of blanks in a name one space, and counts a control character in
a header as a defect even when it is encoded.

## What the client decides

- One message a session, one command at a time, no pipelining: a session is short, and
  pipelining would let replies run ahead of the commands they answer.
- A reply is read whole over its lines, within explicit limits; anything after it, which no
  command asked for, ends the session. That is also what keeps bytes sent in the clear before
  TLS from being read as replies under it, the attack on `STARTTLS` that several clients had.
- With `STARTTLS` configured, a server that does not offer it is left, never written to in the
  clear (`Smtp.Conn.step_private`); credentials go only over TLS whatever the configuration
  (`Smtp.Conn.step_secret`). `PLAIN` is preferred to `LOGIN`; no other mechanism is offered.
- Every recipient must be taken, or the message is not sent: a refused `RCPT` ends the session
  before `DATA`. A message to some of its recipients is a partial effect the caller cannot
  undo or retry cleanly.
- The answer says whether the message was sent: `sent`, `failed` (not sent, with why) or
  `uncertain`, which is said only once the message's end was sent
  (`Smtp.Conn.step_uncertain`), after which it is said not sent only on the server's refusal
  (`Smtp.Conn.step_failed_content`).

## Once, from an outbox

SMTP has no idempotency key: nothing at the relay tells a message sent again from a new one.
So the reasoning is SES's. An email that must be sent once is a job of an outbox; with one
attempt, its claim counts the attempt and a later claim fails the job (`Queue.claim_attempts`),
so it is sent at most once, and one whose answer is lost is left failed, sent or not. With more
attempts, `Smtp.classify` attempts again only what the session knows was not sent and never what
may have been, so a message is sent twice only after an attempt whose answer was lost
altogether, by a crash or a full inbox, and whose lease ran out.

## Reach and cost

Reach: any program in Lean that must send mail, through any provider or its own company's
relay, from an outbox, with the guarantees above. Cost: the mail directory, one trusted IO file,
and the concepts of a message and a session; to people who send no mail, a root in the lakefile
and a line of `LanesCli/Layers.lean`, and nothing in `import Lanes`.

## Not done

Attachments; DKIM signing, which a relay usually does; delivery to a recipient's own server by
its MX records; a session reused for several messages; pipelining, `SIZE`, `SMTPUTF8` and
`8BITMIME`; `HELO` when `EHLO` is refused; a handler for a system that sends mail without an
outbox; a run through SMTP checked against the email model with `Outside.allows`.
