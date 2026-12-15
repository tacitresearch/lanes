/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Declare
public import Lanes.Data.Secret
public import Lanes.Db.AppWrites
public import Lanes.Web.Http.Client

/-!
# Typed email messages, pure HTTP transports, and outbox workers

Header-injection-proof email types (`Address`, `Subject`, `Body`, `Message`), a pure HTTP
`Transport` interface with a vendor-neutral JSON reference transport (`Transport.httpJson?`),
and a pure `App.Worker` builder (`Mail.worker`) for transactional outbox delivery via
`Jobs.Queue`.

Use `Mail.Message` as the payload of a `Jobs.Queue` (`Queue.json`) so email sends commit or
roll back with the database transaction that decided them, and bind `Mail.worker` with
`Mail.boundWorker` (`Lanes.Web.IO.Mail`) in production or `Testing.Mail.Fake.boundWorker`
(`Lanes.Testing.Mail`) in tests. Vendor-specific adapters (Resend, Postmark, SES, etc.)
implement `Mail.Transport` in userland (`Lanes/Services/README.md`).
-/

@[expose] public section

namespace Lanes.Mail

open Lanes Lanes.Db Lanes.Http

/-- A character safe to appear in an email header value: printable ASCII (`0x20..0x7E`) or
non-ASCII Unicode (`≥ 0x80`). Rejects CR (`\r`), LF (`\n`), NUL (`\0`), and all ASCII
control characters (`0x00..0x1F`, `0x7F`), making header injection unrepresentable. -/
def headerSafeChar (c : Char) : Bool :=
  c.toNat ≥ 0x20 && c.toNat != 0x7F

/-- Maximum UTF-8 byte length of an email address (RFC 5321 path limit: 254 octets). -/
def Address.maxBytes : Nat := 254

/-- Unicode `White_Space` code points beyond ASCII/C1 (RFC 5321 / Unicode PropList). -/
def Address.isUnicodeWhitespace (c : Char) : Bool :=
  let n := c.toNat
  n == 0x00A0 || n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200A)
    || n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F || n == 0x3000

/-- A character allowed in an email address: no ASCII or Unicode whitespace, no CR/LF/NUL,
and no ASCII or C1 control characters (`≤ 0x20` or `0x7F..0x9F`). -/
def Address.safeChar (c : Char) : Bool :=
  c.toNat > 0x20 && !(0x7F ≤ c.toNat && c.toNat ≤ 0x9F)
    && !c.isWhitespace && !Address.isUnicodeWhitespace c

/-- Whether `cs` has exactly one `'@'`, with a non-empty local part before it and a
non-empty domain part after it. -/
def Address.hasLocalAndDomain (cs : List Char) : Bool :=
  let localPart := cs.takeWhile (· != '@')
  match cs.dropWhile (· != '@') with
  | '@' :: domain => !localPart.isEmpty && !domain.isEmpty && !domain.contains '@'
  | _ => false

/-- Whether `s` is a bounded (`≤ 254` UTF-8 octets), header-injection-safe email address
(`local@domain`). -/
def Address.valid (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize ≤ Address.maxBytes &&
  s.toList.all Address.safeChar &&
  Address.hasLocalAndDomain s.toList

/-- A validated, header-injection-proof email address. Holds no CR, LF, NUL, control
characters, or whitespace, and has bounded UTF-8 byte length (`≤ 254` octets). -/
structure Address where
  val : String
  ok : Address.valid val = true
  deriving DecidableEq

instance : Repr Address where
  reprPrec a p := reprPrec a.val p

instance : ToString Address where
  toString a := a.val

instance : Hashable Address where
  hash a := hash a.val

/-- Parse and validate an email address. Returns `none` on empty, overlong, malformed, or
control-character-containing input. -/
def Address.parse? (s : String) : Option Address :=
  if h : Address.valid s = true then some ⟨s, h⟩ else none

instance : ToJson Address where
  toJson a := Json.str a.val

instance : FromJson Address where
  fromJson? j := do
    let s ← fromJson? (α := String) j
    match Address.parse? s with
    | some a => .ok a
    | none => .error "invalid mail address"

instance : LawfulJson Address where
  fromJson?_toJson a := by
    simp [toJson, fromJson?, Json.getStr?, Address.parse?, a.ok, bind, Except.bind]

instance : NonNullJson Address where
  toJson_ne_null _ := nofun

instance : PlainJson Address where
  toJson_plain _ := by
    simp [toJson, Json.Plain, Json.normalize, Json.NoExponent]

/-- Maximum length of an email subject (RFC 5322 line length limit). -/
def Subject.maxLen : Nat := 998

/-- Whether `s` is a non-empty, bounded, header-injection-safe email subject. -/
def Subject.valid (s : String) : Bool :=
  !s.isEmpty && s.length ≤ Subject.maxLen && s.toList.all headerSafeChar

/-- A validated, header-injection-proof email subject. Holds no CR, LF, NUL, or ASCII control
characters, and has bounded length (`≤ 998`). -/
structure Subject where
  val : String
  ok : Subject.valid val = true
  deriving DecidableEq

instance : Repr Subject where
  reprPrec s p := reprPrec s.val p

instance : ToString Subject where
  toString s := s.val

instance : Hashable Subject where
  hash s := hash s.val

/-- Parse and validate an email subject. Returns `none` on empty, overlong, or
control-character-containing input. -/
def Subject.parse? (s : String) : Option Subject :=
  if h : Subject.valid s = true then some ⟨s, h⟩ else none

instance : ToJson Subject where
  toJson s := Json.str s.val

instance : FromJson Subject where
  fromJson? j := do
    let s ← fromJson? (α := String) j
    match Subject.parse? s with
    | some subj => .ok subj
    | none => .error "invalid mail subject"

instance : LawfulJson Subject where
  fromJson?_toJson s := by
    simp [toJson, fromJson?, Json.getStr?, Subject.parse?, s.ok, bind, Except.bind]

instance : NonNullJson Subject where
  toJson_ne_null _ := nofun

instance : PlainJson Subject where
  toJson_plain _ := by
    simp [toJson, Json.Plain, Json.normalize, Json.NoExponent]

/-- An email body: either plain text, or HTML paired with a mandatory plain-text fallback. -/
lanes_data inductive Body where
  | text (plain : String)
  | html (plain : String) (html : String)
  deriving ToJson, FromJson, DecidableEq, Repr, Hashable

/-- The plain-text representation of `b`. -/
def Body.plainText : Body → String
  | .text plain => plain
  | .html plain _ => plain

/-- The HTML representation of `b`, if present. -/
def Body.html? : Body → Option String
  | .text _ => none
  | .html _ h => some h

/-- A typed, header-injection-proof email message ready for `Jobs.Queue.json` outbox storage
and HTTP transport delivery. -/
lanes_data structure Message where
  sender : Address
  to : Address
  replyTo : Option Address := none
  subject : Subject
  body : Body
  deriving ToJson, FromJson, DecidableEq, Repr, Hashable

/-- A pure HTTP email delivery transport: turns `(idempotencyKey, Message)` into an
`Http.Client.Call`, and classifies the HTTP response into a `Jobs.Verdict`. Network and
client transport failures (`Http.Client.Failure`) are mapped to `Rpc.Reply.unknown` and
retried automatically by `Jobs.http` and `Lease.workflow`. -/
structure Transport where
  /-- Pure request builder carrying `idempotencyKey`. -/
  call : (idempotencyKey : String) → Message → Http.Client.Call
  /-- Pure HTTP response classifier: 2xx → `.ok`, 408/429/5xx → `.retry`,
  permanent 4xx → `.fatal`. -/
  verdict : Http.Response → Jobs.Verdict

/-- Standard HTTP status classification for mail delivery:
- 2xx → `.ok`
- 408, 429, or 5xx → `.retry`
- all other statuses (permanent 4xx) → `.fatal`.
Transport/network failures (`Http.Client.Failure`) are always retried by `Jobs.http`. -/
def Transport.httpVerdict (resp : Http.Response) : Jobs.Verdict :=
  if 200 ≤ resp.status && resp.status < 300 then .ok
  else if resp.status == 408 || resp.status == 429 || 500 ≤ resp.status then
    .retry s!"HTTP {resp.status}"
  else
    .fatal s!"HTTP {resp.status}"

/-- Configuration for the vendor-neutral HTTP JSON reference transport (`Transport.httpJson?`). -/
structure HttpJsonConfig where
  /-- Origin URL, e.g. `"https://mail.example.com"` (parsed once via `Http.Client.Call.at`). -/
  endpoint : String
  /-- Path segments to POST to, e.g. `["v1", "messages"]`. -/
  path : List String := ["v1", "messages"]
  /-- Optional Bearer token sent in `Authorization: Bearer <token>`. -/
  bearerToken : Option Secret := none
  /-- Header name carrying the idempotency key. -/
  idempotencyHeader : String := "Idempotency-Key"
  deriving DecidableEq, Repr

/-- Encode a `Message` into the JSON body sent by `Transport.httpJson?`. -/
def Message.toWireJson (msg : Message) : Json :=
  let base : List (String × Json) := [
    ("from", Json.str msg.sender.val),
    ("to", Json.str msg.to.val),
    ("subject", Json.str msg.subject.val),
    ("text", Json.str msg.body.plainText)
  ]
  let withReply := match msg.replyTo with
    | some r => base ++ [("reply_to", Json.str r.val)]
    | none => base
  let withHtml := match msg.body.html? with
    | some h => withReply ++ [("html", Json.str h)]
    | none => withReply
  Json.mkObj withHtml

/-- Build the vendor-neutral HTTP JSON reference transport by parsing `cfg.endpoint` once.
Returns `none` if `cfg.endpoint` is not a valid `http://` or `https://` origin. -/
def Transport.httpJson? (cfg : HttpJsonConfig) : Option Transport := do
  let template ← Http.Client.Call.at cfg.endpoint
    { method := .post, path := cfg.path, headers := [], body := ByteArray.empty }
  let authHeaders : List (String × String) := match cfg.bearerToken with
    | some tok => [("Authorization", s!"Bearer {tok.reveal}")]
    | none => []
  return {
    call := fun key msg =>
      let body := (msg.toWireJson.compress).toUTF8
      let headers :=
        [("Content-Type", "application/json"), (cfg.idempotencyHeader, key)] ++ authHeaders
      { template with request := { template.request with headers, body } }
    verdict := Transport.httpVerdict
  }

/-- Pure `App.Worker` specification for delivering queued `Mail.Message`s via `transport`.
Pair with `Mail.boundWorker` (`Lanes.Web.IO.Mail`) in production or
`Testing.Mail.Fake.boundWorker` (`Lanes.Testing.Mail`) in tests. -/
def worker {S E : Type} [DbState S]
    (queue : Jobs.Queue S Message)
    (transport : Transport)
    (jobs : Jobs.Config := {})
    (attempt_ms : Nat := 10000)
    (attempt_lt_lease : attempt_ms < jobs.lease_ms := by decide)
    (onEnd : Jobs.Ending Message → TxnM S E Unit := fun _ => pure ())
    (onAnswer : Jobs.Job Message → Http.Response → Jobs.Verdict → TxnM S E Unit :=
      fun _ _ _ => pure ())
    (poll_ms : Nat := 1000) : App.Worker S E where
  W := Message
  A := Http.Response
  queue := queue
  lease := {
    jobs := jobs
    attempt_ms := attempt_ms
    attempt_lt_lease := attempt_lt_lease
    classify := transport.verdict
  }
  onEnd := onEnd
  onAnswer := onAnswer
  poll_ms := poll_ms

/-- Build the outgoing `Http.Client.Call` for a `Lease.Call Message` under `name`, letting
`transport` be the sole owner of how the idempotency key (`Run.sentKey name`) is placed in
the request (avoiding duplicate `Idempotency-Key` headers). -/
def prepareCall (name : Jobs.KeyName) (transport : Transport)
    (call : Lease.Call Message) : Http.Client.Call :=
  transport.call (call.run.sentKey name none) call.work

end Lanes.Mail
