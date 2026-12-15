/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Outside.Mail
import Lanes.Testing.Mail

/-!
Tests for `Lanes.Mail`, `Lanes.Outside.Mail`, and `Lanes.Testing.Mail`:
- header-injection rejection (`\r`, `\n`, `\0`, control chars, bounds) in `Address` and `Subject`,
- JSON round-trip and `Jobs.Payload.json` encoding for `Message` and `Body`,
- reference HTTP JSON transport (`Transport.httpJson?`) request construction and verdict mapping,
- `Outside.Mail` model runs (delayed delivery, idempotency deduplication across `unknown` + retry,
  permanent rejection, bounded repeated deliveries, unsent-message rejection), and
- in-memory `Testing.Mail.Fake` recording and fault injection.
-/

namespace LanesTests.Mail

open Lanes Lanes.Db Lanes.Http Lanes.Mail Lanes.Model Lanes.Outside

private def mustAddr (s : String) : Address :=
  match Address.parse? s with
  | some a => a
  | none => ⟨"fallback@example.com", by decide⟩

private def mustSubj (s : String) : Subject :=
  match Subject.parse? s with
  | some subj => subj
  | none => ⟨"fallback", by decide⟩

private def sampleTextMsg : Message :=
  { sender := mustAddr "noreply@example.com"
    to := mustAddr "alice@example.com"
    replyTo := none
    subject := mustSubj "Welcome to Lanes"
    body := .text "Hello Alice!" }

private def sampleHtmlMsg : Message :=
  { sender := mustAddr "noreply@example.com"
    to := mustAddr "bob@example.com"
    replyTo := some (mustAddr "support@example.com")
    subject := mustSubj "Reset your password"
    body := .html "Click https://example.com/reset" "<p>Click <a href=\"https://example.com/reset\">here</a></p>" }

private def verdictIsOk : Jobs.Verdict → Bool
  | .ok => true
  | _ => false

private def verdictIsRetry : Jobs.Verdict → Bool
  | .retry _ => true
  | _ => false

private def verdictIsFatal : Jobs.Verdict → Bool
  | .fatal _ => true
  | _ => false

private def mkResp (status : Nat) : Http.Response :=
  { status, headers := [], body := ByteArray.empty }

def tests : List (String × Bool) :=
  let overlongAddr := String.ofList (List.replicate 250 'a') ++ "@b.com"
  let utf8Addr254 := String.ofList (List.replicate 124 'é') ++ "@b.com"
  let utf8Addr255 := String.ofList (List.replicate 124 'é') ++ "a@b.com"
  let overlongSubj := String.ofList (List.replicate 999 'x')
  let addrTests : List (String × Bool) := [
    ("mail: Address accepts standard email", (Address.parse? "alice+tag@sub.example.com").isSome),
    ("mail: Address accepts multibyte UTF-8 at 254 bytes",
      utf8Addr254.utf8ByteSize == 254 && (Address.parse? utf8Addr254).isSome),
    ("mail: Address rejects multibyte UTF-8 at 255 bytes",
      utf8Addr255.utf8ByteSize == 255 && (Address.parse? utf8Addr255).isNone),
    ("mail: Address rejects empty", (Address.parse? "").isNone),
    ("mail: Address rejects missing @", (Address.parse? "alice.example.com").isNone),
    ("mail: Address rejects double @", (Address.parse? "a@b@c.com").isNone),
    ("mail: Address rejects empty local", (Address.parse? "@example.com").isNone),
    ("mail: Address rejects empty domain", (Address.parse? "alice@").isNone),
    ("mail: Address rejects space", (Address.parse? "alice smith@example.com").isNone),
    ("mail: Address rejects CR", (Address.parse? "alice@example.com\rBcc: eve@evil.com").isNone),
    ("mail: Address rejects LF", (Address.parse? "alice@example.com\nBcc: eve@evil.com").isNone),
    ("mail: Address rejects CRLF", (Address.parse? "alice@example.com\r\nBcc: eve@evil.com").isNone),
    ("mail: Address rejects NUL", (Address.parse? "alice@example.com\x00").isNone),
    ("mail: Address rejects DEL", (Address.parse? "alice@example.com\x7f").isNone),
    ("mail: Address rejects Unicode NBSP", (Address.parse? "a\u00A0b@example.com").isNone),
    ("mail: Address rejects C1 control", (Address.parse? "a\u0085b@example.com").isNone),
    ("mail: Address rejects overlong (>254 bytes)", (Address.parse? overlongAddr).isNone)
  ]
  let subjTests : List (String × Bool) := [
    ("mail: Subject accepts UTF-8", (Subject.parse? "Confirm your email — résumé").isSome),
    ("mail: Subject rejects empty", (Subject.parse? "").isNone),
    ("mail: Subject rejects CR", (Subject.parse? "Hi\rBcc: eve@evil.com").isNone),
    ("mail: Subject rejects LF", (Subject.parse? "Hi\nBcc: eve@evil.com").isNone),
    ("mail: Subject rejects CRLF", (Subject.parse? "Hi\r\nBcc: eve@evil.com").isNone),
    ("mail: Subject rejects NUL", (Subject.parse? "Hi\x00there").isNone),
    ("mail: Subject rejects TAB", (Subject.parse? "Hi\tthere").isNone),
    ("mail: Subject rejects overlong (>998)", (Subject.parse? overlongSubj).isNone)
  ]
  let jsonTests : List (String × Bool) := [
    ("mail: text Message JSON round-trip",
      match fromJson? (toJson sampleTextMsg) with | .ok m => m == sampleTextMsg | .error _ => false),
    ("mail: html Message JSON round-trip",
      match fromJson? (toJson sampleHtmlMsg) with | .ok m => m == sampleHtmlMsg | .error _ => false),
    ("mail: Jobs.Payload.json text round-trip",
      Jobs.Payload.json.decode (Jobs.Payload.json.encode sampleTextMsg) == some sampleTextMsg),
    ("mail: Jobs.Payload.json html round-trip",
      Jobs.Payload.json.decode (Jobs.Payload.json.encode sampleHtmlMsg) == some sampleHtmlMsg)
  ]
  let transportTests : List (String × Bool) :=
    let badEndpoint := (Transport.httpJson? { endpoint := "not a url" }).isNone
    let goodCfg : HttpJsonConfig := {
      endpoint := "https://mail.example.com"
      path := ["v1", "send"]
      bearerToken := some ⟨"tok-secret-123"⟩
      idempotencyHeader := "Idempotency-Key"
    }
    let callChecks := match Transport.httpJson? goodCfg with
      | none => false
      | some t =>
        let c := t.call "job-key-42" sampleHtmlMsg
        let bodyStr := String.fromUTF8! c.request.body
        let bodyOk := match Json.parse bodyStr with
          | .ok j => j == sampleHtmlMsg.toWireJson
          | .error _ => false
        c.host == "mail.example.com"
        && c.port == 443
        && c.scheme == .https
        && c.request.method == .post
        && c.request.path == ["v1", "send"]
        && (("Content-Type", "application/json") ∈ c.request.headers)
        && (("Idempotency-Key", "job-key-42") ∈ c.request.headers)
        && (("Authorization", "Bearer tok-secret-123") ∈ c.request.headers)
        && bodyOk
    let noAuthChecks := match Transport.httpJson? { endpoint := "http://127.0.0.1:8025" } with
      | none => false
      | some t =>
        let c := t.call "k1" sampleTextMsg
        c.host == "127.0.0.1" && c.port == 8025 && c.scheme == .http
        && !(c.request.headers.any (·.1 == "Authorization"))
    let customHeaderChecks := match Transport.httpJson? {
        endpoint := "https://mail.example.com"
        idempotencyHeader := "X-Request-Id"
      } with
      | none => false
      | some t =>
        let leaseCall : Lease.Call Message := { run := ⟨1, 0⟩, work := sampleTextMsg }
        let name : Jobs.KeyName := ⟨"mail", by decide⟩
        let expectedKey := leaseCall.run.sentKey name none
        let c := Mail.prepareCall name t leaseCall
        (("X-Request-Id", expectedKey) ∈ c.request.headers)
        && !(c.request.headers.any (fun h => h.1.toLower == "idempotency-key"))
    [
      ("mail: Transport.httpJson? rejects invalid endpoint", badEndpoint),
      ("mail: Transport.httpJson? builds POST with key, bearer, and JSON body", callChecks),
      ("mail: Transport.httpJson? omits Authorization when bearerToken is none", noAuthChecks),
      ("mail: Mail.prepareCall with custom idempotencyHeader adds no duplicate Idempotency-Key",
        customHeaderChecks),
      ("mail: httpVerdict 200 is ok", verdictIsOk (Transport.httpVerdict (mkResp 200))),
      ("mail: httpVerdict 202 is ok", verdictIsOk (Transport.httpVerdict (mkResp 202))),
      ("mail: httpVerdict 408 is retry", verdictIsRetry (Transport.httpVerdict (mkResp 408))),
      ("mail: httpVerdict 429 is retry", verdictIsRetry (Transport.httpVerdict (mkResp 429))),
      ("mail: httpVerdict 500 is retry", verdictIsRetry (Transport.httpVerdict (mkResp 500))),
      ("mail: httpVerdict 503 is retry", verdictIsRetry (Transport.httpVerdict (mkResp 503))),
      ("mail: httpVerdict 400 is fatal", verdictIsFatal (Transport.httpVerdict (mkResp 400))),
      ("mail: httpVerdict 401 is fatal", verdictIsFatal (Transport.httpVerdict (mkResp 401))),
      ("mail: httpVerdict 422 is fatal", verdictIsFatal (Transport.httpVerdict (mkResp 422)))
    ]
  -- Outside.Mail model checks
  let srv := Outside.Mail.server Nat String
  let boundedSrv := Outside.Mail.serverWithRepeats 2 Nat String
  let retryAfterTransientOk := match srv.run [
    .call ⟨0, 1000, ⟨some 5, "reset"⟩⟩,
    .reply 0 (.answer .retryable),
    .call ⟨1, 1000, ⟨some 5, "reset"⟩⟩,
    .reply 1 (.answer .accepted),
    .event (.deliver 0 "reset")
  ] with
    | some st =>
      st.server.slots.length == 1
      && st.server.queued == [(0, "reset")]
      && st.server.delivered == [(0, "reset")]
    | none => false
  let acceptedNoRetryable := (srv.run [
    .call ⟨0, 1000, ⟨some 6, "done"⟩⟩,
    .reply 0 (.answer .accepted),
    .call ⟨1, 1000, ⟨some 6, "done"⟩⟩,
    .reply 1 (.answer .retryable)
  ]).isNone
  let rejectedNoRetryable := (srv.run [
    .call ⟨0, 1000, ⟨some 6, "nope"⟩⟩,
    .reply 0 (.answer .rejected),
    .call ⟨1, 1000, ⟨some 6, "nope"⟩⟩,
    .reply 1 (.answer .retryable)
  ]).isNone
  let retryDedupRun := srv.run [
    .call ⟨0, 1000, ⟨some 7, "welcome"⟩⟩,
    .reply 0 .unknown,
    .call ⟨1, 1000, ⟨some 7, "welcome"⟩⟩,
    .reply 1 (.answer .accepted),
    .event (.deliver 0 "welcome")
  ]
  let retryDedupOk := match retryDedupRun with
    | some st =>
      st.server.slots.length == 1
      && st.server.queued == [(0, "welcome")]
      && st.server.delivered == [(0, "welcome")]
    | none => false
  let deliverThenRejectBlocked := (srv.run [
    .call ⟨0, 1000, ⟨some 8, "silent"⟩⟩,
    .reply 0 .unknown,
    .event (.deliver 0 "silent"),
    .call ⟨1, 1000, ⟨some 8, "silent"⟩⟩,
    .reply 1 (.answer .rejected)
  ]).isNone
  let deliverThenAcceptAllowed := (srv.run [
    .call ⟨0, 1000, ⟨some 8, "silent"⟩⟩,
    .reply 0 .unknown,
    .event (.deliver 0 "silent"),
    .call ⟨1, 1000, ⟨some 8, "silent"⟩⟩,
    .reply 1 (.answer .accepted)
  ]).isSome
  let rejectedNoDeliver := (srv.run [
    .call ⟨0, 1000, ⟨some 9, "bad"⟩⟩,
    .reply 0 (.answer .rejected),
    .event (.deliver 0 "bad")
  ]).isNone
  let unsentNoDeliver := (srv.run [
    .event (.deliver 0 "forged")
  ]).isNone
  let repeatsOk :=
    (boundedSrv.run [
      .call ⟨0, 1000, ⟨some 1, "hi"⟩⟩,
      .reply 0 (.answer .accepted),
      .event (.deliver 0 "hi"),
      .event (.deliver 0 "hi")
    ]).isSome
    &&
    (boundedSrv.run [
      .call ⟨0, 1000, ⟨some 1, "hi"⟩⟩,
      .reply 0 (.answer .accepted),
      .event (.deliver 0 "hi"),
      .event (.deliver 0 "hi"),
      .event (.deliver 0 "hi")
    ]).isNone
  let outsideTests : List (String × Bool) := [
    ("mail: Outside.Mail retryable is nonterminal and retry can accept", retryAfterTransientOk),
    ("mail: Outside.Mail disallows retryable after accepted", acceptedNoRetryable),
    ("mail: Outside.Mail disallows retryable after rejected", rejectedNoRetryable),
    ("mail: Outside.Mail deduplicates retry after unknown reply", retryDedupOk),
    ("mail: Outside.Mail blocks permanent rejection after silent delivery", deliverThenRejectBlocked),
    ("mail: Outside.Mail allows accepted replay after silent delivery", deliverThenAcceptAllowed),
    ("mail: Outside.Mail blocks delivery after permanent rejection", rejectedNoDeliver),
    ("mail: Outside.Mail blocks delivery of unsent message", unsentNoDeliver),
    ("mail: Outside.Mail serverWithRepeats bounds repeated deliveries", repeatsOk)
  ]
  addrTests ++ subjTests ++ jsonTests ++ transportTests ++ outsideTests

private def verdictOfResult : Except Http.Client.Failure Http.Response → Option Jobs.Verdict
  | .ok resp => some (Transport.httpVerdict resp)
  | .error _ => none

def fakeTests : IO (List (String × Bool)) := do
  let fake ← Lanes.Testing.Mail.Fake.new
  fake.queueFaults [.transient 503, .transient 429, .networkFailure, .permanent 400, .accept]
  let r1 ← fake.send "k1" sampleTextMsg
  let r2 ← fake.send "k1" sampleTextMsg
  let r3 ← fake.send "k1" sampleTextMsg
  let r4 ← fake.send "k2" sampleHtmlMsg
  let r5 ← fake.send "k1" sampleTextMsg
  let sent ← fake.sent
  let delivered ← fake.delivered
  fake.clear
  let sentAfterClear ← fake.sent
  let deliveredAfterClear ← fake.delivered
  return [
    ("mail fake: 503 maps to retry", (verdictOfResult r1).map verdictIsRetry == some true),
    ("mail fake: 429 maps to retry", (verdictOfResult r2).map verdictIsRetry == some true),
    ("mail fake: networkFailure maps to Rpc.Reply.unknown",
      Http.Client.Failure.toReply r3 == .unknown),
    ("mail fake: 400 maps to fatal", (verdictOfResult r4).map verdictIsFatal == some true),
    ("mail fake: accept maps to ok", (verdictOfResult r5).map verdictIsOk == some true),
    ("mail fake: records all 5 attempts in order",
      sent.length == 5 && sent.map (·.idempotencyKey) == ["k1", "k1", "k1", "k2", "k1"]),
    ("mail fake: records only the 1 accepted delivery",
      delivered == [⟨"k1", sampleTextMsg⟩]),
    ("mail fake: clear resets sent and delivered",
      sentAfterClear.isEmpty && deliveredAfterClear.isEmpty)
  ]

end LanesTests.Mail
