/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Anthropic.Stream

/-!
# A call to the Messages API, and what its answer says

`POST /v1/messages` on `api.anthropic.com`, the key in `x-api-key`, the API's version in
`anthropic-version`, and the request as JSON with `"stream": true`, so that a long answer is a
stream of events and not one wait (`call`). A request past a bound of `Config` is not sent
(`admitted`).

What came back is an `Answer` (`interpret`): the stream's outcome, after a `200`; a `429` or a
`529`, worth another try after the `retry-after` the service names; a `429` of a spent limit, a
`400`, a `401`, a `403` and every other `4xx` but `408` and `409`, refused for good; a `408`, a
`409` and a `5xx`, worth a few more tries; and anything else, unreadable. An
`x-should-retry: false` takes the worth of another try from a limit or a failure.

`again` decides, from the answer and the tries made so far, whether to try again within one
attempt and after how long: only after a limit or a failure the service did not mark
`x-should-retry: false` (`again_retryable`), never after a stream, which may have cost tokens
(`again_stream`), at most `retries_max` times (`again_bounded`), and never sooner than the
`retry-after` the service named (`again_after`).
-/

@[expose] public section

namespace Lanes.Anthropic

open Lanes.Http

structure Account where
  key : Secret
  host : String := "api.anthropic.com"
  port : UInt16 := 443
  scheme : Client.Scheme := .https
  /-- The `anthropic-version` header: the API's behaviour the client is written against. -/
  version : String := "2026-10-21"
  deriving DecidableEq, Repr

/-- Every limit is explicit (rule 2.6). -/
structure Config where
  /-- A request's `max_tokens` above this is not sent. -/
  maxTokens_max : Nat := 128000
  /-- A request whose body is longer is not sent. -/
  requestBytes_max : Nat := 4194304
  /-- A response longer than this, its stream of events included, is no answer. A stream takes
  some hundred bytes an event, and `maxTokens_max` tokens may take as many events. -/
  responseBytes_max : Nat := 67108864
  /-- Tries after the first, within one attempt, after a `408`, a `409`, a `429`, a `529` or a
  `5xx`. -/
  retries_max : Nat := 3
  /-- The wait before the first try again; it doubles after each, up to `backoff_max_ms`. -/
  backoff_ms : Nat := 1000
  backoff_max_ms : Nat := 30000
  deriving DecidableEq, Repr

def path : List String := ["v1", "messages"]

def body (r : Request) : ByteArray := (Json.compress (toJson { r with stream := some true })).toUTF8

/-- The request, streamed, with the key and the version in their headers. -/
def call (a : Account) (r : Request) : Client.Call :=
  { host := a.host, port := a.port, scheme := a.scheme
    request :=
      { method := .post, path
        headers := [("x-api-key", a.key.reveal), ("anthropic-version", a.version),
          ("content-type", "application/json"), ("accept", "text/event-stream")]
        body := body r } }

/-- Why a request is not sent. -/
inductive Unsent where
  | maxTokens (max_tokens : Nat)
  | requestBytes (bytes : Nat)
  /-- A `temperature` on the API version `2026-10-21` or later, which refuses it. -/
  | temperature
  deriving DecidableEq, Repr

/-- The call, or why it is not sent: `max_tokens` or the body past its bound, or a
`temperature` the account's version refuses. -/
def admitted (cfg : Config) (a : Account) (r : Request) : Except Unsent Client.Call :=
  let c := call a r
  if cfg.maxTokens_max < r.max_tokens then .error (.maxTokens r.max_tokens)
  else if cfg.requestBytes_max < c.request.body.size then .error (.requestBytes c.request.body.size)
  else if r.temperature.isSome && decide ("2026-10-21" ≤ a.version) then .error .temperature
  else .ok c

inductive Answer where
  /-- A `200`: the stream, folded. -/
  | streamed (outcome : Outcome)
  /-- A `429` or a `529`: too many requests, or the service overloaded, with the wait the
  service named in `retry-after-ms` or `retry-after`, and `false` when it said
  `x-should-retry: false`. -/
  | limited (status : Nat) (retryAfter_ms : Option Nat) (retry : Bool)
  /-- A `429` whose error is `enforced_spend_limit_reached`: none succeeds until the limit is
  raised. -/
  | spent
  /-- A `4xx` but `408`, `409` and `429`, with the error's type: this request will not succeed. -/
  | refused (status : Nat) (type : String)
  /-- A `408`, a `409` or a `5xx`, and `false` when the service said `x-should-retry: false`.
  It may have been billed. -/
  | failing (status : Nat) (retry : Bool)
  /-- A `200` whose stream is malformed, or another status, with why. -/
  | unreadable (status : Nat) (why : String)
  deriving DecidableEq, Repr

def errorJson? (r : Response) : Option Json :=
  ((String.fromUTF8? r.body).bind fun s => (Json.parse s).toOption).map (·.getObjValD "error")

/-- The service's `retry-after-ms`, or else its `retry-after` in whole seconds. -/
def retryAfter_ms? (r : Response) : Option Nat :=
  ((r.header? "retry-after-ms").bind decimal?).or
    (((r.header? "retry-after").bind decimal?).map (· * 1000))

def interpret (r : Response) : Answer :=
  let error := errorJson? r
  let type := ((error.map (·.getObjValD "type")).bind fun t => t.getStr?.toOption).getD ""
  let code := ((error.map fun e => (e.getObjValD "details").getObjValD "error_code").bind
    fun c => c.getStr?.toOption).getD ""
  let retry := r.header? "x-should-retry" != some "false"
  if r.status = 200 then
    match (String.fromUTF8? r.body).map Outcome.ofBody with
    | some (.ok outcome) => .streamed outcome
    | some (.error why) => .unreadable 200 why
    | none => .unreadable 200 "a body that is not UTF-8"
  else if r.status = 429 then
    if code = "enforced_spend_limit_reached" then .spent else .limited 429 (retryAfter_ms? r) retry
  else if r.status = 529 then .limited 529 (retryAfter_ms? r) retry
  else if r.status = 408 ∨ r.status = 409 then .failing r.status retry
  else if 400 ≤ r.status ∧ r.status < 500 then .refused r.status type
  else if 500 ≤ r.status ∧ r.status < 600 then .failing r.status retry
  else .unreadable r.status "a status the API does not answer with"

/-- Whether an answer is worth another try: a limit or a failure not marked
`x-should-retry: false`. -/
def Answer.retryable : Answer → Bool
  | .limited _ _ retry => retry
  | .failing _ retry => retry
  | .streamed _ => false
  | .spent => false
  | .refused .. => false
  | .unreadable .. => false

/-- The wait before try `retry + 1`, which waits at least `jitter`-chosen half of the backoff. -/
def wait_ms (cfg : Config) (retry jitter : Nat) : Answer → Option Nat
  | .limited _ after true => some (max (after.getD 0) (Db.Retry.backoff_ms cfg.backoff_ms cfg.backoff_max_ms retry jitter))
  | .limited _ _ false => none
  | .failing _ true => some (Db.Retry.backoff_ms cfg.backoff_ms cfg.backoff_max_ms retry jitter)
  | .failing _ false => none
  | .streamed _ => none
  | .spent => none
  | .refused .. => none
  | .unreadable .. => none

/-- Whether to try again after `answer`, the `retry`-th try again being next, with `left_ms`
before the attempt's deadline: the wait, if the try fits before it. -/
def again (cfg : Config) (retry jitter left_ms : Nat) (answer : Answer) : Option Nat :=
  if retry < cfg.retries_max then
    (wait_ms cfg retry jitter answer).bind fun w => if w < left_ms then some w else none
  else none

theorem again_bounded {cfg : Config} {retry jitter left_ms : Nat} {answer : Answer} {w : Nat}
    (h : again cfg retry jitter left_ms answer = some w) : retry < cfg.retries_max := by
  unfold again at h
  split at h
  · assumption
  · cases h

theorem again_retryable {cfg : Config} {retry jitter left_ms : Nat} {answer : Answer} {w : Nat}
    (h : again cfg retry jitter left_ms answer = some w) : answer.retryable = true := by
  unfold again at h
  split at h
  · cases answer with
    | limited s a r => cases r <;> simp_all [wait_ms, Answer.retryable]
    | failing s r => cases r <;> simp_all [wait_ms, Answer.retryable]
    | _ => simp_all [wait_ms]
  · cases h

/-- A stream, whole, failed or cut, is never tried again: it may have cost tokens. -/
theorem again_stream (cfg : Config) (retry jitter left_ms : Nat) (o : Outcome) :
    again cfg retry jitter left_ms (.streamed o) = none := by
  simp [again, wait_ms]

theorem again_after {cfg : Config} {retry jitter left_ms status after w : Nat}
    (h : again cfg retry jitter left_ms (.limited status (some after) true) = some w) :
    after ≤ w ∧ w < left_ms := by
  unfold again at h
  split at h
  · simp only [wait_ms, Option.getD_some, Option.bind_some] at h
    split at h
    · cases h; exact ⟨Nat.le_max_left .., by assumption⟩
    · cases h
  · cases h

end Lanes.Anthropic
