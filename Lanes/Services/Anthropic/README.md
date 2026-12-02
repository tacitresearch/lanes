# Anthropic

Status: **a client with a model checked only against a fake**. Nothing here has run against the
API in CI, which has no key. Its tests are `Tests/Anthropic.lean`.

- **Types**: `Messages.lean`, the body of `POST /v1/messages` (`Request`) and of its reply
  (`Reply`), with JSON that reads back what it writes (`LawfulJson`). A field is named as the
  wire names it.
- **Streams**: `Stream.lean`, a streamed reply's server-sent events folded into the reply, or
  into the error or the cut that ended the stream (`Outcome.ofBody`).
- **Client**: `Client.lean`, `IO/Client.lean`. It sends a request, streamed, with the key in
  `x-api-key` (`call`, `admitted`), reads what came back as an `Answer` (`interpret`), and tries
  again within one attempt when `again` says so (`send`).
- **Model**: `Model.lean`, a call to the service (`Lanes/Outside/Rpc.lean`) that may get any
  answer, each read for what it means for the bill.
- **Jobs**: `Job.lean`, `IO/Job.lean`. A call from an outbox (`Lanes/Db/Jobs.lean`): what a job
  makes of its call (`classify`), and an attempt that writes the reply back before it answers
  (`perform`).
- **Fake**: `Testing.lean`, for an application's tests, which answers as `Fake.script` says.
- **Oracle**: Anthropic's Python SDK reads the same replies and accumulates the same streams
  (`oracles/README.md`, "Anthropic").

## What a request can say

- `model` is any model's name, a string the application sets. The examples use
  `claude-opus-5-5`. Nothing here lists models.
- `system`, `messages`, `max_tokens`, `stop_sequences`, `metadata` and `tools`.
- `temperature` is refused with a `400` on every model from the API version `2026-10-21`, and on
  every version from Claude Opus 4.7, Claude Opus 5.5 among them. It is there for an older model
  on an older version.
- `metadata.user_id` is at most 512 characters, by its type.
- A message is the user's or the assistant's. Its content is a list of blocks: text, a tool's
  use, and a tool's result as text. A system message in the middle of a conversation, images,
  documents, a tool's result as blocks, thinking's settings and the rest of the API are not
  written.

## What a reply is read as

- `id`, `model`, `content`, `stop_reason`, `stop_sequence` and `usage`. Other fields are not
  read.
- A block is text, a tool's use, thinking or redacted thinking when that constructor writes it
  back exactly. Any other block that names a type is kept whole (`Block.other`): a server tool's
  use, a text block with `citations`, a tool's use with a `caller`, a block of a known type whose
  fields do not read. So every block of a reply is written back as it came, a `null` field left
  out (`Block.written`), and an assistant's turn sent back in a tool's loop is not edited.
- `Block.text?` and `Block.toolUse?` read text and a tool's use in either form.
- `stop_reason` is a string, since the service adds reasons.

## What a stream is read as

`fold` reads the events in order (`Outcome`):

- `stopped`, with the reply, once `message_stop` came, and only then (`fold_stopped`).
- `failed`, with the error's type and message, when an `error` event ended the stream. The
  service sends one where it would answer a `529` before the stream began.
- `cut`, with what had come of the reply, when the events ran out first. A block whose input had
  begun to come is the block as it started.
- Malformed (`.error`) when events come out of order (a delta or a stop after its block's stop,
  a block started before the last one stopped, a `message_stop` with a block not stopped), a
  delta names no block or is one its block does not take, or JSON does not read.

A delta adds to its block, as a constructor or kept whole: text to text, thinking and its
signature to thinking, a citation to text (which makes it a block kept whole), and pieces of
JSON to a tool's or a server tool's input, read whole at the block's stop. An input that does not
read as JSON, as one cut at `max_tokens`, is kept as the string that came. `ping`, whatever its
data, a delta of a type this file does not name, and an event of another type are passed over.
The counts of a `message_delta` are totals: each one given replaces the last, and one with no
`usage` keeps them.

The fold reads a whole body: tokens are not shown as they arrive.

## What an answer means

`send` hands back why a request was not sent (`Unsent`: `max_tokens` or the body past its bound,
or a `temperature` the account's version refuses), the last `Answer`, or `none` when there was
none: by the deadline, from a connection that failed or ended early, or within
`responseBytes_max`. A connection refused, which sent nothing, is not told apart from a deadline.

| Response | `Answer` | Tried again within the attempt | The model reads |
| --- | --- | --- | --- |
| `200`, a stream | `streamed`, its `Outcome` | no | a whole reply, or uncertain |
| `200`, a stream that does not read | `unreadable` | no | uncertain |
| `429`, `529` | `limited`, with the `retry-after` | yes, not before the `retry-after` | unbilled |
| `429` of a spent limit | `spent` | no | unbilled |
| other `4xx` (`402`'s `billing_error` among them) but `408`, `409` | `refused`, with the error's type | no | unbilled |
| `408`, `409`, `5xx` | `failing` | yes | uncertain |
| any other status | `unreadable` | no | uncertain |
| none | `none` | no | unknown |

- `x-should-retry: false` on a limit or a failure means no try again; the service's other
  answers are read as the table says, whatever the header.
- A try again waits the backoff (`backoff_ms`, doubling to `backoff_max_ms`, half of it chosen
  at random) or the `retry-after`, whichever is longer, and is made only if the wait ends before
  the attempt's deadline. So a `retry-after` past the deadline is the answer at once. A
  `retry-after-ms` is read before a `retry-after`, and either only in whole numbers.
- It tries again at most `retries_max` times (`again_bounded`), only after a limit or a failure
  (`again_retryable`), and never after a stream, whole, failed or cut, which may have cost tokens
  (`again_stream`). A failure may itself have been billed, so a `5xx` tried again may be billed
  twice.
- An application's `classify` decides what a job does with the answer. A cut or failed stream,
  `failing` and `none` may be worth another attempt, each billed again; a `refused` or a `spent`
  is not.

## Bounds

`Config` bounds every quantity: a request's `max_tokens` (`maxTokens_max`) and its body's bytes
(`requestBytes_max`), past which nothing is sent; a response's bytes, its stream included
(`responseBytes_max`), past which there is no answer; and the tries again (`retries_max`). The
attempt's deadline bounds the time.

## Keys and billing

- The key is a `Secret`: it shows as `<secret>` and the adapter logs nothing.
- The API takes no idempotency key. A request sent again is a call of its own, billed again,
  and an answer lost may have been processed and billed. The model reads what each answer means
  for the bill (`Read`): a whole reply was billed; a limit and a refusal are assumed not; the
  rest may have been. An answer tried again is never a whole reply (`Answer.read_retryable`).

## A call from an outbox

A job of `Lanes/Db/Jobs.lean` whose work is a prompt calls the model through `Anthropic.perform`,
the worker's `perform`, and the worker reads its answer with `Anthropic.classify`:

| What came of the call | The job |
| --- | --- |
| a whole reply | done (`classify_ok`), after the reply is written back |
| a whole reply not written back within `record_ms` | tried again (`classify_unrecorded`) |
| a stream failed or cut, a limit or a failure the client gave up on, a body that does not read, no answer | tried again after the job's backoff |
| a refusal, a spent limit, a request not sent | failed, the status and the error's type in its note (`classify_fatal`) |

- A spent limit, a `401`, a `403` and a `404` (a revoked key, a model's name wrong) are the
  account's or the configuration's: each fails every job it reaches, and those jobs are enqueued
  again by hand once it is mended.

- The reply is written back by the application's own transaction, `record`, keyed by the job's
  run (`Jobs.Run`: the job and the run's number, a new one each time a recurring job runs),
  within `record_ms` of the attempt's deadline, which `send` leaves free. A reply that `record`
  did not commit in time is `unrecorded`, and the job is tried again. The transaction keeps the
  first reply under a run and answers a repeat as written, so that a reply written and then lost
  to a crash before the job's verdict is recorded is not written twice (rule 1.5).
- Each attempt is a call of its own, billed again: the API takes no key of a request. Its
  `metadata` takes only an end user's id (`user_id`), which is not the job's to fill, so the job's
  id is not sent.
- `Tests/Anthropic.lean` runs such a job kind on the store in memory against the fake: a summary
  per prompt, written back under its job's run.
