# Anthropic

Status: **client only**, and only its types and its reader of streams so far. Nothing here has run against the API. Its
tests are `Tests/Anthropic.lean`.

- **Types**: `Messages.lean`, the body of `POST /v1/messages` (`Request`) and of its reply
  (`Reply`), with JSON that reads back what it writes (`LawfulJson`). A field is named as the
  wire names it.
- **Streams**: `Stream.lean`, a streamed reply's server-sent events folded into the reply, or
  into the error or the cut that ended the stream (`Outcome.ofBody`).
- **Oracle**: Anthropic's Python SDK reads the same replies and accumulates the same streams
  (`oracles/README.md`, "Anthropic").

## What a request can say

- `model` is any model's name, a string the application sets. The examples use
  `claude-opus-5-5`. Nothing here lists models.
- `system`, `messages`, `max_tokens`, `stop_sequences`, `metadata` and `tools`.
- `temperature` is there for an API version before `2026-10-21`: on `2026-10-21` and later the
  service answers a request that has it with a `400`, on every model.
- A message's content is a list of blocks: text, a tool's use, and a tool's result as text.
  Images, documents, thinking's settings and the rest of the API are not written.

## What a reply is read as

- `id`, `model`, `content`, `stop_reason`, `stop_sequence` and `usage`. Other fields are not
  read.
- A block is text, a tool's use, thinking, redacted thinking, or a block of another type kept
  whole (`Block.other`), such as a server tool's use. A thinking block is sent back unchanged in
  the turn after a tool's use, and a block kept whole is written back as it came
  (`Block.toJson_other`).
- `stop_reason` is a string, since the service adds reasons.

## What a stream is read as

`fold` reads the events in order (`Outcome`):

- `stopped`, with the reply, once `message_stop` came, and only then (`fold_stopped`).
- `failed`, with the error's type and message, when an `error` event ended the stream. The
  service sends one where it would answer a `529` before the stream began.
- `cut`, with what had come of the reply, when the events ran out first. A block whose input had
  begun to come is the block as it started.
- Malformed (`.error`) when events come out of order, a delta names no block, or JSON does not
  read.

A delta adds to its block: text to text, thinking and its signature to thinking, pieces of JSON
to a tool's input, read whole at the block's stop. A delta its block does not take, a
`citations_delta`, `ping` and an event of another type are passed over. The counts of a
`message_delta` are totals: each one given replaces the last.
