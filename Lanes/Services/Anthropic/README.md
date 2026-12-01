# Anthropic

Status: **client only**, and only its types so far. Nothing here has run against the API. Its
tests are `Tests/Anthropic.lean`.

- **Types**: `Messages.lean`, the body of `POST /v1/messages` (`Request`) and of its reply
  (`Reply`), with JSON that reads back what it writes (`LawfulJson`). A field is named as the
  wire names it.
- **Oracle**: Anthropic's Python SDK reads the same replies (`oracles/README.md`, "Anthropic").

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
