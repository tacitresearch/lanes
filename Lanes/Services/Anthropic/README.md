# Anthropic

Status: **types only**, for now: no call, no handler and no model of the service. Nothing here
has run against the API. Its tests are `Tests/Anthropic.lean`.

- **Types**: `Messages.lean`, the body of `POST /v1/messages` (`Request`) and of its reply
  (`Reply`), with JSON that reads back what it writes (`LawfulJson`). A field is named as the
  wire names it.
- **Oracle**: Anthropic's Python SDK reads the same replies (`oracles/README.md`, "Anthropic").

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
