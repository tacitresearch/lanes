"""Anthropic's Python SDK as the reference for `Tests/Oracle/Anthropic.lean`: how it reads the
body of a Messages API reply.

Reads the cases `lanesOracle` writes, one JSON object per line ({"id", "op", "in": hex}), and
answers one per line ({"id", "ok", "out"}). Ops: reply, request.

For reply, the input is the body of a reply. It is read with `Message.model_validate_json` in
strict mode, and the answer is what was read: the id, the model, the stop reason and sequence,
the four counts of tokens, and each block as its type and fields. A body the SDK refuses has no
answer.

For request, the input is the body of a request ours wrote. The answer is whether the SDK's
`MessageCreateParamsNonStreaming` takes it, validated in strict mode.
"""

import json
import sys

import pydantic
from anthropic.types import Message
from anthropic.types.message_create_params import MessageCreateParamsNonStreaming

REQUEST = pydantic.TypeAdapter(MessageCreateParamsNonStreaming)


def block(b):
    if b.type == "text":
        return ["text", b.text]
    if b.type == "tool_use":
        return ["tool_use", b.id, b.name, b.input]
    if b.type == "thinking":
        return ["thinking", b.thinking, b.signature]
    if b.type == "redacted_thinking":
        return ["redacted_thinking", b.data]
    return [b.type]


def summary(m):
    u = m.usage
    return {"id": m.id, "model": m.model, "stop_reason": m.stop_reason,
            "stop_sequence": m.stop_sequence, "input_tokens": u.input_tokens,
            "output_tokens": u.output_tokens,
            "cache_creation_input_tokens": u.cache_creation_input_tokens,
            "cache_read_input_tokens": u.cache_read_input_tokens,
            "blocks": [block(b) for b in m.content]}


def reply(text):
    try:
        return True, summary(Message.model_validate_json(text, strict=True))
    except pydantic.ValidationError:
        return False, None


def request(text):
    try:
        REQUEST.validate_json(text, strict=True)
        return True, True
    except pydantic.ValidationError:
        return True, False


def main():
    out = sys.stdout
    with open(sys.argv[1], encoding="utf-8") as cases:
        for line in cases:
            if not line.strip():
                continue
            c = json.loads(line)
            if c["op"] not in ("reply", "request"):
                raise SystemExit("unknown op " + c["op"])
            run = reply if c["op"] == "reply" else request
            ok, answer = run(bytes.fromhex(c["in"]).decode("utf-8"))
            row = {"id": c["id"], "ok": ok}
            if ok:
                row["out"] = answer
            out.write(json.dumps(row, ensure_ascii=False) + "\n")


main()
