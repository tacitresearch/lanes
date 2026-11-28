"""Messages as Python's `email` package reads them, for `Tests/Oracle/Message.lean`.

Reads the cases `lanesOracle` writes, one JSON object per line ({"id", "op", "in": hex}), and
answers one per line ({"id", "ok", "out"}). Op: read. The input is a JSON object whose `wire` is
a message as `Lanes.Mail.Message.bytes` wrote it; the rest is what it was written from, which
this program does not read. `message_from_bytes` with the default policy reads the wire, and the
answer is what a mail reader would show: each mailbox of From, To and Cc as its name and
address, the subject, the text and HTML bodies (`get_body`, `get_content`), and the name of
every defect the parser registered, on the message or a part.

The `email` package is the standard library's, so the reference is the Python that made the
environment, and the program refuses any but Python `VERSION`. Before 3.13 the parser keeps the
folding space between two adjacent encoded words of a display name, which RFC 2047 (section 6.2)
says to drop; `Lanes.Mail.Message.bytes` folds a long name between encoded words.
"""

import email
import email.policy
import json
import sys

VERSION = (3, 13)
if sys.version_info[:2] != VERSION:
    WANTED = ".".join(map(str, VERSION))
    raise SystemExit(f"Python {sys.version.split()[0]} is not Python {WANTED}: make the "
                     f"environment with it, as LANES_PYTHON=python{WANTED} lake exe lanesOracle")


def mailboxes(msg, name):
    field = msg[name]
    if field is None:
        return []
    return [[a.display_name, a.addr_spec] for a in field.addresses]


def body(msg, kind):
    part = msg.get_body(preferencelist=(kind,))
    return None if part is None else part.get_content()


def defects(msg):
    found = [type(d).__name__ for d in msg.defects]
    for part in msg.walk():
        if part is not msg:
            found += [type(d).__name__ for d in part.defects]
    for name in ("From", "To", "Cc", "Subject"):
        field = msg[name]
        if field is not None:
            found += [type(d).__name__ for d in field.defects]
    return found


def answer(op, data):
    if op != "read":
        raise ValueError("unknown op " + op)
    wire = json.loads(data.decode("utf-8"))["wire"].encode("ascii")
    msg = email.message_from_bytes(wire, policy=email.policy.default)
    return {
        "from": mailboxes(msg, "From"),
        "to": mailboxes(msg, "To"),
        "cc": mailboxes(msg, "Cc"),
        "subject": str(msg["Subject"]),
        "text": body(msg, "plain"),
        "html": body(msg, "html"),
        "defects": defects(msg),
    }


def main():
    out = sys.stdout
    with open(sys.argv[1], encoding="utf-8") as cases:
        for line in cases:
            if not line.strip():
                continue
            c = json.loads(line)
            try:
                result = {"id": c["id"], "ok": True, "out": answer(c["op"], bytes.fromhex(c["in"]))}
            except SystemExit:
                raise
            except Exception:  # pylint: disable=broad-except
                result = {"id": c["id"], "ok": False}
            out.write(json.dumps(result) + "\n")


main()
