"""An SMTP server for `Tests/Smtp.lean`'s live test: aiosmtpd, for one session.

Arguments: the port, the mode, the server's certificate and key. Modes: `starttls`, `STARTTLS`
required before anything else, then AUTH PLAIN or LOGIN over it (port 587's way);
`starttls-login`, the same offering LOGIN only; `implicit`, TLS from the first byte (port 465's
way), with AUTH; `none`, no TLS and no AUTH. One user, `lanes`, whose password is
`not-a-secret`. The handler refuses the recipient `refused@example.org` with a 550.

It prints `ready` once it listens, takes one session, and when the session ends prints one JSON
line: the envelope, the message as it read it after the line `.` (hex), and the session's lines,
`C: ` for what it read from the client, `S: ` for each line of its replies, and `TLS` where the
handshake went.
"""

import asyncio
import json
import ssl
import sys
import threading

from aiosmtpd.controller import Controller
from aiosmtpd.smtp import SMTP, AuthResult, LoginPassword

USER, PASSWORD = b"lanes", b"not-a-secret"

lines = []
result = {}
ended = threading.Event()

_readuntil = asyncio.StreamReader.readuntil


async def readuntil(self, separator=b"\n"):
    line = await _readuntil(self, separator)
    lines.append("C: " + line.rstrip(b"\r\n").decode("latin-1"))
    return line


asyncio.StreamReader.readuntil = readuntil


sessions = []


class Recording(SMTP):
    """Records the second session: the first is the controller's own, which checks that the
    server answers and sends nothing."""

    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        sessions.append(self)
        self.recorded = len(sessions) == 2

    async def push(self, status):
        text = status if isinstance(status, str) else status.decode("latin-1")
        if self.recorded:
            lines.append("S: " + text)
        await super().push(status)
        if self.recorded and text.startswith("220 ") and lines[-2:-1] == ["C: STARTTLS"]:
            lines.append("TLS")

    def connection_lost(self, error):
        super().connection_lost(error)
        if self.recorded:
            ended.set()


class Handler:
    async def handle_RCPT(self, server, session, envelope, address, rcpt_options):
        if address == "refused@example.org":
            return "550 5.1.1 No such user"
        envelope.rcpt_tos.append(address)
        return "250 2.1.5 OK"

    async def handle_DATA(self, server, session, envelope):
        result["mail_from"] = envelope.mail_from
        result["rcpt_tos"] = envelope.rcpt_tos
        result["content"] = envelope.original_content.hex()
        return "250 2.0.0 OK queued as LANES1"


def authenticate(server, session, envelope, mechanism, auth_data):
    ok = isinstance(auth_data, LoginPassword) and auth_data.login == USER \
        and auth_data.password == PASSWORD
    return AuthResult(success=ok)


class Live(Controller):
    def __init__(self, mode, context, **kwargs):
        self.mode = mode
        self.context = context
        super().__init__(Handler(), **kwargs)

    def factory(self):
        if self.mode == "none":
            return Recording(self.handler, hostname="smtp.lanes.test")
        exclude = ["PLAIN"] if self.mode == "starttls-login" else []
        starttls = self.mode != "implicit"
        # Under implicit TLS aiosmtpd does not see that the connection is secure, and would
        # not offer AUTH if it had to be.
        return Recording(self.handler, tls_context=self.context if starttls else None,
                         require_starttls=starttls, authenticator=authenticate,
                         auth_require_tls=starttls, auth_exclude_mechanism=exclude,
                         hostname="smtp.lanes.test")


def main():
    port, mode, cert, key = int(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4]
    context = ssl.create_default_context(ssl.Purpose.CLIENT_AUTH)
    context.load_cert_chain(cert, key)
    if mode == "implicit":
        lines.append("TLS")
    live = Live(mode, context, hostname="127.0.0.1", port=port,
                ssl_context=context if mode == "implicit" else None)
    live.start()
    print("ready", flush=True)
    ended.wait(30)
    live.stop()
    result["lines"] = lines
    print(json.dumps(result), flush=True)


main()
