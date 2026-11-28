# D127. A TLS server, from the same OpenSSL binding

Status: Accepted

An application on one machine, a small VPS or a box at home, had to put a proxy in front of
its server (Caddy, nginx) to be reached over HTTPS: D67 left out a server because a load
balancer or a proxy terminates TLS. That is still the right choice behind a load balancer
(`docs/DEPLOY.md`), but it makes the simplest deployment two programs. So the HTTP server
terminates TLS itself when `ServerConfig.tls` names a certificate and a key (#234). This
replaces D67's "No server".

## The binding

The server's sessions are the client's: OpenSSL's `SSL` over two memory BIOs, fed what arrives
and asked what to send, with the same `feed`, `take`, `read`, `write`, `closed` and `shutdown`
(`native/tls.c`, `Lanes/Lib/Net/IO/Tls.lean`). Two functions are new. `Tls.Identity.load` reads a
certificate chain and its private key from PEM files into an `SSL_CTX`, which every session of
the server shares; `Tls.Session.accept` begins a session with a client. The settings are fixed
in the C, so no application chooses them wrong:

- TLS 1.2 or 1.3. TLS 1.2 offers ECDHE with AES-GCM or ChaCha20-Poly1305 only, Mozilla's
  "intermediate" list without the DHE suites, which would need parameters of their own; TLS 1.3
  OpenSSL's suites, all AEAD.
- ALPN: `http/1.1` when the client offers it. A client that offers protocols but not that one is
  refused with `no_application_protocol`, as RFC 7301 says, rather than served HTTP/1.1 it did
  not ask for. A client that offers none is served.
- One certificate, whatever name the client sends in SNI. Several certificates chosen by SNI
  would be a callback and a table in C; left until an application needs it.
- An encrypted key is refused, as `native/sign.c` refuses one, rather than asked a password for
  on the terminal. Nothing of a key is written anywhere: an error is OpenSSL's reason.
- No client certificates.

## In the server

`Lanes/Web/IO/Transport.lean` is a connection's bytes: the socket's `recv?` and `send`, or the same
contract through a session. `Conn`, the gate, the limits, the protocol a connection switches to
and the stop are unchanged and do not know which a connection has. The handshake is done by the
first reads: a read decrypts what the session has, and while it has nothing reads the socket and
feeds it. So a handshake is under the deadlines of a connection that has not sent a request
(`idle_ms`, then `head_ms`), counts against `connections_max`, and one that fails ends the
connection as a broken socket does; the end of a connection sends what the session has left,
so a refused client gets the alert that says why. A session is used
under a lock, and what it gives is handed to the socket under the same lock, because a
connection that switched protocols reads while it writes. The end of a connection sends
`close_notify` before the socket's own end.

The identity is loaded before the server listens, so a server with a bad file does not start.
Certificates are replaced every 60 to 90 days by tools such as certbot or lego, so
`Server.reloadTls` reads the files again, and `Server.stopOnSignal` does it on SIGHUP, the
signal those tools' hooks send, as nginx takes it. A connection keeps the identity it began
with. A reload that fails throws, or is said on stderr after SIGHUP, and the identity is left as
it was.

## Reach and cost

Reach: a Lanes application can be a single binary on the internet, with nothing in front of it;
behind a TCP load balancer that passes TLS through, the instance can hold the certificate. Cost:
under a hundred lines of C in a file already trusted, and an IO file of about as many, both in
`TRUSTED.md`; no new library, since OpenSSL is linked into every executable already; two names a
newcomer learns, `ServerConfig.tls` and `Server.reloadTls`. A server without `tls` loads and runs
nothing of it: its reads and writes are the socket's, behind one match. Coupling: none outside
the HTTP adapter.

## Not done

Obtaining certificates (ACME), OCSP stapling, several certificates by SNI, client certificates,
HTTP/2, a listener on port 80 that redirects, and an answer in the clear to a client that speaks
HTTP to the TLS port (Go writes a `400`; this server closes). Each is a later decision.

## Checked

`Tests/TlsServer.lean`, with certificates made by `openssl`: the HTTPS client and a client over
`Tls.Session` (several requests on one connection, ALPN, a WebSocket, `close_notify`, the limits
and the gate over TLS), `openssl s_client` (TLS 1.3 and 1.2, ALPN, a suite without AEAD and
TLS 1.1 refused), a request in the clear, an expired certificate and one for another name refused
by the client, start refused on a key that is not the certificate's or is encrypted, and
`reloadTls`; a child process reloaded by SIGHUP and stopped by SIGTERM over TLS. The mutants
named `tls server` in `scripts/mutants.py` each fail a test. Not killed by a test: TLS 1.2 as
the least version, since OpenSSL's default security level refuses TLS 1.1 already; it stays as
the statement of the setting.
