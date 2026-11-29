# Trusted code

Everything Lanes asks you to trust rather than proves is listed here (rule 5.5). A property of
an application is only as strong as this list. Keep it short, and add an entry in the same
change that adds trusted code.

## Trusted by every Lean program

The Lean kernel, compiler and runtime, `Std.Async`, `Std.Sync`, `Std.Net`, libuv, the C
toolchain, the operating system and the hardware.

## Trusted in Lanes

Lanes uses one cryptography library: the OpenSSL that Lean's toolchain ships and links into
every executable. TLS, the signature check, the signing key and the C below bind it. No other
library is installed to build or run an application.

Each entry names its files with their line counts, then says:

- **Does:** what the code performs.
- **Trusted:** what a reader takes on trust. An entry without this line is trusted to do what
  **Does** says.
- **Decided elsewhere:** the pure modules that make the decisions the code performs. Their
  theorems are in `docs/CLAIMS.md`.
- **Checked by:** the test files, and the groups of mutants in `scripts/mutants.py` that those
  tests kill.
- **Not tested:** the gaps.

`lanes lint` fails when a file does not have the line count given here (rule `trusted-size`),
so trusted code cannot grow without this file changing. The counts are written by
`lake exe lanes lint --fix`, never by hand.

### The runtime shell

`Lanes/Runtime/IO/Shell.lean`, 700 lines

- **Does:** It runs the actors on worker threads. It performs each transition of the
  scheduler's model (`Sched.Step`) by calling the decision that the transition applies, under
  the lock that makes it atomic. One thread keeps the agenda of timers, and a watchdog thread
  looks for steps that run past `stepLimitMs`.
- **Trusted:**
  - It performs the model's transitions as the model states them, and hands each output on as
    the step gave it.
  - `stop` ends the workers once every input taken has reached its actor, and leaves no caller
    waiting.
  - A step that stops its actor finds no message to it waiting to be pushed, as the model
    asks. A step that sends holds a shared lock (`Std.BaseSharedMutex`) from before its
    write-back to its last push, and a step that stops its actor holds that lock alone.
  - Beyond the model: a worker keeps the state it steps between the steps of one turn, and
    writes it back when it lets go of the actor. No thread reads the state of an actor held.
  - Beyond the model: an actor let go of at rest (`Actor.fresh`) leaves the table. Its next
    message starts it from `init`, which gives the same state (`Actor.fresh_recover`). With
    `record` on, every actor is kept.
  - The agenda is trusted for timeliness only. A timer cancelled or armed again is dropped
    when taken (`Slot.take`).
  - A step that sends past `mailCapacity` is handed to `onOverflow`. A step that runs past
    `stepLimitMs` is handed to `onStuck`, once. Each default reports it and ends the process
    with status 75, the model's restart (`Sched.Step.restart`). Trusted: that the process
    ends.
  - A step's start is noted before the step function runs and cleared after it returns.
  - Each step is run with the moment recorded for it. The moment is the wall clock read at the
    start plus the monotonic clock since, and a seed from the worker's SplitMix64 generator,
    seeded from `IO.getRandomBytes`.
  - With `record`, one mutex covers recording and pushing an input, and writing back and
    recording a step. So the record is in the order they happened.
  - `Runtime.hasRecovered` and `Runtime.depth` read and change nothing.
- **Decided elsewhere:** `Lanes/Runtime/Sched.lean`, proved in `Lanes/Runtime/SchedSound.lean`.
- **Checked by:** `Tests/Runtime.lean`, `Tests/Sched.lean`, `Tests/Release.lean`,
  `Tests/Scale.lean`, `Tests/Web.lean`.

### The HTTP adapter's IO

`Lanes/Web/IO/Server.lean`, 942 lines

- **Does:** It accepts connections on `Std.Net`. For each, it tells the connection's
  `Http.Conn` what happened, one event at a time, and does the actions it answers, in order. It
  puts each request before the gate and hands what the gate admits to the runtime. One loop
  (`serveOn`) serves both `serve` and `serveFronted`.
- **Trusted:**
  - *Connections.* Each event is reported when it happened and only then. The actions are done
    as asked and in order. `Std.Net` and libuv do what they say.
  - *Deadlines.* One thread looks at every connection's next deadline each `tick_ms`. So a
    deadline is acted on up to `tick_ms` late.
  - *Lanes.* With `ServerConfig.ioThreads` above zero (four by default), each connection's loop
    runs on one of that many threads. A lane runs what is posted to it, in order, and ends
    once the server is down. On libuv's thread the continuations of reads and writes only
    post, and never call libuv.
  - *Prepare.* `Bridge.prepare` is applied to every request before it has an id or enters the
    runtime. So what it removes (a password, a cookie) never enters the system.
  - *The gate.* The table of waiters and the gate's state are in one mutex. Under it the server
    does what `Gate.step` decides on each arrival, each response and each passed deadline. It
    holds the mutex until the runtime has taken or refused an input. When the inbox refuses, it
    answers `503` with the gate's state as it was. Each answer goes to the connection and
    number its waiter was made for.
  - *Decoding.* The runtime decodes an admitted request as the gate did. Both call the same
    `decode`.
  - *Ids.* Ids come from `Http.Waiting` and start at 0 in each process. A restart starts the
    system afresh, so no id it holds is from before.
  - *Reads.* A request the application's `view` names (`Http.View`) is never handed to the
    runtime as an input. It is answered from a peek of the actors its view names, and of every
    started actor that its view's `every` holds of.
  - *`arrive`.* It runs before `prepare`, for at most `ServerConfig.arriving_max` requests at
    once (64). One more is answered `503`, and one that throws `500`. Requests of one
    connection may then enter in another order than they were read.
  - *Streams* (`ServerConfig.streams`). Each answer goes to the piece or pull it was asked
    under. The tag is the head's id. `sent` is told only once every write before it has ended.
  - *Upgrades* (`Http.Upgrade`). The connection is registered under the head's id before the
    runtime's next output is read. A push goes to the connection of its id and no other. The
    protocol's machine is told each event when it happens. With no `upgrade` the table of
    registrations is never looked at.
  - *Stopping.* `stop` answers the requests in flight `503` and returns once every connection
    has closed. `stopOnSignal` does what `Http.Shutdown.step` answers.
  - *TLS* (`ServerConfig.tls`). The identity is loaded before the server listens.
    `Server.reloadTls`, which `stopOnSignal` calls at SIGHUP, loads it again for later
    connections, and keeps the old one when the load throws. A failure's reason, written to
    stderr, is OpenSSL's and holds no key. Without `tls` nothing of TLS is loaded or called.
- **Decided elsewhere:** `Lanes/Web/Http/Conn.lean`, `Lanes/Web/Http/Gate.lean`,
  `Lanes/Web/Http/Waiting.lean`, `Lanes/Web/Http/Compress.lean`,
  `Lanes/Web/Http/Shutdown.lean`, `Lanes/Web/Http/WebSocketSession.lean`.
- **Checked by:** `Tests/Web.lean`, `Tests/TlsServer.lean`, `Tests/WebSocket.lean` (with
  `oracles/websockets/live.py` when its environment is there), `Tests/Ops.lean`,
  `Tests/Reads.lean`, `Tests/Fronted.lean`, `Tests/OAuth.lean`. Mutants: `tls server`, and
  two single mutants (a request admitted as it came, past `arrive`; a connection read only
  while it reads requests).

### Waiting for a stop signal

`Lanes/Runtime/IO/Signal.lean`, 55 lines

- **Does:** `awaitStopSignal` waits, through `Std.Async`'s waiters, for SIGTERM, SIGINT or the
  end of the action it was given. Then it stops both waiters, so the signals have their
  default actions again and a second one ends the process. `Runtime.stopOnSignal` calls
  `Runtime.stop` at a signal.
- **Checked by:** `Tests/Signal.lean`, `Tests/Ops.lean`.

### Writing log lines

`Lanes/Runtime/IO/Log.lean`, 77 lines

- **Does:** It reads the wall clock, and writes a line to standard error or hands it to the
  configured function. A write that fails is dropped. A logger writes a record only at or
  above its level.
- **Trusted:** A line is written whole, with its newline. The clock read is the wall clock.
- **Decided elsewhere:** `Lanes/Lib/Log.lean`.
- **Checked by:** `Tests/Log.lean`, `Tests/Ops.lean`.

### What the server tells its operators

`Lanes/Web/IO/Ops.lean`, 114 lines

- **Does:** It keeps the server's counts in one reference, and reads the monotonic clock around
  each request. It reads the wall clock and eight random bytes for a log line and a new
  request id. It answers an operator's request with what `Ops.answer` gives. It counts a
  request the connection refuses by its status, and logs it. For the metrics page it runs
  `OpsConfig.metrics` and renders what it reads after the server's own counts.
- **Trusted:** `front` answers an operator's request without handing it on. It hands every
  other request on unchanged. With nothing configured it returns what it was given, so a
  system is the same with observability on as off.
- **Decided elsewhere:** `Lanes/Web/Http/Ops.lean`, `Lanes/Lib/Metrics.lean`.
- **Checked by:** `Tests/Ops.lean`. Mutants: `ops`.

### The clock adapter's handler

`Lanes/Outside/IO/Clock.lean`, 47 lines

- **Does:** It reads the wall clock and hands the time back as an input. It never gives a time
  earlier than one it gave, nor earlier than the floor it was started with.
- **Decided elsewhere:** `Lanes/Outside/Clock.lean`, the model.
- **Checked by:** `Tests/Clock.lean`.

### The HTTP client adapter's handler

`Lanes/Web/IO/Client.lean`, 251 lines

- **Does:** It resolves the host to the first IPv4 address of its name, opens a socket and
  sends a request. It reads until the answer is whole or cannot be one, or until the deadline.
  Then it closes the socket and hands the answer back as an input. Over `https` it sends and
  reads through a session of the entry "TLS".
- **Trusted:**
  - Over `https` an answer is ended only by the server's `close_notify`, never by the end of
    the connection, which an attacker can cause.
  - A call given up on leaves no socket and no task behind. This rests on `close` failing the
    read still pending, which is `Std`'s.
- **Decided elsewhere:** `Lanes/Web/Http/Wire.lean`, `Lanes/Web/Http/Sse.lean`.
- **Checked by:** `Tests/HttpClient.lean`, `Tests/Tls.lean`, `Tests/S3.lean`. Mutants:
  `https client`, `http client`.
- **Not tested:** A connection that never opens.

### A deadline on network work

`Lanes/Lib/Net/IO/Deadline.lean`, 51 lines

- **Does:**
  - `Async.within` races the work against `Async.sleep`. It gives what the work gives, or
    `none` when the time passes first. The HTTP client, the server connection's linger, the
    SMTP client, the PostgreSQL client's connect and a wait for a connection of the PostgreSQL
    pool go through it.
  - `Deadline.watch` is the watcher of a connection's requests. It reads the clock, tells
    `Deadline.Watch.wake`, and does what it answers: it sleeps, runs the connection's `close`,
    or leaves. A PostgreSQL session's requests have their deadline through it.
- **Trusted:**
  - `Std`'s race and sleep. The loser of a race is left running, as `Async.race` leaves it, so
    each caller of `within` closes what the work holds, whoever wins.
  - The watcher's sleep ends no earlier than asked, and a timer that cannot be had closes the
    connection.
- **Decided elsewhere:** `Lanes/Lib/Net/Deadline.lean`.
- **Checked by:** `Tests/HttpClient.lean`, `Tests/Worker.lean`. `Tests/PostgresLive.lean`, on
  PostgreSQL, for the watcher. Mutants: `deadline`.

### Signature Version 4's IO

`Lanes/Web/IO/SigV4.lean`, 30 lines

- **Does:** `SigV4.now` reads the wall clock to the second, the moment a signature names.
  `SigV4.credentialsFromEnv` reads `AWS_ACCESS_KEY_ID`, `AWS_SECRET_ACCESS_KEY` and
  `AWS_SESSION_TOKEN` with `Environment.vars`, once.
- **Trusted:** The wall clock is within the fifteen minutes of the service's that AWS allows.
- **Decided elsewhere:** `Lanes/Web/Http/SigV4.lean`, proved in
  `Lanes/Web/Http/SigV4Sound.lean`.
- **Checked by:** `Tests/S3.lean`, `Tests/S3Upload.lean`, `Tests/Aws.lean`.
- **Not tested:** `credentialsFromEnv`'s reading of the environment. A test could see it only
  in a process started with its own environment. Its parts, `Environment.vars` and
  `credentialsOf?`, are each tested.

### The S3 client's IO

`Lanes/Services/S3/IO/Client.lean`, 93 lines

- **Does:** It reads the credentials of each call from its `SigV4.Source` and the wall clock,
  and makes the call through the HTTP client. It sends nothing when there are no credentials.
  It hands back the reading of the answer, or `unknown` when there is none by the call's
  deadline or the client's timeout, whichever is shorter. `S3.upload` makes the calls of a
  multipart upload one after another.
- **Trusted:**
  - It formats and logs no secret. `SigV4.Secret` makes that hard (it prints as `<secret>`)
    but does not prevent it.
  - The clock is within the fifteen minutes of the store's that S3 allows.
- **Decided elsewhere:** `Lanes/Web/Http/SigV4.lean`, `Lanes/Web/Http/SigV4Sound.lean`,
  `Lanes/Services/S3/Basic.lean`, `Lanes/Services/S3/Xml.lean`,
  `Lanes/Services/S3/Multipart.lean`, `Lanes/Services/S3/MultipartModel.lean`.
- **Checked by:** `Tests/S3.lean`, `Tests/S3Upload.lean`, `Tests/Aws/Imds.lean`, against a
  fake S3. Mutants: `s3`.
- **Not tested:** A real store (AWS, MinIO).

### The AWS credentials' IO

`Lanes/Services/Aws/IO/Credentials.lean`, 134 lines

- **Does:** A task reads the wall clock, ticks `Aws.Refresh.step` with it, makes the fetch the
  step says through the HTTP client, and draws the jitter with `IO.rand`. A fetch is held to
  its deadline, measured from its start on the monotonic clock. `origin` reads the variables
  `Imds.chain` names, and the token file `AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE` names, once.
- **Trusted:**
  - It performs the step's decisions in order and keeps the state in one reference.
  - It ticks at least once a second.
  - It prints nothing and keeps no value in a failure's reason.
  - The wall clock is right to within `skew_ms`.
  - `IO.monoMsNow` does not go back.
- **Decided elsewhere:** `Lanes/Services/Aws/Refresh.lean`, `Lanes/Services/Aws/Imds.lean`.
- **Checked by:** `Tests/Aws.lean`, against a fake metadata service. Mutants:
  `aws credentials`.
- **Not tested:**
  - AWS's metadata service and ECS's endpoint themselves.
  - That it ticks at least once a second, and that the fetch's deadline is on the monotonic
    clock. These matter only when the wall clock is stepped, which a test cannot do.
  - The jitter it draws, which no test can tell from another draw.
  - `origin`'s reading of the environment and the token file. A test could see it only in a
    process started with its own environment.

### The SES adapter's IO

`Lanes/Services/Aws/IO/Ses.lean`, 59 lines

- **Does:** It reads the credentials and the wall clock, and makes the call through the HTTP
  client. It hands back the reading of the answer, or `unknown` when there is none by the
  call's deadline or the client's timeout, whichever is shorter, or no credentials.
  `Ses.perform` is an attempt of the outbox's worker.
- **Trusted:**
  - It prints and logs no message, address or secret.
  - It makes one call for each send or attempt.
  - SES takes no key, so the job's id is not sent. An email is sent at most once only when its
    job has one attempt (`Worker.callPort`).
- **Decided elsewhere:** `Lanes/Services/Aws/Ses.lean`.
- **Checked by:** `Tests/Aws.lean`, against a fake SES. Mutants: `ses`.
- **Not tested:** SES itself.

### The SMTP client's IO

`Lanes/Lib/Mail/IO/Smtp.lean`, 180 lines

- **Does:** It opens a socket to the server's first address, tells the session's state machine
  (`Smtp.Conn.step`) what happened, and sends what the machine answers, in order. It runs the
  TLS handshake on the same socket when the machine asks. The whole session has one deadline.
  When it passes, or the connection fails, the answer is `failed` before the message's end was
  sent and `uncertain` after.
- **Trusted:**
  - It prints and logs no message, address or credential.
  - It writes bytes to the socket only through TLS once TLS is up.
  - It opens one session per send.
- **Decided elsewhere:** `Lanes/Lib/Mail/Smtp.lean`, proved in `Lanes/Lib/Mail/SmtpSound.lean`.
- **Checked by:** `Tests/Smtp.lean`, against aiosmtpd when the oracle's environment is there,
  and on the sessions it recorded.
- **Not tested:** A real provider's relay.

### The signing key

`native/sign.c`, 114 lines\
`Lanes/Lib/Crypto/Sign.lean`, 83 lines

- **Does:** The C binds OpenSSL's libcrypto, and the Lean file declares it. It reads a private
  key from PEM, gives its public half as DER, and signs with `EVP_DigestSign` over SHA-1 or
  SHA-256. RSA uses PKCS #1 v1.5 padding. ECDSA uses the nonce of RFC 6979 (OpenSSL 3.2 and
  later) when Lean asks for it, as it does under a P-256 key. It does no IO and chooses
  nothing.
- **Trusted:**
  - OpenSSL's PEM, RSA and ECDSA code.
  - A signature is a function of the key and the message, for ECDSA as RFC 6979 makes it. This
    makes signing pure in Lean.
  - The C declares its thirteen functions as the linked OpenSSL 4.1.0 does.
    `scripts/tls-declarations.py` checks this in CI against the system's headers only (3.0 on
    Ubuntu 24.04).
  - It reads its arguments without taking them over and frees what it makes. The PEM handed to
    it stays in the caller's memory.
  - The password callback fails, so an encrypted key is refused and no password is asked for.
  - Nothing about the key leaves it but the public half. A failure is `none` with no reason,
    and `SigningKey` prints as `<signing key>`.
- **Decided elsewhere:** `Lanes/Lib/Crypto/PublicKey.lean` decides which keys are taken, from
  the public half. What is signed is the caller's.
- **Checked by:** `Tests/Sign.lean`, which also refuses an encrypted key, RSA of 1024 bits,
  P-384, secp256k1 and Ed25519. `Tests/Aws/CloudFront.lean`, against Python's `cryptography`
  50.0.2 (`oracles/botocore`). Mutants: `sign`, each failing a test that needs no `openssl`.
- **Not tested:**
  - The comparison with `openssl` is skipped where there is no `openssl` command.
  - The password callback has no mutant. Without it OpenSSL asks the terminal for a password.
    A callback that gives an empty password still fails to decrypt the test's key. So no
    change to it is both safe to run and caught.

### A server connection's bytes

`Lanes/Web/IO/Transport.lean`, 123 lines

- **Does:** The reads and writes of a connection the HTTP server accepted: the socket's own,
  or through its TLS session, with the socket's contract either way. Through a session, the
  first reads do the handshake, a read gives the end once the client's `close_notify` came or
  the socket ended, and the end of the connection sends what the session has left and
  `close_notify`.
- **Trusted:**
  - The session is used by one task at a time, under its lock.
  - What the session gives is handed to the socket under the same lock, so records go out in
    the order it made them. This needs libuv to send in the order asked.
  - Nothing reaches the server's loop that the session did not decrypt.
- **Decided elsewhere:** `Lanes/Web/Http/Conn.lean`, as in the clear.
- **Checked by:** `Tests/TlsServer.lean`. Mutants: `tls server`.

### TLS

`native/tls.c`, 314 lines\
`Lanes/Lib/Net/IO/Tls.lean`, 163 lines

- **Does:** The C binds the TLS of OpenSSL, the static copy Lean's toolchain ships, and the
  Lean file declares it. A session does no IO. It is fed the bytes that arrived and gives the
  bytes to send, over two memory BIOs. A server session is the client's `SSL` in accept state.
- **Trusted, server sessions:**
  - An identity is read once from two PEM files: the certificate chain and an unencrypted
    private key, which OpenSSL checks is the certificate's. The password callback fails, so an
    encrypted key is refused and no password is asked for. The identity is freed when Lean
    drops it, and its sessions hold their own reference.
  - The C asks OpenSSL for these settings. At least TLS 1.2. Of TLS 1.2's suites, only ECDHE
    with AES-GCM or ChaCha20-Poly1305. TLS 1.3's suites as OpenSSL has them. ALPN answered
    `http/1.1` when the client offers it. A client that offers only other protocols refused
    with `no_application_protocol`. A client that offers none served. One certificate whatever
    the SNI. No client certificate asked for.
  - It never writes a key, or anything else, but into OpenSSL. An error is OpenSSL's reason.
- **Trusted, client sessions:**
  - OpenSSL's TLS and X.509 code.
  - The C declares OpenSSL's functions and constants as the OpenSSL it links does. The
    toolchain ships OpenSSL 4.1.0 and no headers. `scripts/tls-declarations.py` compiles the
    declarations against the headers of the system's OpenSSL, 3.0 on Ubuntu 24.04. So a
    declaration that 4.1 changed and 3.0 did not would pass.
  - The C asks OpenSSL for what it says: peer verification, the name or the address unless the
    flag of `require` is given, SNI, at least TLS 1.2, the ALPN offer.
  - The server's certificate is verified against the certificates of one file. That file is
    the one given. Without one, it is the file `SSL_CERT_FILE` names when that is set and not
    empty, which is trusted as the environment sets it. Without that, it is the first of
    `Tls.systemFiles` there is.
  - The certificate must be for the name called, without partial wildcards, or for the IPv4 or
    IPv6 address called. A name is sent as SNI, never an address.
  - Only `Tls.Session.startChain`, which the PostgreSQL client's `require` uses, leaves the
    name check out. `Tls.Session.start` and the HTTP client cannot.
  - The DER it gives is the peer's whole certificate.
  - It reads its arguments without taking them over, and frees the session once, when Lean
    drops it.
  - A session is used by one task at a time, which the client does.
- **Decided elsewhere:** `Lanes/Lib/Crypto/Certificate.lean` (what the certificate means for
  channel binding).
- **Checked by:** `Tests/Tls.lean` (against `openssl s_server`, and Go's `crypto/tls` in
  `oracles/go/tls`), `Tests/PostgresTls.lean`, `Tests/TlsServer.lean`. Mutants: `tls`, and the
  `tls server` mutants in `native/tls.c`.
- **Not tested:**
  - Not checked: revocation.
  - Not killed by a test: TLS 1.2 as the least version of a server session, which OpenSSL's
    default security level enforces already.
  - The comparison with `crypto/tls` is skipped where there is no `go` command.
  - The tests that need `openssl` are skipped where there is no `openssl` command.
  - A public server is called only when the network reaches one.

### The signature check

`native/verify.c`, 51 lines\
`Lanes/Lib/Crypto/Verify.lean`, 32 lines

- **Does:** The C says whether a signature signs a message with SHA-256 under a public key,
  with OpenSSL's libcrypto. The Lean file declares it. The key, a DER `SubjectPublicKeyInfo`,
  is refused unless read whole. RSA is checked with PKCS #1 v1.5 padding, and ECDSA with a DER
  signature. It does no IO and chooses nothing.
- **Trusted:**
  - OpenSSL's RSA, ECDSA and DER code.
  - OpenSSL refuses P-256 points off the curve.
  - The C declares its eight functions as the linked OpenSSL 4.1.0 does.
    `scripts/tls-declarations.py` checks this in CI against the system's OpenSSL headers only
    (3.0 on Ubuntu 24.04).
  - It reads its arguments without taking them over and frees what it makes.
  - RSA has a Lean reference, `Rsa.verifyReference` (RFC 8017 §8.2.2), which the binding is
    compared with. ECDSA has none.
- **Decided elsewhere:** `Lanes/Lib/Crypto/PublicKey.lean` says which keys are valid: an RSA
  modulus of 2048 to 8192 bits with an odd exponent above one, or a P-256 point of two 32-byte
  coordinates. `Jose.Jwk.fits` says which key may check which algorithm.
- **Checked by:** `Tests/Signature.lean`. Mutants: `signature`.
- **Not tested:** The keys made by `openssl` are skipped where there is no `openssl` command.

### The sign-in's IO

`Lanes/Web/IO/SignIn.lean`, 150 lines

- **Does:** It performs what `Lanes/Web/Auth/OAuth.lean` decides, where a request arrives
  (`serve`'s `arrive`). It drops identity headers a client sent. It draws a key of 32 bytes at
  start and a state of 32 bytes for each sign-in begun. For a callback it reads the wall
  clock, calls the provider's token endpoint, and fetches the JWK Set or asks the user API.
- **Trusted:**
  - It performs the decisions in order and passes the values on unchanged.
  - It calls the URLs of the provider it was configured with.
  - It prints nothing.
  - A callback's request enters only through `withIdentity`, without its query.
  - The states used and each provider's keys are changed only through `modifyGet`, so each
    decision is atomic. A fetch of keys is recorded before it is made, so concurrent callbacks
    do not fetch twice.
  - That nobody without the key makes a ticket is HMAC-SHA-256's (`Auth.sign`).
  - The key and the states used are in memory. A restart refuses the callbacks of sign-ins
    begun before it.
- **Decided elsewhere:** `Lanes/Web/Auth/OAuth.lean`.
- **Checked by:** `Tests/OAuth.lean`. Mutants: `oauth` and `sign-in`, each failing a test or a
  theorem.

### The PostgreSQL client's IO

`Lanes/Services/Postgres/IO/Client.lean`, 429 lines

- **Does:** It resolves the host at each connect, opens a TCP socket, and draws the SCRAM
  nonce from the operating system. It tells the connection (`Conn.step`) what the server wrote
  and sends what the connection asks, in order. It runs the handshake of the entry "TLS" when
  the connection asks. `Store.handler` performs each request of the store on its transaction's
  session. `Client.fromEnv` reads the variables and files `Settings.read` asks for.
- **Trusted:**
  - *A round trip.* `Session.exec` starts the send, starts the read where the send ends, and
    tells the connection what was read on the one task the read woke. A send that fails, or
    cannot start, is told as a broken socket. A send started after another on one socket fails
    if the earlier one failed, so only the last send started is waited for.
  - *The event loop's lock.* The read is started on the event loop's thread, in the
    continuation of the send's promise. Trusted: that thread may take the loop's lock while it
    holds it, as Lean's runtime does when a callback frees a socket.
  - *Deadlines.* A request has `timeout_ms` from its start (`Deadline.Watch.start`). When the
    watcher (`Deadline.watch`) finds it late, it closes the socket. The read or send in
    progress then fails, the connection is told `broken`, and the request is answered
    `unknown`. Connecting and authenticating have one deadline, through `Async.within`.
  - *Addresses.* A name is resolved by DNS to its first IPv4 address, or to its first IPv6
    address when it has none. `localhost` is `127.0.0.1`.
  - *TLS.* It uses `Tls.Session.start` for `verifyFull` and `startChain` for `verifyCa`. It
    tells the connection `secured` only once the handshake is done, with
    `Certificate.endPoint` of the certificate the session gives. From then on it sends every
    byte through the session, and tells the connection only what the session decrypts.
  - *Lost answers.* An answer of `Store.handler` that finds the inbox full is dropped, which
    the store model allows as a lost answer.
  - *The model.* The server behaves like the store model (`Lanes/Outside/Store/Basic.lean`)
    at the isolation level asked for. This is a premise of every theorem proved against the
    model.
  - *More hosts* (`moreHosts`). It connects to each in order. Unless `targetSessionAttrs` is
    `any`, it asks the server its state and keeps the session only if
    `TargetSessionAttrs.accepts` the reply.
  - *File modes.* A file's mode is read from the output of `stat -L -c %f` (GNU) or
    `stat -L -f %p` (BSD), since Lean's `IO.FS.Metadata` has none. Trusted: that `stat`
    reports the mode `stat(2)` gives. A file whose mode `stat` cannot give is taken as
    readable by all.
- **Decided elsewhere:** `Lanes/Services/Postgres/Conn.lean`,
  `Lanes/Services/Postgres/Table.lean`, `Lanes/Services/Postgres/ConnInfo.lean`,
  `Lanes/Services/Postgres/Settings.lean`, `Lanes/Lib/Net/Deadline.lean`.
- **Checked by:** `Tests/PostgresLive.lean`, against a local PostgreSQL 16 when
  `LANES_POSTGRES` names one (`scripts/postgres-test-server`; nightly in
  `.github/workflows/services.yml`): among the rest, a request past its deadline, one started
  while the watcher sleeps, and one after the connection sat idle. `Tests/Postgres.lean`.
  `Tests/PostgresTls.lean`, against `openssl s_server`, and against PostgreSQL 16 with TLS when
  `LANES_POSTGRES_TLS` names one. `Tests/PostgresPool.lean`: the event loop's thread takes the
  loop's lock again. `Tests/PostgresSettings.lean`, and `oracles/libpq` for connection strings
  and service files. Mutants: `postgres client`, one of them under the check `postgres`.
- **Not tested:** A send that fails while its read stays open. A run in which the event loop's
  thread could not take its lock again would hang in the first request and fail no test but
  the one that names it.

### The PostgreSQL pool's IO

`Lanes/Services/Postgres/IO/Pool.lean`, 100 lines

- **Does:** It tells the pool's policy (`Pool.step`) each checkout, each connection opened,
  failed or handed back, and each client whose deadline passed. It does what the policy
  answers: it opens a connection, answers a waiting client, or closes a connection.
- **Trusted:**
  - It numbers connections and clients from one counter, so no number is used twice. This is
    the premise of `Pool.never_again`.
  - A connection is reported opened only once it is.
  - A client given a connection after its deadline passed gets it.
  - A client answered at once, with a connection or a refusal, has no deadline started. One
    that waits has its deadline through `Async.within`.
- **Decided elsewhere:** `Lanes/Lib/Pool.lean`, model-checked in `Tests/PostgresPool.lean`.
- **Checked by:** `Tests/PostgresTls.lean`, against PostgreSQL 16 when `LANES_POSTGRES_TLS`
  names one (nightly in `.github/workflows/services.yml`). `Tests/PostgresPool.lean`, with no
  PostgreSQL. Mutants: `postgres pool`, one of them under the check `postgres` of
  `scripts/mutants.py`, beside a PostgreSQL made for the run.
- **Not tested:** No mutant covers the numbering from one counter. A number given twice
  replaces one client's promise with another's, and the client whose promise was dropped
  waits forever. So a run with such a mutant hangs and fails no test.

### The typed store's driver

`Lanes/Services/Postgres/IO/Db.lean`, 249 lines

- **Does:** It runs a call of the typed store in attempts on connections of the pool:
  `BEGIN ISOLATION LEVEL SERIALIZABLE`, one statement per operation, `COMMIT`, and `ROLLBACK`
  on an attempt that ended otherwise. `BEGIN` goes with the first operation's statement as one
  request (`Request.beginThen`), so an attempt of `n` operations is `n + 1` round trips. An
  attempt of a transaction with no operation sends nothing and takes no connection
  (`Sql.start`). An attempt of a request the store's `queries` names
  begins `BEGIN ISOLATION LEVEL SERIALIZABLE READ ONLY`. `migrateOnce` runs the pending migrations in one
  transaction under an advisory lock. `prepare` runs them and compares the declared tables
  with the catalog, so an application refuses to start on tables its transactions were not
  written for. A store given `Counts` applies `Tally.called` when a call begins,
  `Tally.attempted` after each attempt and `Tally.ended` with the call's result, to one
  reference, under the kind `Store.kind` gives the request.
- **Trusted:**
  - It feeds each operation's answer to the transaction's next step, runs each attempt from
    the start, and hands the result back as an input.
  - After an error in a batch PostgreSQL skips every message up to the `Sync`. So a statement
    sent with a `BEGIN` that failed is not run. An attempt whose first reply is an error sends
    `ROLLBACK` whichever of the two failed.
  - PostgreSQL at `SERIALIZABLE` behaves like the model (`Lanes/Db/Model.lean`). This is a
    premise of every theorem proved against the model.
  - It asks `Sql.isolation` with whether `queries` names the request, and begins the attempt
    with what it answers.
  - PostgreSQL gives a `SERIALIZABLE READ ONLY` transaction the reads the model gives a
    transaction that only reads. Its documentation says what such a transaction read is valid
    once it has committed, so the driver sends its `COMMIT` and tries again on a serialization
    failure, as for any attempt.
- **Decided elsewhere:** `Lanes/Services/Postgres/Sql.lean`, `Lanes/Db/Retry.lean`,
  `Lanes/Db/Txn.lean`, `Lanes/Db/ReadOnly.lean`, `Lanes/Services/Postgres/Counts.lean`.
- **Checked by:** `Tests/Oracle/Service/Db.lean`, against PostgreSQL 16 when `LANES_POSTGRES`
  names one (nightly in `.github/workflows/services.yml`), with runs recorded in
  `oracles/postgres/db.jsonl`. `examples/todo-db`'s `todoLive`, nightly. `Tests/Worker.lean`,
  on PostgreSQL. `Tests/PostgresStore.lean`, on PostgreSQL: the counts of two calls that
  conflict on one row; a query's call reads `transaction_read_only` as `on` and a
  transaction's as `off`, each in the first statement, sent with `BEGIN`; a first statement
  the server refuses fails the call, and the next call commits; the server refuses a write in
  a transaction begun as a query's. The same file, with no PostgreSQL: a transaction with no
  operation is answered on a pool that can open no connection. `Tests/PostgresLive.lean`: what
  PostgreSQL answers to `BEGIN` sent with a statement, and with one that fails.
  Mutants: `postgres store`, under the check `postgres`.
- **Not tested:** No mutant covers these three.
  - That an attempt is `SERIALIZABLE`. Read committed differs only when two calls interleave so
    that each writes what the other read. A test cannot arrange that through handlers whose transactions
    run whole, and the oracle's three calls at once find it only by chance.
  - `migrateOnce`'s advisory lock, which matters only when instances start at once.
  - The `ROLLBACK`. Without it the connection goes back in a failed transaction, which
    `Conn.reusable` refuses, so the pool closes it and no test can tell.

  A `BEGIN` that fails with its statement is not tested against PostgreSQL: a primary refuses
  none the driver sends. `Tests/PostgresConn.lean` checks the connection against a model of
  the server that refuses one.

### Serving with the typed store

`Lanes/Web/IO/Store.lean`, 44 lines

- **Does:** It joins the server to a way to run the typed store's calls (`Http.serveStore`).
  An output the port reads as a call runs on a task of its own through the function given,
  and its result is handed back with `Server.tryInput`. It decides nothing.
- **Checked by:** `Tests/Shelf/EndToEnd.lean`, on the test kit's store in memory.
  `examples/counter`'s and `examples/rookery`'s tests, on PostgreSQL when `LANES_POSTGRES`
  names one.

### The worker of a jobs table

`Lanes/Services/Postgres/IO/Worker.lean`, 62 lines\
`Lanes/Web/IO/Jobs.lean`, 33 lines

- **Does:** The first file runs the worker's system on a runtime of its own and does what it
  emits. A call to the store goes to the typed store's driver, and an attempt to the job's
  adapter. A clock ticks every `poll_ms` with the wall clock's time. The second file makes an
  attempt over HTTP, with the job's id in a header unless the call carries a key there
  already, cut off at the attempt's deadline or the client's timeout, whichever is shorter.
- **Trusted:**
  - An attempt's answer, or `unknown` when it throws or gives none, is handed back with the
    job and lease it was emitted with.
  - An input that finds the inbox full is dropped, which the model allows. A tick comes again,
    and a job whose answer is lost is due again when its lease runs out.
- **Decided elsewhere:** `Lanes/Db/Worker.lean` and `Lanes/Db/Jobs.lean`, proved in
  `Lanes/Db/JobsSound.lean`.
- **Checked by:** `Tests/Worker.lean`, against PostgreSQL 16 when `LANES_POSTGRES` names one
  (nightly in `.github/workflows/services.yml`), and against a local service with no
  PostgreSQL. Mutants: `jobs http`, and `jobs worker` under the check `postgres`.

### The HTTP wire format

`Lanes/Web/Http/Wire.lean`, 465 lines\
`Lanes/Web/Http/Grammar.lean`, 72 lines

- **Does:** Pure code, with no IO. The first file gives the bytes of a request
  (`Request.wire`), what the bytes received so far amount to (`Response.read`), and the bytes
  a server sends for a response (`Response.wire`, `wireChunked`, `wireToEnd`, `wireAfter`).
  The second file holds the rules of the fields it reads and writes.
- **Trusted:** These are tested, not proved.
  - What the reader makes of the forms a server may send that those writers do not write: a
    reason phrase; `HTTP/1.0`; no blank after a colon, or tabs around a value; a length with
    leading zeros or given twice alike; a coding spelt `CHUNKED`; a chunk size in capitals,
    with leading zeros, blanks or an extension; a trailer; a 204 or 304 that gives a length; a
    body in chunks or to the end after interim responses.
  - That the reader refuses what cannot be one response: two lengths that differ; a length
    beside a coding; a coding other than `chunked` alone; a folded header; a blank before a
    colon; a control character in a head; a chunk without its CRLF; more than sixteen hex
    digits or 256 bytes of extension.
  - The head of a request sent as `HEAD` (`Request.wireHead`), and the reader of its answer
    (`Response.readHead`), which takes no body whatever the headers say.
  - That the bytes of `Request.wire` are its lines, each ended by CRLF. The theorems about the
    request writer are about the lines.
- **Decided elsewhere:** `Lanes/Web/Http/WireSound.lean` proves the rest: what the reader
  makes of the responses the four writers write, and the request writer's lines.
- **Checked by:** `Tests/HttpClient.lean`.

### The file system's binding

`Lanes/Outside/IO/FileSystem.lean`, 102 lines

- **Does:** It makes each call of the file system model with Lean's `IO.FS` and the C of the
  entry "The C". It reads an error back as the model's `Error`, and anything the model does
  not name as `io`.
- **Trusted:**
  - A call that succeeds does what `Fs.step` says and answers what it answers.
  - A call refused with an error the model names changes nothing.
  - A call failing with any other error leaves what `Fs.failures` allows.
  - The model's assumptions about a loss of power, which are not proved. Linux's ext4 gives
    them and POSIX does not promise them:
    - The file system honours `fsync` of a file and of a directory.
    - A rename is atomic.
    - A file's changes since its last `fsync` survive a crash as their first few, in order,
      the next torn to a prefix of its bytes. This is true of appends on ext4 with
      `data=ordered`, its default. XFS may leave zeros. Pages written in place may reach the
      disk in any order, so a program must not rely on the order of writes it has not synced.
    - A directory's changes survive as their first few, in order, each whole.
    - After an `fsync` that failed, the file is as a crash may leave it.
- **Decided elsewhere:** `Lanes/Outside/FileSystem/Basic.lean`, the model.
- **Checked by:** `Tests/FileSystem.lean`.
- **Not tested:** A loss of power.

### Reading the environment

`Lanes/Outside/IO/Environment.lean`, 39 lines

- **Does:** It runs a reader of the environment through `Reader.runM`, the model's own
  interpreter, with `IO.getEnv` for each variable the reader asks. `Environment.vars` reads the
  variables it is given into `Vars`, for a pure reader of them. An empty value is read as
  unset.
- **Trusted:** `IO.getEnv` gives the value the process was started with. Nothing sets a
  variable while it reads.
- **Decided elsewhere:** `Lanes/Outside/Environment.lean` (which variables are read, how each
  is parsed, and that a secret is never shown).
- **Checked by:** `Tests/Environment.lean`.

### The C

`native/lanes.c`, 228 lines\
`Lanes/Lib/Crypto/Native.lean`, 76 lines\
`Lanes/Runtime/IO/Park.lean`, 59 lines\
`Lanes/Outside/IO/FileSystem.lean`, 102 lines

- **Does:** The C binds what Lean cannot express or check, and the three Lean files declare
  it.
  - The file calls Lean's `IO.FS` lacks: `fsync` of a file or a directory, a write at an
    offset or at the end of a file that is there (`FileSystem.IO.writeAt`), and a truncation.
  - From OpenSSL's libcrypto: SHA-256, HMAC-SHA-256, the comparison of two byte strings
    (`CRYPTO_memcmp`), Argon2id and random bytes (`RAND_bytes`, `randomBytes`).
  - A thread's wait with a timeout (`Lanes.Parker`), which Lean has only without a timeout.
- **Trusted:**
  - OpenSSL's SHA-256, HMAC, comparison, Argon2id and random generator. The generator seeds
    itself from the operating system and is a CSPRNG by its documentation.
  - The C computes what its Lean reference does. A bound function with a reference
    (`Sha256.reference`, `Hmac.reference`, `Bytes.sameReference`) has that reference as its
    body. So every theorem about it is about the reference, and holds of the binary only as
    far as the C computes the same.
  - The C declares its sixteen OpenSSL functions as the linked OpenSSL 4.1.0 does.
    `scripts/tls-declarations.py` checks this in CI against the system's OpenSSL headers only
    (3.0 on Ubuntu 24.04, which lacks `OSSL_PARAM_clear_free`).
  - It reads its arguments without taking them over and returns a fresh array.
  - `CRYPTO_memcmp`, SHA-256 and HMAC-SHA-256 take a time that depends on the lengths of their
    inputs only. Lean's compiler promises nothing about time, so a hash or a comparison
    written in Lean may take a time that depends on a secret.
  - `fsync` waits for the disk on Linux. On macOS it does not empty the drive's own cache.
  - `writeAt` never creates the file. It writes every byte or returns the error, some bytes
    perhaps written.
  - A parker returns once `unpark` has been called since it last returned, or its time is up,
    or earlier. Its callers look again at what they wait for.
  - Argon2id has no reference: that it is Argon2id is OpenSSL's. The types (`Argon2id`,
    `Argon2id.derive`) hold that a salt is at least 8 bytes and that the cost and the lanes
    are within RFC 9106's limits. The process ends when OpenSSL cannot run it.
  - `randomBytes` throws on a request of more than `INT_MAX` bytes, or when the generator
    cannot be seeded. It never returns fewer bytes than asked.
- **Decided elsewhere:** the references are `Lanes/Lib/Crypto/Sha256.lean` and
  `Lanes/Lib/Crypto/Hmac.lean`, pure Lean with nothing trusted in them.
- **Checked by:** `Tests/Crypto.lean`, which compares the C with the references on 2,301
  messages, 531 keys and 5,000 pairs of strings. `Tests/FileSystem.lean`. `Tests/Auth.lean`.
  Mutants: `crypto`.
- **Not tested:** That an `fsync` reaches the disk. Only a loss of power would show it.

### The template macro

`Lanes/Web/Html/Syntax.lean`, 113 lines

- **Does:** It turns template syntax into `Html` values.
- **Trusted:** That it produces the element the template shows. What it produces is
  type-checked, but this is not proved.
- **Checked by:** `Tests/Html.lean`.

### What pure code decides is not listed

These decisions are pure Lean, proved or tested, so no entry above holds them.

- **A connection of the HTTP server:** `Lanes/Web/Http/Conn.lean`, proved in
  `Lanes/Web/Http/ConnSound.lean`, model-checked in `Tests/HttpConn.lean`.
- **A connection to PostgreSQL:** `Lanes/Services/Postgres/Conn.lean`, proved in
  `Lanes/Services/Postgres/ConnSound.lean`, model-checked in `Tests/PostgresConn.lean`. Its
  messages are proved to read back as written in `Lanes/Services/Postgres/MessageSound.lean`,
  and tested against recorded sessions of `psql` in `Tests/Postgres.lean`.
- **A pool:** `Pool.step` in `Lanes/Lib/Pool.lean`, proved (`Pool.run_size`,
  `Pool.never_again`).
- **The deadline of a connection's request:** `Deadline.Watch` in
  `Lanes/Lib/Net/Deadline.lean`, proved (`Deadline.Watch.wake_close`,
  `Deadline.Watch.wake_sleep`), model-checked in `Tests/Deadline.lean`.
- **MD5 and PBKDF2:** `Lanes/Lib/Crypto/Md5.lean` and `Lanes/Lib/Crypto/Pbkdf2.lean`, tested
  against their RFCs' vectors and libpq's answers, not proved.
- **The HTTP reader, on the responses the four writers write:** proved in
  `Lanes/Web/Http/WireSound.lean`. The entry "The HTTP wire format" says what is only tested.
- **The scheduler:** `Lanes/Runtime/Sched.lean`. `Lanes/Runtime/SchedSound.lean` proves that
  every run of its model is a run of the semantics, under an environment whose links are
  reliable (`Sched.Run.reachable`).
- **The kernel**, which `Http.Loopback` and the tests run on one thread:
  `Lanes/Runtime/Kernel.lean`, proved in `Lanes/Runtime/KernelSound.lean` and
  `Lanes/Runtime/KernelTimers.lean`.
- **The gate:** `Gate.step` in `Lanes/Web/Http/Gate.lean`, proved in
  `Lanes/Web/Http/FrontSound.lean` and `Lanes/Semantics/Front.lean`, model-checked in
  `Tests/Gate.lean` and `Tests/Fronted.lean`. `serve` makes the same decisions before the
  runtime (`Lanes/Web/Http/Admit.lean`), and `Lanes/Web/Http/AdmitSound.lean` proves that the
  server so modelled is `served sys`.

## Assumptions the runtime makes

- **The shell performs the scheduler's transitions.** `Sched.Run.reachable` proves that every
  run of the scheduler's model is a run of the semantics from `SysState.init`, and that the
  outputs it hands over are that run's. This holds in any order of transitions, with any
  inputs, any clock readings, and timers pushed early, late, twice or never armed. Assumed:
  the shell's threads take those transitions as the entry "The runtime shell" says, and hand
  outputs to the adapter as the steps gave them.
- **Progress.** That a message is eventually handled and a pending timer eventually fires is
  not proved as a statement about time.
  - Proved of the data: an actor with mail is queued or running, and a queued one is on a run
    queue (`Sched.Model.Placed`).
  - Assumed: the workers run, wake and steal, and the agenda's thread pushes each timer when
    the clock reaches it.
  - A worker steps an actor on at most `budget` items, then puts it at the back of its run
    queue. No bound is proved.
  - Liveness theorems are stated of fair runs of the semantics (`System.Run.Fair`). That the
    runtime's runs are fair is this assumption, not a theorem.
- **What a jobs table's time means.** A job is due at a time its requester wrote, and a claim
  takes the jobs due by the time the worker's clock gave (`Lanes/Db/Jobs.lean`). Those times
  change when a job is attempted, never whether it is attempted or what it does. Assumed: a
  lease (`lease_ms`) outlasts an attempt (`attempt_ms`) on the worker's clock, so a job is not
  attempted twice at once. With clocks of several instances apart by more than the
  difference, it may be, and the idempotency key makes the second attempt take no effect.
- **What the gate guarantees, and under what.** The theorems are about `served sys`: the gate
  joined in front of `sys`, with requests its only inputs and responses its only outputs.
  - Trusted: the server does what `Gate.step` decides, as `Http.Front.World` models it. Then
    what is proved of `served sys` holds of the server (`Http.Front.World.refines`).
  - Trusted: the ticker passes to the gate every deadline that stays armed.
  - *At most once* is proved: no request id is output more often than it was input
    (`Http.served_answered_le_arrived`). The environment may crash and restart every actor,
    and may lose, reorder and duplicate messages on every link but one. The link from the
    outside world to the gate must not duplicate, and `Http.Front.servedEnv` does not.
  - "No id is answered twice" follows when the ids that arrive are distinct. `Http.Waiting`
    hands out each id once. Trusted: the server takes its ids from it
    (`Lanes/Web/IO/Server.lean`).
  - *At least once* is proved of fair runs, for a request the gate has admitted, in any
    environment that does not crash the gate (`Http.served_pending_answered`). Assumed: the
    runtime's runs are fair, which is the progress assumption above. The gate does not crash,
    since the server makes the gate's decisions itself, in no actor.
  - An arrival is answered when the link from outside to the gate also loses nothing
    (`Http.served_arrival_answered`).
  - `Tests/Gate.lean` checks exactly once on two requests, and shows that each precondition
    is needed.
  - The same holds of `serveFronted`, with the same assumptions.
- **Volatile state.** The runtime keeps actor state in memory, and it is lost with the
  process. Every start is a boot, with every actor in its initial state. State that must
  outlive the process belongs in a service outside, reached through an adapter whose model
  says what the service keeps. An output counts as handed over when its handler was called: a
  handler that throws is not called again for it. A driver that must not repeat an effect
  takes the key the application gives it (`Http.Client.handlerKeyed`), or is the adapter of an
  outbox's worker, which attempts a job under its id (`Lanes/Db/Worker.lean`).
- **Environment model.** One process stays within an environment whose links are reliable and
  ordered (`Sched.Reliable`, which `Kernel.env` is). Its only crashes are an actor stopping
  itself and the process restarting (`Sched.Step.restart`). The watchdog, the mail's bound and
  the supervisor end and start the process. An application's proofs cover a restart only if
  its environment allows restarts (`EnvModel.mayRestart`). Properties proved under a stronger
  model do not apply to a running system.
- **Bounded mail.** No mailbox has a bound of its own. The mail between actors is bounded as a
  whole. The inbox limits the inputs waiting for their actor. No input is taken while
  `mailHighWater` messages between actors wait. Past `mailCapacity` the process restarts by
  default, which an application's proofs cover only if its environment allows restarts.
- **Cryptography.**
  - Trusted: OpenSSL's libcrypto (the entry "The C"), checked against the Lean references by
    the differential test.
  - Tested, not proved: that the references in `Lanes/Lib/Crypto/Sha256.lean` and
    `Lanes/Lib/Crypto/Hmac.lean` compute what their names say. SHA-256 is tested against the
    NIST examples and HMAC-SHA-256 against RFC 4231 (`Tests/Crypto.lean`).
  - Assumed: HMAC-SHA-256 is a pseudorandom function, so nobody without the key can make a
    tag. This is what makes a session cookie or a form token of `Lanes.Auth` unforgeable.
  - Assumed: Argon2id makes a password hash slow to guess from, at the cost it was made at,
    which a stored hash carries (`Auth.Phc`).
  - A request signed with Signature Version 4 rests on the same assumption of HMAC-SHA-256.
    That the signature is the one AWS computes is tested against AWS's vectors
    (`Tests/SigV4.lean`) and botocore (`oracles/botocore`), not proved. What the canonical
    request is, is proved (`Lanes/Web/Http/SigV4Sound.lean`).
- **Identity providers.** What the sign-in accepts is as good as the provider it is configured
  with. Assumed:
  - The provider's JWK Set, fetched over TLS from the URL its preset names, holds only its
    keys.
  - The provider signs only tokens it means, and answers its token endpoint and user API only
    for codes and tokens it issued.
  - A preset's endpoints and issuers are the vendor's (`Lanes/Services/Oidc/`, checked against
    documents recorded from the vendor, or written from its documentation).
  - The wall clock, against which expiry is read, is within `Settings.skew_s` of the
    provider's.
- **AWS's role credentials.** Assumed, as AWS documents: the metadata service and a
  container's endpoint give credentials of the instance's or the task's role, with an expiry
  that is right, and new ones at least five minutes before the old ones expire. IMDSv2's
  session token is required for every request but its own. The refresh's theorems are about
  the credentials the answers carry.
- **Models of external services.** A theorem about a system beside a model of a service
  (`Lanes/Outside/`, and the services' own in `Lanes/Services/`) holds of the system beside
  the real service only as far as the service does no more than its model allows. That is
  assumed, not proved.
  - It is checked by recording runs of a real or reference implementation and testing them
    with `Outside.allows` (`oracles/README.md`).
  - The object store's and the multipart models are checked against moto's S3, the email model
    against moto's SES, the queue model against moto's SQS, and the store model against
    PostgreSQL 16 (`oracles/moto/s3.jsonl`, `oracles/moto/s3-multipart.jsonl`,
    `oracles/moto/ses.jsonl`, `oracles/moto/sqs.jsonl`, `oracles/postgres/store.jsonl`). Moto
    is a reference, not AWS.
  - The payment model, keys and webhooks are tested only against runs written by hand
    (`Tests/Outside.lean`). A payment service's idempotency keys expire after 24 hours, and
    the model's do not.
  - SES takes no idempotency key, so the model gives every send an effect of its own. Sent
    from an outbox with one attempt per job, each email is sent at most once
    (`Tests/Worker.lean`).
  - The object store's model (`Lanes/Outside/ObjectStore.lean`) assumes read-after-write, as
    S3 has promised since December 2020 and MinIO gives. A store that is only eventually
    consistent breaks it.
  - The multipart model (`Lanes/Services/S3/MultipartModel.lean`) assumes three things. S3
    makes the object of exactly the parts a Complete lists. An ETag names a part's content (an
    MD5, unless the bucket encrypts with KMS). A Complete sent again with the same listing is
    answered as the first. It is tested against the fake (`Tests/S3Upload.lean`) and moto, not
    against S3.
  - The models of a queue, a cache, the wall clock, a shared cache in front and a service that
    throttles (`Queue`, `Cache`, `Clock.wall`, `Http.SharedCache`, `Throttle`) assume
    properties of SQS, Redis and memcached, the host's clock, RFC 9111 and a rate limit. None
    is tested against a real system.

## Trusted by tests, not by applications

The test kit, `Lanes/Testing/`, and the fakes of services beside it, such as the fake S3
(`Lanes/Services/S3/Testing.lean`): a fake identity provider, a scripted browser, a server of
a handler, all of them IO on local sockets, and the typed store in memory
(`Lanes/Testing/Db.lean`).

- No deployed system imports them: `import Lanes` and the services' umbrellas do not include
  them. So no property of an application rests on them, and their lines are not counted above.
- The tests that run against them do rest on them. A fake that accepts what the real service
  refuses makes a test pass that should fail.
- The store in memory runs each transaction with `Txn.run`. So it never conflicts, fails or
  loses an answer, as PostgreSQL may.
- The fakes run on one server (`Testing.serve`), which reads a request with the server's
  reader (`Request.read`) and writes an answer as the server writes one. So a fake refuses the
  bytes the server refuses.
- The fake S3 checks each signature with the functions the client signs with
  (`SigV4.authorization`, `SigV4.signature`). So it does not check that those are S3's. The
  AWS test suite does (`Tests/SigV4.lean`).
- The fake S3 judges a form with `Post.check`, the function its tests exercise. So it does not
  check that S3 judges a form so.
- What the fakes refuse is tested (`Tests/Testing.lean`).

## Not trusted

These are checked by Lean:

- actor `step` functions and `SysState.step`;
- the kernel (`Kernel.run1_sound`);
- the model checker's exploration of a state (`SysState.mem_successors_iff`) and its search
  (`Check.search_sound`);
- what a complete PASS of `Check.system` means (`Check.system_sound_of_respects`,
  `Check.system_sound`);
- what a complete PASS of a refinement check means (`Check.refines_sound`,
  `Check.refines_traces`);
- the refinement theory and every theorem in `Lanes/`, `Tests/` and `examples/`.

`Check.system_sound_of_respects` holds for actor states whose `==` is equality, a driver state
whose `==` is an equivalence with a matching hash that the driver respects, and properties
that do not tell merged worlds apart. `Check.system_sound` is the case where `==` on the
driver's state is equality. The refinement theorems hold under a monitored driver, for a spec
state whose `==` is equality.

No `sorry`, `axiom`, `unsafe` or `@[implemented_by]` appears in them. `@[extern]` appears only
in the files of the entries "The C", "TLS", "The signing key" and "The signature check".
