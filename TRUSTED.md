# Trusted code

Everything Lanes trusts and does not prove is listed here. A property of an application is only
as strong as this list. Add an entry in the same change that adds trusted code.

Each entry names its files with their line counts, which `lake exe lanes lint --fix` writes and
`lanes lint` checks (rule `trusted-size`), followed by:

- **Does:** what the code is, where the heading does not say.
- **Trusted:** what more a reader takes on trust.
- **Not tested:** the gaps.

Trusted of every entry below that performs IO: it performs what its pure module decides, in order
and unchanged, and reports each event when it happened. Pure modules and tests are found from the
code, and theorems from `docs/CLAIMS.md`.

## Trusted by every Lean program

The Lean kernel, compiler and runtime, `Std.Async`, `Std.Sync`, `Std.Net`, libuv, the C
toolchain, the operating system and the hardware.

## Native C bindings and vendored C

Lanes uses one cryptography library: the OpenSSL that Lean's toolchain ships and links into
every executable.

Trusted of every C file (`native/`):

- It declares OpenSSL's functions and constants in `native/ossl_abi.h` as the linked OpenSSL
  4.1.0 does, without OpenSSL 4-removed `ENGINE *` prototypes. `scripts/tls-declarations.py`
  checks `native/ossl_abi.h` and each C file in CI against the system's headers (3.0 on Ubuntu
  24.04, which lacks `OSSL_PARAM_clear_free`). So a declaration that 4.1 changed and 3.0 did not
  would pass.
- It reads its arguments without taking them over, and frees what it makes.

### The C

`native/ossl_abi.h`, 164 lines\
`native/lanes.c`, 109 lines\
`Lanes/Lib/Crypto/Native.lean`, 99 lines\
`Lanes/Lib/Crypto/Pbkdf2.lean`, 64 lines

- **Does:** The C binds what Lean cannot express or check: OpenSSL's SHA-256, HMAC-SHA-256,
  PBKDF2-HMAC-SHA-256 (`PKCS5_PBKDF2_HMAC`), `CRYPTO_memcmp`, and Argon2id. `randomBytes` uses
  Lean's `IO.getRandomBytes`.
- **Trusted:**
  - OpenSSL's code for those five.
  - The C computes what its Lean reference does (`Sha256.reference`, `Hmac.reference`,
    `Pbkdf2.deriveReference`, `Bytes.sameReference`). Theorems are about the reference, and hold
    of the binary only as far as the C computes the same. When OpenSSL returns an error (or
    lengths exceed `INT_MAX`), SHA-256, HMAC-SHA-256, and PBKDF2 return `none` from C and fall
    back to their pure Lean references.
  - Argon2id has no reference: that it is Argon2id is OpenSSL's. `lanes_argon2id` returns
    `Option ByteArray` (`none` when OpenSSL cannot run it or allocate the requested memory).
  - `CRYPTO_memcmp`, SHA-256, HMAC-SHA-256, and PBKDF2 take a time that depends on the lengths of
    their inputs only.

### TLS

`native/tls.c`, 417 lines\
`Lanes/Lib/Net/IO/Tls.lean`, 246 lines

- **Does:** The C binds OpenSSL's TLS and `stat(2)` helpers (`fileMode` and `fileStamp`). A
  session does no IO: it is fed the bytes that arrived and gives the bytes to send.
- **Trusted, server sessions:**
  - An identity is the certificate chain and an unencrypted private key, read once from two
    PEM files. OpenSSL verifies that the private key matches the certificate at load time
    (`SSL_CTX_check_private_key`). An encrypted key is refused.
  - The C asks OpenSSL for these settings. At least TLS 1.2. Of TLS 1.2's suites, only ECDHE
    with AES-GCM or ChaCha20-Poly1305. TLS 1.3's suites as OpenSSL has them. No renegotiation
    (`SSL_OP_NO_RENEGOTIATION`). ALPN `http/1.1`
    when the client offers it, `no_application_protocol` when it offers only others, and
    service when it offers none. One certificate whatever the SNI. No client certificate.
  - It writes a key, or anything else, only into OpenSSL. An error is OpenSSL's reason.
- **Trusted, client sessions:**
  - OpenSSL's TLS and X.509 code.
  - The C asks OpenSSL for what it says: peer verification, the name or the address unless the
    flag of `require` is given, SNI, at least TLS 1.2, no renegotiation
    (`SSL_OP_NO_RENEGOTIATION`), the ALPN offer.
  - The server's certificate is verified against the certificates of one file: the one given,
    else the one `SSL_CERT_FILE` names, which is trusted as the environment sets it, else the
    first of `Tls.systemFiles` there is. `Tls.Trusted.load` caches up to 32 client `SSL_CTX`
    contexts in Lean (`Std.Mutex (Std.HashMap ...)`) keyed by path and file stamp
    (`stat` / `GetFileAttributesExA`), sharing each `Trusted` handle across threads and evicting
    stale entries when the file changes.
  - Host names, IP addresses, and PEM paths containing embedded NUL bytes are rejected before
    calling OpenSSL.
  - The certificate must be for the name called, without partial wildcards, or for the IPv4 or
    IPv6 address called. A name is sent as SNI, never an address.
  - Only `Tls.Session.startChain`, which the PostgreSQL client's `require` uses, leaves the
    name check out.
  - The DER it gives is the peer's whole certificate.
  - A session is used by one task at a time.
- **Not tested:**
  - Not checked: revocation.
  - Not killed by a test: TLS 1.2 as the least version of a server session, which OpenSSL's
    default security level enforces already.
  - The comparison with Go's `crypto/tls` is skipped where there is no `go` command, and the
    tests that need `openssl` where there is no `openssl` command.
  - A public server is called only when the network reaches one.

### The signature check

`native/verify.c`, 33 lines\
`Lanes/Lib/Crypto/Verify.lean`, 34 lines

- **Does:** The C says, with OpenSSL, whether a signature signs a message with SHA-256 under a
  public key.
- **Trusted:**
  - OpenSSL's RSA, ECDSA and DER code. RSA is checked with PKCS #1 v1.5 padding, and ECDSA
    with a DER signature.
  - The key, a DER `SubjectPublicKeyInfo`, is refused unless read whole.
  - OpenSSL refuses P-256 points off the curve.
  - It does no IO and chooses nothing.
  - RSA has a Lean reference, `Rsa.verifyReference` (RFC 8017 §8.2.2), which the binding is
    compared with. ECDSA has none.
- **Not tested:** The keys made by `openssl` are skipped where there is no `openssl` command.

### Authenticated encryption

`native/aead.c`, 120 lines\
`Lanes/Lib/Crypto/Aead.lean`, 100 lines

- **Does:** The C encrypts and decrypts with OpenSSL's AES-256-GCM and ChaCha20-Poly1305: the
  ciphertext, then a 16-byte tag.
- **Trusted:**
  - OpenSSL's code for both, and that its time depends on the lengths of its inputs only.
  - The C checks that the key is 32 bytes and the nonce is 12 bytes before calling OpenSSL,
    matching the types of `Aead.Key` and `Aead.Nonce`.
  - For ChaCha20-Poly1305 the C computes what its Lean reference does
    (`Lanes/Lib/Crypto/ChaCha20Poly1305.lean`). Theorems are about the reference.
  - AES-256-GCM has no reference: that it is AES-256-GCM, that it decrypts what it encrypted
    and that the result is 16 bytes longer are OpenSSL's.
  - Decryption gives a message only when OpenSSL's check of the tag passes. A message
    shorter than a tag is refused before OpenSSL sees it.
  - It does no IO and chooses nothing. Encryption returns `Option ByteArray` from C (`none` if
    OpenSSL cannot seal, with `Aead.encrypt` falling back to the reference for ChaCha20-Poly1305
    and empty for AES-256-GCM; `Aead.encrypt?` exposes the `Option`).
- **Not tested:**
  - A message over 2^30 bytes, which goes to OpenSSL in pieces.
  - That the plaintext of a message whose tag fails is cleared before its memory is given
    back. No test reads memory that was freed.
  - The time taken.

### SQLite's binding

`native/sqlite.c`, 360 lines\
`Lanes/Services/Sqlite/IO/Binding.lean`, 69 lines\
`Lanes/Services/Sqlite/IO/Session.lean`, 117 lines

- **Does:** `native/sqlite.c` binds a connection, a statement prepared on it and a run of the
  statement. `IO/Session.lean` keeps a connection's statements prepared and runs an attempt as
  `Stage.begin` and `Stage.next` say (`Lanes/Services/Sqlite/Attempt.lean`).
- **Trusted:**
  - The C reads its arguments without taking them over, and frees what it makes. Paths with
    embedded NUL bytes are rejected in `lanes_sqlite_open`. Each prepared statement retains a
    Lean reference to its owning connection (`lean_inc_ref`/`lean_dec_ref`) so the connection
    cannot drop into `SQLITE_STATE_ZOMBIE` while a statement is live. A prepare and a run hold
    the connection's mutex until their error is copied. A connection is opened with SQLite's full
    mutex, so a statement may be finalized on any thread.
  - A run binds the parameters in order, steps the statement to its end, and reads each value
    as SQLite holds it: text after validating UTF-8 (invalid UTF-8 is answered `SQLITE_MISMATCH`),
    and a float, which no table Lanes declares holds,
    as its text. It checks `bytes_max` before allocating each value and stops where `Answer.bounded`
    says, past `rows_max` rows or `bytes_max` bytes.
  - One attempt at a time runs on a session.
  - `Session.attempt` is `partial`: each answer moves its stage on, and a transaction has
    finitely many operations.
- **Not tested:** an answer of `SQLITE_IOERR`, `SQLITE_FULL` or `SQLITE_NOMEM` from a real
  disk; `LanesTests/Sqlite/Sql.lean` checks what an attempt does with each at `BEGIN`, at an
  operation and at `COMMIT`, as a value. A `ROLLBACK` that fails.

### SQLite

`native/sqlite/sqlite3.c`, third-party: SQLite 3.52.0, the amalgamation as released, SHA-256 `a503acc9fe98f628eed36eb2aa2116a26f2541270d757f9b7cdbc2f19eb72b8f`\
`native/sqlite/sqlite3.h`, third-party: SQLite 3.52.0, SHA-256 `37537d6131c1d2e507b34a6cee5590e27cedb7d82f543f257afbc72c0cbbcc22`

- **Does:** SQLite, in the public domain, vendored as its authors released it and not counted
  in the trusted lines. Only a program that imports a module of `Lanes.Services.Sqlite` builds
  and links it (`lean_lib LanesSqlite` in `lakefile.lean`), with the options of the target
  `sqliteAmalgamation` there. `lake test` checks both files against these checksums.
- **Trusted:**
  - SQLite does what its documentation says. A transaction happens whole or not at all. One
    connection writes at a time: `BEGIN IMMEDIATE` takes the lock to write, or answers
    `SQLITE_BUSY` once the connection's wait is up. A reader of a file in WAL mode reads one
    committed state, and its own write is busy if a commit came after that state.
  - After a `COMMIT` answered busy, the transaction is still open. After any other error the
    transaction may be open or not. `Session.attempt` throws when one is still open after its
    `ROLLBACK`, and its caller uses that connection no more.
  - A `STRICT` table refuses a value of another type. `COLLATE BINARY` compares text as its
    UTF-8 bytes, a `BLOB` compares as its bytes, and an `INTEGER` as a signed 64-bit integer.
    `ORDER BY` and `LIMIT` order and cut as written.
  - The files are those of `sqlite-autoconf-3520000.tar.gz` (SHA-256
    `f6b50b0c103392af32a8be15b2b9d25959de9a00a70c3979128aafeaa5338b3f`), whose `SQLITE_SOURCE_ID`
    is `2026-03-06 16:01:44 557aeb43869d3585137b17690cb3b64f7de6921774daae9e56403c3717dceab6`.
- **Checked** on 2026-11-30: `https://www.sqlite.org/2026/sqlite-autoconf-3520000.tar.gz`,
  downloaded from sqlite.org itself, has that SHA-256 and the SHA3-256
  `45a4911475950ab5fd486afb776102eb29d69e7569b48947f21e3c8501b51822`, and the `sqlite3.c` and
  `sqlite3.h` in it have the checksums above. The files were first taken from the same archive
  in the npm package `sqlite3` 6.0.1.

### wepoll

`native/wepoll/wepoll.c`, third-party: wepoll v1.5.8, SHA-256 `b89a91fa9b3b665c6d6cfaac807ed17831202187738284eb5a08514c2b4eaa3c`\
`native/wepoll/wepoll.h`, third-party: wepoll v1.5.8, SHA-256 `20aa8653cea63caf6f234f278f5681288cd3c5c27aeab6961151b362bf5e47e1`

- **Does:** `wepoll` (BSD-2-Clause, `native/wepoll/LICENSE`), an IOCP-backed `epoll` drop-in for
  Windows, vendored as released at tag `v1.5.8` (commit `0598a791bf9cbbf480793d778930fc635b044980`)
  and not counted in the trusted lines. Compiled and linked only on Windows (`target wepoll` in
  `lakefile.lean`). `lake test` checks both files against these checksums.
- **Trusted:** `wepoll` reports socket readiness via Windows IOCP as its `epoll_*` API specifies.

## Web and runtime IO

### The server on loops

`Lanes/Web/IO/Cores.lean`, 249 lines\
`Lanes/Web/IO/Cores/LogRing.lean`, 98 lines\
`Lanes/Web/IO/Cores/Offload.lean`, 168 lines\
`Lanes/Web/IO/Cores/Types.lean`, 87 lines\
`Lanes/Web/IO/Cores/Acceptor.lean`, 116 lines\
`Lanes/Web/IO/Cores/Loop.lean`, 1023 lines\
`Lanes/Web/IO/Hub.lean`, 239 lines\
`Lanes/Web/IO/WebSocket.lean`, 330 lines\
`Lanes/Lib/Net/IO/Loop.lean`, 130 lines\
`Lanes/Lib/Net/IO/Channel.lean`, 63 lines\
`native/loop.c`, 1220 lines

- **Does:** `Http.serveDispatch` serves on threads, each on a CPU of its own with a loop over its
  sockets, and one more that accepts, what stands behind each core's gate (`Cores.Behind`):
  typed routers (`Http.App.router`, `Http.App.routerBackend`), WebSocket connections with
  `Http.Hub` (`Http.App.websocket`, `Http.App.routerWebsocket`), and pure request handlers
  (`Http.App.respond`). The C binds
  non-blocking TCP sockets, their readiness (epoll, kqueue, or wepoll/IOCP on Windows) and a wake pipe. The Lean does what
  `Acceptor.next`, `Acceptor.decide`, `Acceptor.offered`, `Acceptor.settle`, `Conn.step`,
  `Gate.Pending.admit`, `Gate.Pending.receive`, `Gate.Pending.expire`, `Router.decide`,
  `Ops.front`, `Streaming.ask`, `Streaming.sentDue` and `Offload`'s functions
  return, and reads and ends a
  connection, in the clear or through its TLS session, as `Channel.next`, `Channel.drained` and `Channel.settle` return.
- **Trusted:**
  - *The C.* It reads and writes the bytes it is given, and reports a socket each time it
    becomes readable or writable. A socket that failed or hung up is reported readable.
  - *Readiness.* A socket is read until a read gives fewer bytes than asked or none, and one
    the C reported as hung up until a read finds its end, so no
    byte waits for a report that will not come.
  - *One thread.* Every reference a core makes is used by its thread alone. The cores share
    `Cores.Shared` and the parts of `Ops`, which a core reads and writes at its ticks and for
    its operators, and what `Cores.serveDispatch` was given.
  - *The acceptor.* One thread accepts on the one listening socket. It decides on what
    `Feed.held` reads, which counts no core to hold fewer than it does: the acceptor alone
    writes a core's count, `offered` before the pipe has the connection and what `settle`
    returns when the pipe refused it, as a taken connection keeps the count
    (`Acceptor.settle_taken`); a core alone writes what it closed. A connection reaches its
    core as its socket's number
    through the core's pipe, whole (a write of 4 bytes, under `PIPE_BUF`), once. The acceptor
    and the cores are a run of `Acceptor.step`. At each wake, at most `tick_ms` apart, the
    acceptor accepts until none waits, the system gives none or it took `accepts_max`.
  - *Prepare.* `Cores.Dispatch.prepare` is applied to every request before
    it has an id or reaches what stands behind the gate, a read included, so what it removes (a
    password, a cookie) never enters the system.
  - *Pulls answered on the core.* A pull of a request that streams that `ServerConfig.pulled`
    answers is answered so on the core's thread, as the system's answer to it would be, and does
    not enter the gate. The function runs on the core's thread, so it must not wait: the
    application's obligation, which `BaseIO` does not enforce.
  - *Offload.* Work in IO a core runs off its thread (`Core.offload`, a request's `arrive` and
    a store's driver through `Cores.Seat.offload` its clients) is a job in one queue of the
    cores, `Cores.Shared.jobs`, which `offloadThreads`
    threads take in turn. A job is given the work, a reference for its outcome, the call's
    number and the wake pipe, and none of the core's state: what tells the call's waiter stays
    in the core's pool, as Lean no longer updates in place what another thread can reach. The cores count the calls whose work waits or
    runs in one count, `Cores.Shared.offloaded`, taken as `Offload.take` decides by one atomic
    `modifyGet` and given back once the work ends or the job is skipped, so the queue holds at
    most `offload_max` jobs. A thread skips a job after the stop or past its deadline, as
    `Offload.runs` decides. A thread that ran a job writes its outcome and its number to the
    core's `landed`, gives back its place, then wakes the core through the pipe. `offloadThreads`
    of 0 starts as many threads as cores. A call's deadline is
    the moment it starts and `requestTimeout_ms`. The pipe is closed by the last of the core, the
    jobs and the server to let it go, and the server lets go once every core has ended, so no
    write reaches a closed or reused descriptor. The core starts,
    finishes, drops at the stop and expires each call as `Offload`'s functions decide, tells
    each waiter once on its own thread, and takes every result at each turn. The queue is
    closed once every core has ended; the stop does not wait for work that runs.
  - *TLS.* The identity is loaded before the server listens, and `Running.reloadTls`, called
    at SIGHUP (`onHangup`), keeps the old one when the load throws, whose reason is OpenSSL's
    and holds no key; a core reads it when it takes a
    connection. A session is made on the core's thread, reads no file, and is used by that
    thread alone. What it gives, its alerts among it, is written before the socket closes.
    A read of the socket is fed to the session whole, and the socket is read only when the
    session has nothing to give. Without `tls` nothing of TLS is loaded or called.
  - *The path.* Each core has its own gate, with an equal share of `maxPending`, and its own
    request ids, a stride of 2^48 apart (`Cores.idSpan`). Each call it starts is the one
    `Router.decide` returned, and each reply it hands the gate is rendered once for that call's
    id.
  - *Refused.* An input that what stands behind the gate refuses is answered `503`: the gate
    arms a request right after it forwards its input, and the core answers that request.
  - *Wake.* Each core has a pipe made before any core starts, which wakes its loop from any
    thread: for offloaded work and for what stands behind the gate. At each turn of its loop
    the core lets what stands behind the gate do its work (`Behind.turn`).
  - *Protocols.* A request the `Upgrade` wants gets its protocol's state, by its head's id, as
    the gate answers it `101`, so an output of the same step that answers that id is the
    protocol's. When `Conn` hands the connection over (`Streaming.switches`), the protocol is
    told `attached`. From then on the core tells the protocol, not `Conn`, what the socket does,
    reads while it writes, tells it `sent` when the socket has taken every byte written, and
    writes and closes as it answers. Each answer to a request it handed on, each push, each tick
    and the stop reach it whether or not the socket is open. When the socket closes, a protocol
    not done is told `broken` once, and its state goes once `Upgrade.closed` holds.
  - *Streams.* A stream's head, pieces and pulls enter the core's gate as they are, not through
    the operators' front or `arrive`. The core keeps each stream's head id with its
    connection and tells the connection each answer as the event its kind says. After each
    write, and each time the socket takes what waited, it tells the connection `sent` once the
    socket holds no byte written, `Streaming.sentRounds` times at most. A stream's request enters
    the gate inside the connection's step, while the connection is out of its slot: every answer
    and every reply of the store reaches the connection through the core's work, after the step.
  - *Deadlines.* Each tick, `tick_ms` apart, a core passes every deadline that has passed to
    its connection or to the gate, breaks a connection whose client has not taken what was
    written for `write_ms`, and closes one that lingered `linger_ms`.
  - *Stop.* The acceptor looks whether the server stops before each wake, and closes the listening socket
    and its ends of the pipes. A core that sees the server stop, at its next tick, answers
    every request in flight `503`, tells every connection, and closes each connection it
    still finds in its pipe. It ends once it has read the pipe's end and holds no connection.
  - *Start.* `Cores.serveDispatch` listens once every core has started,
    and throws what a core that could not start threw, after the cores that did have ended.
- **Not tested:** a client that does not take what is written (`write_ms`), the wait of
  `linger_ms`, a socket still readable after 16 reads in a turn, an answer for an earlier use
  of a socket's number, a process with no file left for a connection, and
  that a core's count is published before, not after, its pipe has the connection.

### Serving with a store

`Lanes/Web/IO/Store.lean`, 133 lines\
`Lanes/Web/IO/Router.lean`, 1069 lines

- **Trusted:** `Db.Calls.handler` runs each call the port reads on a task of its own and hands
  its result back as an input, once. A call that throws is answered unknown. `Http.App.router`
  serves by the store's driver on loops exactly when the store's `WebStore.loops` says a loop
  does all that is asked, and else with `Http.Cores.offloaded`: each call's work, the call
  run to its end on an offload thread, writes its result to a reference that the core reads
  once it is told what became of the work, and answers as `Offloaded.result` decides. `Postgres.Typed.Driver.call` throws only
  between attempts: what an attempt throws, and what making the call's context throws, it
  catches itself ("The typed store's driver"). `Http.start` prints `Lifetime.notice` of the store's lifetime on standard error. `Db.Counts` applies `Tally` to its references
  with `modify`, which Lean makes atomic: a store's driver on a core writes that core's own
  (`Counts.part`), the offload threads of offloaded calls write one together, and `read` adds
  them. With `OpsConfig.telemetry`, `Cores.traced` records a span for a call the core started for
  a request that carries one, from the call to its reply, and hands the reply on unchanged; at
  most `open_max` are open on a core, and only that core's thread reads or writes them.

### Live routes served

`Lanes/Web/IO/Live.lean`, 407 lines\
`Lanes/Web/IO/live.js`, run by the browser, which `lanes lint` does not count

- **Does:** One thread steps the live machine (`Db.Live.step`) on the inputs that wait in one
  queue of at most `inbox_max`: the store's announcements, a stream's opening and watches, a
  tick every `tick_ms` and up to `jitter_ms` more, a re-check every `recheck_ms`, and a stream
  gone when it was not pulled for `lease_ms`. Each output waits for its stream's next pull,
  which `Live.render` answers. A live query is answered on the core's loop by the core's
  driver (`Cores.Driver.watch`), with the headers of `docs/LIVE.md` (`Live.Runner.watching`).
- **Trusted:**
  - The machine's state is on its thread alone, and each input is one step.
  - An announcement is sent blocking, so none is dropped for a full queue. A stream's opening, a
    watch, a tick and a re-check are refused when it is full: an opening or a watch ends the
    stream as `busy`, after `gone` is sent for it if it had opened; a tick waits for the next;
    and a re-check is sent again at the next tick.
  - An output is kept for a stream the runner holds, and dropped for one it has let go of; a
    stream is held before the machine hears it opened, and let go of before `gone` is sent.
  - The tokens' keys are the application's, the same on every instance (`docs/DEPLOY.md`).
  - The relay gives a live query's reply to what waits for its id, once, on the core's thread
    (`Cores.Place.seat`), and the gate of reads answers it as any read.
  - The browser runs `live.js` as written: it keeps the client's rules of `docs/LIVE.md`, which
    `LanesTests/LiveWatch.lean` checks as a model, not as this script.
- **Tested:** `LanesTests/LiveServe.lean`, on the store in memory and on PostgreSQL: the headers of a
  live route, a write told on the stream and one to another row not told, a re-check, a token
  not signed and too many tokens denied, the script served, and a start with no key refused.
  `scripts/test_live_js.py` runs `live.js` in Node with fake `fetch`, `EventSource` and timers:
  network error retries, `503`/`504` backoff and `unwatch` timer cancellation, `lanes-rewatch`
  backoff, the 16-token cap, `refused` stream reopening, empty `changed` payloads, `onerror`
  reconnection, snapshot monotonicity and `data-lanes-live` binding.
- **Not tested:** A full queue, a lease that ends, and `live.js` in a real browser. A full queue
  depends on how fast the machine's thread takes its inputs, which a test cannot fix.

### The sequencer of a sequenced table

`Lanes/Web/IO/Sequencer.lean`, 86 lines

- **Does:** One thread waits for a hint of `wait`, or `wake_ms`, then calls `number` until a
  call numbers fewer than `batch_max`, fails, or `calls_max` calls were made, until it is
  stopped.
- **Trusted:** `number` is a call of the program's `Sequenced.sequence`, whose numbering the
  model check of `LanesTests/Sequenced.lean` covers; the runner decides only when to call it. A call
  that fails is said on standard error, at most once a minute. Stopping sets a flag that the
  runner reads before each call, and waits for the runner to end: within `wake_ms`, after the
  call it is making.
- **Tested:** `LanesTests/Sequencer.lean`: a turn calls until a batch is not full, at most
  `calls_max` calls, and `wake_ms` wakes it with no hint. `examples/chat/Tests/Main.lean`: a line said
  is numbered on the store in memory, woken by `Database.written`, and on PostgreSQL, woken by
  the staged table's rule.

### The store in memory

`Lanes/Web/IO/Memory.lean`, 574 lines

- **Trusted:**
  - Each call and each start of a program is one `modifyGet` of the one reference, of
    `Memory.Held.call` or `Memory.Held.declare`. Lean's `modifyGet` takes the value, applies
    the function and puts the result back; a thread that finds it taken waits. So each step is
    made alone, which `Lanes.Db.Memory.keeps` takes as its `Busy` events.
  - A store's beginning is drawn from 8 bytes of `IO.getRandomBytes`, below
    `Memory.begin_max`, and drawing fails the start if they cannot be read. That two
    processes' calls do not meet (`hapart` of `keeps`) rests on it: two lives of n calls meet
    with a chance of about n in 2^43.
  - A process makes at most 2^55 − 2^44 − 7 calls (`hfew` of `keeps`: its beginning, below
    2^44, and its calls end by `Memory.next_max`, 2^55 − 8): a year at a billion a second.
  - A call's seed is 8 bytes of `IO.getRandomBytes`. A call whose bytes cannot be read is
    answered `unavailable` before it is stepped, so it changes nothing and draws no number.
  - `written` is given after each call that committed and changed something (`Memory.changes`),
    so that a sequencer whose call numbered nothing is not woken by it.
  - A commit that changed something is numbered, and announced with its changes, in the same
    `modifyGet` as its call, so listeners hear commits in their order; a listener more than
    `heard_max` behind hears `lost`. A listener stopped is taken out of the list, which holds
    at most `listeners_max`. A live query reads the tables and the count of
    commits at one `get`.
  - A call's order (`Handler.Ctx.order`) is its number plus one, and a call is numbered at its
    step, which is also its commit, so a call that began after another committed has the larger.
- **Tested:** `LanesTests/MemoryStore.lean`: tables taken and refused, numbers from the beginning
  given and apart at random, calls on loops by its driver and on offload threads.

### The worker of a jobs table

`Lanes/Web/IO/Jobs.lean`, 330 lines

- **Trusted:**
  - An attempt's answer, or `unknown` when it throws or gives none, is handed back with the
    job and lease it was emitted with.
  - An input that finds the inbox full is dropped, which the model allows. A job whose answer
    is lost is due again when its lease runs out.
  - Every tick carries the worker's salt, 8 random bytes drawn once at its start.
  - When work was found and free slots open up, the loop wakes the ticker immediately via `Hint`
    instead of waiting out `poll_ms`; when a listing returns empty, it sleeps `poll_ms`.
  - `Worker.startDbM` and `Worker.startDbMWith` dispatch `.due` listings as read-only queries via
    `store.query` and `.claim`/`.finish` via `store.exec`, mapping `Db.Outcome` to `Db.Result`.
  - An attempt over HTTP (`Jobs.http`) carries `Run.sentKey` in a header, in place of any
    value the call has there.
  - With `telemetry`, an attempt whose work names a span (`trace`) is recorded as its child,
    after the attempt and before its answer is handed back.
- **Not tested:** That two workers draw different salts. With one salt they claim the same
  jobs of a listing first, which costs claims that find their job taken and breaks no claim
  (`LanesTests/Worker.lean`, two workers with one salt).

### A hint to wake one waiter

`Lanes/Lib/Net/IO/Hint.lean`, 68 lines

- **Does:** The store in memory's `written`, PostgreSQL's listener, S3 credential refresh, and
  Redis subscribers give a hint, and a waiter waits for it or for a cancellable timeout.
- **Trusted:** `Hint` wakes its waiter on a hint given before or during `wait`, or after its
  timeout; one atomic `IO.Ref` prevents lost hints and concurrent-waiter clobbering, and a
  cancellable `Std.Internal.UV.Timer` leaves no sleeping timer behind.
- **Tested:** `LanesTests/Sequencer.lean`: a hint given before the wait is taken, a wait with none
  ends after its time, a hint is taken once, and concurrent waiters both wake without clobbering.

### The sign-in's IO

`Lanes/Web/IO/SignIn.lean`, 161 lines

- **Trusted:**
  - It prints no secrets (only a startup warning if a shared `key` is set without `claimUsed`).
  - When `secure = true`, `SignIn.start` rejects `http://` provider URLs so client secrets and
    Bearer tokens are never sent in cleartext.
  - Its key (unless a shared `key` is configured) and the state of each sign-in begun are 32 random bytes.
  - It calls the URLs of the provider it was configured with.
  - Verified `OAuth.Identity` values are passed directly to `onIdentity` via `SignIn.routes`
    (`Lanes/Web/IO/Router.lean`); no authorization code, token or client secret enters the system.
  - It gives each stage of `Lanes/Web/Auth/Callback.lean` what the stage before gave and the
    answer of the call it asked for, and decides nothing between them:
    - `claim` the provider's name, the states used as the callback arrives, and the wall-clock time
      it arrived, atomically claiming the state locally (and via `claimUsed` when configured)
      before contacting the provider's token endpoint;
    - the token endpoint the form `claim` gave, and `exchanged` its answer;
    - `known` the ticket `claim` gave, a fresh wall-clock time read after the token and key
      exchanges, the issuers `exchanged` named, and the keys `Keys.claim` and `Keys.put` gave
      under the provider's name;
    - the user API the URLs `Callback.next` names, in turn, until it names none, and `told`
      their answers;
    - `finish` the ticket `claim` gave and a fresh wall-clock time read after the identity was
      known.
  - The claim of a state and each decision on a provider's keys is one `modifyGet`.
  - A call that fails for a reason other than no answer from the provider is the server's
    `500`.
  - That nobody without the key makes a ticket is HMAC-SHA-256's (`Auth.sign`).
  - Without a shared `key` and `claimUsed`, the key and the states used are in memory, and a
    restart refuses the callbacks of sign-ins begun before it.
- **Not tested:** Two callbacks of one state at once, which only the `modifyGet` keeps apart; a
  fetch of the keys that fails while keys are held; a restart between a sign-in's start and its
  callback. `LanesTests/OAuth.lean` runs the flow end to end against a fake provider, one callback
  at a time.

### What the server tells its operators

`Lanes/Web/IO/Ops.lean`, 155 lines

- **Trusted:** `front` answers an operator's request without handing it on, and hands every
  other request on unchanged. With nothing configured it returns what it was given, so a
  system is the same with observability on as off.

### The HTTP client adapter's handler

`Lanes/Web/IO/Client.lean`, 445 lines

- **Trusted:**
  - Over `https`, `Net.Transport` ends an answer only on the server's `close_notify`, never on
    a plain TCP EOF, which an attacker can cause.
  - A call given up on leaves no socket, timer, or task behind: each call uses a cancellable
    `Deadline.Slot` that closes only the underlying socket on timeout (never racing `Tls.Session`
    or spawning a dedicated OS thread). This rests on `close` failing the read still pending,
    which is `Std`'s.
  - `Client.Pool` bounds the whole call (checkout, idle checks, exchange, and safe stale retry)
    by one total `timeout_ms`, reuses a connection only when `Response.Reader.receiveKeepAlive`
    returns `true`, discards connections past `idle_ms`, bounds origin pools by `hosts_max`, and
    retries a peer-closed reused socket at most once and only for safe methods (`GET`, `OPTIONS`,
    `HEAD`).
  - When `Config.proxy` routes an `https` call through an HTTP `CONNECT` proxy (`Proxy.route`),
    `Client` and `Client.Pool` connect TCP to the proxy, perform the bounded `CONNECT` handshake
    (`establishTunnelIO`), feed any trailing bytes into the TLS session, and verify SNI and the
    server certificate against the target host (`call.host`), never the proxy host.
- **Not tested:** A connection that never opens.

## Core and platform IO

### A deadline, resolver, and connection pool on network work

`Lanes/Lib/Net/IO/Deadline.lean`, 175 lines\
`Lanes/Lib/Net/IO/Resolve.lean`, 49 lines\
`Lanes/Lib/Net/IO/Transport.lean`, 159 lines\
`Lanes/Lib/Net/IO/Pool.lean`, 175 lines

- **Trusted:**
  - `Async.within` and `Deadline.Slot` use cancellable `Std.Internal.UV.Timer` timers stopped in
    `finally`, so a finished wait leaves no sleeping timer behind.
  - `Deadline.watch`, the one watcher of a connection's requests, sleeps no shorter than asked.
  - `Net.resolve` and `Net.resolveBytes` delegate IP literals to `Net.Address.of` and hostnames
    to `Std.Async.DNS.getAddrInfo`, picking via `Net.Address.preferred`.
  - `Net.Transport` wraps a TCP socket with optional OpenSSL `Tls.Session`, checking
    `session.closed` (`close_notify`) on TLS EOF and failing on truncation.
  - `Pool.Runner` numbers connections and clients from one counter (the premise of
    `Pool.never_again`), reports a connection opened only once it is, and on `close` refuses new
    and waiting checkouts, closes idle and returned connections, and joins tracked connect/close
    tasks. A timer that cannot be had closes the connection.

### Waiting for a stop signal

`Lanes/Runtime/IO/Signal.lean`, 52 lines

- **Trusted:** `awaitStopSignal` returns at SIGTERM, SIGINT or the end of the action it was
  given. Then it stops both waiters, so a second signal ends the process.

### Wall clock and randomness

`Lanes/Lib/Time/IO/Clock.lean`, 45 lines\
`Lanes/Lib/Crypto/Random.lean`, 34 lines

- **Does:** `Clock.wallMs` and `Clock.wallS` read the OS wall clock and fail closed (`IO.userError`)
  when the clock fails or returns a non-positive timestamp; `Clock.wallMsOrZero` is reserved for
  non-security log timestamps. `Random` wraps `IO.getRandomBytes` into `randomBytes`, `randomNat`,
  and `randomUInt64`.
- **Trusted:** `Std.Time.Timestamp.now` reads the OS wall clock and `IO.getRandomBytes` reads the
  OS CSPRNG.
- **Tested:** `LanesTests/Clock.lean`.

### Writing log lines

`Lanes/Runtime/IO/Log.lean`, 71 lines

- **Trusted:** A line is written whole, with its newline. The clock read is the wall clock
  (`Clock.wallMsOrZero`). A write that fails is dropped.

### The clock adapter's handler

`Lanes/Runtime/IO/Clock.lean`, 33 lines

- **Trusted:** It hands back the wall clock's time, never earlier than one it gave, nor
  earlier than the floor it was started with.

### Reading the environment

`Lanes/Runtime/IO/Environment.lean`, 39 lines

- **Trusted:** `IO.getEnv` gives the value the process was started with. Nothing sets a
  variable while it reads.

### Signature Version 4's IO

`Lanes/Web/IO/SigV4.lean`, 30 lines

- **Trusted:** The wall clock that `SigV4.now` reads is within the fifteen minutes of the
  service's that AWS allows. Every signed call rests on this.
- **Not tested:** `credentialsFromEnv`'s reading of the environment. A test could see it only
  in a process started with its own environment. Its parts, `Environment.vars` and
  `credentialsOf?`, are each tested.

## Service IO adapters

### The PostgreSQL client's IO

`Lanes/Services/Postgres/IO/Engine.lean`, 1150 lines

Unified non-blocking `Loop`-backed PostgreSQL transport (`Wire`), process-wide connection
`Budget`, shared DNS `HostBook`, HA multi-host failover (`targetSessionAttrs`), out-of-band
`CancelRequest`, single refcounted background `Loop` thread (`BgLoop`) with `IO.Promise`
bridge (`Session`, `Pool`, `BgListenerHandle`), and `Env.io`.

- **Trusted:**
  - Every `Session`, `Pool`, and `Listen` runs on the same non-blocking `Loop` transport (`Wire`)
    as HTTP cores, with at most one shared refcounted `BgLoop` thread for `Async` callers.
  - `Budget` enforces `Pool.Config.max` process-wide across all HTTP core loops and `BgLoop`;
    idle connections are shed when another core/pool contends for a slot.
  - A request has `timeout_ms` from its start; on timeout or `Session.cancel`, `Engine` fires a
    non-blocking out-of-band `CancelRequest` (`BackendKeyData`) and closes the session as `broken`
    so the request is answered `unknown`. Connecting and authenticating use `connectTimeout_ms`
    (defaulting to `timeout_ms`).
  - `verifyFull` passes `chainOnly := false` to `Tls.Session.startTrusted`, and `verifyCa` passes
    `chainOnly := true`. The connection is told `secured` only once the handshake is done, with
    `Certificate.endPoint` of the session's certificate. From then on every byte goes through
    `Channel.encrypt`/`decrypt`.
  - `Wire.ready` caps each socket wakeup at `readRoundsMax` (16) rounds and re-queues edge-triggered
    sockets (`moreReadable`) so large query results cannot starve HTTP connections sharing the loop.
  - `Pool` numbers connections and clients from one counter (`nextId`), so no number is used twice
    (the premise of `Pool.never_again`). A connection is reported opened only once it is.
  - A file's mode is read via C `stat(2)` (`Tls.fileMode`, zero subprocesses). A file whose mode
    `stat(2)` cannot give is treated as world-readable so a password file is refused rather than
    read unchecked.
  - Resolver threads (`SharedResolver`) and `BgLoop` join cleanly via `IO.wait` when released.
- **Not tested:**
  - A send that fails while its read stays open.
  - No mutant covers the numbering from one counter (`nextId`).

### The PostgreSQL listener

`Lanes/Services/Postgres/IO/Listen.lean`, 80 lines\
`Lanes/Services/Postgres/IO/Hub.lean`, 76 lines

- **Does:** Registers a `LISTEN` session on the shared `BgLoop` (`Engine.startBgListener`, zero
  dedicated per-listener threads), outside the pool, and wakes a waiter at each notification and
  once it listens. A lost session is re-dialed `retry_ms` later until stopped; why the last one
  did not listen is kept in `failure`. It sends a probe (`SELECT 1`) and closes the session as
  `Listen.Probe.wake` decides (`Lanes/Services/Postgres/Probe.lean`).
- **Trusted:**
  - A notification is a hint and no more: what was written is read from the rows, and a waiter
    woken late or not at all only waits for its time.
  - All socket IO, probing, and notification callbacks run sequentially on `BgLoop`.
  - `heard` is told each notification's payload in the order the session read them, and
    `listening` is told once `LISTEN` took effect, before any notification of that session.
- **Not tested:** The probe over TLS: the live test of a path that dies runs in the clear.

### The typed store's driver

`Lanes/Services/Postgres/IO/Core.lean`, 1462 lines\
`Lanes/Services/Postgres/IO/Database.lean`, 241 lines\
`Lanes/Services/Postgres/IO/Migration.lean`, 52 lines

`IO/Core.lean` is the unified typed-store driver for both `Async` callers (`Pool` on `BgLoop`,
supporting legacy `Db.Txn`/`Program`, v0.1 `DbM`/`SqlOp` with 1-RTT `DbM.both` pipelining, and
`prepare`/`migrate`) and direct HTTP core loops (`Driver.backend` using `Engine.Wire`, sharing
the pool's process-wide `Budget` and HA multi-host `HostBook`). `IO/Database.lean` is
`Postgres.Database`, the store `main` chooses. `IO/Migration.lean` runs a migration's SQL from
given rows in a transaction it rolls back, for the oracle and an application's checks only
(`Lanes.Services.Postgres.Testing`).

- **Trusted:**
  - An attempt is `BEGIN ISOLATION LEVEL SERIALIZABLE` (or `SERIALIZABLE READ ONLY` for queries),
    one statement (or 1-RTT pipelined batch for `DbM.both`) per step, `COMMIT`, and `ROLLBACK`
    when it ended otherwise. Retry/backoff/deadline/id-memoization follow `Lanes/Db/CallFlow.lean`.
  - On HTTP core loops, TLS, HA multi-host failover (`targetSessionAttrs`), DNS refresh
    (`HostBook`), 16-round read caps, and out-of-band `CancelRequest` on query timeout all run
    directly through `Engine.Wire`.
  - On HTTP core loops, the driver tells `Lanes.Pool.step` each checkout, opening, failure,
    checkin and expiry, acquires/releases slots from the shared `Engine.Budget`, and sheds idle
    connections when another core or `BgLoop` contends for a slot.
  - `BEGIN` goes with the first operation's statement (or `DbM.both` batch) as one request
    (`Request.beginThen` / `Request.batch`). After an error in a batch PostgreSQL skips every
    message up to the `Sync`, so a statement sent with a `BEGIN` that failed is not run.
  - An attempt of a transaction with no operation sends nothing and takes no connection
    (`Sql.start` / `DbStage.begin`).
  - It takes ids only as `Ids.Supply.take` and `Ids.Supply.refill` say (and lazy retry-memoized
    `DbM.IdMemo` for `DbM.freshId`). A `nextval` on a sequence of increment `block` answers a
    value no other caller is given within `block`.
  - A call whose request the program names `ordered` takes no held id: its ids are of a block
    fetched for it, and its order (`Handler.Ctx.order`) is the block's first. `nextval` on a
    sequence with `CACHE 1`, which `prepare` requires, answers each caller a larger value than any
    it answered before, so a call that began after another committed has the larger order
    (`LanesTests/PostgresSequenced.lean`). Without a source of ids such a call is answered
    `unavailable`.
  - PostgreSQL at `SERIALIZABLE` behaves like the model (`Lanes/Db/Model.lean`). This is a
    premise of every theorem proved against the model.
  - A live query's attempt sends `SELECT pg_current_snapshot()` with `BEGIN`, so its text is the
    snapshot every later statement of the attempt reads at, since the attempt runs at
    `REPEATABLE READ` or above (`Sql.isolation true`). A write's attempt sends what
    `Live.announcement` makes of the changes its operations' answers give (`Op.changes`) as one
    statement before `COMMIT`: a row of `Live.table` keyed by `pg_current_xact_id()`, which is
    there exactly when the transaction commits. A snapshot sees a transaction exactly when its id
    is below `xmin`, or below `xmax` and not in progress (`LanesTests/PostgresLiveStore.lean`).
  - `Database.listen` runs one read at a time on a thread of its own, each `Live.Reader.read`
    in one statement, so the rows it answers are those of its own snapshot. It tells what
    `Live.Reader.step` heard, in order, timed when the read began, and sends the `DELETE` it
    chooses. A snapshot sees every transaction an earlier one saw, so a row let go of was seen
    by a read that began within half of `keep_ms`; this holds across instances whose clocks
    drift by less than half of `keep_ms` over it. Stopping waits for the read in flight.
  - `Database.start` creates `Live.table` for a program with live tables, under the lock of the
    migrations, before any of its calls runs.
  - An attempt begins `READ ONLY` when `Sql.isolation` says so. PostgreSQL gives such a
    transaction the reads the model gives a transaction that only reads. By its documentation
    they are valid once it has committed.
  - `migrateOnce` runs the pending migrations in one transaction under an advisory lock, and
    does what `Sql.plan` decides: it refuses, rolled back and running nothing, when a recorded
    migration's text changed (`LanesTests/PostgresMigrations.lean`).
  - `Database.start` runs a program's calls only after `prepare` found no problem, and only
    when a call takes no more ids than a block of the store's source. Every program started on
    one `Database` draws from its one `Source`.
  - Nothing in an attempt throws once its `COMMIT` has been sent: `Session.exec` answers a
    reply that is lost as `unknown`, and handing the connection back (`Pool.withSession`)
    does not throw. `Driver.attempts` catches whatever an attempt throws and takes the attempt
    as one that did not commit (`Attempt.dropped`), which `Retry.next` tries again. So an
    exception thrown after `COMMIT` was sent would run again a transaction that may have
    committed.
- **Not tested:** On a core's loop: a connection lost after `COMMIT` is sent, the deadlines of
  a request and of a connection that opens, the pool's refusal and a checkout that expires, a
  fetch of ids that fails, and SCRAM. `LanesTests/PostgresCores.lean` runs only beside a PostgreSQL.
  On tasks, no mutant covers these three.
  - That an attempt is `SERIALIZABLE`. Read committed differs only when two calls interleave so
    that each writes what the other read. A test cannot arrange that through handlers whose
    transactions run whole, and the oracle's three calls at once find it only by chance.
  - `migrateOnce`'s advisory lock, which matters only when instances start at once.
  - The `ROLLBACK`. Without it the connection goes back in a failed transaction, which
    `Conn.reusable` refuses, so the pool closes it and no test can tell.

  A `BEGIN` that fails with its statement is not tested against PostgreSQL: a primary refuses
  none the driver sends. `LanesTests/PostgresConn.lean` checks the connection against a model of
  the server that refuses one.

### SQLite as a store

`Lanes/Services/Sqlite/IO/Database.lean`, 1013 lines

- **Does:** `Sqlite.Database`, the store an application's `main` gives a server for a `sqlite:`
  URL (`LanesTests/Sqlite/Todo.lean` chooses it so; what `lanes new` writes refuses it): its connections
  managed by `Lanes.Pool.Runner` (bounded by `checkoutTimeout_ms`), each attempt on a free one off the
  thread that asked, its start, its calls and its ids. On tasks an attempt runs on Lean's managed task
  pool; on loops on an offload thread of the server (`Cores.Seat.offload`), and the core's driver
  (`Database.Core`) waits out each backoff.
- **Trusted:**
  - A connection is given back in `try/finally` only once its attempt has ended, so no two attempts
    share one. A file's connection whose attempt threw or left a transaction open is returned as
    not reusable so `Pool.Runner` closes it and opens a fresh one on demand.
  - On loops the core's driver is used by the core's thread alone. An attempt's job writes what
    it ran to a reference of its own before the core is told, and the core reads it only when
    told `done`: what it is told of the attempt is `Offloaded.classify`'s, and an attempt is
    tried again only as `Retry.next` says of that, so one that may still run is never tried
    again. An attempt still queued for a thread past its deadline is skipped and so `unknown`
    too, though it never ran. Checkout waits are bounded by `checkoutTimeout_ms`.
  - A file is set to write-ahead logging and `synchronous = FULL`, each answer checked at the
    connection's opening, under which SQLite has a
    commit on the disk before it answers it, so a committed write survives a restart and a
    loss of power (contract 4).
  - Every attempt of a call runs at the call's one context: the wall clock, 8 random bytes and
    the ids the supply gives. A block of ids is used only once the transaction that moved
    `lanes_ids` past it is answered committed, so the blocks given are disjoint in every life
    of a file (the premise of `Ids.Supply.given_nodup`). A database in memory begins at
    random below `Memory.begin_max` blocks of `Memory.block`, as the store in memory does, and
    trusts what it trusts for that (`hapart`, `hfew` of `Lanes.Db.Memory.keeps`, which is not
    proved of this store): its ids advance `Config.block` at a time, so two lives of n blocks meet
    with a chance of about n · `Config.block` / 256 in 2^43, four times the store in memory's by
    default.
  - A call whose request the program names `ordered` takes no held id: its ids, and its order,
    are of a block it takes, and blocks are taken in transactions on the one file, so a call that
    began after another committed has the larger order. Each such call uses a block, so the chance
    above counts one block for each, and what was held of a lane is let go.
  - `start` runs the migrations and makes the store's tables in one `BEGIN IMMEDIATE`
    transaction, so instances started at once on one file run each migration once. It reads
    the migrations recorded, with their hashes, in that transaction, and sends what
    `Store.migrationSteps` gives, in order, or nothing when it refuses.
- **Not tested:** a connection replaced after a `ROLLBACK` failed; a loss of power.

### The Redis client's IO

`Lanes/Services/Redis/IO/Client.lean`, 168 lines\
`Lanes/Services/Redis/IO/Pool.lean`, 68 lines\
`Lanes/Services/Redis/IO/Subscriber.lean`, 179 lines\
`Lanes/Services/Redis/IO/Hub.lean`, 65 lines

- **Does:** A TCP socket wrapped in `Net.Transport` (TLS through `Tls.Session` when
  `TlsMode.trustFor` returns a trust: plaintext on loopback, system TLS on remote hosts by
  default), and the connection (`Redis.Conn.step`), the pool's policy (`Pool.step`) and the
  subscriber (`Redis.Subscriber.step`) told what happened and obeyed.
- **Trusted:**
  - A session is used by one task at a time: `Session.exec` sends a command and reads until its
    reply, and nothing else reads the socket meanwhile.
  - Connecting and authenticating have `timeout_ms`, and each command its deadline, through
    cancellable `Deadline.Slot`. When one passes, the connection is told `broken`, the socket is
    closed, and the reply is `unknown`. A pool's command has its call's deadline in all, waiting
    for a connection included.
  - A send that fails is told as a broken socket, and so is a read that fails, gives no bytes,
    or hits TLS EOF without `close_notify`.
  - TLS uses `Tls.Session.start`: the server's certificate must chain to the trust and be for
    `host`. From then on every byte goes through `Net.Transport`.
  - The pool numbers connections and clients from one counter, so no number is used twice (the
    premise of `Pool.never_again`). A connection is handed back whatever its command does, and
    a command is not sent when checking out took the whole deadline.
  - The subscriber's one task reads its connection, sends on it and tells it, so its TLS and its
    `Conn` have one thread. A read in progress is kept across the probe's sleeps, not started
    again. It hands on what the pure subscriber answers, in order, and opens the connection
    again after the delay it answers (via cancellable `Hint.wait`), until `Handle.stop` closes
    any connecting or active socket and joins the subscriber task.
  - A connection made by `connect` that cannot have a socket, or whose connecting throws, is
    `none`: the pool is told it failed, and the subscriber tries again.
  - `Session.exec` drops the pushes a pooled connection holds: no command the pool sends
    subscribes, so none comes but by a server's own choice.
- **Not tested:** A send that fails while its read stays open; a TLS session through the pool
  or the subscriber (the live test of TLS connects one session); the probe against a connection
  dropped without a word (its decisions are tested pure); a socket that cannot be had.

### The S3 client's IO

`Lanes/Services/S3/IO/Client.lean`, 152 lines

- **Does:** Runs signed S3 calls and multipart uploads over `Http.Client.Pool` (caching each
  multipart part's slice and SHA-256 across retries).
- **Trusted:**
  - It formats and logs no secret. `SigV4.Secret` makes that hard (it prints as `<secret>`) but
    does not prevent it.
  - It catches nothing: what reading the source and the client give or throw is a value
    (`observing`), classed by `SigV4.Outcome.ofSource` and `ofClient` (`LanesTests/SigV4.lean`).
- **Not tested:** A real store (AWS, MinIO).

### The AWS credentials' IO

`Lanes/Services/S3/IO/Credentials.lean`, 204 lines

- **Trusted:**
  - `start` runs the initial fetch synchronously before returning and then ticks `S3.Refresh.step`
    at least once a second via cancellable `Hint`, holding each fetch to its deadline on the
    monotonic clock, which does not go back. `stop` wakes and joins the refresh task (`join` / `close`).
  - `AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE` takes precedence over `AWS_CONTAINER_AUTHORIZATION_TOKEN`
    on initial load and every refresh, and is read only when a container URI is configured and static
    keys are absent.
  - It prints nothing and keeps no value in a failure's reason.
  - It catches nothing: what the client gives or throws is a value (`observing`), classed by
    `Imds.classify`. A token file that cannot be read throws from `origin`.
  - The wall clock is right to within `skew_ms`.
- **Not tested:**
  - AWS's metadata service and ECS's endpoint themselves.
  - That it ticks at least once a second, and that the fetch's deadline is on the monotonic
    clock. These matter only when the wall clock is stepped, which a test cannot do.
  - The jitter it draws, which no test can tell from another draw.
  - `origin`'s reading of the environment. A test could see it only in a process started with its
    own environment.

## Trusted Lean

### The HTTP wire format

`Lanes/Web/Http/Wire.lean`, 694 lines\
`Lanes/Web/Http/Grammar.lean`, 75 lines

- **Trusted:** This is pure code. These parts of it are tested, not proved, and the rest is
  proved.
  - What the reader makes of the forms a server may send that the writers do not write, such
    as a reason phrase, `HTTP/1.0`, a trailer, or a body after interim responses.
  - That the reader refuses what cannot be one response, such as two lengths that differ, a
    length beside a coding, or a folded header.
  - `Request.wireHead` and `Response.readHead`, for `HEAD`. The reader takes no body whatever
    the headers say.
  - That the bytes of `Request.wire` are its lines, each ended by CRLF. The theorems about the
    request writer are about the lines.

### The template macro

`Lanes/Web/Html/Syntax.lean`, 214 lines

- **Trusted:** It produces the `Html` element the template shows. What it produces is
  type-checked, but this is not proved.

### Standalone raw SQL queries

`Lanes/Db/RawSql.lean`, 49 lines

- **Does:** Standalone read-only raw SQL query descriptor (`RawQuery Db E α`), kept strictly
  outside `DbM` so `DbM.liftQuery` cannot lift it into a writable `TxnM`.
- **Trusted:** The application-supplied `spec` and `tables` footprint are trusted to match what
  the raw SQL string computes and reads; SQL backends enforce read-only execution
  (`BEGIN READ ONLY` on PostgreSQL, `PRAGMA query_only = ON` on SQLite).

### Unproved runtime and PostgreSQL state-machine modules

`Lanes/Services/Postgres/EngineState.lean`, 713 lines\
`Lanes/Services/Postgres/CoreState.lean`, 619 lines\
`Lanes/Web/LiveState.lean`, 474 lines\
`Lanes/Web/CoresTypes.lean`, 225 lines\
`Lanes/Web/ServerConfig.lean`, 124 lines

- **Does:** Pure state structures, step transitions, and configuration types extracted from the
  PostgreSQL engine/core loops, live-route server hub, and per-core HTTP runtime (`IO/` shells).
- **Trusted:** These modules have no proved soundness theorems yet; they are exercised by the live
  PostgreSQL, live-route, and per-core HTTP test suites (`LanesTests/PostgresStore.lean`,
  `LanesTests/PostgresCores.lean`, `LanesTests/LiveServe.lean`, `LanesTests/CoresLive.lean`).
- **Not tested:** Formal invariants over arbitrary interleavings of `EngineState`, `CoreState`, and
  `LiveState` transitions.

### What pure code decides is not listed

The decisions the entries above perform are pure Lean, proved or tested, so no entry holds
them. MD5 and PBKDF2 (`Lanes/Lib/Crypto/Md5.lean`, `Lanes/Lib/Crypto/Pbkdf2.lean`) are tested
against their RFCs' vectors and libpq's answers, not proved.

## Assumptions the runtime makes

- **Progress.** No statement about time is proved. On loops (`Http.Cores.serveDispatch`), it is
  assumed that a core's ticks pass each deadline that stays armed, the gate is given each result
  of a call, each call is started and each answer written, and the store answers every call
  (`Db.Answers`).
- **A jobs table's time.** Assumed: a lease (`lease_ms`) outlasts an attempt (`attempt_ms`) on
  the worker's clock, so a job is not attempted twice at once. With instances' clocks apart by
  more than the difference it may be, and the idempotency key makes the second attempt take no
  effect.
- **The gate.** The theorems in `Lanes/Web/Http/Gate.lean` and `Lanes/Web/Http/GateSound.lean`
  are about `Gate.admit`, `Gate.receive`, `Gate.expire`, and their ordered-set implementation
  `Gate.Pending`. They hold of the server as far as the entry "The server on loops" does.
- **Cryptography.**
  - Tested, not proved: that the references in `Lanes/Lib/Crypto/Sha256.lean`,
    `Lanes/Lib/Crypto/Hmac.lean` and `Lanes/Lib/Crypto/ChaCha20Poly1305.lean`, and
    `Lanes/Lib/Crypto/Hkdf.lean` over the bound HMAC, compute SHA-256, HMAC-SHA-256, HKDF and
    ChaCha20-Poly1305, and that a Signature Version 4 signature is the one AWS computes.
  - Assumed: HMAC-SHA-256 is a pseudorandom function, so nobody without the key can make a
    tag. Session cookies, form tokens and Signature Version 4 rest on this.
  - Assumed: Argon2id makes a password hash slow to guess from, at the cost it was made at.
  - Assumed: under a key nobody else has, AES-256-GCM and ChaCha20-Poly1305 keep a message
    secret and let nobody make one that decrypts, while no nonce is used twice under the key.
  - Assumed: nobody without an Ed25519 secret key makes a signature that checks under its
    public key, and nobody with two public keys of X25519, or two of P-256, and neither secret key
    tells their shared secret from random bytes.
  - Assumed: HKDF's output is a key as good as random when its keying material has the
    entropy of one.
- **Identity providers.** Assumed:
  - The provider's JWK Set, fetched over TLS from the URL its preset names, holds only its
    keys.
  - The provider signs only tokens it means, and answers its token endpoint and user API only
    for codes and tokens it issued.
  - A preset's endpoints and issuers are the vendor's (`Lanes/Services/Oidc/`).
  - The wall clock is within `Settings.skew_s` of the provider's.
- **AWS's role credentials.** Assumed, as AWS documents: the metadata service and a
  container's endpoint give credentials of the instance's or the task's role, with an expiry
  that is right, and new ones at least five minutes before the old ones expire. IMDSv2's
  session token is required for every request but its own.
- **Models of external services.** A theorem about a system beside a model of a service holds
  of the real service only as far as the service does no more than its model allows. That is
  assumed, and checked against recorded runs (`oracles/README.md`), with these limits:
  - Moto, which the S3 and multipart models are checked against, is a reference, not AWS.
  - The payment model is tested only against a fake Stripe and runs written by hand.
    stripe-mock reads no idempotency key, runs no payment and sends no webhook, so no run of
    the model is recorded from it. A payment service's idempotency keys expire after 24 hours, and the
    model's do not.
  - The object store's model assumes read-after-write, as S3 has promised since December 2020
    and MinIO gives.
  - The multipart model assumes that S3 makes the object of exactly the parts a Complete
    lists, that an ETag names a part's content (an MD5, unless the bucket encrypts with KMS),
    and that a Complete sent again with the same listing is answered as the first. It is not
    tested against S3.
  - The model `Clock.wall` assumes properties of the host's clock and is not tested against a real
    system.
  - The Redis, cache and pub/sub models are checked against one `redis-server`, and one Valkey,
    on one machine. A failover between replicas is not run: a restart from a snapshot stands in
    for one. The cache model's leases are memcached's and are not checked against memcached.

## Trusted by tests, not by applications

The test kit (`Lanes/Testing/`) and the fakes of services beside it. No deployed system
imports them, and their lines are not counted above. The tests that run against them rest on
them:

- A fake that accepts what the real service refuses makes a test pass that should fail.
- A test on the store in memory (`Lanes/Web/IO/Memory.lean`) sees no conflict, failure or lost
  answer, as PostgreSQL may give.
- The fake S3 (`Lanes/Services/S3/Testing.lean`) checks a signature and judges a form with
  Lanes' own functions. So it does not check that those are S3's.

## Not trusted

Lean checks database transactions and handlers, the model checker (`Check.search_sound`,
`Check.system_sound`), the refinement theory and every theorem in `Lanes/`, `LanesTests/` and
`examples/`.

The checker's theorems hold for states whose `==` is equality, or a driver state whose `==` is
an equivalence with a matching hash that the driver respects, and for properties that do not
tell merged worlds apart.

No `sorry`, `axiom`, `unsafe` or `@[implemented_by]` appears in them. `@[extern]` appears only in the files under "Native C bindings and vendored C" and
`Lanes/Lib/Net/IO/Loop.lean` under "The server on loops".
