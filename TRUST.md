# What Lanes claims, and what it rests on

One ledger. The first part says how to read it. The second lists everything Lanes runs and does not prove, and what it assumes. The third lists each thing Lanes claims, with its status and the entries of the second part it rests on.

# How to read this

Each item is one thing Lanes claims, or one thing it does not: a sentence, a status word, then the evidence. The file holds what a person building on Lanes relies on, and what they must not assume. A theorem that is a step toward another is in its axiom gate only. The status words:

- **proved**: theorems, each in an axiom gate, which stops compiling when a `sorry` or a new axiom reaches it.
- **model-checked**: every run of a small instance, by the checker.
- **differentially tested**: generated inputs compared with the real engine or another implementation (`oracles/README.md`).
- **tested**: tests someone wrote.
- **enforced**: a rule of `lanes lint` or `lanesReach`, checked on every change.
- **measured**: a benchmark, in the file that has the numbers.
- **rests on**, after the evidence, names the entries of the foundations below that the claim also needs: code that is tested and cannot be proved, vendored code, or an assumption.
- **not proved** and **limit** are not evidence: the first says what nobody should read into another claim, the second what the design accepts.

## How strong each status is

A claim is as strong as the weakest thing it rests on. A line whose theorems are followed by **rests on** is proved of Lanes' pure code and its models, and holds of a running system only as far as those entries do. A theorem beside a model of PostgreSQL, a browser or a payment service says nothing of the real one beyond what the tests of that model show.

| Status | What backs it | What can still be wrong |
| --- | --- | --- |
| **proved** | The Lean kernel, for every input | The statement says less than its sentence; the model it is about differs from the real thing |
| **model-checked** | Every run of a small instance, by a checker proved sound (`Check.search_sound`) | A fault the model lacks, or a failure that needs a larger instance |
| **differentially tested** | Generated inputs compared with the real engine or another implementation | An input the generator does not draw; for PostgreSQL, histories of more than three transactions |
| **tested** | The cases someone wrote | Any other case |
| vendored | Third-party code as released, pinned by checksum, tested through its binding | Its own defects |
| assumed | Nothing, by design: cryptography, durability, clocks, vendors' contracts | The world differs |
| **measured** | A benchmark run | Another machine or load. Time and memory have no other evidence: no theorem bounds either |

IO and C cannot be proved in Lean. They are tested, and the foundations list every such file with its line count, what its tests leave out, and what is assumed of it.

## Which evidence a property gets

- Safety over every reachable state or every input, where a violation is silent or costly, gets a proof. Invariants, isolation between accounts, at-most-once effects and access policy are of this kind.
- A failure that needs an interleaving, a crash, a retry or a late reply is model-checked with faults on, and the bound is stated.
- Agreement of a model with PostgreSQL, SQLite or a protocol cannot be proved and is differentially tested.
- That a behaviour happens at all is tested or witnessed by one run; that it always happens is proved.

Two levels follow different defaults. Lanes' pure library is proved once for every application: a pure definition with no theorem is a defect unless the foundations list it with its evidence. An application has a floor that `lanesReach --app` enforces (a closed write set, a theorem that each command commits, a `Migration.Keeps` theorem for each migration that changes rows) and, above it, the properties it chooses to state and prove; the rest of its behaviour is tested. The gates check that a theorem exists, not that it says enough: reading the statements is a person's work.

Three subjects carry these statuses, and a property of a deployed application needs all three. An application's own theorems (its `Proofs/`) are as strong as the invariants it states. Lanes' pure library is proved once for every application. The runtime and the outside world are tested, vendored or assumed.

What a person reads: the statements of the gated theorems and the definitions they name (an application's are in its `SPEC.md`, the receipt without proofs that `lake exe lanesReach --app <dir> --receipt --write` writes and that `lanesReach --app <dir>` fails on when it differs from the build, with each route's method, path and whether a login is required), the models of outside services, an application's migrations and the IO it gives its routes and workers, and the **Assumed** and **Not tested** lines of the foundations. Proofs need no reading.

`lanes lint` (rule `claims`) fails when a name given as proved is not, in full, a name an axiom gate checks. The gates are the files of `LanesTests/Axioms/` and each example's own, such as `examples/rookery/Proofs/Axioms.lean`. A new claim or limit is added here in the change that makes it true. A claim whose evidence says less than its sentence is a defect (`SECURITY.md`).

# Foundations: code outside the proofs, and assumptions

Everything Lanes runs and does not prove is listed here: IO, C, the pure modules that are tested
and not proved, vendored code and assumptions. A property of an application is only as strong as
this list. Add an entry in the same change that adds such code.

Each entry names its files with their line counts, which `lake exe lanes lint --fix` writes and
`lanes lint` checks (rule `unproved-size`), followed by:

- **Does:** what the code is, where the heading does not say.
- **Assumed:** what the tests do not show and a reader takes on faith.
- **Not tested:** the gaps.

Assumed of every entry below that performs IO: it performs what its pure module decides, in order
and unchanged, and reports each event when it happened. Pure modules and tests are found from the
code, and theorems from the claims below.

## Assumed of every Lean program

The Lean kernel, compiler and runtime, `Std.Async`, `Std.Sync`, `Std.Net`, libuv, the C
toolchain, the operating system and the hardware.

## Native C bindings and vendored C

Lanes uses one cryptography library: the OpenSSL that Lean's toolchain ships and links into
every executable.

Assumed of every C file (`native/`):

- It declares OpenSSL's functions and constants in `native/ossl_abi.h` as the linked OpenSSL
  4.1.0 does, without OpenSSL 4-removed `ENGINE *` prototypes. `scripts/tls-declarations.py`
  checks `native/ossl_abi.h` and each C file in CI against the system's headers (3.0 on Ubuntu
  24.04, which lacks `OSSL_PARAM_clear_free`). So a declaration that 4.1 changed and 3.0 did not
  would pass.
- It reads its arguments without taking them over, and frees what it makes.

### The C

`native/ossl_abi.h`, 167 lines\
`native/lanes.c`, 114 lines\
`Lanes/Lib/Crypto/Native.lean`, 111 lines\
`Lanes/Lib/Crypto/Pbkdf2.lean`, 66 lines

- **Does:** The C binds what Lean cannot express or check: OpenSSL's SHA-256, HMAC-SHA-256,
  PBKDF2-HMAC-SHA-256 (`PKCS5_PBKDF2_HMAC`), `CRYPTO_memcmp`, and Argon2id. `randomBytes` uses
  Lean's `IO.getRandomBytes`.
- **Assumed:**
  - OpenSSL's code for those five.
  - The C computes what its Lean reference does (`Sha256.reference`, `Hmac.reference`,
    `Pbkdf2.deriveReference`, `Bytes.sameReference`). Theorems are about the reference, and hold
    of the binary only as far as the C computes the same. When OpenSSL returns an error — or when
    an `int`-bounded parameter exceeds `INT_MAX` (the key length for HMAC-SHA-256; password length,
    salt length, `iterations`, or `length` for PBKDF2; SHA-256 and HMAC-SHA-256 messages take
    `size_t`) — SHA-256, HMAC-SHA-256, and PBKDF2 return `none` from C (or fail the Lean bound
    check for PBKDF2 `iterations`/`length`) and abort fail-closed via `cryptoFatal`
    (`lean_internal_panic`) rather than falling back to their timing-unsafe pure Lean references.
  - Argon2id has no reference: that it is Argon2id is OpenSSL's. `lanes_argon2id` returns
    `Option ByteArray` (`none` when OpenSSL cannot run it or allocate the requested memory).
  - `CRYPTO_memcmp`, SHA-256, HMAC-SHA-256, and PBKDF2 take a time that depends on the lengths of
    their inputs only.

### TLS

`native/tls.c`, 419 lines\
`Lanes/Lib/Net/IO/Tls.lean`, 246 lines

- **Does:** The C binds OpenSSL's TLS and `stat(2)` helpers (`fileMode` and `fileStamp`). A
  session does no IO: it is fed the bytes that arrived and gives the bytes to send.
- **Assumed, server sessions:**
  - An identity is the certificate chain and an unencrypted private key, read once from two
    PEM files. OpenSSL verifies that the private key matches the certificate at load time
    (`SSL_CTX_check_private_key`). An encrypted key is refused.
  - The C asks OpenSSL for these settings. At least TLS 1.2. Of TLS 1.2's suites, only ECDHE
    with AES-GCM or ChaCha20-Poly1305. TLS 1.3's suites as OpenSSL has them. No renegotiation
    (`SSL_OP_NO_RENEGOTIATION`). ALPN `http/1.1`
    when the client offers it, `no_application_protocol` when it offers only others, and
    service when it offers none. One certificate whatever the SNI. No client certificate.
  - It writes a key, or anything else, only into OpenSSL. An error is OpenSSL's reason.
- **Assumed, client sessions:**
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
    calling OpenSSL, and so is a name that starts with a dot, which OpenSSL would match
    against every name under that suffix.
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

`native/verify.c`, 83 lines\
`Lanes/Lib/Crypto/Verify.lean`, 56 lines

- **Does:** The C says, with OpenSSL, whether a signature signs a message under a public key:
  RSASSA-PKCS1-v1_5 with SHA-256, RSASSA-PSS with SHA-256 / MGF1-SHA256 / 32-byte salt (`PS256`),
  ECDSA on P-256 with SHA-256 (`ES256`), or Ed25519 (`EdDSA`).
- **Assumed:**
  - OpenSSL's RSA (PKCS #1 v1.5 and PSS), ECDSA, Ed25519 and DER code.
  - The key, a DER `SubjectPublicKeyInfo`, is refused unless read whole.
  - OpenSSL refuses P-256 points off the curve and invalid Ed25519 points.
  - It does no IO and chooses nothing.
  - RSASSA-PKCS1-v1_5 has a Lean reference, `Rsa.verifyReference` (RFC 8017 §8.2.2), which the
    binding is compared with. RSASSA-PSS, ECDSA and Ed25519 have none.
- **Not tested:** The keys made by `openssl` are skipped where there is no `openssl` command.

### Authenticated encryption

`native/aead.c`, 120 lines\
`Lanes/Lib/Crypto/Aead.lean`, 104 lines

- **Does:** The C encrypts and decrypts with OpenSSL's AES-256-GCM and ChaCha20-Poly1305: the
  ciphertext, then a 16-byte tag.
- **Assumed:**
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
    OpenSSL cannot seal). `Aead.encrypt?` returns that `Option` directly for both AES-256-GCM and
    ChaCha20-Poly1305; `Aead.encrypt` takes a ChaCha20-Poly1305 key only and aborts fail-closed
    via `cryptoFatal` (`lean_internal_panic`) if OpenSSL cannot seal, rather than falling back to
    the timing-unsafe reference.
- **Not tested:**
  - A message over 2^30 bytes, which goes to OpenSSL in pieces.
  - That the plaintext of a message whose tag fails is cleared before its memory is given
    back. No test reads memory that was freed.
  - The time taken.

### SQLite's binding

`native/sqlite.c`, 363 lines\
`Lanes/Services/Sqlite/IO/Binding.lean`, 69 lines\
`Lanes/Services/Sqlite/IO/Session.lean`, 101 lines

- **Does:** `native/sqlite.c` binds a connection, a statement prepared on it and a run of the
  statement. `IO/Session.lean` keeps a connection's statements prepared and runs an attempt as
  `Stage.begin` and `Stage.next` say (`Lanes/Services/Sqlite/Attempt.lean`).
- **Assumed:**
  - The C reads its arguments without taking them over, and frees what it makes. Paths with
    embedded NUL bytes are rejected in `lanes_sqlite_open`, and statement text with one in
    `lanes_sqlite_prepare`, where SQLite would read no further. Each prepared statement retains a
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
  - `Session.attemptDbM` is `partial`: each answer moves its stage on, and a transaction has
    finitely many operations.
- **Not tested:** an answer of `SQLITE_IOERR`, `SQLITE_FULL` or `SQLITE_NOMEM` from a real
  disk; `LanesTests/Sqlite/Sql.lean` checks what an attempt does with each at `BEGIN`, at an
  operation and at `COMMIT`, as a value. A `ROLLBACK` that fails.

### SQLite

`native/sqlite/sqlite3.c`, third-party: SQLite 3.52.0, the amalgamation as released, SHA-256 `a503acc9fe98f628eed36eb2aa2116a26f2541270d757f9b7cdbc2f19eb72b8f`\
`native/sqlite/sqlite3.h`, third-party: SQLite 3.52.0, SHA-256 `37537d6131c1d2e507b34a6cee5590e27cedb7d82f543f257afbc72c0cbbcc22`

- **Does:** SQLite, in the public domain, vendored as its authors released it and not counted
  in the line total. Only a program that imports a module of `Lanes.Services.Sqlite` builds
  and links it (`lean_lib LanesSqlite` in `lakefile.lean`), with the options of the target
  `sqliteAmalgamation` there. `lake test` checks both files against these checksums.
- **Assumed:**
  - SQLite does what its documentation says. A transaction happens whole or not at all. One
    connection writes at a time: `BEGIN IMMEDIATE` takes the lock to write, or answers
    `SQLITE_BUSY` once the connection's wait is up. A reader of a file in WAL mode reads one
    committed state, and its own write is busy if a commit came after that state.
  - After a `COMMIT` answered busy, the transaction is still open. After any other error the
    transaction may be open or not. `Session.attemptDbM` throws when one is still open after its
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
  and not counted in the line total. Compiled and linked only on Windows (`target wepoll` in
  `lakefile.lean`). `lake test` checks both files against these checksums.
- **Status (experimental):** Windows (`wepoll`) support is **experimental**. CI builds Lanes on
  Windows and runs the pure test suite plus a live HTTP/SSE smoke test; PostgreSQL, TLS, and SQLite
  live suites are tested on Linux and macOS.
- **Assumed:** `wepoll` reports socket readiness via Windows IOCP as its `epoll_*` API specifies.

## Web and runtime IO

### The server on loops

`Lanes/Web/CoresTypes.lean`, 146 lines\
`Lanes/Web/IO/Cores.lean`, 258 lines\
`Lanes/Web/IO/Cores/LogRing.lean`, 98 lines\
`Lanes/Web/IO/Cores/Offload.lean`, 214 lines\
`Lanes/Web/IO/Cores/Types.lean`, 96 lines\
`Lanes/Web/IO/Cores/Acceptor.lean`, 139 lines\
`Lanes/Web/IO/Cores/Loop.lean`, 1033 lines\
`Lanes/Lib/Net/IO/Loop.lean`, 182 lines\
`Lanes/Lib/Net/IO/Channel.lean`, 72 lines\
`native/loop.c`, 1283 lines

- **Does:** `Http.serve` serves a `Site` on threads, each on a CPU of its own with a loop over its
  sockets, and one more that accepts: typed `Router`s (`Http.Site.serve`), whose core does what
  `Serving.step` decides, and pure request handlers (`Http.Site.respond`). The C binds non-blocking TCP sockets, their readiness (epoll, kqueue, or
  experimental wepoll/IOCP on Windows) and a wake pipe. The Lean does what `Acceptor.next`,
  `Acceptor.decide`, `Acceptor.offered`, `Acceptor.settle`, `Conn.step`, `Gate.Pending.admit`,
  `Gate.Pending.receive`, `Gate.Pending.expire`, `Gate.Pending.stop`, `Router.decide`, `Ops.front`,
  `Streaming.ask`, `Streaming.sentDue` and `Offload`'s functions return, and reads and ends a
  connection, in the clear or through its TLS session, as `Channel.next`, `Channel.drained` and
  `Channel.settle` return.
- **Assumed:**
  - *The C.* It reads and writes the bytes it is given, and reports a socket each time it
    becomes readable or writable. A socket that failed or hung up is reported readable.
  - *Readiness.* A socket is read until a read gives fewer bytes than asked or none, and one
    the C reported as hung up until a read finds its end, so no
    byte waits for a report that will not come.
  - *One thread.* Every reference a core makes is used by its thread alone. The cores share
    `Cores.Shared` and the parts of `Ops`, which a core reads and writes at its ticks and for
    its operators, and what `Http.serve` was given.
  - *The acceptor.* One thread accepts on the one listening socket. It decides on what
    `Feed.held` reads, which counts no core to hold fewer than it does: the acceptor alone
    writes a core's count, `offered` before the pipe has the connection and what `settle`
    returns when the pipe refused it, as a taken connection keeps the count
    (`Acceptor.settle_taken`); a core alone writes what it closed. A connection reaches its
    core as its socket's number
    through the core's pipe, whole (a write of 4 bytes, under `PIPE_BUF`), once. The acceptor
    and the cores are a run of `Acceptor.step`. At each wake, at most `tick_ms` apart, the
    acceptor accepts until none waits, the system gives none or it took `accepts_max`.
  - *Prepare.* `Site.Started.prepare` is applied to every request before
    it has an id or reaches what serves the gate, a read included, so what it removes (a
    password, a cookie) never enters the system.
  - *Pulls answered on the core.* A pull of a response that streams is answered by
    `Cores.Served.pull` on the core's thread, under the id its request entered with, and does not
    enter the gate. For a router, `Serving.step` decides each pull, and work a stream's step needs off the
    core is sent off it and its pull answered with nothing until the work wakes the connection.
    `Site.respond`'s `pull` runs on the core's thread, so it must not wait: the application's
    obligation, which `BaseIO` does not enforce.
  - *Offload.* Work in IO a core runs off its thread (`Core.offload`, and what serves the gate
    through `Cores.Place.offloadCancellable`) is a job in one queue of the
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
  - *The path.* Each core has its own gate, with an equal share of `pending_max`, and its own
    request ids, a stride of 2^48 apart (`Runtime.idSpan`). Each call it starts is the one
    `Router.decide` returned, and each reply it hands the gate is rendered once for that
    call's id.
  - *Served.* The core hands each request the gate admits to `Cores.Served.enter` with its id,
    every answer `Served` gives reaches the gate under that id, and the core tells `Served` each
    stream no connection writes (`closed`) and each request the gate answered itself (`cancel`).
  - *Wake.* Each core has a pipe made before any core starts, which wakes its loop from any
    thread: for offloaded work and for streams told to wake (`Cores.Place.wakeStream`).
  - *Streams.* A stream's pulls enter the core's gate as they are, not through the operators'
    front. The core keeps each stream's head id with its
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
  - *Start.* `Http.serve` listens once every core has started,
    and throws what a core that could not start threw, after the cores that did have ended.
- **Tested:** live suites (`LanesTests/CoresLive.lean`, `LanesTests/CoresStream.lean`,
  `LanesTests/CoresTls.lean`, `LanesTests/CoresOffload.lean`, `LanesTests/WebSocket.lean`) and
  deterministic single-threaded simulation over `Loop.Ops` (`LanesTests/Sim/Loop.lean`,
  `LanesTests/Sim/Serve.lean`): a stalled client hitting `write_ms` (including from monotonic
  clock `0`) breaking and closing immediately without extra linger, `linger_ms` closing early on
  trailing bytes + FIN and on timeout for a silent client, a socket still readable after 16 reads
  in a turn re-queuing via `Core.again`, a delayed answer for an earlier generation of a recycled
  descriptor dropped without leaking to the new connection, descriptor exhaustion (`EMFILE` /
  `Loop.unaccepted`) backing off and recovering, full feed pipe refusal rolling back `dealt`, and
  multi-core seeded swarm chaos checking connection-count bounds and zero descriptor leaks on
  clean stop.
- **Not tested:** `native/loop.c` and TLS are outside the deterministic simulation (tested via
  live suites); real cross-thread hardware memory ordering of `dealt` publication before the OS
  pipe write.

### Serving with a store

`Lanes/Db/IO/Counts.lean`, 44 lines\
`Lanes/Db/IO/Backend.lean`, 188 lines\
`Lanes/Runtime/IO/Runner.lean`, 229 lines\
`Lanes/Db/IO/Prune.lean`, 76 lines\
`Lanes/Runtime/IO/Socket.lean`, 39 lines\
`Lanes/Web/IO/Router/Run.lean`, 67 lines\
`Lanes/Web/IO/Router/Serve.lean`, 608 lines\
`Lanes/Web/IO/App.lean`, 438 lines

- **Assumed:** `Http.Site.serve` performs what `Serving.step` returns and feeds it what each
  effect gives back, on the core's thread, and only answers each ask: `.query`, `.watch`, and `.txn` on each
  core's `Db.Driver`, a live token minted inline, `OffloadOp.randomBytes`, and the offloaded operations
  (`OffloadOp.compute` and modelled `.call`s via `RouterOptions.call`) plus streaming pulls via
  `Cores.Place.offloadCancellable`. `Db.Counts` applies
  `Tally` to its references with `modify`, which Lean makes atomic: a store's driver on a core
  writes that core's own (`Counts.part`), offloaded callers write one together, and `read` adds
  them.
- **Assumed:** a store answers a read or a watch with what the query reads, at some moment, from
  some state of the database's type, or with a fault (`RouteM.Answers`, `RouteM.WatchAnswers`): the
  theorems that a route's commands are allowed (`Router.commands_allowed`) follow a route only past
  such answers. It is what the SQL soundness of each read (`ReadOp.sound`) gives on a stored
  database; `DbState.Stores` itself is not relied on, so a vacuous one does not weaken it. A store
  answering a read outside the query's semantics (a hand-written driver, a live watch answered from
  a cache that drifted from the rows) is not covered.
- **Assumed:** a store's calls off the HTTP cores (`Db.Store.txn`, `Db.Store.query`,
  `Db.Store.watch`) run on its database's `Runtime.Runner`: one thread whose loop runs each call
  handed to it, its driver's hooks, and the readiness of the sockets its driver watches, so the
  driver is used by that thread alone. A call handed to it after `Runner.stop` is answered
  `unavailable`, and calls still queued at the stop are answered `unavailable` unrun. Work it
  offloads runs on a thread of its own, at most `offload_max` at once, and its waiter is told on
  the runner's thread, once, and not at all once cancelled. Unless its hooks keep the thread
  (`Postgres.Core.hooks`, whose connections the server may write to), the thread ends once nothing
  has waited for `linger_ms`, and the next call starts another, so a memory or SQLite database
  left open does not keep its process from ending (Lean waits for every thread at exit).
- **Assumed:** `App.start` starts each of an `App.Writes`'s workers on `App.Worker.workflow`, its
  prune tasks on one `Db.Pruner`, and its server on `App.Writes.commands`, and nothing else that
  writes; stopping the server stops them. So every transaction it commits is one of
  `App.Writes.alphabet`'s, which `App.Writes.invariant_sql` is about.

### Live routes served

`Lanes/Web/IO/Live.lean`, 446 lines\
`Lanes/Web/IO/live.js`, run by the browser, which `lanes lint` does not count

- **Does:** One dedicated machine thread steps the indexed live machine (`Db.Live.Indexed.step`)
  on the inputs that wait in one bounded queue (`inbox_max`): the store's announcements, stream
  openings and watches, ticks, re-checks, and disconnected/expired streams. A second dedicated
  timer thread maintains the lease heap, periodic ticks/re-checks, and optional DB-backed session
  revocation polling (`checkAuth`). `POST /_lanes/live` creates/updates/removes/closes handles and
  mints an `HttpOnly`, `SameSite=Lax`, `Path=/_lanes/live`-scoped encrypted `StatelessSub` cookie
  so any replica sharing `Auth.Keys` can hydrate `GET /_lanes/live?sub=<handle>` with zero shared
  RAM. Outputs wake the stream's owning core loop immediately via `Shared.wakeStream`. A live query
  runs on the core's loop by the core's `Db.Driver.watchQuery`, with the headers of
  `docs/LIVE.md`.
- **Assumed:**
  - The machine's state is on its thread alone, and each input is one step.
  - An announcement is sent blocking, so none is dropped for a full queue. A stream's opening, a
    watch, a tick and a re-check are refused when it is full: an opening or a watch returns `503`
    on `POST` or ends the stream as `busy` on `GET`, after `gone` is sent for it if it had opened;
    a tick waits for the next; and a re-check is sent again at the next tick.
  - An output is kept for a stream the runner holds, and dropped for one it has let go of; a
    stream is held before the machine hears it opened, and let go of before `gone` is sent.
  - The tokens' keys are the application's, the same on every instance (`docs/DEPLOY.md`).
  - The browser runs `live.js` as written: it keeps the client's rules of `docs/LIVE.md`, which
    `LanesTests/LiveWatch.lean` checks as a model, not as this script.
- **Tested:** `LanesTests/LiveServe.lean`, on the store in memory and on PostgreSQL: live query
  headers, `POST /_lanes/live` create/upsert/remove/close and cross-instance stateless cookie
  hydration, a client's share at its bound and one past it (`429`) while another client is let in, writes told on the stream and writes to other rows not told, re-checks, forged/expired
  and session-mismatched tokens denied, `/_lanes/live.js` served with ETag, and immediate session
  revocation (`expired`). `scripts/test_live_js.py` runs `live.js` in Node with fake `fetch`,
  `EventSource`, DOM, and timers (network error retries, `503`/`504` backoff, `unwatch` timer
  cancellation, `lanes:changed` HTMX composition, `lanes:expired`, `MutationObserver` cleanup,
  DOM morphing, a region taken by `id` out of the page fetched again, the script loaded twice
  running once, and snapshot monotonicity). `scripts/live_browser_test.py` drives two live
  PostgreSQL-backed `examples/chat` instances in real Chromium.
- **Not tested:** A full queue and a lease that ends under live load. A full queue depends on how
  fast the machine's thread takes its inputs, which a test cannot fix.

### The store in memory

`Lanes/Db/IO/Memory.lean`, 199 lines

- **Assumed:**
  - Each `DbM` transaction, query, live watch, and schema declaration is one `modifyGet` of the one
    reference (`Memory.Held`). Lean's `modifyGet` takes the value, applies the function and puts the
    result back; a thread that finds it taken waits, so each transaction runs atomically.
  - A store's beginning is drawn from 8 bytes of `IO.getRandomBytes`, below
    `Memory.begin_max`, and drawing fails the start if they cannot be read.
  - A call runs at the `Moment` its caller gives.
  - A commit that changed something is numbered, and announced with its changes, in the same
    `modifyGet` as its call, so listeners hear commits in their order; a listener more than
    `heard_max` behind hears `lost`. A listener stopped is taken out of the list, which holds
    at most `listeners_max`. A live query reads the tables and the count of commits at one `get`.
- **Tested:** `LanesTests/MemoryStore.lean`: tables taken and refused, `DbM` queries and
  transactions, live commit announcements, and calls on loops by its `Db.Store`.

### The worker of a jobs table

`Lanes/Web/IO/Jobs.lean`, 176 lines

- **Does:** Performs the steps of a lease worker's programs (`Lanes/Db/Lease.lean`): a ticker
  starts a round when `Lease.next` allows one, and a task for each start `Lease.follow` gives.
- **Assumed:**
  - A program's steps are folded in order (`Db.Workflow.Of.fold`), each ask answered by
    `Worker.answer`; a step that throws is answered `unknown`.
  - The starts in flight are those given to `Lease.next`: a task's followers are entered before
    it leaves.
  - A round that claimed, or an attempt that ended, wakes the ticker at once via `Hint`; a round
    that claimed nothing leaves it to wait `poll_ms`.
  - `Worker.stop` starts no round and no attempt, and waits for none in flight.
  - An attempt over HTTP (`Jobs.http`) carries `Run.sentKey` in a header, in place of any
    value the call has there, and is cut off at the attempt's deadline.
- **Tested:** `LanesTests/Worker.lean`: on the store in memory and on PostgreSQL, a refused
  attempt made again under its key, a schedule's second run, a finish sent again after a
  conflict, a hook that aborts, and a stop with an attempt in flight.

### A hint to wake one waiter

`Lanes/Lib/Net/IO/Hint.lean`, 69 lines

- **Does:** The store in memory, PostgreSQL's listener, S3 credential refresh, jobs workers, and
  Redis subscribers give a hint, and a waiter waits for it or for a cancellable timeout.
- **Assumed:** `Hint` wakes its waiter on a hint given before or during `wait`, or after its
  timeout; one atomic `IO.Ref` prevents lost hints and concurrent-waiter clobbering, and a
  cancellable `Std.Internal.UV.Timer` leaves no sleeping timer behind.
- **Tested:** `LanesTests/Worker.lean`: hints wake sleeping
  loops immediately on work arrival or commit notifications.

### The sign-in's IO

`Lanes/Web/IO/SignIn.lean`, 492 lines

- **Assumed:**
  - It prints no secrets.
  - When `secure = true`, `SignIn.start` rejects `http://` provider URLs so client secrets and
    Bearer tokens are never sent in cleartext.
  - The state of each sign-in begun (`OAuth.subRouter` drawing 32 bytes via
    `HandlerM.randomBytes` and calling `OAuth.begin`) is 32 random bytes, tagged under the
    configured `key`.
  - It calls the URLs of the provider it was configured with.
  - `OAuth.subRouter` validates the callback purely (`Callback.validate`) and claims `ticket.state`
    in the application's store via its `TxnM` command (`OAuthStates.claim`) *before* handing the
    code exchange off the core to `SignIn.performCall` (`SignIn.exchange`), which answers a verified
    `OAuth.Identity` or a `Refusal`; no authorization code, token or client secret enters the
    system.
  - `SignIn.exchange` gives each stage of `Lanes/Web/Auth/Callback.lean` what `Callback.validate`
    and the stage before gave and the answer of the call it asked for, and decides nothing between
    them:
    - the token endpoint the form `Callback.validate` gave, and `exchanged` its answer;
    - `known` the ticket `Callback.validate` gave, a fresh wall-clock time read after the token and
      key exchanges, the issuers `exchanged` named, and the keys `Keys.claim` and `Keys.put` gave
      under the provider's name;
    - the user API the URLs `Callback.next` names, in turn, until it names none, and `told`
      their answers;
    - `Callback.finish` the ticket `Callback.validate` gave and a fresh wall-clock time read after
      the identity was known.
  - Each decision on a provider's cached JWK Set keys is one `modifyGet`, a losable cache in
    process memory.
  - A call that fails for a reason other than no answer from the provider is the server's
    `500`.
  - That nobody without the key makes or reads a ticket is HMAC-SHA-256's and ChaCha20-Poly1305's
    (`Auth.Box`).
- **Not tested:** A fetch of the keys that fails while keys are held. `LanesTests/OAuth.lean` runs
  the flow end to end against a fake provider.

### What the server tells its operators

`Lanes/Web/IO/Ops.lean`, 160 lines

- **Assumed:** `front` answers an operator's request without handing it on, and hands every
  other request on unchanged. With nothing configured it returns what it was given, so a
  system is the same with observability on as off.

### The HTTP client adapter's handler

`Lanes/Web/IO/Client.lean`, 607 lines

- **Assumed:**
  - Over `https`, `Net.Transport` ends an answer only on the server's `close_notify`, never on
    a plain TCP EOF, which an attacker can cause.
  - A name's lookup has the call's `timeout_ms` of its own (`Net.resolveWithin`), as closing the
    socket does not end it; the system's lookup, once given up on, ends on the resolver's thread.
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
    (`establishTunnel`), feed any trailing bytes into the TLS session, and verify SNI and the
    server certificate against the target host (`call.host`), never the proxy host.
  - A call with no response gives as its `Client.Failure` the stage that failed (address,
    connection, proxy, TLS, sending or reading), or `timedOut` once the deadline has passed;
    `Client.Pool` gives `noConnection` for a connection it could not open, whatever the stage.
- **Not tested:** A connection that never opens.

## Core and platform IO

### A deadline, resolver, and connection pool on network work

`Lanes/Lib/Net/IO/Deadline.lean`, 175 lines\
`Lanes/Lib/Net/IO/Resolve.lean`, 64 lines\
`Lanes/Lib/Net/IO/Transport.lean`, 159 lines\
`Lanes/Lib/Net/IO/Pool.lean`, 137 lines

- **Assumed:**
  - `Async.within` and `Deadline.Slot` use cancellable `Std.Internal.UV.Timer` timers stopped in
    `finally`, so a finished wait leaves no sleeping timer behind.
  - `Deadline.watch`, the one watcher of a connection's requests, sleeps no shorter than asked.
  - `Net.resolve` and `Net.resolveBytes` delegate IP literals to `Net.Address.of` and hostnames
    to `Std.Async.DNS.getAddrInfo`, picking via `Net.Address.preferred`.
  - `Net.Transport` wraps a TCP socket with optional OpenSSL `Tls.Session`, checking
    `session.closed` (`close_notify`) on TLS EOF and failing on truncation.
  - `Pool.Shell` tells `Pool.step` each checkout, opening, failure, hand-back, deadline and its
    `close`, one at a time, and performs what it answers; it keeps no word of its own on whether
    the pool is closed. It numbers connections and clients from one counter (the premise of
    `Pool.never_again`), reports a connection opened only once it is, and its `close` joins
    tracked connect/close tasks. A timer that cannot be had closes the connection.

### Waiting for a stop signal

`Lanes/Runtime/IO/Signal.lean`, 52 lines

- **Assumed:** `awaitStopSignal` returns at SIGTERM, SIGINT or the end of the action it was
  given. Then it stops both waiters, so a second signal ends the process.

### Wall clock and randomness

`Lanes/Lib/Time/IO/Clock.lean`, 45 lines\
`Lanes/Lib/Crypto/Random.lean`, 58 lines

- **Does:** `Clock.wallMs` and `Clock.wallS` read the OS wall clock and fail closed (`IO.userError`)
  when the clock fails or returns a non-positive timestamp; `Clock.wallMsOrZero` is reserved for
  non-security log timestamps. `Random` wraps `IO.getRandomBytes` into `randomBytes`, `randomNat`,
  and `randomUInt64`; `Secret.Bytes.fresh` is 32 of its bytes, and `Hmac.Key.fresh` those as a
  signing key, failing closed on any other count.
- **Assumed:** `Std.Time.Timestamp.now` reads the OS wall clock and `IO.getRandomBytes` reads the
  OS CSPRNG.
- **Tested:** `LanesTests/Clock.lean`.

### Writing log lines

`Lanes/Runtime/IO/Log.lean`, 71 lines

- **Assumed:** A line is written whole, with its newline. The clock read is the wall clock
  (`Clock.wallMsOrZero`). A write that fails is dropped.

### Reading the environment

`Lanes/Runtime/IO/Environment.lean`, 106 lines

- **Assumed:** `IO.getEnv` gives the value the process was started with. Nothing sets a
  variable while it reads. `IO.FS.Handle.read` gives the `.env` file's bytes; a file that grows
  is read to its bound and a byte, no further.
- **Not tested in-process:** `--env-example`, which ends the process; `lanesReach --app` runs it
  on each built example.

### Signature Version 4's IO

`Lanes/Web/IO/SigV4.lean`, 30 lines

- **Assumed:** The wall clock that `SigV4.now` reads is within the fifteen minutes of the
  service's that AWS allows. Every signed call rests on this.
- **Not tested:** `credentialsFromEnv`'s reading of the environment. A test could see it only
  in a process started with its own environment. Its parts, `Environment.vars` and
  `credentialsOf?`, are each tested.

## Service IO adapters

### The PostgreSQL client's IO

`Lanes/Services/Postgres/IO/Engine.lean`, 438 lines

Non-blocking `Loop`-backed PostgreSQL transport (`Wire`),
shared DNS `HostBook`, HA multi-host failover (`targetSessionAttrs`), out-of-band
`CancelRequest`, the `Pool` a `Database` is opened on, and `Env.io`.

- **Assumed:**
  - Every connection runs on the non-blocking `Loop` transport (`Wire`): an HTTP core's, or
    the one loop thread of a `Database`'s runner (`Runtime.Runner.start`).
  - A request has `timeout_ms` from its start; on timeout the driver fires a non-blocking
    out-of-band `CancelRequest` (`BackendKeyData`) and tells the connection `deadline`, so the
    request is answered `unknown`. Connecting and authenticating use `connectTimeout_ms`
    (defaulting to `timeout_ms`).
  - A call given up on (`Core.cancel`) sends no further request on its line and is not tried
    again when its attempt ends (`Core.afterCancel`), and the connection a `CancelRequest` was
    started for (`Core.retire`) is closed when its
    request is over, not pooled (`Core.LineOf.poolable`): the server may act on a
    `CancelRequest` late, on whatever the connection runs then. Tested in
    `LanesTests/Postgres.lean`.
  - `Wire.run` drops a `NotificationResponse`: nothing the driver sends runs `LISTEN`.
  - `verifyFull` passes `chainOnly := false` to `Tls.Session.startTrusted`, and `verifyCa` passes
    `chainOnly := true`. The connection is told `secured` only once the handshake is done, with
    `Certificate.endPoint` of the session's certificate. From then on every byte goes through
    `Channel.encrypt`/`decrypt`.
  - `Wire.ready` caps each socket wakeup at `readRoundsMax` (16) rounds and re-queues edge-triggered
    sockets (`moreReadable`) so large query results cannot starve HTTP connections sharing the loop.
  - A file's mode is read via C `stat(2)` (`Tls.fileMode`, zero subprocesses). A file whose mode
    `stat(2)` cannot give is treated as world-readable so a password file is refused rather than
    read unchecked.
  - Resolver threads (`SharedResolver`) join cleanly via `IO.wait` when released.
- **Tested (DST):** A send that fails while its read stays open (`SimWorld.breakWrite`), partial
  frames (`readRoundsMax` = 16 / `moreReadable`), `CancelRequest` timeout and blackholed
  cancel-socket reaping (`Core.wakeAt`), `connectTimeout_ms` + HA failover, and SCRAM-SHA-256
  (valid handshake and forged server signature rejection) are tested deterministically in
  `LanesTests/Sim/Postgres.lean` over `SimWorld` against an in-memory wire-protocol fake
  PostgreSQL server (cleartext; TLS over `Loop` is tested in `LanesTests/PostgresCores.lean`).

### The typed store's driver

`Lanes/Services/Postgres/IO/Core.lean`, 340 lines\
`Lanes/Services/Postgres/IO/Database.lean`, 208 lines\
`Lanes/Services/Postgres/IO/App.lean`, 54 lines

`IO/Core.lean` is the one typed-store driver (`Postgres.Core`). It runs on HTTP core loops
(`Postgres.onCores`) and on the runner a `Database` starts at `Database.open` and stops at
`Database.close` (`Runtime.Runner`, with `Postgres.Core.hooks`). Each holds its own slice of the pool's `max` (`Postgres.corePool`,
`Postgres.runnerPool`), and all share the HA multi-host `HostBook`. A job is a `DbM`/`Sql.Op` transaction (1-RTT `DbM.both` pipelining) or a pure `Script`
(`Lanes/Services/Postgres/Script.lean`): migrations, the schema check,
`Database.exec`, and the live poller's read and prune. `IO/Database.lean` is `Postgres.Database`,
the store `main` chooses.

- **Assumed:**
  - An attempt is `BEGIN ISOLATION LEVEL SERIALIZABLE` (or `SERIALIZABLE READ ONLY` for queries),
    one statement (or 1-RTT pipelined batch for `DbM.both` on reads or terminal writes) per step,
    `COMMIT` (coalesced onto the final batch or `lanes_announced` when no live-table write remains
    to announce), and `ROLLBACK` when it ended otherwise. Retry/backoff/deadline/id-memoization
    follow `Lanes/Db/CallFlow.lean`.
  - On HTTP core loops, TLS, HA multi-host failover (`targetSessionAttrs`), DNS refresh
    (`HostBook`), 16-round read caps, and out-of-band `CancelRequest` on query timeout all run
    directly through `Postgres.Wire`.
  - On HTTP core loops, the driver tells `Lanes.Pool.step` each checkout, opening, failure,
    checkin, expiry, and its close (`Pool.Event.close`) at core stop, and opens a connection only
    when `Lanes.Pool.step` says `connect`, so a loop's connections stay within its slice.
  - A core's driver refuses to open (`Postgres.onCores`) and a database to open
    (`Postgres.Database.open`) when `Postgres.sliceProblem` names a problem.
  - The driver numbers connections and clients from one counter, so no number is used twice
    (the premise of `Pool.never_again`). A connection is reported opened only once it is.
  - A `Script` job sends each request on one connection and is given each reply in order; it
    ends when the script does or the connection is lost. Every `DbM` call runs at the `Moment`
    its caller gives (`Postgres.Core.driver`).
  - `BEGIN` goes with the first operation's statement (or `DbM.both` batch) as one request
    (`Request.beginThen` / `Request.batch`), and `COMMIT` goes with the final batch (or
    `lanes_announced`) as one committing `Request.batch` (`.commit` / `.beginCommit`) when no
    unannounced live-table write remains. After an error in a batch PostgreSQL skips every
    message up to the `Sync`, so a statement sent with a `BEGIN` that failed is not run.
  - An attempt of a transaction with no operation sends nothing and takes no connection
    (`LiveStage.begin`).
  - It takes ids lazily per transaction via `DbM.freshId` with retry-memoization (`CallFlow.takeId`)
    from `Source`'s sequence blocks. A `nextval` on a sequence of increment `block` answers a value
    no other caller is given within `block`.
  - PostgreSQL at `SERIALIZABLE` behaves like the `DbM` store model (`Lanes/Db/DbMModel.lean`).
    This is a premise of every theorem proved against the model.
  - A live query's attempt sends `SELECT pg_current_snapshot()` with `BEGIN`, so its text is the
    snapshot every later statement of the attempt reads at, since the attempt runs at
    `SERIALIZABLE READ ONLY` (`isolationOf .read`). A write's attempt sends what
    `Live.announcement` makes of the changes its operations' answers give (`Sql.Op.changes`) as one
    statement before `COMMIT`: a row of `Live.table` keyed by `pg_current_xact_id()`, which is
    there exactly when the transaction commits. A snapshot sees a transaction exactly when its id
    is below `xmin`, or below `xmax` and not in progress (`LanesTests/PostgresLiveStore.lean`).
  - `Database.listen` runs one read at a time from a thread of its own, each `Live.Reader.read`
    in one statement through `Database.exec`, so the rows it answers are those of its own snapshot. It tells what
    `Live.Reader.step` heard, in order, timed when the read began, and sends the `DELETE` it
    chooses. A snapshot sees every transaction an earlier one saw, so a row let go of was seen
    by a read that began within half of `keep_ms`; this holds across instances whose clocks
    drift by less than half of `keep_ms` over it. Stopping waits for the read in flight.
  - `prepare` creates `Live.table` when live tables are declared, under the lock of the
    migrations, before serving starts.
  - An attempt begins `READ ONLY` when `isolationOf .read` says so (`QueryM`). PostgreSQL gives
    such a transaction the reads the model gives a read-only query. By its documentation they are
    valid once it has committed.
  - `migrateOnce` runs the pending migrations in one transaction under an advisory lock, and
    does what `Sql.plan` decides: it refuses, rolled back and running nothing, when a recorded
    migration's text changed (`LanesTests/PostgresMigrations.lean`).
  - `Database.prepareSchema` runs migrations (`Postgres.prepare`) and checks declared tables/sequences before serving.
  - Nothing in an attempt throws once its `COMMIT` has been sent: a reply lost with its
    connection is answered `unknown`.
- **Tested (DST):** On a core's loop (`LanesTests/Sim/Postgres.lean`, deterministic over `SimWorld`
  against an in-memory wire-protocol fake PostgreSQL server backed by `Sql.Op.exec`, running in
  `lanesTest fast` with no external PostgreSQL): a connection lost after `COMMIT` is sent
  (`Outcome.unknown`, never retried), the deadlines of a request (`timeout_ms` + out-of-band
  `CancelRequest`, including blackholed cancel-socket reaping via `Core.wakeAt`) and of a
  connection that opens (`connectTimeout_ms` + HA failover), the pool's refusal (`waiting_max`)
  and a checkout that expires (`checkout_ms`), a fetch of ids (`DbM.freshId`) that fails (pre-tx,
  in-tx, and `source = none`), stale prepared statements (`26000`), SCRAM-SHA-256 (valid + forged
  signature rejection), and 30-seed concurrent swarm chaos checking continuous FD, pool, and
  balance-conservation invariants with zero FD leaks on stop.
- **Not tested:** Live-PostgreSQL loop tests (`LanesTests/PostgresCores.lean`) run only beside a
  PostgreSQL. On tasks, no mutant covers these two.
  - `migrateOnce`'s advisory lock, which matters only when instances start at once.
  - The `ROLLBACK`. Without it the connection goes back in a failed transaction, which
    `Conn.reusable` refuses, so the pool closes it and no test can tell.

  A `BEGIN` that fails with its statement is not tested against PostgreSQL: a primary refuses
  none the driver sends. `LanesTests/PostgresConn.lean` checks the connection against a model of
  the server that refuses one.

### SQLite as a store

`Lanes/Services/Sqlite/IO/Database.lean`, 409 lines\
`Lanes/Services/Sqlite/IO/App.lean`, 35 lines

- **Does:** `Sqlite.Database`, the store an application's `main` gives a server for a `sqlite:`
  URL (`LanesTests/Sqlite/Store.lean` exercises it; what `lanes new` writes refuses it): its connections
  managed by `Lanes.Pool.Shell` (bounded by `checkout_ms`), each attempt on a free one off the
  thread that asked, its start, its calls and its ids. An attempt runs on Lean's managed task
  pool; on a core's loop and on the database's runner an offload thread waits for each call, its
  backoffs included (`Store.Calls.offloaded`), at the `Moment` its caller gives.
- **Assumed:**
  - A connection is given back in `try/finally` only once its attempt has ended, so no two attempts
    share one. A file's connection whose attempt threw or left a transaction open is returned as
    not reusable so `Pool.Shell` closes it and opens a fresh one on demand.
  - On loops the core's driver is used by the core's thread alone. A call's job runs its
    attempts off the core's thread, tried again only as `Retry.next` says, and writes the outcome
    it reached to a reference of its own before the core is told. The core reads it only when
    told, and what it answers is `Offloaded.classify`'s, so a call that may still run is answered
    `unknown`, never `failed`. A call still queued for a thread past its deadline is skipped and
    so `unknown` too, though it never ran. Checkout waits are bounded by `checkout_ms`.
  - A file is set to write-ahead logging and `synchronous = FULL`, each answer checked at the
    connection's opening, under which SQLite has a
    commit on the disk before it answers it, so a committed write survives a restart and a
    loss of power (contract 4).
  - Every attempt of a call runs at the call's one `Moment` (wall clock and 8 random bytes) with
    lazy retry-memoized ids (`Lanes/Db/CallFlow.lean`). A block of ids is used only once the
    transaction that moved `lanes_ids` past it is answered committed, so the blocks given are
    disjoint in every life of a file. A database in memory begins at random below
    `Memory.begin_max` blocks of `Memory.block`, as the store in memory does: its ids advance
    `Config.block` at a time, so two lives of n blocks meet with a chance of about n ·
    `Config.block` / 256 in 2^43.
  - `prepareSchema` runs the migrations and checks declared tables in one `BEGIN IMMEDIATE`
    transaction, so instances started at once on one file run each migration once. It reads
    the migrations recorded, with their hashes, in that transaction, and sends what
    `Store.migrationSteps` gives, in order, or nothing when it refuses.
- **Not tested:** a connection replaced after a `ROLLBACK` failed; a loss of power.

### The Redis client's IO

`Lanes/Services/Redis/IO/Client.lean`, 171 lines\
`Lanes/Services/Redis/IO/Pool.lean`, 68 lines\
`Lanes/Services/Redis/IO/Subscriber.lean`, 180 lines

- **Does:** A TCP socket wrapped in `Net.Transport` (TLS through `Tls.Session` when
  `TlsMode.trustFor` returns a trust: plaintext on loopback, system TLS on remote hosts by
  default), and the connection (`Redis.Conn.step`), the pool's policy (`Pool.step`) and the
  subscriber (`Redis.Subscriber.step`) told what happened and obeyed.
- **Assumed:**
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

`Lanes/Services/S3/IO/Client.lean`, 445 lines

- **Does:** Runs signed S3 calls and multipart uploads over `Http.Client.Pool` (caching each
  multipart part's slice and SHA-256 across retries).
- **Assumed:**
  - It formats and logs no secret. `Lanes.Secret` makes that hard (it prints as `<secret>`) but
    does not prevent it.
  - It catches nothing: what reading the source and the client give or throw is a value
    (`observing`), classed by `SigV4.Outcome.ofSource` and `ofClient` (`LanesTests/SigV4.lean`).
- **Not tested:** A real store (AWS, MinIO).

### The AWS credentials' IO

`Lanes/Services/S3/IO/Credentials.lean`, 202 lines

- **Assumed:**
  - `start` runs the initial fetch synchronously before returning and then ticks `S3.Refresh.step`
    after each wait `S3.Refresh.State.wait_ms` gives, on a cancellable `Hint`, and makes the calls
    `S3.Imds.Flow.turn` gives at the monotonic clock's reading, which does not go back. `stop` wakes
    and joins the refresh task (`join` / `close`).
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

## Pure Lean that is tested, not proved

### The HTTP wire format

`Lanes/Web/Http/Wire.lean`, 725 lines\
`Lanes/Web/Http/Grammar.lean`, 75 lines

- **Assumed:** This is pure code. These parts of it are tested, not proved, and the rest is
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

`Lanes/Web/Html/Syntax.lean`, 244 lines

- **Assumed:** It produces the `Html` element the template shows. What it produces is
  type-checked, but this is not proved.

### htmx

`Lanes/Web/Html/htmx.min.js`, third-party: htmx 2.0.11, the minified build as released, SHA-256 `d6fdc75f204e6bdefa99b69bf1e6d4ac69b8a364f77929f45c13476b4000f717`\
`Lanes/Web/Html/htmx-lanes.js`, run by the browser, which `lanes lint` does not count

- **Does:** `Hx.script` (`Lanes/Web/Html/Form.lean`) is htmx, under the Zero-Clause BSD licence,
  vendored as its authors released it and not counted in the line total, followed by the lines
  of `htmx-lanes.js`. Those turn off htmx's evaluation of attributes as script (`allowEval`) and
  its running of `<script>` elements it swaps in (`allowScriptTags`), have it swap in a `422`,
  and add the content of the page's `<meta name="csrf-token">`, which `Hx.Head` renders for a
  session, or else the `csrf` field of the form a request comes from, as the `X-CSRF-Token`
  header (or the one the tag names) of each htmx request that is not a `GET`. Only an application that puts `Hx.script` in a `.static` endpoint serves it. `lake test`
  checks `htmx.min.js` against this checksum.
- **Assumed:**
  - htmx does what its documentation says of version 2: it sends requests to the page's own
    origin only (`selfRequestsOnly`), evaluates no attribute with `allowEval` off and runs no
    swapped-in `<script>` with `allowScriptTags` off, leaves the fields `hx-params` excludes out
    of a request, picks what to do
    with an answer from the first entry of `responseHandling` that matches its status, fires `htmx:configRequest` before each request with the
    request's method in `detail.verb` and its headers in `detail.headers`, and sends the fields of
    a `GET` and of a `DELETE` in the URL. The `Hx` vocabulary (`Lanes/Web/Html/Htmx.lean`) is
    written against it.
  - The file is `dist/htmx.min.js` of the npm package `htmx.org` 2.0.11, whose archive
    `htmx.org-2.0.11.tgz` has the SHA-256
    `165a2655073e9e6e55e307a7c74e8ebcdb76afb7701f9c16cfd106a13add408e`.
- **Checked** on 2026-12-13: `https://registry.npmjs.org/htmx.org/-/htmx.org-2.0.11.tgz`,
  downloaded from the npm registry, has that SHA-256 and the registry's SHA-1
  `a85363c4c5af94cd634df04c4b83d06dd0e91aa7`, and the `dist/htmx.min.js` in it has the checksum
  above.
- **Tested:** `LanesTests/Csrf.lean` checks that the asset is htmx followed by those lines, and
  that the header they send passes the CSRF check. `scripts/htmx_browser_test.py` runs the script
  in Chromium against `examples/counter`: a click is an htmx `POST`, it carries the token of a
  meta tag when the page has one, a `422` is swapped in and its `<script>` does not run, and an
  htmx `DELETE` form's request has neither hidden field in its URL and the form's token in the
  header.
- **Not tested:** a session's page in a browser. No example has both htmx and cookie sessions; the
  browser test adds the meta tag to `counter`'s page by hand.

### SQL compilation

`Lanes/Services/Postgres/Sql.lean`, 1009 lines\
`Lanes/Services/Sqlite/Sql.lean`, 575 lines

- **Does:** Compiles typed `Db.Sql.Op` table operations, `WhereClause` predicates, `SetClause`
  assignments, DDL, and `Db.MigrationOp` schema migrations into backend SQL text and positional
  parameter arrays for PostgreSQL (`Postgres.Sql.sqlOpSql`) and SQLite (`Sqlite.Sql.sqlOpSql`).
- **Assumed:** `DbM.runViaSql_eq_run` proves every `TableRef` operation against the pure relational
  evaluator `Sql.Op.exec`. That the emitted SQL strings and parameter bindings evaluate on
  PostgreSQL and SQLite identically to `Sql.Op.exec` (including `NOT EXISTS` unique-clash guards,
  three-valued `NOT`, and `LIKE` escaping) is tested against live PostgreSQL 16/17/18
  and SQLite 3.52.0 in the oracle and parity suites (`LanesTests/Oracle/Service/Db.lean`,
  `LanesTests/Oracle/Service/Edges.lean`, `LanesTests/Sqlite/Sql.lean`, `LanesTests/StoreParity.lean`).

### Unproved runtime and PostgreSQL state-machine modules

`Lanes/Services/Postgres/CoreMachine.lean`, 926 lines\
`Lanes/Services/Postgres/EngineState.lean`, 214 lines\
`Lanes/Web/LiveState.lean`, 633 lines

- **Does:** Pure state structures and step transitions extracted from the PostgreSQL core driver
  (`Core.turn`), PostgreSQL engine loop (`Wire`), and live-route server hub (`IO/` shells).
- **Assumed:** Partial lemmas cover `Core.turn` stop cleanup, cancel retirement, cancelled-job
  no-retry, `moreReadable` immediate wakeup, and fail-closed `tryDrawLocalId`
  (`Lanes/Services/Postgres/CoreMachineSound.lean`), `ResolverMap` positive refcounts, `Wire`
  failover/probe step helpers, and selected `StreamTable` guards
  (`Lanes/Services/Postgres/EngineStateSound.lean`, `Lanes/Web/LiveStateSound.lean`), but full
  post-state `WellFormed` invariants (heap ordering, `revokeSession`,
  `attachSub`/`removeSub`/`expireCandidates`) are not yet proved; they are exercised by
  `LanesTests/Sim/Postgres.lean`, `LanesTests/PostgresStore.lean`, `LanesTests/PostgresCores.lean`,
  and `LanesTests/LiveServe.lean`.
- **Not tested:** Formal invariants over arbitrary interleavings of `CoreMachine`, `EngineState`,
  and `LiveState` transitions.

### What pure code decides is not listed

The decisions the entries above perform are pure Lean, proved or tested, so no entry holds
them. MD5 and PBKDF2 (`Lanes/Lib/Crypto/Md5.lean`, `Lanes/Lib/Crypto/Pbkdf2.lean`) are tested
against their RFCs' vectors and libpq's answers, not proved.

## Assumptions the runtime makes

- **Progress.** No statement about time is proved. On loops (`Http.serve`), it is
  assumed that a core's ticks pass each deadline that stays armed, the gate is given each result
  of a call, each call is started and each answer written, and the store answers every call.
- **A jobs table's time.** A lease worker's configuration holds a proof that an attempt
  (`attempt_ms`) is shorter than a lease (`lease_ms`). Assumed: on the worker's clock the lease
  also outlasts the attempt's finish, so a job is not attempted twice at once. With instances'
  clocks apart by more than the difference it may be, and the idempotency key makes the second
  attempt take no effect.
- **The gate.** The theorems in `Lanes/Web/Http/Gate.lean` and `Lanes/Web/Http/GateSound.lean`
  are about `Gate.admit`, `Gate.receive`, `Gate.expire`, `Gate.stop`, and their ordered-set implementation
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
  - The provider's JWK Set (fetched over TLS from the URL its preset or discovery document names)
    holds only its keys, and its discovery document at `/.well-known/openid-configuration` names
    only its own endpoints.
  - The provider signs only tokens it means, and answers its token endpoint, UserInfo endpoint,
    and user API only for codes and tokens it issued.
  - A preset's endpoints and issuers are the vendor's (`Lanes/Services/Oidc/`).
  - The wall clock is within `Settings.skew_s` of the provider's.
- **AWS's role credentials.** Assumed, as AWS documents: the metadata service and a
  container's endpoint give credentials of the instance's or the task's role, with an expiry
  that is right, and new ones at least five minutes before the old ones expire. IMDSv2's
  session token is required for every request but its own.
- **Models of external services.** A theorem about a system beside a model of a service holds
  of the real service only as far as the service does no more than its model allows. Open-source
  infrastructure engines (PostgreSQL, SQLite, Redis/Valkey) are differentially checked against
  real server binaries (`oracles/README.md`). Cloud/SaaS models (S3, Stripe, OIDC) are
  contract-assumed specifications with these limits:
  - Moto, which the S3 and multipart models are checked against, is a reference, not AWS.
  - The payment model is tested only against a fake Stripe and runs written by hand.
    stripe-mock reads no idempotency key, runs no payment and sends no webhook, so no run of
    the model is recorded from it. Real payment services expire idempotency keys after a finite
    retention window (e.g. Stripe's 24 hours); `Outside.Idempotent.serverWithExpiry` models
    expiration explicitly (`expire_allows_duplicate`), while `Outside.Idempotent.server` assumes
    keys remain retained for the run.
  - The object store's model assumes read-after-write, as S3 has promised since December 2020
    and MinIO gives.
  - The multipart model assumes that S3 makes the object of exactly the parts a Complete
    lists, that an ETag names a part's content (an MD5, unless the bucket encrypts with KMS),
    and that a Complete sent again with the same listing is answered as the first. It is not
    tested against S3.
  - The wall-clock model of `LanesTests/WallClock.lean` assumes properties of the host's clock
    and is not tested against a real system.
  - The Redis, cache and pub/sub models are checked against one `redis-server`, and one Valkey,
    on one machine. A failover between replicas is not run: a restart from a snapshot stands in
    for one. The cache model's leases are memcached's and are not checked against memcached.

## What the tests rest on, and applications do not

The test kit (`Lanes/Testing/`) and the fakes of services beside it. No deployed system
imports them, and their lines are not counted above. The tests that run against them rest on
them:

- A fake that accepts what the real service refuses makes a test pass that should fail.
- A test on the store in memory (`Lanes/Db/IO/Memory.lean`) sees no conflict, failure or lost
  answer, as PostgreSQL may give.
- The fake S3 (`Lanes/Services/S3/Testing.lean`) checks a signature and judges a form with
  Lanes' own functions. So it does not check that those are S3's.

## What an application's receipt rests on

### Loading built modules with their extensions

`LanesReach/Import.lean`, 21 lines

- **Does:** Lets Lean run the initializers of the modules `lanesReach` imports (`unsafe`), as
  `lean` does before it elaborates a file that imports them, so that their environment extensions
  load: the notation an application's `SPEC.md` prints its statements with. Printing then runs
  the unexpanders and delaborators of the application and its dependencies too; the receipt lists
  those from outside Lean and Lanes keyed on a constant or kind of term its statements have.
- **Assumed:** An application's initializers are those its build already ran, and have no effect
  outside the process; `lanesReach` imports on one thread, and no module twice. A listed
  unexpander or delaborator prints what its source says it does.
- **Not tested:** An application with an `initialize` of its own: no example has one.

## What Lean checks

Lean checks database transactions and handlers, the model checker (`Check.search_sound`,
`Check.search_sound_of_lawful`), the refinement theory and every theorem in `Lanes/`, `LanesTests/` and
`examples/`.

The checker's theorems hold for states whose `==` is equality, or a driver state whose `==` is
an equivalence with a matching hash that the driver respects, and for properties that do not
tell merged worlds apart.

No `sorry`, `axiom`, `unsafe` or `@[implemented_by]` appears in them. `@[extern]` appears only in the files under "Native C bindings and vendored C" and
`Lanes/Lib/Net/IO/Loop.lean` under "The server on loops".

# Claims, by component

## Specification model and semantics

- Refinement (`Refines`) composes transitively and preserves state invariants and reflexive-transitive two-state transition invariants (`Spec.StepInvariant`) across abstraction maps; weak-fairness liveness (`LeadsTo`) composes transitively and by well-founded measure induction over `FairRun`. proved: `Lanes.Model.Spec.Invariant.of_inductive`, `Lanes.Model.Spec.StepInvariant.of_under`, `Lanes.Model.Spec.StepInvariant.mtr`, `Lanes.Model.Refines.of_map`, `Lanes.Model.Refines.trans`, `Lanes.Model.Refines.preserves_invariant`, `Lanes.Model.Refines.preserves_stepInvariant`, `Lanes.Model.LeadsTo.trans`, `Lanes.Model.LeadsTo.ensures_of_invariant`, `Lanes.Model.LeadsTo.induction`
- limit: What relates two moments does not survive a process restart in general: liveness and in-process state. Each such theorem assumes no restart.

## The gate and the HTTP server

- The server answers no request more often than it arrived: it hands each request to the gate itself, once, and an answer for an id the gate is not waiting on is dropped. proved: `Lanes.Http.Gate.receive_absent`, `Lanes.Http.Waiting.exec_handed_nodup`. rests on: "The server on loops"
- Every request arriving at the gate is either answered immediately (`503` when full, or the dispatch error response) or added to the pending set up to `pending_max`, with no duplicate ids, and leaving on answer or deadline expiry keeps the set bounded. proved: `Lanes.Http.Gate.admit_arrive`, `Lanes.Http.Gate.admit_bounded`, `Lanes.Http.Gate.receive_bounded`, `Lanes.Http.Gate.expire_bounded`, `Lanes.Http.Gate.admit_refused`. rests on: "The server on loops"
- A core's deadline heaps (gate requests and offload calls) hold within a constant of what is in flight, not every deadline armed in the last `requestTimeout_ms`: a deadline whose request or call ended stays in its heap until it is due or a push finds more than `2 * live + TimerQueue.pruneSlack` entries, and then the heap is rebuilt from the live entries (`TimerQueue.prune`), keeping heap order and every live entry. proved: `Lanes.TimerQueue.WellFormed.prune`, `Lanes.TimerQueue.perm_prune_filter`, `Lanes.TimerQueue.mem_prune`, `Lanes.TimerQueue.size_prune_le`. model-checked: `LanesTests/HeapScale.lean`. rests on: "The server on loops"
- Every request the server hands on carries the wall clock time the server read it (`Request.arrived_ms`), also each pull of a response that streams. `Http.Loopback` gives a request its own time. Each pull that reaches the system is a request at its own time, so an application that judges a session on each such pull counts an open stream as use of it. tested: `LanesTests/Web.lean`, `LanesTests/CoresLive.lean`, `LanesTests/Router.lean`. rests on: "The server on loops"
- On loops one thread accepts, and a new connection goes to a core that holds the fewest, so cores that differ by at most one connection still do after it. It is given to a core whenever the cores hold fewer than `connections_max` by the acceptor's count. proved: `Lanes.Http.Acceptor.place_fewest`, `Lanes.Http.Acceptor.place_balanced`, `Lanes.Http.Acceptor.place_some`, `Lanes.Http.Acceptor.decide_refuse`. tested: `LanesTests/CoresLive.lean`. rests on: the acceptor does what `Acceptor.decide` and `Acceptor.settle` return ("The server on loops")
- In every run of the acceptor's spec (`Acceptor.step`), where a core closes a connection at any moment, the acceptor decides on what it last read of a core's closes, a pipe refuses when it will, and the acceptor and each core see the stop at moments of their own, the cores have at most `connections_max` connections open between them, and every connection counted for a core is offered to its pipe, in it, served or closed. A connection its pipe did not take is taken back from the count. proved: `Lanes.Http.Acceptor.run_sound`, `Lanes.Http.Acceptor.step_sound`. model-checked: `LanesTests/Accept.lean`, with a stop that leaves no connection open and a server that did not start. tested: `LanesTests/CoresLive.lean`, with a full pipe, and a stop with connections in one. rests on: the acceptor and the cores are a run of the spec ("The server on loops")
- With `reusePort` each core accepts on a listener of its own, and a connection is taken exactly while the cores count fewer than `connections_max` open between them; one that closes is taken from the count. proved: `Lanes.Http.Conn.Count.admit_le`, `Lanes.Http.Conn.Count.admit_iff`. tested: `LanesTests/CoresLive.lean`. rests on: a core does what `Conn.Count.admit` returns, and gives back each connection it closes ("The server on loops")
- limit: The acceptor refuses a connection while its count of what the cores closed is behind theirs and says the cores are full, and when the pipe to the chosen core is full.
- limit: A connection that waits while the system can give the server none (no file, no memory) is tried again within `tick_ms`. It is counted (`lanes_http_accepts_failed_total`) and logged at most once in ten seconds; an error of a connection already gone, which `accept(2)` says to retry, is retried at once. tested: `LanesTests/CoresLive.lean`, with a listener that is not one.
- limit: A core's connections that close do not move the others: after closes two cores can differ by more than one until new connections fill the emptier.
- limit: On loops one thread accepts every connection. It accepts at least 104,513 connections a second, measured with a connection a request on 32 cores at 256 at a time, where Go's `net/http` serves 60,912 (`bench/run.sh` with `CLOSE=1`). What limits it there, the load generator included, and the thread's CPU are not measured.
- On loops, a deadline that passes while a request's transaction runs answers the request `504`, and the request waits no longer (`Gate.expire`). tested: `LanesTests/Web.lean`, `LanesTests/CoresOffload.lean`. rests on: "The server on loops"
- On loops, a route's work that blocks or costs CPU time (`OffloadOp.compute` and modelled `.call`s via `RouterOptions.call`) runs off its core's thread, on one of `offloadThreads` threads the cores share, so a core answers other requests while the work runs. A request is answered `503` before its work begins while `offload_max` calls wait or run across the cores. Work that answers is that answer (or `.unknown` / `504` when a `.call` throws or expires, and `500` when `OffloadOp.compute` throws), a request whose work waits or runs past `requestTimeout_ms` is answered `504` and its late result reaches no store, a stop answers each request whose work waits or runs `503` at the core's next tick and does not wait for the work, a call that waited for a thread past its deadline or until the stop is never run, a call that is run and one that is skipped each give back their place, and a result wakes its core between ticks. tested: `LanesTests/CoresOffload.lean`, on one core and on two, and with one thread. rests on: "The server on loops"
- In every run of a core's calls of work (`Offload.step`), where requests arrive while the other cores have any number of calls, a thread takes the oldest queued call while the other cores' calls hold any number of the threads, its clock late or not, a call's work ends with any outcome for any number, started or not, the core takes its result later, a request's deadline passes for any number, and the server stops, at any moment: at most `offload_max` calls wait or run, and at most the threads run; each call waits for a thread or runs; a request arriving after the stop is refused; every request that reached the core is refused, waits, was told its work's result, expired or was dropped at the stop; each call has its own number; each request is served once at most, with its own call's result; after the stop no request waits for a call and none is told a result; the queue stays oldest first; and a thread starts no work after the stop, for a call whose waiter no longer waits, or when its clock says it is late, whose waiter is then told by the core. proved: `Lanes.Runtime.Offload.World.sound_run`, `Lanes.Runtime.Offload.World.step_stopsEntry`, `Lanes.Runtime.Offload.World.begin_waits`, `Lanes.Runtime.Offload.runs_iff`, `Lanes.Runtime.Offload.take_isSome`, `Lanes.Runtime.Offload.finish_start`, `Lanes.Runtime.Offload.finish_lookup`. model-checked: `LanesTests/Offload.lean`, with each answer reached, a refusal while the other cores' calls fill the bound, a call that waits for a thread, calls skipped after the stop, after their request expired and late, and the end of every call's work freeing every slot. rests on: the cores count the calls in one shared count, the threads take jobs in turn from one queue, and a core starts, finishes, drops and tells as `Offload` decides ("The server on loops")
- limit: A thread whose request was answered `504` or `503` while its work ran runs on, and holds its place within `offload_max`, until its work ends (issue #547). Operators can observe this via `lanes_http_offload_in_flight` and `lanes_http_offload_expired_total`.
- A request that arrives while `pending_max` wait is answered `503`, which is `Gate.admit`'s definition (`Lanes/Web/Http/Gate.lean`). tested: `LanesTests/CoresLive.lean`, `LanesTests/GatePending.lean`
- The server keeps the requests waiting as an ordered set, which decides what the gate decides on a list of the same ids, and holds no more than `pending_max`. proved: `Lanes.Http.Gate.Pending.admit_holds`, `Lanes.Http.Gate.Pending.receive_holds`, `Lanes.Http.Gate.Pending.expire_holds`, `Lanes.Http.Gate.Pending.Holds.size_le`. rests on: "The server on loops"
- A core that stops tells its gate (`Gate.stop`), which then waits on no request and disarms every deadline; the set disarms the deadlines the gate disarms on its list, in its own order. Each request that waited is answered `503` and cancelled behind the gate. proved: `Lanes.Http.Gate.Pending.stop_holds`. tested: `LanesTests/CoresLive.lean`, a core stopped with a request behind its gate; `LanesTests/GatePending.lean`. rests on: "The server on loops"
- An arrival and its answer cost the gate time logarithmic in the requests waiting, also under the server's lock, where Lean updates nothing in place. tested: `LanesTests/GatePending.lean`
- A connection writes responses in the order requests were read, each once, within `message_max` buffered and `inflight_max` in flight; while a response it wrote is unsent it reads no request, so a client that sends requests and takes nothing is owed no more than the responses in flight. proved: `Lanes.Http.Conn.run_writes`, `Lanes.Http.Conn.run_buffer`, `Lanes.Http.Conn.run_slots`, `Lanes.Http.Conn.take_unsent`. A stream that comes to the front behind one that ended is the one a core wakes, and the one that ended is closed (`Lanes.Http.Streaming.frontStream_replaces`, `Lanes.Http.Streaming.frontStream_keeps`). rests on: "The server on loops"
- A request whose head asks for `100 Continue` is sent it once every earlier response is written, also when its head was read behind a request not yet answered. model-checked: `LanesTests/HttpConn.lean`
- What a connection remembers of a request that is not whole stays true of its bytes: how far it looked for the end of the head, and where reading a chunked body stopped. At the head it looks no further exactly when the head is not whole, and at a chunked body exactly when the request is not. Where it looks no further, the strict reader needs more of the request, and the connection waits as it does when it reads the request from its start. Every request it hands on is read by the strict reader from the bytes it holds. proved: `Lanes.Http.Conn.run_remembers`, `Lanes.Http.Conn.look_more_iff`, `Lanes.Http.Conn.look_more`, `Lanes.Http.Conn.look_rest`, `Lanes.Http.Conn.step_submit_read`. model-checked: `LanesTests/HttpConn.lean`
- A connection's steps do not read a request again from its start as its bytes arrive: a head or a chunked body received a byte at a time costs them time linear in its bytes. tested: `LanesTests/HttpPieces.lean`
- The strict reader of requests reads back what `Request.wire` writes, and refuses a length beside a coding, two lengths, obs-fold, a blank in a field's name, a bare CR, a bare LF and a chunk size that is no number. proved: `Lanes.Http.Request.read_wire`, `Lanes.Http.Request.read_lengthAndCoding`, `Lanes.Http.Request.read_twoLengths`, `Lanes.Http.Request.read_fold`, `Lanes.Http.Request.read_blankInName`, `Lanes.Http.Request.read_bareCR`, `Lanes.Http.Request.read_bareLF`, `Lanes.Http.Request.read_badChunkSize`
- On a corpus of 130 requests the reader is stricter than or alike Go's, Node's and h11's parsers. differentially tested: `oracles/go/requests/requests.py`, run by hand and not in CI; `lake test` replays the corpus against the reader's own recorded verdicts (`LanesTests/ReadRequest.lean`)
- The reader accepts exactly the requests RFC 9112 allows. not proved
- Each step of a streamed response gives the client its head and the system's parts in order, for a body under 10^18 bytes; a part of no bytes writes nothing, as its chunk would be the one that ends the response. An HTTP/1.0 client, which reads no chunked body, is given the parts as they are, on a response that says `Connection: close` and ends where the connection closes, so such a client cannot tell a stream cut short from one that finished. proved: `Lanes.Http.Conn.read_streamed`, `Lanes.Http.Conn.pulled_empty`, `Lanes.Http.Conn.answer_opens_plain`, `Lanes.Http.Conn.Outflow.frame_last`. tested: `LanesTests/HttpConn.lean`. rests on: "The server on loops"
- Everything a WebSocket session (`WebSocket.Session`) writes after the `101` is frames a client reads back, none longer than `Session.Config.cap`, which is `frame_max` kept between 125 and 2^62; its codec agrees with Python's websockets on generated byte streams, and the live server (`Endpoint.ws` over `Cores/Loop`) passes the Autobahn WebSocket conformance suite (301 non-compression cases, excluding `permessage-deflate` sections `12.*`/`13.*`, with 0 `FAILED` and up to 14 documented RFC 6455-compliant `NON-STRICT` cases for immediate fail-closed pipelining and completion-time UTF-8 checks). proved: `Lanes.WebSocket.Session.start_inv`, `Lanes.WebSocket.Session.step_writes`, `Lanes.WebSocket.decode_encode`. differentially tested: `LanesTests/Oracle/WebSocket.lean`, `scripts/autobahn.py` (nightly in `.github/workflows/services.yml`)
- A message the system sends on a WebSocket that may still send, with room for its frames within `outbox_max`, is written whole and in order after everything sent before it, by that step or left waiting for a later one; a message with no room ends the socket `1008`. proved: `Lanes.WebSocket.Session.step_push`, `Lanes.WebSocket.Session.fragments_carries`, `Lanes.WebSocket.Session.step_push_full`. tested: `LanesTests/WebSocket.lean`
- A WebSocket delivers the system at most one message in a step, and none while one is with it but on the answer to that one. proved: `Lanes.WebSocket.Session.step_delivers`, `Lanes.WebSocket.Session.step_withSystem`
- The bytes a WebSocket holds waiting to be written are bounded: at most `outbox_max` while live and at most `outbox_max + 127` (one close frame beyond `outbox_max`) in any state, and every post-handshake write action is within `outbox_max + 127`. proved: `Lanes.WebSocket.Session.start_outboxBounded`, `Lanes.WebSocket.Session.step_outboxBounded`, `Lanes.WebSocket.Session.step_write_bounded`
- Stateless, actor-free WebSocket endpoints (`Http.Endpoint.ws`) dispatch through `Router.decide` and `Serving.enter` (sharing top-level and sub-router rate limits, `Access` authentication, and `Router.commands_allowed_all` command authorization across HTTP routes and WebSocket `onMessage` handlers), enforce fail-closed RFC 6455 handshake validation and browser `Origin` CSWSH protection (rejecting cookie upgrades and `Origin`-bearing upgrades when `scheme.origin = none`, and rejecting mismatched origins), run read-only `onConnect` before upgrading to `101`, route incoming frame mutations through `App.Writes` commands (stepped in `Check.Service.Routes`), and push updates across replicas via read-only `watch` queries (`Http.WsWatch.perSocket` or coalesced `Http.WsWatch.topic`). proved: `Lanes.Http.checkWsOrigin_none_origin_cookie_false`, `Lanes.Http.checkWsOrigin_none_origin_header_false`, `Lanes.Http.checkWsOrigin_cross_origin_false`, `Lanes.Http.checkWsOrigin_same_origin_true`, `Lanes.Http.Endpoint.ws_resultCommandsHold`, `Lanes.Http.Endpoint.ws_topic_poll_independent`, `Lanes.Http.Router.commands_allowed_all`. tested: `LanesTests/WebSocket.lean`
- Coalesced WebSocket topic fan-out (`Http.WsTopic.Topic`, `Http.WsTopic.Hub`, configured via `Http.RouterOptions.wsTopics`) keeps each topic ring strictly ascending in `(floorCursor, headCursor]` with `headCursor` monotonically non-decreasing, bounds retained batch count by `ring_max`, retained payload bytes by `ringBytes_max`, and retained frame count by `ringFrames_max`, enforces subscriber uniqueness structurally via `Std.HashMap` with exact cursor lookup/join/leave/advance semantics (`subCursor?_init`, `subCursor?_leave`, `subCursor?_advanceSub_self`, `subCursor?_advanceSub_ne`, `advanceSub_of_none`, `subCursor?_join_lagged`, `subCursor?_join_ok`, `subCursor?_join_ne`), emits unique `(subscriber, cursor)` push pairs strictly above each subscriber's previous cursor while advancing its cursor (`no_duplicate_delivery`, `no_duplicate_push_pairs`), delivers every accepted batch above a non-lagged subscriber's cursor without silent drops (`no_silent_drop`, closing lagged subscribers `1012 "lagged"`), bounds active topics per core by `topics_max` (closing overflow joins `1013 "topics full"`), and erases topics when the last subscriber leaves; for any fixed `(env, topic, cursor)`, `Http.WsWatch.topic`'s `poll` query is independent of caller identity (`r.me`) and request headers (applications authorize topic membership in `Access`/`onConnect` and choose tenant-scoped topic keys when data is tenant-private). proved: `Lanes.Http.WsTopic.Topic.ring_bounded`, `Lanes.Http.WsTopic.Topic.headCursor_mono`, `Lanes.Http.WsTopic.Topic.ring_sorted`, `Lanes.Http.WsTopic.Topic.subCursor?_init`, `Lanes.Http.WsTopic.Topic.subCursor?_leave`, `Lanes.Http.WsTopic.Topic.subCursor?_advanceSub_self`, `Lanes.Http.WsTopic.Topic.subCursor?_advanceSub_ne`, `Lanes.Http.WsTopic.Topic.advanceSub_of_none`, `Lanes.Http.WsTopic.Topic.subCursor?_join_lagged`, `Lanes.Http.WsTopic.Topic.subCursor?_join_ok`, `Lanes.Http.WsTopic.Topic.subCursor?_join_ne`, `Lanes.Http.WsTopic.Topic.no_duplicate_delivery`, `Lanes.Http.WsTopic.Topic.no_duplicate_push_pairs`, `Lanes.Http.WsTopic.Topic.no_silent_drop`, `Lanes.Http.WsTopic.Hub.topics_bounded`, `Lanes.Http.WsTopic.Hub.leave_topics_bounded`, `Lanes.Http.WsTopic.Hub.applyPoll_topics_bounded`, `Lanes.Http.WsTopic.Hub.leave_last_erases`, `Lanes.Http.Endpoint.ws_topic_poll_independent`. tested: `LanesTests/WebSocket.lean` (`wsTopicUnitTests`, `loopbackTopicTests`, `topicFanOutLive`, `topicRaceLive`)
- A client cannot send a pull of a stream: it is a typed value a connection hands the server (`Conn.Action.pull`), never a request, and every request a connection hands on has only headers whose names are tokens. proved: `Lanes.Http.Conn.run_handed`, `Lanes.Http.Conn.flushStream_going`. rests on: "The server on loops". tested: `LanesTests/ReadRequest.lean`
- HTTP requests a second at 1, 16 and 64 connections, beside Go `net/http`. measured: `bench/README.md`
- Readiness answers `200` exactly when the server is not stopping or draining. proved: `Lanes.Http.Ops.answer_ready`
- The metrics page is answered to a peer on a loopback address whose request no proxy passed on, or one `metricsAccess` lets in, and to no other, which gets the answer of no page; liveness and readiness are the same to every peer. proved: `Lanes.Http.Ops.route?_allowed`, `Lanes.Http.Ops.route?_metrics`, `Lanes.Http.Ops.route?_metrics_loopback`, `Lanes.Http.Ops.route?_hidden`, `Lanes.Http.Ops.route?_peer`. rests on: "What the server tells its operators"
- limit: The metrics page's rule reads the TCP peer, and hides the page from a loopback peer whose request carries `X-Forwarded-For`, `Forwarded`, `X-Real-IP` or `Via` (`Lanes.Http.Ops.relayed`). Behind a reverse proxy on the same machine every client is a loopback peer, so a proxy that adds none of those headers and forwards the metrics path opens the page to its clients.
- What `Site.Started.prepare` takes out of a request, such as a password or a cookie, never enters the system. rests on: "The server on loops"
- Nothing of the operators' pages, ids and logs reaches a system, and the access log holds no query, header or body. rests on: "What the server tells its operators". tested: `LanesTests/Ops.lean`
- limit: `ServerConfig.logRing_max` bounds the non-blocking per-core access-log ring buffer; under sustained backpressure excess log lines are dropped without blocking any core loop and counted in `lanes_http_access_log_dropped_total`.
- The server counts a connection's own refusals by status. rests on: "What the server tells its operators". tested: `LanesTests/Ops.lean`
- The metrics page holds, after the server's own counts, the metrics `OpsConfig.metrics` reads, such as the typed store's counts. rests on: "What the server tells its operators". tested: `LanesTests/Ops.lean`
- With `ServerConfig.reusePort` a core accepts every connection its own listener holds, at most `ServerConfig.accepts_max` a wake and the rest at its ticks, with no later connection to say that more wait. tested: `LanesTests/CoresLive.lean`. rests on: "The server on loops"
- With `ServerConfig.tls` the server is reached over TLS 1.3 and 1.2 only, with forward-secret AEAD suites and ALPN `http/1.1`, and serves requests, streams, its limits and its stop as in the clear. rests on: "TLS", "The server on loops". tested: `LanesTests/TlsServer.lean`
- A TLS connection that does not finish its handshake is closed at its deadline. rests on: "The server on loops". tested: `LanesTests/TlsServer.lean`
- On loops, responses that stream are served on their connection's core: a stream of events, each pull carrying the time its core read it, a download of parts of a megabyte, a stream opened by a call to the store, and a stop with a stream open. tested: `LanesTests/CoresStream.lean`. rests on: "The server on loops"
- The answer to a request that opens a stream makes its slot a stream whose head is written first; an answer that opens none is written as it is. proved: `Lanes.Http.Conn.answer_opens`, `Lanes.Http.Conn.answer_waiting`
- On loops, any route may stream, one that asks the store first among them: its stream is sent in chunks, the work of its pulls counts against `ServerConfig.offload_max`, and the open stream is in flight until it ends. A pull whose work off the core fails, outlasts its deadline or is refused cuts the response short. tested: `LanesTests/CoresStream.lean`. rests on: "Serving with a store"
- On a fixed sequence of requests, `Http.Loopback` and the application served on the store in memory give the same status, body, and the headers `Testing.parity` compares (not `x-content-type-options`, which `Conn` adds to every response). tested: `examples/counter/Tests/Main.lean`, `examples/payments/Tests/Main.lean`. rests on: "Serving with a store"
- What a core decides for the requests its gate admits (`Serving.step`, pure): a pull changes nothing it holds and is answered once, by a reply, the live machine, or stepping its stream, whose step is one reply; a stream that ended is held no more, what runs for it is let go, and it is finished; one whose work off the core gave no part likewise, and cut short; work off the core returning for a waiting pulled stream marks it ready and wakes its connection; one no connection writes is held no more and what runs for it is let go; a request the gate cancelled runs no more and is let go; an answer or a loss for a request that runs no more changes nothing (not proved for a late live subscription's answer); work that gave no answer is answered by why, once; a live subscription answer for a running request answers it once with the router's CORS headers and drops it from `running`; the top-level router rate limit in `Serving.enter` refuses excess `/_lanes/live` and route requests alike before allocating streams or subscriptions (and before `Router.prepareRequest` parses request bodies), and a mounted sub-router's rate-limit refusal applies both the sub-router's and the top-level router's CORS headers under its bucket key; a stream of pulls is held before its head is answered; and stopping holds nothing and lets go of every request and stream. not proved: what `Serving.enter` decides for live routes and scripts once the top-level rate limit allows the request. proved: `Lanes.Http.Serving.step_pull_one`, `Lanes.Http.Serving.step_stepped_one`, `Lanes.Http.Serving.step_ended_drops`, `Lanes.Http.Serving.step_ended`, `Lanes.Http.Serving.step_lost`, `Lanes.Http.Serving.step_worked`, `Lanes.Http.Serving.step_closed_drops`, `Lanes.Http.Serving.step_closed_releases`, `Lanes.Http.Serving.step_cancel_drops`, `Lanes.Http.Serving.step_cancel_releases`, `Lanes.Http.Serving.step_resumed_late`, `Lanes.Http.Serving.step_lost_late`, `Lanes.Http.Serving.step_lost_answers`, `Lanes.Http.Serving.step_subscribed`, `Lanes.Http.Serving.enter_topRateLimit_refuses`, `Lanes.Http.Serving.enter_subRateLimit_cors`, `Lanes.Http.Serving.step_stop`, `Lanes.Http.Serving.finish_response`, `Lanes.Http.Serving.finish_streamPull`. rests on: a core performs each effect `Serving.step` returns and feeds it what the effect gives back ("The server on loops", "Serving with a store")
- On loops, a pull of a response that streams is answered on the core (`Cores.Served.pull`) directly with a typed `Http.Stream.Part` (`.data`, `.event`, `.nothing`, `.finish`, or `.cut`, with no HTTP status sentinels) and does not enter the gate, so it runs no route and counts against no rate limit. A pull no stream answers returns `Stream.Part.cut`, cutting the response short. tested: `LanesTests/CoresStream.lean`. rests on: "The server on loops"
- The client's Server-Sent Events parser (`Http.Sse.parse`) reads back the valid events a stream writes in order, each once, across keep-alive comments, and `Http.Sse.Event.sanitize` makes every event valid. proved: `Lanes.Http.Sse.parse_written`, `Lanes.Http.Sse.Event.sanitize_valid`
- limit: Incoming HTTP request bodies are buffered whole in RAM up to `ServerConfig.body_max` before the server hands the request on; streaming uploads use presigned S3 `S3.Post.form` policies.
- On a core's loop the system is asked for a stream's next part only once the socket has taken every byte written, so a connection holds one part at most, and no `sent` is still due after the core's turn; every pull is asked under the id its request entered with, also when streams are pipelined. proved: `Lanes.Http.Streaming.sentDue_taken`, `Lanes.Http.Streaming.sentDue_of`, `Lanes.Http.Streaming.Heads.lookup_enter`, `Lanes.Http.Streaming.Heads.mem_enter_of`, `Lanes.Http.Streaming.ask_pull`. model-checked: `LanesTests/Streaming.lean`, with `Conn.step`, a download and a stream of events on one connection, and a stream of events, to a socket that takes every byte as it is written, or a little at a time. rests on: a core does what `Streaming.ask`, `Heads.enter`, `sentRounds` and `Streaming.sentDue` say ("The server on loops")
- On loops, `Http.serve` with `ServerConfig.tls` serves HTTPS on each core's thread: requests, several on a connection, the handshake's alerts, `reloadTls`, and its stop with a connection open, which is sent `close_notify`. tested: `LanesTests/CoresTls.lean`. rests on: "The server on loops", "TLS"
- In every run of a connection's reading on a loop (`Channel.Reading.step`), in the clear or over TLS, where the peer sends any number of bytes at any moment and each read asks for at least one, a connection that waits for the loop to say its socket is readable has no byte waiting in its socket or its session; every byte sent is given or waiting; and the session holds less than one read of the socket and one record more. A socket that ends while its session needs bytes is broken, not the peer's end, and the session is asked again only once it took the socket's bytes. proved: `Lanes.Channel.Reading.sound_run`, `Lanes.Channel.drained_iff`, `Lanes.Channel.next_socket`, `Lanes.Channel.classify_ended`, `Lanes.Channel.classify_retry_iff`. model-checked: `LanesTests/Channel.lean`, with a short read of a session while the socket holds more, and every byte given after any six events. rests on: a core reads as `Channel.next`, `Channel.classify` and `Channel.drained` decide, and a record is decrypted once it is whole ("The server on loops", "TLS")
- In every run of a connection's end on a loop (`Channel.Ending.step`), where the connection and its session write bytes when they will, the socket takes bytes, breaks, and the client ends when they will, every byte written is taken, waiting or dropped by a broken socket; the socket is shut or closed only once the connection is over and the socket took every byte written, the session's handshake, alerts and `close_notify` among them, but what a broken socket dropped; over TLS only after `close_notify`, which is written once, also when the client ended first; and it is shut once. proved: `Lanes.Channel.Ending.sound_run`, `Lanes.Channel.settle_ready`, `Lanes.Channel.settle_farewell`, `Lanes.Channel.settle_clear`. model-checked: `LanesTests/Channel.lean`, with closes at the client's end and after the linger, over TLS after `close_notify`. tested: `LanesTests/CoresTls.lean`. rests on: a core ends a connection as `Channel.settle` decides ("The server on loops")
- limit: On loops the gate does not bound the transactions running at once: a request answered `504` leaves the gate while its transaction runs on. The pool does: at most `max` connections and `waiting_max` calls waiting, and a call beyond them fails, which the router renders.
- limit: The server answers `501` for a method it does not know (#314).
- limit: The HTTP server and PostgreSQL driver run one OS event loop (`epoll`/`kqueue`) per core; other async IO (`Std.Async`, HTTP client, Redis) still shares Lean's single libuv loop.
- limit: A server has one certificate. `Running.reloadTls`, or SIGHUP under `stopOnSignal`, reads its files again for the connections accepted after it.
- limit: There is no WebSocket client and no extension (permessage-deflate). Coalesced `Http.WsWatch.topic` polling is per core (`O(topics × cores)` queries per round), and WebSocket authentication/session revocation is checked at upgrade (`onConnect`), not re-checked mid-socket on pushed topic frames.
- limit: A request is judged at the time the server read it (`Request.arrived_ms`), not when its transaction runs, which can be later by its wait at the gate and in the store's queue. On loops the time is the core's wall clock, read once a turn.
- limit: On a core loop, the server anchors its wall clock once at startup (throwing if the OS wall clock cannot be read) and falls back to monotonic elapsed time from that anchor if a subsequent wall-clock read fails.

## Pages, sessions and sign-in

- A link printed from a typed route is matched by that route, two different values of a route print two different links, and `Path.map` neither drops nor adds a capture, so a value has one URL, as `Path.refine` keeps one URL per refined value and matches no capture its parse refuses; which capture a field is for is the binder order written in the route's `Path.map`, which nothing checks against the URL, so two captures of one type can be swapped there, though not by a link or a handler, which use the field names, and disjoint typed routes (including structural `PathPat.disjoint` path patterns) never match the same request. A link written by hand is not covered. proved: `Lanes.Http.Route.match?_link`, `Lanes.Http.Route.link_injective`, `Lanes.Http.RoutePath.print_injective`, `Lanes.Http.Path.map_parse_eq_some`, `Lanes.Http.Path.refine_parse_eq_some`, `Lanes.Http.Path.refine_parse_eq_none`, `Lanes.Http.Route.link_target`, `Lanes.Http.Route.match?_target`, `Lanes.Http.Route.disjoint_of_method`, `Lanes.Http.Route.disjoint_of_pre`, `Lanes.Http.PathPat.disjoint_sound`, `Lanes.Http.Route.disjoint_of_pattern`
- A request a test makes from a typed route and its values (`Route.request`, which `Route.requests` enumerates over small domains) is matched by that route, with its path value, and with the query value its codec reads back from what it prints. proved: `Lanes.Http.Route.match?_request`
- A typed `Http.Router` built from `Endpoint.read` (`GET`/`HEAD` only, database-read-only `ReadHandlerM` over `Db.NoCmd` by type), `Endpoint.write` (mutating non-`GET`/`HEAD` methods only), `Endpoint.writeGet` (explicit state-changing `GET` callbacks, which `HEAD → GET` fallback never runs), and `Endpoint.static` preserves `GET` requests across `Router.prepareRequest` (never promoting `GET` to a mutating method), dispatches matched `Router.findEndpoint` programs wrapped in `Router.cors` (with decidable `Router.routesDisjoint` guaranteeing non-shadowing endpoint lookup and end-to-end `Route.link` dispatch regardless of registration order), is built one way, `Router.of`, from sub-routers each of a name that is its identity (every endpoint's rate-limit bucket is under its sub-router's name, whatever the prefix and the order listed: `SubRouter.mount_subRouter`; where `Router.routesDisjoint` or the check at server start, `Router.subRoutersDistinct`, holds, no two sub-routers share a name and no endpoint of one has the bucket of another's: `Router.pairwise_of_subRoutersDistinct`, `Router.subRouter_ne_of_subRoutersDistinct`, a check of the names of the sub-routers the router holds, each of whose endpoints is under its name by type (`Mounted.endpoints_under`), so that no router passes it with two sub-routers in one bucket, and a router that fails it has a name that repeats, which the refusal names (`Router.repeatedSubRouters_ne_nil`); `Http.Loopback` answers `500` and changes nothing on a router that fails it, as a server does not start: `Loopback.send_of_not_subRoutersDistinct`; and a request a core admits changes no bucket but that of the sub-router it is routed to: `Serving.enter_mounts_of_ne`), enforces per-route body limits (`413`), fail-closed capability-typed authentication (`Access.required`, `Access.optional`, `Access.anon`, given explicitly on every route, with no default; which routes require a logged-in user is a check computed from the router, `Router.requiresExactly`, turned into a theorem by `Router.auth_required_iff`), role narrowing (`Access.role` over `Auth.Verified` credentials, both pure and after DB-backed `AuthScheme.resolve` / `AuthResolver` session verification; under a scheme resolved against the database the guard runs a route only as whom the session query's answer admits, `AuthScheme.admittedBy`, or as no one, `guard_db_admits`; a route that reads no credential, `Access.anon`, asks no session query, and a read route where a login is optional (`Endpoint.read`, `AuthMode.anyRead`) runs as no one when the store fails or does not answer it, the `503`/`504` of a failed session read kept for every route that may write, `Endpoint.writeGet` and `Endpoint.ws` included, and for routes that need a login), principal-scoped command authorization (`Router.commands_allowed`; a mounted endpoint issues its handler's commands and no other, `SubRouter.mountEndpoint_commandsHold`; a route is followed past a read only on answers a store can give it, what the read answers on some state or a fault (`RouteM.Answers`), so under a scheme resolved by a query the handler runs as a user that query answers for the request's credential (`AuthScheme.Resolves`, a `Loopback.ofSchema` answering so, `Loopback.ofSchema_runQuery_answers`), and an application proves commands run as the caller from its query alone answering the user the credential names, `AuthScheme.Resolves.names`), per-route read confidentiality over `Http.Loopback` (`Loopback.runProgram_read_congr`: full `Http.Response` equality across distinct databases on non-live read routes when the route's `QueryM` evaluations agree at the same request moment and random draw, and `Loopback.live_congr` at equal commit count; for a `GET` of a non-live `Endpoint.read` route of a router, two states serving it alike (`Loopback.Alike`, which asks nothing of how their stores answer, so a store may fail or not answer) answer alike when their stores answer alike the sub-router's scheme's query of the request's credential, if it resolves against the database, and its handler's queries for whoever the scheme lets in (`AuthScheme.admittedBy`), the guard, mounting and `send` included: `Loopback.read_confidential`; two stores that fail or do not answer a read by one rule of the moment, the query and its outcome (`Loopback.FaultsBy`) answer a query alike when its outcome is alike: `Loopback.FaultsBy.runQuery_eq`; a request sent through a `Loopback` whose router and endpoints set no rate limit is the run of `Router.decide` on the prepared request, `Loopback.send_eq_execProgram`, and the endpoints of a router built by `Router.of` are its sub-routers', `Router.mem_of` and `Router.forall_mem_of`), and CSRF/origin checks (skipping browser CSRF for non-cookie Bearer credentials, failing closed when both `Origin` and `Sec-Fetch-Site` are absent, and optionally verifying pre-login `AnonCsrf` cookie+form tokens on anonymous routes; a mutating request one of a sub-router's endpoints matches fails that endpoint's check when the sub-router's scheme refuses it and each of its mutating endpoints checks CSRF, a check computed from the sub-router, `SubRouter.csrf_of_mem_mount`) before invoking any handler or write transaction, and returns `405`/`308` appropriately (`405` at once, with no query or transaction, when some route matches the path but the methods the router allows on it, `Router.allowedMethods`, a check computed from the router, leave out the request's: no endpoint then matches it, `Router.findEndpoint_eq_none`) (with `308` canonical trailing-slash redirect `Location` targets always starting with a single `/` and never protocol-relative `//` or `/\`). On multi-core loops, each core enforces `1/N` of the configured `RateLimitPolicy` (`RateLimitPolicy.forCore`: `period_ms * cores` refill scaling, non-zero `burst`/`keys_max` floored at `1`) with zero cross-core locking; not proved. proved: `Lanes.Http.Router.prepareRequest_get`, `Lanes.Http.Router.of_endpoints`, `Lanes.Http.Router.of_subRouters`, `Lanes.Http.Router.mem_of_cons`, `Lanes.Http.Router.mem_of_nil`, `Lanes.Http.Loopback.send_of_not_subRoutersDistinct`, `Lanes.Http.SubRouter.mount_subRouter`, `Lanes.Http.Router.pairwise_of_subRoutersDistinct`, `Lanes.Http.Router.subRouter_ne_of_subRoutersDistinct`, `Lanes.Http.Router.subRoutersDistinct_of_routesDisjoint`, `Lanes.Http.Router.repeatedSubRouters_ne_nil`, `Lanes.Http.Serving.enter_mounts`, `Lanes.Http.Serving.enter_mounts_of_ne`, `Lanes.Http.Router.decide_of_findEndpoint`, `Lanes.Http.MountedEndpoint.disjoint_sound`, `Lanes.Http.Router.findEndpoint_of_mem`, `Lanes.Http.Router.decide_link`, `Lanes.Http.Router.decide_read_link`, `Lanes.Http.guard_maxBody`, `Lanes.Http.guard_auth`, `Lanes.Http.guard_csrf`, `Lanes.Http.guard_authz`, `Lanes.Http.guard_authz_checkDb`, `Lanes.Http.guard_db_admits`, `Lanes.Http.AuthScheme.admittedBy_db`, `Lanes.Http.Router.decide_requires_auth`, `Lanes.Http.Router.decide_enforces_csrf`, `Lanes.Http.Router.decide_enforces_maxBody`, `Lanes.Http.Router.decide_enforces_authz`, `Lanes.Http.Router.decide_enforces_authz_checkDb`, `Lanes.Http.Router.findEndpoint_head_allowHead`, `Lanes.Http.Router.commands_allowed`, `Lanes.Http.SubRouter.mountEndpoint_commandsHold`, `Lanes.Http.guard_commandsHold`, `Lanes.Http.AuthScheme.Resolves.names`, `Lanes.Http.AuthScheme.resolves_of_admittedBy`, `Lanes.Http.Loopback.ReadFault.answer_answers`, `Lanes.Http.Loopback.ofSchema_runQuery_answers`, `Lanes.Http.SubRouter.csrf_of_mem_mount`, `Lanes.Http.Router.auth_required_iff`, `Lanes.Http.Loopback.runProgram_read_congr`, `Lanes.Http.Loopback.live_congr`, `Lanes.Http.Loopback.read_confidential`, `Lanes.Http.Loopback.send_eq_execProgram`, `Lanes.Http.Router.route_endpoint_mem`, `Lanes.Http.Router.mem_of`, `Lanes.Http.Router.forall_mem_of`, `Lanes.Http.SubRouter.mem_mount`, `Lanes.Http.Router.normalizeReq_strict`, `Lanes.Http.Router.prepareRequest_lowercaseHeaders`, `Lanes.Http.Router.lowercaseHeaders_lowercaseHeaders`, `Lanes.Http.Router.methodNotAllowed_405`, `Lanes.Http.Router.findEndpoint_eq_none`, `Lanes.Http.Router.subPreflight?_eq_none`, `Lanes.Http.Router.trailingSlash_redirect_308`, `Lanes.Http.TrailingSlashPolicy.redirectTarget?_not_protocolRelative`, `Lanes.Http.Router.forall_routes`, `Lanes.Http.Router.forall_routes_auth_pure`, `Lanes.Http.checkCsrf_none_origin`, `Lanes.Http.checkCsrf_bearer`, `Lanes.Http.checkCsrf_cookie_none_keys`, `Lanes.Http.checkCsrf_missing_origin_headers`, `Lanes.Http.checkCsrf_anon_none_keys`, `Lanes.Http.checkCsrf_anon_missing_cookie`, `Lanes.Http.anonCsrf_verify_valid`, `Lanes.Http.anonCsrf_verify_expired`, `Lanes.Http.stripPrefix_eq_some`, `Lanes.Http.rateLimit_check_bounded`. tested: `LanesTests/Router.lean`. rests on: "Serving with a store"
- The default CSRF check (`defaultCheckCsrf`, a scheme's `checkCsrf` without `customCheckCsrf`) refuses a request not of its origin, whoever it is made as, unless its credential came in a header (`defaultCheckCsrf_cross_origin`), and a request made as a cookie's session whose supplied token (`CsrfNames.supplied?`, its header, else its field) `Auth.checkForm` does not accept for that session (`defaultCheckCsrf_cookie_token`); a scheme whose `verify` reads only cookies extracts no header credential (`AuthScheme.extract_viaCookie`), so an application proves its router's CSRF theorem from these with no unfolding of the check. proved: `Lanes.Http.defaultCheckCsrf_cross_origin`, `Lanes.Http.defaultCheckCsrf_cookie_token`, `Lanes.Http.AuthScheme.checkCsrf_cross_origin`, `Lanes.Http.AuthScheme.checkCsrf_cookie_token`, `Lanes.Http.AuthScheme.extract_of_verify`, `Lanes.Http.AuthScheme.extract_viaCookie`. tested: `LanesTests/Csrf.lean`
- A handler is given one record (`Http.In`: the request's context, the route's captures and parameters, and who `Access` resolved) by `Endpoint.read`, `Endpoint.write`, `Endpoint.writeGet` and `Endpoint.ws`'s `onConnect`, and runs in `Http.HandlerM`, whose store helpers (`HandlerM.query`, `HandlerM.total`, `HandlerM.cmd`, `HandlerM.live`, `HandlerM.liveTotal`) hand back the rows or the application's abort and leave a store fault (`Http.StoreFault`) to the endpoint. The endpoint answers it with the sub-router's `formatError`, as the guard answers a fault of a database-backed authentication, with the one text of each (`StoreFault.message`): `503` when the request changed nothing, `504` when it may have taken effect, and nothing of the handler after the fault runs. A fault is of the kind of the outcome it came from, as of the request: once a step of the handler took an effect (a command that committed or may have, or an outside call), a later fault is `504`, never a `503` that says a retry is safe (the endpoint's answer walks the handler's steps, a program written out included, with `HandlerM.bindFrom`: `HandlerM.answerAfter`, `StoreFault.after`). A read route issues no command, a write route only its handler's, and a socket route only its `onMessage`'s; a request for a read route's link decides to its handler's program; and the read-confidentiality argument of `Loopback.runProgram_read_congr` goes through a handler's steps, `HandlerM.andThen` (the bind that ends in a stream) included. proved: `Lanes.Http.HandlerM.answer_eq`, `Lanes.Http.HandlerM.answerAfter_andThen_query`, `Lanes.Http.HandlerM.answerAfter_andThen_cmd`, `Lanes.Http.HandlerM.answerAfter_andThen_total`, `Lanes.Http.HandlerM.answerAfter_andThen_call`, `Lanes.Http.HandlerM.answerAfter_txn_ok_fault`, `Lanes.Http.HandlerM.answerAfter_live`, `Lanes.Http.HandlerM.answerAfter_liveTotal`, `Lanes.Http.HandlerM.instLawfulMonadOf`, `Lanes.Db.DbM.runQuery_mapError`, `Lanes.Http.HandlerM.ofOutcome_eq_error_iff`, `Lanes.Http.HandlerM.commandsHold_andThen`, `Lanes.Http.HandlerM.commandsHold_bind`, `Lanes.Http.HandlerM.commandsHold_cmd`, `Lanes.Http.HandlerM.commandsHold_live`, `Lanes.Http.HandlerM.commandsHold_liveTotal`, `Lanes.Http.HandlerM.commandsHold_answer`, `Lanes.Http.Endpoint.read_commandsHold`, `Lanes.Http.Endpoint.write_commandsHold`, `Lanes.Http.Endpoint.writeGet_commandsHold`, `Lanes.Http.Endpoint.ws_resultCommandsHold`, `Lanes.Http.Router.decide_read_link`, `Lanes.Http.Loopback.NoWatch.handlerAndThen`, `Lanes.Http.Loopback.NoWatch.handlerBind`, `Lanes.Http.Loopback.NoWatch.handlerAnswer`, `Lanes.Http.Loopback.ReadQueriesAgree.handlerAndThen`, `Lanes.Http.Loopback.ReadQueriesAgree.handlerBind`, `Lanes.Http.Loopback.ReadQueriesAgree.handlerQuery`, `Lanes.Http.Loopback.ReadQueriesAgree.handlerTotal`, `Lanes.Http.Loopback.ReadQueriesAgree.handlerAnswer`, `Lanes.Http.Loopback.live_congr`. tested: `LanesTests/Router.lean` (`handlerTests`: rows, aborts, a failing and an unknown store on a query, a total query, a live query, a live query that cannot abort and a command, a fault after a committed command, after an outside call and in a program written out that commits answered `504`, and a first command's fault `503`; a stream after an outside call).
- Every kind of endpoint keeps the promise of a `503`, that the request changed nothing (`Http.Endpoint.Kind`, one kind for each constructor of `Endpoint`: `read`, `write`, `writeGet`, `static`, `ws`): for every route, access, request its route matched, credential its access lets in and formatter, a handler (a WebSocket's `onConnect` included) whose outside call was answered and whose next query fails is answered `504`, one whose command committed and whose next query fails `504`, and one whose first query fails `503`; a static endpoint runs no step of the store. The statement matches on the kind, so a new kind does not build until it is covered. proved: `Lanes.Http.Endpoint.Kind.answersFaults`
- limit: The theorem covers a handler whose first two steps are those of each case, not every program a handler can be; that every fault is answered as of the effects before it is `HandlerM.answerAfter`'s, which the kinds but `ws` answer through. An endpoint built without a constructor of `Endpoint` names a kind of its own choosing.
- limit: A store fault after an outside call is answered `504`, on a read route too, though the call may have taken no effect: the library cannot tell a call that reads from one that writes (#1156).
- limit: `Endpoint.read` prevents database writes (`Db.NoCmd`), while `ReadHandlerM.Of` with non-empty `C` still permits modelled outside `.call` steps (e.g. reading from S3, Redis, or an upstream HTTP service). `Endpoint.writeGet` (blocked from `HEAD` fallback: `Endpoint.Kind.allowsHead`) is exempt from method-based `checkCsrf` because `Method.get.isMutating = false`; any `Endpoint.writeGet` callback route (such as `OAuth.subRouter`'s single-use `state` + browser-bound ticket) must verify its own anti-CSRF state token. `Router.routesDisjoint` is an opt-in decidable check (`rfl` or test assertion); routers with overlapping routes dispatch the first matching endpoint in `Router.findEndpoint`.
- limit: Rate limits are per core: a client whose requests all reach one core, as on one kept-alive connection, is held to `1/cores` of the policy, and a `burst` below `cores` admits up to `cores` requests at once across the server.
- `Http.Cors` makes `Access-Control-Allow-Origin: *` with `Access-Control-Allow-Credentials: true` unrepresentable, reflects only exact allow-listed origins with `Vary: Origin`, rejects duplicate `Origin` headers, never emits CORS grant headers for disallowed origins (while preserving `Vary: Origin` under `.allowList`), and answers CORS preflights without touching the database (`403` when disallowed). proved: `Lanes.Http.Cors.never_wildcard_with_credentials`, `Lanes.Http.Cors.allowList_exact`, `Lanes.Http.Cors.duplicate_origin_disallowed`, `Lanes.Http.Cors.disallowed_origin_unchanged`, `Lanes.Http.Cors.preflight_disallowed_forbidden`. tested: `LanesTests/Router.lean`
- A W3C `traceparent` header accepted by `Ops.TraceParent.accept?` has exact length 55 and holds only lowercase hex digits and `-`, so optional `OpsConfig.traceContext` logging preserves one-line JSON access logs without leaking arbitrary header values. proved: `Lanes.Http.Ops.TraceParent.accept?_safe`, `Lanes.Http.Ops.Access.parse_line`, `Lanes.Http.Ops.Access.oneLine`. tested: `LanesTests/Ops.lean`, `LanesTests/Router.lean`. rests on: "What the server tells its operators"
- A `SealedCookie` (a session, a preference, the flash notice) carries a value sealed with `Auth.Box`: the cookie `SealedCookie.make` builds is `HttpOnly`, `SameSite=Lax`, kept for its `CookieLifetime` (until the browser closes, with no `Max-Age`, for a sign-in's session; a `Max-Age` for a preference, the flash notice and the sign-in's binding cookie), and over HTTPS a `Secure` `__Host-` cookie with `Path=/` and no `Domain`, and the cookie `SealedCookie.clear` sets is that one, empty and expired at once; it is `none` exactly when its token would pass `Auth.box_max` bytes, so its caller chooses the answer without it; and a request carrying it reads back its value before expiry, and nothing once expired, under any keys. `Flash.set` is the flash notice's `SealedCookie.make`, and the sign-in's binding cookie is a `SealedCookie` (`OAuth.bindingCookie`); static asset serving answers only `GET`, returns `304` with an empty body on matching `If-None-Match`, and `200` with the asset body otherwise; `Form.runData` succeeds only when no field errors were recorded; and `Form.overrideMethod` overrides a request's method only on `POST` requests carrying an explicit `application/x-www-form-urlencoded` or `multipart/form-data` `Content-Type` (`Request.isFormBody`), preventing `_method` smuggling on JSON or raw `POST`s (with body parsing in `Serving.enter` running only after gate admission and top-level rate limiting). proved: `Lanes.Http.SealedCookie.read_make`, `Lanes.Http.SealedCookie.read_make_expired`, `Lanes.Http.SealedCookie.make_eq_none`, `Lanes.Http.SealedCookie.make_attributes`, `Lanes.Http.SealedCookie.clear_attributes`, `Lanes.Http.Static.serve_non_get`, `Lanes.Http.Static.respond_not_modified`, `Lanes.Http.Static.respond_ok`, `Lanes.Form.runData_ok_valid`, `Lanes.Form.overrideMethod_nonForm`. tested: `LanesTests/Router.lean`, `LanesTests/Auth.lean`
- Rendered HTML is read by a model of the browser's tokenizer as the tree it was rendered from (including escaping closing tags and `<!--` inside raw-text `<script>`/`<style>` nodes so `<script>` never enters HTML5's script-data-escaped state, and omitting `.raw` nodes inside `<svg>` and `<math>` foreign content), and sanitized HTML holds only the policy's elements, attributes and URL schemes. proved: `Lanes.Html.lex_render`, `Lanes.Html.escapeRaw_no_comment_open`, `Lanes.Html.sanitize_safe`
- Cookies and forms read back as written. proved: `Lanes.Http.setCookie_read`, `Lanes.Http.parseCookies_cookieHeader`, `Lanes.Http.parseForm_encodeForm`
- A form's origin check passes exactly when at least one of `Origin` or `Sec-Fetch-Site` is present, `Origin` is absent or appears once equal to the form's origin, and `Sec-Fetch-Site` is absent or appears once equal to `same-origin` or `none` (duplicate or missing-both headers fail closed). proved: `Lanes.Http.Request.sameOrigin_iff`
- A `Form` for a route that is not `GET` does not compile unless it says how its submit passes the CSRF check (`Form.Csrf`); given a token it renders the hidden field `Http.defaultCheckCsrf` reads once, and none for a `GET` route and for `.originOnly`. A form with `htmx` is also the plain form, with `method`, `action` and its hidden fields, so it submits where the script did not load; an htmx `DELETE`, whose fields htmx sends in the URL, keeps the token and `_method` fields out of htmx's request with `hx-params`. `Hx.Head` renders a session's token in a meta tag, and `Hx.script` sends it, or else the field of the form the request comes from, in the sub-router's header with each htmx request of the page that is not a `GET`, which the check accepts. The field and header come with the token from the handler's `Ctx.csrf`, which the sub-router fills from its `AuthScheme.csrf`: under a sub-router with its own field and header, the page's htmx requests and plain submits pass, and the default names are refused. tested: `LanesTests/Csrf.lean` (the tests `csrf, own names: …`), `scripts/htmx_browser_test.py` (Chromium, `examples/counter`). rests on: "htmx"
- limit: `.originOnly` on a form served under a cookie session compiles and its submit is answered `403`. An htmx element that is in no form sends a token only when its page renders `Hx.Head` with one, which nothing checks. `Http.CsrfNames` is a plain record: a page that writes one by hand, not the handler's `r.csrf`, is not checked against its sub-router, and its submit is refused `403`.
- A token is accepted exactly when it was signed for its purpose and session and is before its expiry, and another's only through an HMAC collision; a purpose's type holds no zero byte. proved: `Lanes.Auth.verify_eq_some`, `Lanes.Auth.verify_sign_other`, of the Lean references. rests on: HMAC-SHA-256 is a pseudorandom function ("Cryptography"), and the C computes the references and compares in constant time ("The C")
- A form token is accepted only for its session under its key, and its MAC input (`formMessage`) is structurally disjoint from every application token's `message` (even for purpose `"form"` or `""`). proved: `Lanes.Auth.checkForm_iff`, `Lanes.Auth.checkForm_other`, `Lanes.Auth.formMessage_ne_message`. rests on: HMAC-SHA-256 is a pseudorandom function ("Cryptography")
- Encrypted `v2` tokens decrypt back to their plaintext before expiry and across key rotation, refuse expired tokens, and derive ChaCha20-Poly1305 nonces from a length-framed MAC input injective in `(ad, plain)` and in `(id, expires_s, purpose, scope, plain)` and disjoint from `v1` token `message` inputs. A typed `Auth.Box α` seals a value as its `Json.text`, and makes the token of every value whose token fits: what it seals opens as that value before expiry and across key rotation, is refused once expired under any keys, opens only where the bytes under it open for the box's purpose and that scope, and a token over `Auth.box_max` (3800) bytes, which leaves a browser's 4096 for a cookie room for its name and attributes, is neither made (`Box.box` answers `none`) nor decrypted. proved: `Lanes.Auth.unbox?_box`, `Lanes.Auth.unbox?_box_rotate`, `Lanes.Auth.unbox?_box_expired`, `Lanes.Auth.Box.unbox?_box`, `Lanes.Auth.Box.unbox?_box_rotate`, `Lanes.Auth.Box.unbox?_box_expired`, `Lanes.Auth.Box.unbox?_eq_some`, `Lanes.Auth.Box.unbox?_oversize`, `Lanes.Auth.Box.box_eq_none`, `Lanes.Auth.Box.box_eq_some_of_size`, `Lanes.Auth.boxAd_inj`, `Lanes.Auth.boxNonceInput_inj`, `Lanes.Auth.boxNonceInput_boxAd_inj`, `Lanes.Auth.boxNonceInput_ne_message`. tested: `LanesTests/Auth.lean`. rests on: HMAC-SHA-256 is a pseudorandom function ("Cryptography"), and AEAD encryption/decryption computes the spec ("Authenticated encryption")
- limit: `Auth.Box α` ties a purpose to one type only by name: two boxes of one purpose name and different types are not told apart, a token of one opening as the other where its JSON reads as both. Purpose names are the application's to keep distinct; the library names its own `lanes-…`.
- From unlocked, an account whose failures are kept in memory is locked exactly once it has failed its limit of times in a row. proved: `Lanes.Auth.Attempts.locked_unlock_repeat`
- Failures kept as rows (`Auth.Rows.Failures` on `DbM`) stay within their limit (`Auth.Attempts.Bounded`, kept below `2^63` by storing `Failures.Config.limit` as `Int64`), keep an active lock intact without extending `lockedAt_s`, and auto-unlock once `lockout_s` seconds have elapsed. proved: `Lanes.Auth.Rows.Failures.failRow_bounded`, `Lanes.Auth.Rows.Failures.succeedRow_bounded`, `Lanes.Auth.Rows.Failures.auto_unlock_after_window`, `Lanes.Auth.Rows.Failures.failed_bounded`. tested: `LanesTests/Auth.lean`
- Sessions kept as rows (`Auth.Rows.Sessions` on `DbM`): closing a session via `Sessions.close` makes both `accepts` and `holder` return `none` without mutation, and `holder` agrees with `accepts` on live/expired/closed sessions while writing nothing. Opening, closing and accepting a session, and reading, checking and recording an account's failed log-ins (`Auth.Rows.Failures`), commit, with the rows their `wp` lemmas state (`DbM.wpTotal`); each operation has a uniform `DbM.wpGen` lemma so `db_wp` reads them under `DbM.wp`, `DbM.wpTotal`, `DbM.wpResult`, and `DbM.wpTotalFresh` alike, and accepting a session is read by applying `Sessions.wpTotal_accepts` (or `Sessions.wpGen_accepts`). proved: `Lanes.Auth.Rows.Sessions.close_refuses`, `Lanes.Auth.Rows.Sessions.wpTotal_create`, `Lanes.Auth.Rows.Sessions.wpTotal_close`, `Lanes.Auth.Rows.Sessions.wpTotal_accepts`, `Lanes.Auth.Rows.Failures.wpTotal_readRow`, `Lanes.Auth.Rows.Failures.wpTotal_locked`, `Lanes.Auth.Rows.Failures.wpTotal_failed`, `Lanes.Auth.Rows.Failures.wpTotal_succeeded`, `Lanes.Auth.Rows.Failures.wpTotal_unlock`. tested: `LanesTests/Auth.lean`, `examples/rookery/Tests/Main.lean`
- limit: Row sessions (`Auth.Rows.Sessions`) extend `used_s` only in session-writing transactions (`Sessions.accepts`); read-only `Endpoint.read` routes verify sessions via `Sessions.holder` without writing, so a session that only browses read-only pages expires `Sessions.Config.idle_s` after its last write.
- A row session's lifetimes are natural numbers of seconds compared with its times as integers, so none is negative and no sum wraps. tested: `LanesTests/Auth.lean`, at 0, at 2^63 - 1 and at 2^63
- A sign-in's binding cookie, its ticket sealed with `Auth.Box`, gives the ticket back until an hour past its expiry; a callback is accepted only with its browser's ticket, for its state and its provider and not expired, and its state is claimed durably in the store (`Auth.Rows.OAuthStates.claim`) at most once, with pruning (`Auth.Rows.OAuthStates.pruneBefore`) preserving every unexpired state. proved: `Lanes.OAuth.Ticket.ofCookie_toCookie`, `Lanes.OAuth.check_ok`, `Lanes.Auth.Rows.OAuthStates.claim_refuses_of_contains`, `Lanes.Auth.Rows.OAuthStates.claim_once`, `Lanes.Auth.Rows.OAuthStates.pruneBefore_preserves_unexpired`. rests on: "The sign-in's IO"
- A sign-in by an ID token is accepted only with the ticket of its browser's cookie, for the callback's state and provider, with an RFC 9207 `iss` parameter satisfying the provider's `IssuerCheck` policy, validated before claiming its state and exchanging the code (`Callback.validate`) and still unexpired when finished (`Callback.finish`), and with a token that one of the keys `known` is given signed and whose claims pass for the client, the issuers `known` is given, `iat`, `auth_time`/`max_age`, `acr`, `at_hash` and the ticket's nonce. The theorem is about the callback's stages (`Lanes/Web/Auth/Callback.lean`) given one ticket; that `OAuth.subRouter` and `SignIn.exchange` claim the state in the store before code exchange and pass each stage the ticket and the answers of the one before is trusted. proved: `Lanes.OAuth.checkIssuer_ok_iff`, `Lanes.OAuth.Callback.validate_ok_iff`, `Lanes.OAuth.Callback.accepted_of_validate`, `Lanes.OAuth.Callback.known_ok_iff`. rests on: "The sign-in's IO"
- A provider's error is told exactly when the callback names the ticket of its browser's cookie, for its provider, not expired, and with an `iss` parameter satisfying `issuerCheck`. proved: `Lanes.OAuth.Callback.validate_denied`
- The callback's stages accept no state more often than it was issued, and only from its browser, with two browsers, two callbacks of one state at the provider at once, a provider that does not answer or answers after the ticket expired, and a restart. model-checked: `LanesTests/OAuth.lean`
- After a callback is told to fetch a provider's keys, none is told so within `minRefresh_ms`, whether or not the fetch has answered; a fetch that fails does not make the keys held new, and keys older than `maxAge_ms` check no token, however long the provider's keys cannot be fetched. proved: `Lanes.OAuth.Keys.claim_once`, `Lanes.OAuth.Keys.failed_fetch_again`, `Lanes.OAuth.Keys.lookup_use_fresh`, `Lanes.OAuth.Keys.put_failed_old`
- A sign-in whose provider has a URL that cannot be called (or an `http://` URL when `secure = true`) does not start. tested: `LanesTests/OAuth.lean`
- Runtime OpenID Connect discovery (`SignIn.discover`, `Provider.discover`, backed by `Discovery.verify`, `Discovery.answer`, and `Discovery.provider`) accepts a discovery document only when its `issuer` equals the expected issuer verbatim (OIDC Discovery 1.0 §4.3), every endpoint URL (`authorize`, `token`, `jwks`, and optional `userinfo`) parses under `Endpoint.parse` with `requireHttps`, and when `UserInfoPolicy.required` is requested, `userinfo_endpoint` is present (failing closed with `Discovery.Refusal.missingUserInfoEndpoint` if absent); initial JWKS can be pre-warmed into the bounded JWKS cache via `SignIn.warmJwks`. proved: `Lanes.OAuth.Discovery.provider_ok_iff`, `Lanes.OAuth.Discovery.verify_ok_iff`, `Lanes.OAuth.Discovery.answer_ok`. tested: `LanesTests/OAuth.lean`. rests on: "The sign-in's IO", "Identity providers"
- An OpenID Connect UserInfo response (`SignIn.fetchUserInfo`, `UserInfo.verify`, `UserInfo.apply`) is accepted only on HTTP 200 with unique-key JSON whose `sub` matches the verified ID token's `subject` verbatim (OIDC Core §5.3.4); merging UserInfo claims (`UserInfo.merge`) never alters `issuer` or `subject` and never inherits `emailVerified = true` across a different email address. proved: `Lanes.OAuth.UserInfo.verify_ok_iff`, `Lanes.OAuth.UserInfo.answer_ok_iff`, `Lanes.OAuth.UserInfo.apply_ok_iff`, `Lanes.OAuth.UserInfo.merge_preserves_key`, `Lanes.OAuth.UserInfo.merge_emailVerified_safe`. tested: `LanesTests/OAuth.lean`. rests on: "The sign-in's IO", "Identity providers"
- An ID token is accepted only when a key of the provider's set checks its RS256, ES256, PS256 or EdDSA signature and every claim (`iss`, `aud`, `azp`, `exp`, `nbf`, `iat`, `auth_time`/`max_age`, `acr`, `at_hash` in constant time per `IdToken.Expect.atHash` — defaulting to `.ignore` on standalone `IdToken.Expect` and set to `.ifPresent` by `Callback.expect` when an access token is returned — and `nonce`) passes; `Jose.verify` agrees with jwcrypto 1.6.2 on generated tokens. proved: `Lanes.OAuth.IdToken.verify_accepted`, `Lanes.OAuth.IdToken.check_ok_iff`. rests on: "The signature check", and that the provider's set holds only its keys ("Identity providers"). differentially tested: `LanesTests/Oracle/Jose.lean`
- The template macro produces the element the template shows. rests on: "The template macro". tested: `LanesTests/Html.lean`
- No code, token or client secret of a sign-in reaches the system. rests on: "The sign-in's IO". tested: `LanesTests/OAuth.lean`
- limit: Failed attempts kept in memory (`Auth.Attempts`) are lost at a restart. What must survive one is kept as rows (`Lanes/Web/Auth/Rows.lean`).
- limit: Templates take no literal inline `<script>` or `<style>` children (raw-text `.element` tags render empty; explicit `Html.rawScript`/`Html.rawStyle`/`Html.rawNoscript` helpers escape closing tags and `<!--`, are omitted inside `<svg>`/`<math>` foreign content, and still execute whatever JavaScript or CSS string the caller supplies). URL attributes (including `hx-get`/`hx-post`/`hx-put`/`hx-patch`/`hx-delete` and `data-hx-*`, which templates require via typed `Hx.*` helpers) take only relative (non-protocol-relative), `http`, `https`, `mailto` and `tel` URLs. Event-handler attributes (`on*`, `hx-on*`), `hx-vals`, `hx-headers`, `hx-trigger` carrying `[expr]`, and `srcdoc` are stripped by `Attr.render`; `style` takes its value as given, escaped.
- limit: `Html.sanitize` nests elements as the input does and does not repair a table or a paragraph as a browser's tree builder does. It keeps no `style` attribute and no CSS.
- limit: Templates take text children as string literals (`<p>"text"</p>`), not bare text.
- limit: A session kept as a row may end up to `touch_s` before `idle_s` after its last use.
- limit: A row session's refusal deletes its row, so one instance whose clock runs ahead by a session's remaining lifetime ends it for every instance.
- limit: A row session past its lifetime is let in by a request judged at an earlier time until a request past it has refused it: one judged by another instance whose clock lags, or by this instance after its own clock stepped back.
- limit: The browser model of `Html.lex_render` covers the tokenizer's data, character-reference, start/end-tag, double-quoted-attribute, RCDATA (`title`, `textarea`), and RAWTEXT (`script`, `style`, `noscript`, rejecting `<!--` inside `<script>`) states, and omits `.raw` nodes inside `<svg>` and `<math>` foreign content. It does not model name lowercasing, duplicate-attribute deduplication, tree-builder foster parenting, or `<plaintext>`.

## Adapters and models of external services

- The HTTP client reads a response a server writes at its last byte and not before, writes its own framing headers and no caller's, never attaches a body to a `HEAD` response (`Response.readHead_empty_body`), never retries mutating methods on stale pooled sockets (`Client.isSafeToRetry_mutating_false`), and its chunk-joining/deferral fast path (`Client.joinChunks`, `Client.canDefer`) matches sequential concatenation and agrees with `Response.resume` (`canDefer_resume_more`). proved: `Lanes.Http.Response.read_wire`, `Lanes.Http.Request.fields_framing`, `Lanes.Http.Response.readHead_empty_body`, `Lanes.Http.Client.joinChunks_eq`, `Lanes.Http.Client.canDefer_false_of_ended`, `Lanes.Http.Client.canDefer_false_of_over_limit`, `Lanes.Http.Client.canDefer_true_iff`, `Lanes.Http.Client.canDefer_resume_more`, `Lanes.Http.Client.isSafeToRetry_mutating_false`
- Per-core gate budgeting (`ServerConfig.perCorePending_max`) never exceeds `pending_max` and stays positive whenever `pending_max > 0`, `clampUInt32` never wraps modulo 2^32, `Live.StreamTable` refuses multi-instance Postgres live keys without a signing key (`startKey_postgres_watched_refused`), guards capacity/session checks, answers a pull from a stream that is not the one attached to the connection it names `finished` without changing anything, and erases evicted streams, and `Postgres.ResolverMap` / `Postgres.Wire` preserve positive refcounts and HA failover/probe transitions. proved: `Lanes.Http.ServerConfig.perCorePending_max_zero`, `Lanes.Http.ServerConfig.perCorePending_max_le`, `Lanes.Http.ServerConfig.perCorePending_max_pos`, `Lanes.Http.clampUInt32_le`, `Lanes.Http.Live.StreamTable.startKey_postgres_watched_refused`, `Lanes.Http.Live.StreamTable.evict_erases_active`, `Lanes.Http.Live.StreamTable.evict_marks_gone`, `Lanes.Http.Live.StreamTable.takeOut_revoked_noop`, `Lanes.Http.Live.StreamTable.createSub_bounded`, `Lanes.Http.Live.StreamTable.hydrateStateless_bounded`, `Lanes.Http.Live.StreamTable.closeSub_mismatch_noop`, `Lanes.Http.Live.StreamTable.pull_revoked_expired`, `Lanes.Http.Live.StreamTable.pull_foreign_finished`, `Lanes.Http.Live.StreamTable.pull_mismatch_denied`, `Lanes.Postgres.clampWaitMs_le`, `Lanes.Postgres.ResolverMap.lookupAndInc_positive`, `Lanes.Postgres.ResolverMap.insertOrInc_positive`, `Lanes.Postgres.ResolverMap.decAndCheckLast_positive`, `Lanes.Postgres.ResolverMap.decAndCheckLast_true_erases`, `Lanes.Postgres.Wire.stepOpened_any`, `Lanes.Postgres.Wire.stepOpened_probing`, `Lanes.Postgres.Wire.stepReply_probe_accepts`, `Lanes.Postgres.Wire.stepReply_probe_rejects`, `Lanes.Postgres.Wire.stepClose_opened`, `Lanes.Postgres.Wire.stepClose_redial`, `Lanes.Postgres.Wire.stepClose_failed`, `Lanes.Postgres.Wire.stepClose_stopped`, `Lanes.Postgres.Wire.classifyShake_failed`
- What the HTTP client remembers of a response that is not whole stays true of its bytes as more arrive: how far it looked for the end of a head or a trailer, where a body with a length ends, and where the next chunk starts. With it the client is answered what reading the bytes from their start answers. Within `maxResponseBytes` it reads them from their start exactly when that needs no more. proved: `Lanes.Http.Response.Seen.holds_start`, `Lanes.Http.Response.resume_holds`, `Lanes.Http.Response.resume_read`, `Lanes.Http.Response.look_more_iff`. rests on: "The HTTP client adapter's handler"
- In whatever pieces a response arrives, at each piece the HTTP client is answered what reading all the bytes so far from their start answers. proved: `Lanes.Http.Response.Reader.receive_read`. tested: `LanesTests/HttpClient.lean`. rests on: "The HTTP client adapter's handler"
- A pooled HTTP/1.1 keep-alive request (`Request.wireKeepAlive`) writes only its own framing headers, and `Response.keepAlive` permits connection reuse only when the peer has not closed, no `Connection: close` token was sent, no unread trailing bytes remain, and body framing is not EOF-delimited; `Client.Pool` drives pure pool state machines (`ClientPool.Origins` for bounded LRU origin eviction and atomic close rejection; `ClientPool.Attempt` for total deadline budgeting, bounded idle-expiry skipping, and safe-only single stale-connection retries), reuses keep-alive connections across calls, and supports IPv4 and IPv6 literals. proved: `Lanes.Http.Request.fieldsKeepAlive_framing`, `Lanes.Http.Response.keepAlive_not_ended`, `Lanes.Http.Response.keepAlive_exact_end`, `Lanes.Http.Response.keepAlive_no_close`, `Lanes.Http.Response.keepAlive_not_toEnd`, `Lanes.Http.ClientPool.Origins.size_bounded`, `Lanes.Http.ClientPool.Origins.closed_rejects`, `Lanes.Http.ClientPool.Origins.closed_touch_rejects`, `Lanes.Http.ClientPool.Origins.closed_stays`, `Lanes.Http.ClientPool.Origins.lru_evicts_oldest`, `Lanes.Http.ClientPool.Origins.acquire_fresh_admits`, `Lanes.Http.ClientPool.Origins.touch_promotes_mru`, `Lanes.Http.ClientPool.Origins.nodup_preserved`, `Lanes.Http.ClientPool.Attempt.unsafe_never_retries`, `Lanes.Http.ClientPool.Attempt.unsafe_stale_fails`, `Lanes.Http.ClientPool.Attempt.stale_retry_at_most_once`, `Lanes.Http.ClientPool.Attempt.second_stale_fails`, `Lanes.Http.ClientPool.Attempt.idle_skip_bounded`, `Lanes.Http.ClientPool.Attempt.idle_skip_exhausted_terminates`, `Lanes.Http.ClientPool.Attempt.deadline_begin_fails`, `Lanes.Http.ClientPool.Attempt.deadline_checkedOut_terminates`, `Lanes.Http.ClientPool.Attempt.deadline_stale_fails`, `Lanes.Http.ClientPool.Attempt.deadline_ok_fails`, `Lanes.Http.ClientPool.Attempt.ok_before_deadline_succeeds`, `Lanes.Http.ClientPool.Attempt.safe_retries_stale_once_and_succeeds`. model-checked: `LanesTests/HttpClient.lean` (`originsModelCheck`, `attemptModelCheck`). tested: `LanesTests/HttpClient.lean`. rests on: "The HTTP client adapter's handler", "A deadline, resolver, and connection pool on network work"
- An HTTPS call routed through an HTTP `CONNECT` proxy (`Proxy.connectLines`, `Proxy.readConnectResponse`) writes only visible ASCII in its `authority-form` target and control-free lines in its head (including `Proxy-Authorization` Basic credentials), establishes a tunnel only on a 2xx response within the head size limit, finishes on EOF, and runs TLS SNI and certificate verification against the target host rather than the proxy; `Client.Pool` separates tunneled and direct connections in `EndpointKey`. proved: `Lanes.Http.Client.Proxy.connectAuthority_visible`, `Lanes.Http.Client.Proxy.connectLines_plain`, `Lanes.Http.Client.Proxy.readConnectResponse_ended`, `Lanes.Http.Client.Proxy.readConnectResponse_established_2xx`, `Lanes.Http.Client.Proxy.readConnectResponse_limit`. tested: `LanesTests/HttpClient.lean`. rests on: "The HTTP client adapter's handler", "A deadline, resolver, and connection pool on network work"
- A call with no response says why (`Client.Failure`): a proxy's refusal of `CONNECT` with its status, a certificate TLS refuses, an answer cut short, and the deadline are told apart by `Client.exchange`; an answer cut short, the deadline, and a closed pool by `Client.Pool.exchange`. tested: `LanesTests/HttpClient.lean`, `LanesTests/Tls.lean`. rests on: "The HTTP client adapter's handler"
- The client's reader, which is pure, does not read a response again from its start as its bytes arrive: a head, a body with a length, a chunked body or a trailer received a byte at a time costs it time linear in its bytes. On a live socket the bytes received are kept on the reading thread and not copied at each piece: a response of 32 MiB takes under 6 times one of 8 MiB, or 150 ms. tested: `LanesTests/HttpPieces.lean`, `LanesTests/HttpClient.lean`. rests on: "The HTTP client adapter's handler"
- Behind idempotency keys, every call and answer the model takes keeps the effects' keys distinct and their requests admitted (`Outside.Idempotent.Holds`), and while that holds a request always sent under one key has at most one effect; under finite vendor key retention (`Outside.Idempotent.serverWithExpiry`), calls and inner events preserve `Holds` while keys remain retained, and once a vendor expires a key (`.expire k`), a retry under `k` creates a duplicate effect (`expire_allows_duplicate`). With a timed vendor clock and bounded client clock skew (`Outside.Idempotent.Timed`), when the client only sends an item under its assigned key `keyOf w` within `sendWindow_ms` of its placement stamp (as `Timed.guard` enforces) and `sendWindow_ms + 2 * skew ≤ keyLifetime_ms`, every logical item is executed at most once (`Timed.at_most_once`, `Timed.guard_at_most_once`); conditionally, when `send` returns `some key` for a placed item within `skew` under an unused key (or from the initial state after placing at `now_ms = 0`), the item executes once (`Timed.attempt_executes`, `Timed.can_execute_once`). proved: `Lanes.Outside.Idempotent.holds_receive`, `Lanes.Outside.Idempotent.holds_answer`, `Lanes.Outside.Idempotent.Holds.at_most_once`, `Lanes.Outside.Idempotent.serverWithExpiry_holds_receive`, `Lanes.Outside.Idempotent.serverWithExpiry_holds_inner`, `Lanes.Outside.Idempotent.expire_allows_duplicate`, `Lanes.Outside.Idempotent.Timed.at_most_once`, `Lanes.Outside.Idempotent.Timed.guard_at_most_once`, `Lanes.Outside.Idempotent.Timed.kept_of_sent`, `Lanes.Outside.Idempotent.Timed.attempt_executes`, `Lanes.Outside.Idempotent.Timed.can_execute_once`. tested: `LanesTests/Outside.lean`
- In every run of a model of a service a call id is answered no more often than it was called, and behind `Outside.Events.bounded` an event is delivered at most `maxDeliveries` times. proved: `Lanes.Model.Rpc.Server.answered_le_called`, `Lanes.Outside.Events.deliveries_le`
- Every call and answer the object store's model takes keeps each object read, held or a key may hold one a put sent under that key. proved: `Lanes.Outside.ObjectStore.sound_receive`, `Lanes.Outside.ObjectStore.sound_answer`, `Lanes.Outside.ObjectStore.held_receive`, `Lanes.Outside.ObjectStore.held_answer`
- limit: Webhooks, idempotency keys and the wall clock have no run recorded from a real system (`oracles/README.md`).

## The core and the services

- limit: The sign-in presets and the S3 client's credentials of an AWS role are clients only, with tests and no model or oracle of their own (`Lanes/Services/README.md`).
- limit: The network and DNS, and standard input and output, have no model.
- A program that imports neither `Lanes.Services.Sqlite` nor a module of it links no SQLite: SQLite is a library of its own (`LanesSqlite`). tested: `LanesTests/Sqlite/Binding.lean`

## The platform: the environment and signals

- A reader lists every problem it finds and reads only the variables it asks for. It goes on past a problem with a stand-in value that no run gives out: a run holds a value or its problems, never both. A variable read with `secret`, or a `field` marked secret, puts no value in a problem; a `Secret` prints as `<secret>`. proved: `Lanes.Environment.Reader.run_bind`, `Lanes.Environment.Reader.problems_eq_nil_iff`, `Lanes.Environment.Reader.run_congr`, `Lanes.Environment.secret_problems`, `Lanes.Environment.field_secret_problems`, `Lanes.Secret.toString_eq`
- A rule a reader says of a value (`Rule`: at least, at most, from–to) refuses a value or a default that breaks it, and a value read keeps every rule; `distinct` refuses two secrets set to the same bytes, compared in constant time (`Bytes.sameReference`), with a problem that names them and shows no bytes, and with no such problem every two set differ; `pairOrNeither` gives no problem exactly when both or neither are set. Each rule is listed by `describe` with its variable and printed in `.env.example`. proved: `Lanes.Environment.Rule.parseWith_holds`, `Lanes.Environment.field_rules`, `Lanes.Environment.get_rules`, `Lanes.Environment.need_rules`, `Lanes.Environment.distinct_problems`, `Lanes.Environment.clashes_eq_nil`, `Lanes.Environment.pairOrNeither_ok`. tested: `LanesTests/Environment.lean`
- A signing key (`Hmac.Key`) is at least 32 bytes, by its type: `Hmac.Key.of?` gives none of fewer, `Hmac.Key.of` takes the proof, and `Hmac.Key.fresh` draws 32 from the system or fails, as `Secret.Bytes.fresh` draws 32 secret bytes that are no key (a pepper made at start). `Environment.key` and `Environment.key?` read one as the UTF-8 bytes of a variable's text, as `Environment.secretBytes` and `Environment.secretBytes?` read secret bytes that are no key (a password pepper); a value too short is a problem that says only that it is short, and a key unset or too short is no key at all, so `App.run` refuses a short `LANES_LIVE_KEY`. proved: `Lanes.Hmac.Key.of?_eq_none_iff`, `Lanes.Hmac.Key.of?_eq_some_iff`, `Lanes.Environment.key?_problems`, `Lanes.Environment.key_problems`, `Lanes.Environment.secretBytes?_problems`, `Lanes.Environment.secretBytes_problems`. tested: `LanesTests/Environment.lean`, `LanesTests/MemoryStore.lean`
- limit: A key's length is checked and its randomness is not: 32 bytes of text an operator typed are a key. A key read from a variable is the text's bytes, so 32 random bytes are given in an encoding that is text (base64, hex) and none is decoded.
- limit: A key made at start (`Hmac.Key.fresh`: `App.run`'s live key off PostgreSQL, `App.keyOrFresh`) is lost when the process ends and is no other replica's: what it signed is then refused. `App.keyOrFresh` says so on stderr.
- A draining server stops only when nothing is in flight or its deadline has passed, and once. proved: `Lanes.Http.Shutdown.step_stop`, `Lanes.Http.Shutdown.step_deadline`, `Lanes.Http.Shutdown.step_stopping`. rests on: `Running.stopOnSignal` performs what the step says and looks every ten milliseconds ("Waiting for a stop signal")
- `Environment.load` reads the process's environment, and a `.env` file in the working directory when there is one, as the model reads the process's `Vars` before the file's: a variable the process sets, even empty, wins (`Dotenv.layered`). proved: `Lanes.Environment.Dotenv.get_append`. rests on: "Reading the environment". tested: `LanesTests/Environment.lean`
- A `.env` file is read by a total parser of a stated grammar (`Lanes/Lib/Dotenv.lean`), bounded in bytes and in each line's bytes, reading only a regular file and no more of it than its bound and a byte, refusing a file too large, one not UTF-8, a malformed line and a name set twice, with the file's path and the line's number and none of its text. `Dotenv.line` writes what `Dotenv.parseLine` reads, for every name and value; `Environment.load` logs how many of the variables read came from the file and the names it sets that are not read, never a value. proved: `Lanes.Environment.Dotenv.parseLine_line`, `Lanes.Environment.Dotenv.unescape_escape`. tested: `LanesTests/Environment.lean` (a file and a line at their bounds and one byte past, a pipe named `.env`, the round trip of drawn values, a `.env.example` read back)
- `<app> --env-example` prints the variables its reader asks for (`Environment.describe`), each once, with its doc text, whether it is required or secret, and its default (`Dotenv.exampleFile`), and `lake exe lanesReach --app <dir>` fails with `stale-env-example` when a committed `.env.example` is not what the built binary prints, or when `main` reaches `Environment.load` and there is none. tested: `lake exe lanesReach --fixture` (the test `stale-env-example: …`), `.github/workflows/ci.yml`
- limit: `.env` feeds only what `Environment.load` reads: Lean cannot set a process variable, so libpq's `PG*` and `LANES_DB_*` (`Postgres.Client.fromEnv`), the AWS credential chain and `HTTPS_PROXY` (`Environment.vars`) are read from the process alone. `Environment.load` names such a variable set in the file as not read.
- limit: A `.env` left in a production working directory is read for every variable the process does not set; a line on stderr at start says so (`docs/DEPLOY.md`).
- limit: Lean cannot list the environment, so a reader names its variables. One built from another's value (`{NAME}_CLIENT_ID`) is listed by `describe` only under the values it was given.
- limit: The model of the environment allows every list of variables, so there is nothing to record against it.
- limit: Signals other than SIGTERM and SIGINT keep their default actions, but for SIGHUP in a server with TLS. The rest of the configuration is read once.
- limit: A second stop signal ends the process at once. SIGKILL and a loss of power are the semantics' restart.
- limit: A key, token or nonce is never made from a step's seed: 64 bits, recorded in a trace, not cryptographic. It comes from `Random.randomBytes`, in an adapter or at start.

## S3 and Signature Version 4

- A request signed by `SigV4.sign` sends the canonical path and query as its target. proved: `Lanes.SigV4.target_sign`
- The signature is over that target and is the one AWS computes, on AWS's test suite and against botocore 1.44.12 on generated requests; `S3.presign` writes AWS's documented example link to the byte. differentially tested: `LanesTests/SigV4.lean`, `LanesTests/Oracle/SigV4.lean`, `LanesTests/S3.lean`
- A file `Post.check` admits under a form's policy is within the policy's size range and posted before its expiry, at most seven days after signing. proved: `Lanes.S3.Post.admitted_bounded`, `Lanes.S3.Post.check_holds`
- A multipart plan has at most 10,000 parts, each but the last of the part size and at least 5 MiB, together the body in order; partitioned into parallel waves of at most `concurrency` (bounded by `concurrency_max`, 16), the waves cover every planned part once in strictly ascending 1-indexed order and within `maxParts`. proved: `Lanes.S3.Multipart.Plan.count_le`, `Lanes.S3.Multipart.Plan.range_full`, `Lanes.S3.Multipart.Plan.range_next`, `Lanes.S3.Multipart.Plan.range_last`, `Lanes.S3.Multipart.Plan.parts_length`, `Lanes.S3.Multipart.Plan.parts_ascending`, `Lanes.S3.Multipart.Plan.batches_flatten`, `Lanes.S3.Multipart.Plan.batches_bound`, `Lanes.S3.Multipart.Plan.batches_numbers`, `Lanes.S3.Multipart.Plan.batches_count_le`. tested: `LanesTests/S3Upload.lean`
- A multipart upload is reported done only on a Complete answered `completed`, or, after a Complete whose answer was lost, on a `HEAD` that finds the object such a Complete makes: its SHA-256 is that of the parts' SHA-256s the flow sent (`Flow.checksummed`, tested against SHA-256s computed apart), or its ETag, quotes and case aside, is the one S3 gives; such a `HEAD` does end it done. Checked against the model with another object of the plan's size at the key, and with a store that keeps the checksum and makes its ETag another way. proved: `Lanes.S3.Multipart.Flow.done_completed`, `Lanes.S3.Multipart.Flow.check_confirmed`, `Lanes.S3.Multipart.Flow.checking_sent`, `Lanes.S3.Multipart.Flow.aborting_sent`. tested: `LanesTests/Multipart.lean`
- moto keeps a multipart object's SHA-256 as the flow computes it, without AWS's `-N`, live against moto (`oracles/moto/run.sh`, nightly). differentially tested: `LanesTests/Oracle/Service/S3Multipart.lean`
- A multipart upload asks the store for SHA-256 checksums only with `Flow.checksums`, on by default; a store that refuses `x-amz-checksum-*` is used with it off, and its uploads are confirmed by the ETag alone. Only the flow's own `HEAD` asks for a checksum, which under SSE-KMS needs `kms:Decrypt`. tested: `LanesTests/Multipart.lean`, `LanesTests/S3.lean`
- A multipart upload is reported failed only when no Complete of it was sent, or one only, which S3 refused for good (a `4xx` but `NoSuchUpload`) at once; one that sent any other Complete ends done or `unknown`, and only such a one ends `unknown`. proved: `Lanes.S3.Multipart.Flow.failed_unsent`, `Lanes.S3.Multipart.Flow.sent_ends`, `Lanes.S3.Multipart.Flow.answer_unsent`
- A multipart upload makes a call again only when it had no answer, an answer it cannot read, or a refusal that may pass (`200` with an error, `429`, a `5xx`, `SlowDown`, `RequestTimeout`, `OperationAborted`, `ExpiredToken`); any other answer moves the flow on from that call at once. proved: `Lanes.S3.Multipart.Flow.again_transient`, `Lanes.S3.Multipart.Flow.final_moves`. tested: `LanesTests/Multipart.lean`
- A multipart upload, its parts hashed, reaches its end within `Flow.bound` answers, whatever they are, so `S3.upload`'s loop is never cut short; before a call made again it waits no longer than `backoff_max_ms`. proved: `Lanes.S3.Multipart.Flow.reaches_bound`, `Lanes.S3.Multipart.Flow.wait_ms_le`. tested: `LanesTests/S3Upload.lean`, `S3.upload` against the fake
- In every run of the multipart model an object read was there before the run or is exactly the parts a Complete of its key listed, each sent with the tag listed, and a Complete is answered `completed` only for such a listing; where each Complete sent was refused for good (the model's `rejected`), every object read was there before the run. proved: `Lanes.Multipart.read_listed`, `Lanes.Multipart.completed_sent`, `Lanes.Multipart.read_rejected`
- A multipart upload reported failed made nothing, joining the flow's theorems to the model's: every object read in a run of the store whose calls and Complete replies match the flow's was there before it. proved: `Lanes.S3.Multipart.Flow.failed_makes_nothing`
- After a multipart upload reported failed, every object read was there before it, with the flow's code beside the model, where a Complete sent before an abort may take effect at any time, its abort answered or not, and S3's refusal for good of a Complete is read as `rejected`. differentially tested: `LanesTests/Multipart.lean`, `oracles/moto/s3-multipart.jsonl`
- `S3.upload` and `S3.uploadFile` upload parts in bounded parallel waves (up to `concurrency_max` = 16, default 4) and abort cleanly on part failure; `S3.uploadFile` reads only one wave at a time from disk, and `S3.downloadStream` / `S3.downloadToFile` stream responses chunk by chunk past `Http.Client.Config.maxResponseBytes` via `Http.Client.exchangeStream`. S3 operations (`put`, `get`, `head`, `delete`, parallel multipart `upload`, streamed `uploadFile`, and `downloadToFile`) are tested end-to-end over TLS against the fake S3 (`Fake.startTls`), including untrusted-CA refusal. tested: `LanesTests/S3.lean`, `LanesTests/S3Upload.lean`
- The reader of the XML S3 writes refuses a document type and every entity it does not know, as Go's `encoding/xml` reads. differentially tested: `LanesTests/Oracle/Xml.lean`
- A get answered `404` is no such key only with S3's `NoSuchKey` or no code; `NoSuchBucket` and every other code is a refusal. tested: `LanesTests/S3.lean`
- limit: A `HEAD` answered `404` is no such key, a bucket that is gone included: its answer has no body to say which.
- A real object store does only what its model allows: a read sees the last write answered, unless a write that timed out, was refused or overlapped it came after. rests on: "Models of external services". differentially tested: `LanesTests/S3.lean`, `oracles/moto/s3.jsonl`
- A real store's multipart uploads do only what the model allows. rests on: "Models of external services". differentially tested: `LanesTests/Multipart.lean`, `LanesTests/S3Upload.lean`, `oracles/moto/s3-multipart.jsonl`
- The S3 client's provider of a role's credentials never hands out credentials within `skew_ms` of their expiry, nor any that no answer gave. proved: `Lanes.S3.Refresh.current_fresh`, `Lanes.S3.Refresh.current_answered`. rests on: "The AWS credentials' IO", and a wall clock right to within `skew_ms`
- A fetch of a role's credentials ends within three calls, makes none once its deadline has passed, and gives each no more than what is left of the deadline nor than the client's timeout; between ticks the provider waits until the refresh's wake, a millisecond at least and a second at most. proved: `Lanes.S3.Imds.Flow.ends`, `Lanes.S3.Imds.Flow.turn_call`, `Lanes.S3.Refresh.State.wait_ms_bounds`, `Lanes.S3.Refresh.State.wait_ms_wake`. tested: `LanesTests/S3Imds.lean`, `LanesTests/S3Refresh.lean`. rests on: "The AWS credentials' IO"
- A link or a form signed with credentials that expire ends no later than they do, and no later than asked. proved: `Lanes.S3.expiryWithin_le`. rests on: the source gives the true expiry and the wall clock is right ("The S3 client's IO")
- limit: Single-request `Op.put` and `Answer.object` hold their bodies whole in memory (use `S3.uploadFile` and `S3.downloadStream` / `S3.downloadToFile` for streamed transfers). A presigned put cannot bound an upload's size; a form under a policy does.
- limit: Nothing of S3 is run against AWS, and there is no MinIO POST policy oracle yet (#322). The fake checks signatures with the client's own functions and refuses a part's or a Complete's SHA-256 with the codes AWS documents, which no recorded run shows; moto checks no signature and no policy, and the metadata service and a container's endpoint are fakes.

## Redis

- The RESP reader reads back what the encoder writes of every value within `Redis.Limits`, wherever it starts in a buffer and whatever follows: in RESP3, and in RESP2 for the values RESP2 has. proved: `Lanes.Redis.Value.read_encode`, `Lanes.Redis.Value.read_encode_resp2`
- The reader reads RESP as hiredis 1.3.0 does, each difference a known one, and a command's bytes are those hiredis writes. differentially tested: `LanesTests/Redis/Resp.lean`, `oracles/hiredis`
- The reader waits on every proper prefix of a value's bytes, and refuses a value nested past `depth_max`, an aggregate past `elements_max`, and a bulk string past `bulk_max_bytes` when it reads its length. tested: `LanesTests/Redis/Resp.lean`
- A connection to Redis sends a command only once open, with fewer than `inflight_max` in flight, and refuses it otherwise; gives a reply to the oldest command in flight; and when it closes answers every command in flight `unknown`. proved: `Lanes.Redis.Conn.submit_sent`, `Lanes.Redis.Conn.submit_refused`, `Lanes.Redis.Conn.onValue_reply`, `Lanes.Redis.Conn.fail_answers`
- A connection to Redis answers each command at most once, with its own reply in the order sent or `unknown`, and every command in flight by the time it closes; a subscription takes its confirmations, and an error to it is its refusal, not another command's reply. tested: `LanesTests/Redis/Client.lean`, pure, on 500 generated runs, and live
- A command whose deadline passes is answered `unknown` and its connection closed; a connection killed by the server answers `unknown`. tested: `LanesTests/Redis/Client.lean`, against `redis-server` with `DEBUG SLEEP` and `CLIENT KILL`. rests on: "The Redis client's IO"
- A subscriber says `opening` each time its connection opens and `gap` once its subscriptions are confirmed; a message published while it was not subscribed is lost; a refused subscription is retried with a delay that doubles; a connection silent past `quiet_ms` is asked, and closed if it has not answered within `answer_ms`. tested: `LanesTests/Redis/Client.lean`, against `redis-server` with `CLIENT KILL` and an ACL that refuses a channel, and the probe pure. rests on: "The Redis client's IO"
- Redis does only what the Redis model allows, of keys this client alone writes: a call takes effect at some moment between its call and its answer, so overlapping calls in either order; a key may vanish when evicted or past a time to live, given or pending; a write without an answer may land at any moment after; and with `failover`, the default, a key may hold any value it ever may have held, as after a restart or a failover that lost writes. rests on: "Models of external services". differentially tested: `LanesTests/Redis/Model.lean`, `oracles/redis/redis.jsonl`, each fault the run shows refused with it turned off
- In the pub/sub model, an opening of the subscriber's connection leaves no message deliverable whose publish was answered before it, and only a new publish makes a message deliverable again. proved: `Lanes.Outside.PubSub.opening_answered`, `Lanes.Outside.PubSub.deliverable_shrinks`, `Lanes.Outside.PubSub.receive_deliverable`
- Redis's pub/sub does only what the pub/sub model allows: at most once, nothing kept for a subscriber not subscribed, and order on a channel between publishes that follow each other. rests on: "Models of external services". differentially tested: `LanesTests/Redis/Model.lean`, `oracles/redis/redis-pubsub.jsonl`
- limit: No run is recorded through a failover between Redis replicas; a restart from a snapshot (`DEBUG RELOAD NOSAVE`) stands in for one.
- limit: The client speaks RESP3 only, through `HELLO 3`: Redis 6 or later, or Valkey.
- limit: The client has no Redis Cluster, no Sentinel, no streams and no data types but strings: a cache, counters, pub/sub and rate limits need none of them.
- limit: The reader refuses RESP3's attributes and bulk errors, which Redis sends only to `DEBUG PROTOCOL`.
- limit: The reader does not bound the bytes it waits for, a line with no CR LF included: whoever holds the buffer bounds it. A value that comes in pieces is read again from its start at each, which is quadratic in the pieces.
- limit: Like hiredis and Redis, the reader skips the two bytes after a bulk string's data without reading them.

## PostgreSQL

- PostgreSQL's messages read back as written, within their bounds. proved: `Lanes.Postgres.Backend.read_encode`, `Lanes.Postgres.Frontend.decode_encode`
- A connection answers requests in the order sent, never reports a failed transaction committed, and answers every request in flight `unknown` when it ends, breaks or passes its deadline. proved: `Lanes.Postgres.Conn.run_fifo`, `Lanes.Postgres.Conn.outcome_committed`, `Lanes.Postgres.Conn.step_lost`. rests on: "The PostgreSQL client's IO"
- A dial not answered within `connectTimeout_ms` (`timeout_ms` without one) is told `Conn.Event.deadline` and its connection's actions are performed as after any event: the next target of the plan is dialled, and with none left the connect fails with `Closing.deadline`. tested: `LanesTests/Postgres.lean`, `LanesTests/PostgresPool.lean`, `LanesTests/PostgresTls.lean`. rests on: "The PostgreSQL client's IO"
- A request in flight keeps at most `rows_max` rows of its reply, of at most `replyBytes_max` bytes. A reply past either is read to its `ReadyForQuery`, its other rows dropped, and answered too large, and the connection stays open. proved: `Lanes.Postgres.Conn.run_kept`. tested: `LanesTests/Postgres.lean`, `LanesTests/PostgresStore.lean`
- The server answers a request's messages with one `ReadyForQuery`, after the last of them. `BEGIN` sent with a transaction's first statement is one request: `BEGIN`'s `Parse`, `Bind` and `Execute`, then the statement as it is sent alone, with one `Sync`. proved: `Lanes.Postgres.Conn.messages_ends`, `Lanes.Postgres.Conn.messages_beginThen`
- A connection binds a statement to a name only when it holds the statement's text under that name, parses one under a name (or evicts the least-recently-used entry via `Close` when full) only with no request in flight, under the digest of its text, and holds at most `prepared_max`. Surviving entries keep each text under its digest. proved: `Lanes.Postgres.Conn.use_prepared`, `Lanes.Postgres.Conn.use_prepare`, `Lanes.Postgres.Conn.run_prepared`, `Lanes.Postgres.Conn.step_grows`, `Lanes.Postgres.Conn.run_named`
- A statement's name is `lanes_` and 24 bytes of the SHA-256 of its text, so a name holds another text only if two texts share those 24 bytes, or something else prepared a statement under a name of that form. This rests on SHA-256 cut to 192 bits having no collision anyone can find. tested: `LanesTests/PostgresLive.lean`
- The server has parsed every text a connection holds, under its name; it is never asked to bind a name it does not hold or to parse under one it holds, unless the session's statements were changed under the connection. A `Parse` that fails, is refused in a failed transaction, or is skipped after a refused `BEGIN` leaves the text not held, and a statement whose `Bind` fails is held. model-checked: `LanesTests/PostgresConn.lean`. tested: `LanesTests/PostgresLive.lean`, but for a refused `BEGIN`
- A request that used a name and is answered that the name is not its statement (`26000` after `DISCARD ALL`, `0A000` after a column's type changed, `42P05` for a name the session held) is answered `stale`, the connection closes, and the driver tries the attempt again on another connection. It is a statement's reply, so no `COMMIT` was sent. model-checked: `LanesTests/PostgresConn.lean`. tested: `LanesTests/PostgresLive.lean`
- limit: Behind a pooler that gives one session's statements to another connection, a statement bound to a name the backend lacks costs one attempt and one connection each time. Set `prepared_max` to 0 there (`LANES_DB_PREPARED_MAX=0`).
- limit: When `prepared_max` (128 by default) is full, a new statement evicts the least-recently-used entry via `Close` (LRU), so a workload with a working set larger than `prepared_max` churns the cache. Uncached statements are parsed at each use when `prepared_max` is 0 or another request is in flight. A scan's `LIMIT` is parameterized (`LIMIT $n::bigint`), so scans with different limits share one prepared statement.
- Rows answer a `BEGIN` sent with a statement only when the server ran the statement in a transaction. A `BEGIN` the server refuses is answered its error, and its statement is not run. A statement that fails leaves the transaction failed, and its `COMMIT` is answered rolled back. model-checked: `LanesTests/PostgresConn.lean`. tested: `LanesTests/PostgresLive.lean`, but for a refused `BEGIN`
- A notification (`NotificationResponse`) that comes while a connection is ready, between the messages of a reply or between replies, is told to whoever runs the connection, and the replies go on. model-checked: `LanesTests/PostgresConn.lean`, with a notification inside a reply and after one.
- A request to PostgreSQL is due `timeout_ms` after its start and has a watcher. The watcher sleeps exactly to the deadline of the request in flight, closes the connection only for a request past its deadline, after which the connection takes no request, and leaves only when no request is in flight. proved: `Lanes.Deadline.Watch.start_due`, `Lanes.Deadline.Watch.start_watcher`, `Lanes.Deadline.Watch.start_late`, `Lanes.Deadline.Watch.start_watched`, `Lanes.Deadline.Watch.finish_watched`, `Lanes.Deadline.Watch.wake_watched`, `Lanes.Deadline.Watch.wake_sleep`, `Lanes.Deadline.Watch.wake_close`, `Lanes.Deadline.Watch.wake_leave`. rests on: "A deadline, resolver, and connection pool on network work", "The PostgreSQL client's IO". tested: `LanesTests/PostgresLive.lean`
- With a watcher that wakes when its sleep ends, no request is in flight past its deadline, the connection is closed only at the deadline of the request in flight, and there is one watcher exactly while the watch says so. model-checked: `LanesTests/Deadline.lean`
- With a password, the client trusts the server only once it proved by SCRAM that it knows the password, unless `requireScram` is off. proved: `Lanes.Postgres.Conn.onMessage_requireScram`, `Lanes.Postgres.Conn.onMessage_saslFinal`
- With TLS, the client sends only `SSLRequest` before the handshake is done, and with `channelBinding := .require` SCRAM binds the hash of the certificate the handshake gave. proved: `Lanes.Postgres.Conn.tls_first`, `Lanes.Postgres.Conn.choose_require`. rests on: "The PostgreSQL client's IO", "TLS"
- Unless asked otherwise, the client uses no TLS to this machine and full verification to any other host; with no authority's file `sslmode=verify-ca` is refused and `sslmode=require` checks the server's name too, as a chain alone to the system's authorities would let any public certificate answer. proved: `Lanes.Postgres.SslMode.defaultFor_disable`, `Lanes.Postgres.SslMode.defaultFor_remote`
- The client reads connection strings, URIs and service files as libpq 18 does, but for bytes that are not UTF-8. differentially tested: `LanesTests/Oracle/Libpq.lean`, `LanesTests/PostgresSettings.lean`
- The pool never has more than `max` connections open or being opened, nor more than `waiting_max` clients waiting. proved: `Lanes.Pool.run_size`, `Lanes.Pool.run_waiting`. rests on: "The PostgreSQL client's IO", "A deadline, resolver, and connection pool on network work"
- A `Postgres.Database`'s runner holds `runner_max` of its pool's `max` connections and each of `cores` HTTP loops a slice of the rest, the slices differing by at most one (by `Postgres.coreSlice`'s definition, not proved), and together they hold `max`; a runner given none, or a server whose loops would get none, refuses to start and says why. A pool raised by `Postgres.fitMax`, as `Postgres.App.store` opens it, always splits, with a runner of at least one. proved: `Lanes.Postgres.slices_sum`, `Lanes.Postgres.coreSlice_pos`, `Lanes.Postgres.sliceProblem_fitMax`. tested: `LanesTests/Postgres.lean` (the slices of 10 with a runner of 1 on 4 cores), `LanesTests/PostgresCores.lean` (a runner of 0, and a server of more loops than connections, refused). rests on: "The typed store's driver"
- limit: A loop's slice is fixed at start: a call waits for its own loop's connections while another loop's are idle.
- A pool told `close` (`Pool.Shell.close`: the pools of the Redis client, of SQLite and of the HTTP client; `Postgres.Database.close`: PostgreSQL's pool on the database's runner) refuses each client waiting and closes each idle connection; from then on, whatever its IO tells it, it hands out and opens nothing (proved), and refuses who asks and closes a connection that opens or is handed back (checked). proved: `Lanes.Pool.close_closed`, `Lanes.Pool.closed_quiet`. model-checked: `LanesTests/PostgresPool.lean`, with the pool closed at any moment: every client is answered once, and every connection not in a client's hands is closed. tested: `LanesTests/PostgresPool.lean`, a `Pool.Shell` closed with a connection idle, one out and one being opened, and PostgreSQL's pool closed with one being opened; `LanesTests/PostgresCores.lean`, PostgreSQL's pool closed with a connection idle, and with one out and a client waiting. rests on: "The PostgreSQL client's IO", "A deadline, resolver, and connection pool on network work"
- limit: Without channel binding, SCRAM shows that the server knows the password, not that it is the server meant.

## The typed store

- Every `DbM` transaction runs over a pure typed database (`TableMap`), with weakest-precondition reasoning (`DbM.wp`, `DbM.wpTotal`, `DbM.wpResult`, `DbM.commits`), read-only queries (`DbM.QueryM.preserves_all`), and typed outcomes (`DbM.wpResult_sound`). proved: `Lanes.Db.DbM.wp_sound`, `Lanes.Db.DbM.wpTotal_sound`, `Lanes.Db.DbM.commits_sound`, `Lanes.Db.DbM.QueryM.preserves_all`, `Lanes.Db.DbM.wpResult_sound`, `Lanes.Db.TableMap.get_upsert`, `Lanes.Db.TableMap.get_delete`, `Lanes.Db.TableMap.get_updateWhere_snd`, `Lanes.Db.TableMap.existsWhere_iff`, `Lanes.Db.TableMap.insert_of_get_none`, `Lanes.Db.TableMap.insert_of_get_some`, `Lanes.Db.TableMap.length_scanInOrder`, `Lanes.Db.TableMap.countWhere_le_size`, `Lanes.Db.TableMap.mem_filter`, `Lanes.Db.TableMap.filter_and`, `Lanes.Db.TableMap.mem_scanInOrder`, `Lanes.Db.TableMap.scanInOrder_ne_nil`. tested: `LanesTests/DbM.lean`, `LanesTests/DbCheck.lean`
- A transaction that draws an id and inserts under it uses `TableRef.insertFresh` (and `Auth.Rows.Sessions.createFresh`), drawing an `Int64` and inserting `mkRow id` in one fail-closed step that returns `some id` iff the row was inserted and `none` (without mutating the table) on a primary-key or `UNIQUE` secondary-index conflict, with weakest-precondition lemmas (`TableRef.wp_insertFresh`, `TableRef.wpTotal_insertFresh`, `TableRef.wpResult_insertFresh`, `TableRef.wpTotalFresh_insertFresh`, `TableRef.writesOnly_insertFresh`). Under `DbM.wpTotalFresh fresh`, `DbM.wpTotalFresh_sound` requires the caller to establish `DbM.drawsFresh` independently (that each drawn id satisfies `fresh id db` at the database of its draw), and when every stored key of `t` lies in the previously issued ids (`TableRef.KeysIn`, or monotonically `TableRef.KeysBelow`, lifted from raw SQL rows by `TableRef.keysIn_of_stores`), `keyId (t.codec.keyOf (mkRow id)) = id`, and `t` has no `UNIQUE` secondary index, an unissued drawn id is unused (`TableRef.KeysIn.get_none`, `TableRef.KeysBelow.get_none`) and `TableRef.insertFresh` never collides and always returns `some id` at the typed level (`TableRef.wpTotalFresh_insertFresh_of_free`, `TableRef.insertFresh_never_collides`) and—provided the encoded insert operation is schema-valid (`Sql.Op.valid`)—at the SQL level (`TableRef.insertFresh_never_collides_sql`); for the in-memory store, `Memory.idAt` is injective on block index and offset below `Memory.next_max` (`Memory.idAt_inj`), so distinct draws within a call or across calls with non-overlapping block ranges never collide. `DbM.wp`, `DbM.wpTotal`, `DbM.wpResult`, and `DbM.wpTotalFresh` are abbreviations of the parameterized weakest precondition `DbM.wpGen`, so `db_wp` reads all four modes uniformly with one `wpGen` lemma for each `DbM` constructor, combinator, `TableRef` operation, and lifted query. `db_wp` also reads and writes each table of a `lanes_data schema` as a field of the database: `(<S>.<f>Ref).getMap db` becomes `db.<f>` and `(<S>.<f>Ref).setMap db m` becomes `{ db with <f> := m }` (the simprocs `tableRefGetMap` and `tableRefSetMap`, which unfold a `TableRef` only as far as an implicit argument is unfolded and leave a variable, or one behind a plain definition, as it is), so no `db_wp` call needs the `<S>.<f>Ref_getMap` and `<S>.<f>Ref_setMap` lemmas; a `rw` or a `simp` outside `db_wp` still names them. The key of a row, `(<S>.<f>Ref).codec.keyOf r`, `db_wp` reads as the row's key columns: the simproc `tableCodecKeyOf` unfolds the codec as far as an implicit argument is and reads it with the `<table>.keyOf_eq` lemma `lanes_data` writes, and `Failures.keyOf_tableCodec`, `Sessions.keyOf_tableCodec` and `OAuthStates.keyOf_tableCodec` read the auth rows' tables. The simprocs are untrusted code that proposes a term; the kernel checks each rewrite by definitional unfolding. proved: `Lanes.Db.DbM.wpTotalFresh_sound`, `Lanes.Db.DbM.wpTotalFresh_true`, `Lanes.Db.DbM.wpTotalFresh_mono`, `Lanes.Db.DbM.wpTotalFresh_of_wpTotal`, `Lanes.Db.DbM.drawsFresh_true`, `Lanes.Db.DbM.wpTotalFresh_bind`, `Lanes.Db.DbM.wpTotalFresh_mapError`, `Lanes.Db.DbM.wpTotalFresh_liftQuery`, `Lanes.Db.DbM.wpGen_sound`, `Lanes.Db.DbM.wpGen_mono`, `Lanes.Db.DbM.wpGen_and`, `Lanes.Db.DbM.wpGen_bind`, `Lanes.Db.DbM.wpGen_query_fresh`, `Lanes.Db.DbM.wpGen_liftQuery`, `Lanes.Db.DbM.wpResult_of_wpTotal`, `Lanes.Db.DbM.wp_of_wpResult`, `Lanes.Db.DbM.wpTotal_both3`, `Lanes.Db.DbM.wpTotal_both4`, `Lanes.Db.TableRef.KeysIn.get_none`, `Lanes.Db.TableRef.KeysBelow.get_none`, `Lanes.Db.TableRef.keysIn_of_stores`, `Lanes.Db.TableRef.wp_insertFresh`, `Lanes.Db.TableRef.wpTotal_insertFresh`, `Lanes.Db.TableRef.wpResult_insertFresh`, `Lanes.Db.TableRef.wpTotalFresh_insertFresh`, `Lanes.Db.TableRef.wpTotalFresh_insertFresh_of_free`, `Lanes.Db.TableRef.insertFresh_never_collides`, `Lanes.Db.TableRef.insertFresh_never_collides_sql`, `Lanes.Db.TableRef.writesOnly_insertFresh`, `Lanes.Db.Memory.idAt_inj`. tested: `LanesTests/DbM.lean`
- limit: While `Memory.idAt_inj` proves the in-memory sequence never repeats an id within a call or across calls with non-overlapping block allocations below `Memory.next_max` and `TableRef.insertFresh_never_collides_sql` proves `insertFresh` never collides when stored keys stay inside previously issued ids (`TableRef.KeysIn`) and the row is schema-valid, PostgreSQL's `lanes_ids` sequence (`nextval`, increment `Sql.Sequence.block`) and SQLite's `lanes_ids` table rest on the driver ("The typed store's driver") not to repeat an id or be reset behind existing keys. A row written under an explicit key from elsewhere (the application's own choice, a migration, or a restored sequence) can still meet a drawn id; on such a conflict `TableRef.insertFresh` returns `none` without mutating the table so the caller fails closed (for example aborting the transaction).
- The store in memory runs each transaction by one pure function of what it holds (`Memory.Held.txn`). Its run is `DbM.runViaSql` with the changes and the spans beside it. An attempt it commits is such a run from the tables held that ends with its answer, and the store then holds the tables that run leaves; an attempt ends in a typed abort exactly when that run does. An attempt it does not commit (a typed abort, SQL refused, no ids left) leaves the tables and the number of the next call as they were and has no change to announce. proved: `Lanes.Db.Memory.runDbMTracked_runViaSql`, `Lanes.Db.Memory.Held.txn_committed`, `Lanes.Db.Memory.Held.txn_aborted`, `Lanes.Db.Memory.Held.txn_kept`. tested: `LanesTests/DbM.lean`, `LanesTests/MemoryStore.lean`. rests on: that the store's shell calls `Held.txn` in one `modifyGet` ("The store in memory")
- A retry of a call on PostgreSQL or SQLite is given at each slot the fresh id an earlier attempt drew for it: the drivers read a slot by `CallFlow.takeId` and record a drawn id by `CallFlow.recordId`, which answers it at its slot and leaves the earlier slots as they were. proved: `Lanes.Db.CallFlow.takeId_recordId`, `Lanes.Db.CallFlow.takeId_recordId_preserved`. tested: `LanesTests/DbM.lean`, `LanesTests/Sqlite/Store.lean`. rests on: that each driver draws an id only for a slot `takeId` answers `none` ("The typed store's driver")
- A scan's order (`OrderBy.before`) is total and transitive (`OrderBy.before_total`, `OrderBy.before_trans`), so the first row a scan returns comes before every row its filter passes (`OrderBy.scanInOrder_head`): by `ORDER BY col ASC` its value of `col` is not after theirs, by `DESC` not before (`Column.asc_before`, `Column.desc_before`), and for integers that is `≤` (`Sql.Value.compare_int_ne_gt`, `Sql.Value.compare_int_ne_lt`). proved: `Lanes.Db.OrderBy.before_total`, `Lanes.Db.OrderBy.before_trans`, `Lanes.Db.OrderBy.scanInOrder_head`, `Lanes.Db.Column.asc_before`, `Lanes.Db.Column.desc_before`, `Lanes.Db.Sql.Value.compare_int_ne_gt`, `Lanes.Db.Sql.Value.compare_int_ne_lt`. tested: `examples/chat/Tests/Main.lean`

- A read that cannot abort (`QueryM Db Empty α`) is a step of a transaction of any error type (`DbM.liftTotal`, by `MonadLift`, so `let c ← readCount`) and a read of any error type (`mapError` of the empty function), changing nothing of what it reads: `db_wp` reads it as the read itself (`DbM.wp_liftTotal`, `DbM.wpTotal_liftTotal`, `DbM.wpResult_liftTotal`, where no error is asked of). proved: `Lanes.Db.DbM.wp_liftTotal`, `Lanes.Db.DbM.wpTotal_liftTotal`, `Lanes.Db.DbM.wpResult_liftTotal`. tested: `examples/counter/Tests/Main.lean`

- Every read and write step of a `DbM` carries the proof that its SQL agrees with its `TableMap` semantics (`ReadOp.sound`, `WriteOp.sound`): run by `Sql.Op.exec` on any raw database storing the typed state (`DbState.Stores`, which `lanes_data schema` generates with each table's frame), SQL the schema admits fails where the step's `ReadSpec.fails` says (a sum past `Int64`), and elsewhere decodes to the step's answer and leaves a raw database storing its state. `TableRef` builds every operation with that proof (`get`, `contains`, `getMany`, `countWhere`, `existsWhere`, `scanWhere`, `scanKeyset`, `sumWhere`, `minWhere`, `maxWhere`, `avgWhere`, `insert`, `upsert`, `replace`, `replaceReturning`, `patch`, `patchReturning`, `updateWhere`, `updateWhereCount`, `delete`, `deleteReturning`, `deleteWhere`, `deleteWhereCount`; `modify` and `modifyReturning` are a `get` and a `replace`, with weakest preconditions of their own, `TableRef.wp_modify` and its `wpTotal`, `wpResult` and `modifyReturning` forms, which `db_wp` uses: `Lanes.Db.TableRef.wp_modify`, `Lanes.Db.TableRef.wpTotal_modify`, `Lanes.Db.TableRef.wpResult_modify`, `Lanes.Db.TableRef.wp_modifyReturning`, `Lanes.Db.TableRef.wpTotal_modifyReturning`, `Lanes.Db.TableRef.wpResult_modifyReturning`), and a step cannot be built without one. So for every `DbM` term, with no proof by the application: its SQL run is refused exactly when a step it reaches sends SQL the schema does not admit or a sum past `Int64` (`DbM.refused`), and otherwise gives the answer, id index, typed abort and stored state of `DbM.run`; read-only `QueryM` congruence lifts per-key and per-filter agreement across `DbM.bind_runQuery_congr`. proved: `Lanes.Db.DbM.runViaSql_eq_run`, `Lanes.Db.DbM.runQueryViaSql_eq_runQuery`, `Lanes.Db.DbM.run_of_runViaSql_ok`, `Lanes.Db.DbM.run_of_runViaSql_aborted`, `Lanes.Db.DbM.bind_runQuery_congr`, `Lanes.Db.TableRef.get_congr`, `Lanes.Db.TableRef.getMany_congr`, `Lanes.Db.TableRef.countWhere_congr`, `Lanes.Db.TableRef.scanWhere_congr`, `Lanes.Db.TableRef.get_sql_sound`, `Lanes.Db.TableRef.contains_sql_sound`, `Lanes.Db.TableRef.countWhere_sql_sound`, `Lanes.Db.TableRef.existsWhere_sql_sound`, `Lanes.Db.TableRef.scanWhere_sql_sound`, `Lanes.Db.TableRef.insert_sql_sound`, `Lanes.Db.TableRef.upsert_sql_sound`, `Lanes.Db.TableRef.replace_sql_sound`, `Lanes.Db.TableRef.patch_sql_sound`, `Lanes.Db.TableRef.delete_sql_sound`, `Lanes.Db.TableRef.updateWhere_sql_sound`, `Lanes.Db.TableRef.deleteWhere_sql_sound`, `Lanes.Db.TableRef.getMany_sql_sound`, `Lanes.Db.TableRef.scanKeyset_sql_sound`, `Lanes.Db.TableRef.sumWhere_sql_sound`, `Lanes.Db.TableRef.minWhere_sql_sound`, `Lanes.Db.TableRef.maxWhere_sql_sound`, `Lanes.Db.TableRef.avgWhere_sql_sound`, `Lanes.Db.TableRef.replaceReturning_sql_sound`, `Lanes.Db.TableRef.patchReturning_sql_sound`, `Lanes.Db.TableRef.updateWhereCount_sql_sound`, `Lanes.Db.TableRef.deleteReturning_sql_sound`, `Lanes.Db.TableRef.deleteWhereCount_sql_sound`. tested: `LanesTests/DbM.lean`, `LanesTests/StoreParity.lean`. rests on: "SQL compilation"
- Store-level `DbM` invariant and two-state transition (`StepInvariant`) lifting (`Lanes/Db/DbMStoreSound.lean`): if `I initDb`, every command of `h : CmdHandler S E Cmd` preserves `I` (`DbM.CmdPreserves h.run I`), and `I` survives `DbState.clearUnlogged` across a database crash (`Semantics.Step.crash` truncating `unlogged table`s, discharged automatically when `I` depends only on logged tables), then `I` holds in every database state reachable by `DbM.Semantics.spec` across every sequence of committed calls and database crashes; the store running SQL refines it (`DbM.Semantics.sqlSpec_refines`), so every raw SQL state reachable by `DbM.Semantics.sqlSpec` from a represented initial database (`DbState.Stores initRaw initDb`) stores a typed state satisfying `I` (`Semantics.invariant_sql`), and unconditional two-state transition obligations (`DbM.CmdStepPreserves`) lift across single steps of `DbM.Semantics.spec` and single and reflexive-transitive multi-step SQL runs (`Semantics.stepInvariant`, `Semantics.stepInvariant_sql`, `Semantics.mtr_sql_rel`). For SQL histories (`DbM.Semantics.sqlSpec`) starting from a represented database (`DbState.Stores initRaw initDb`), where every reachable state is stored (`DbState.Stored`), `DbM.CmdPreservesStored` and `DbM.CmdStepPreservesStored` allow preservation obligations to assume `DbState.Stored` of the pre-state, lifting to `Semantics.invariant_sql_stored`, `Semantics.stepInvariant_sql_stored` (when `I` and `T` are preserved across `DbState.clearUnlogged`), and `Semantics.mtr_sql_rel_stored` (when `T` is also reflexive on stored `I` states and transitive). Faults (interleaved tasks, retries/failures, typed aborts, lost `COMMIT`s / `Outcome.unknown`, and crashes/restarts) are modeled by `Check.Service.model` (`Check.Service.ofApp`), which refines `DbM.Semantics.spec` (`Check.Service.refines_store`, `Check.Service.invariant_of_store`, `Check.Service.ofApp_invariant`). proved: `Lanes.Db.DbM.Semantics.invariant`, `Lanes.Db.DbM.Semantics.sqlSpec_refines`, `Lanes.Db.DbM.Semantics.invariant_sql`, `Lanes.Db.DbM.Semantics.invariant_sql_stored`, `Lanes.Db.DbM.Semantics.stepInvariant`, `Lanes.Db.DbM.Semantics.stepInvariant_sql`, `Lanes.Db.DbM.Semantics.stepInvariant_sql_stored`, `Lanes.Db.DbM.Semantics.mtr_sql_rel`, `Lanes.Db.DbM.Semantics.mtr_sql_rel_stored`, `Lanes.Check.Service.refines_store`, `Lanes.Check.Service.invariant_of_store`, `Lanes.Check.Service.ofApp_invariant`. model-checked: `LanesTests/DbM.lean`, `LanesTests/DbCheck.lean` (a handler under the store's faults in `Check.Service.model`)
- An application's writes are one closed set (`App.Writes`, `Lanes/Db/AppWrites.lean`), enforced by `lanesReach --app`'s allow-list write-set closure gate (checking direct references from the application's production definitions to guarded raw store, driver, worker, pruner, and serving declarations, and requiring every reached `App.Writes` to be named by at least one gated theorem; a definition is one by its return type, read through nested definitions as a write transaction's is, below) and sealed `App.OptionsContext`: its router's commands (which sealed `App.withStore` / `App.StoreHandle` also runs), each worker's claims and finishes with its `onEnd` and `onAnswer`, and each prune task, which `App.run` starts and nothing else. If every component preserves `I` (`App.Writes.Preserves`, one obligation each) and `I` survives `DbState.clearUnlogged` across database crashes (`Semantics.Step.crash`), every transaction of the whole set (`App.Writes.alphabet`) preserves `I`, `I` holds in every database `DbM.Semantics.spec` and `DbM.Semantics.sqlSpec` (from a represented initial database `DbState.Stores initRaw initDb`) reach (`App.Writes.invariant`, `App.Writes.invariant_sql`; from the empty database of the schema it is `writes.Always I`, the statement an application's headline names, by `App.Writes.always`), and two-state transition relations (`App.Writes.StepPreserves`) lift across single steps of `DbM.Semantics.spec` and single and multi-step SQL histories (`App.Writes.stepInvariant`, `App.Writes.stepInvariant_sql`, `App.Writes.mtr_sql`). For SQL histories (`DbM.Semantics.sqlSpec`) starting from a represented database (`DbState.Stores initRaw initDb`), where every reachable state satisfies `DbState.Stored`, `App.Writes.PreservesStored` and `App.Writes.StepPreservesStored` allow preservation obligations to assume `DbState.Stored` of the pre-state (and therefore `TableRef.Keyed` via `TableRef.keyed_of_stored` / `TableRef.keyOf_of_stored`), lifting to `App.Writes.invariant_sql_stored`, `App.Writes.always_stored`, `App.Writes.stepInvariant_sql_stored` (when `I` and `T` are preserved across `DbState.clearUnlogged`), `App.Writes.mtr_sql_stored` (when `T` is also reflexive on stored `I` states and transitive), and `App.Writes.invariant_sql_after_migration_stored` (and what every stored state has, such as each table keeping each row under its own key (`TableRef.Keyed`), is `writes.Always` with nothing to preserve, by `App.Writes.always_of_stores` and `TableRef.keyed_of_stores`); `App.Writes.invariant_sql_after_migration` carries unconditional invariants from any reachable Day-1 SQL database across `Migration.Keeps` onto an evolved Day-2 schema. proved: `Lanes.App.Writes.preserves`, `Lanes.App.Writes.preservesStored`, `Lanes.App.Writes.invariant`, `Lanes.App.Writes.invariant_sql`, `Lanes.App.Writes.invariant_sql_stored`, `Lanes.App.Writes.always`, `Lanes.App.Writes.always_stored`, `Lanes.App.Writes.always_of_stores`, `Lanes.Db.TableRef.keyed_of_stores`, `Lanes.Db.TableRef.keyed_of_stored`, `Lanes.Db.TableRef.keyOf_of_stored`, `Lanes.App.Writes.stepPreservesStored`, `Lanes.App.Writes.stepInvariant`, `Lanes.App.Writes.stepInvariant_sql`, `Lanes.App.Writes.stepInvariant_sql_stored`, `Lanes.App.Writes.mtr_sql`, `Lanes.App.Writes.mtr_sql_stored`, `Lanes.App.Writes.invariant_sql_after_migration`, `Lanes.App.Writes.invariant_sql_after_migration_stored`. enforced: `LanesReach/Graph.lean` (`writeBypasses`, `unprovedWrites`, and `unkeptMigrations`: a reached definition that names a migration operation changing or dropping rows, raw SQL included, needs a gated theorem stating `Migration.Keeps` of it; which invariant that theorem names is not checked; and `unwitnessedCommands`: a reached write transaction of the application that no other one names needs a gated theorem about it stating `DbM.wpTotal`, `DbM.wpTotalFresh` or `DbM.commits`, whose precondition and result are not checked; a definition is a write transaction by its return type, `TxnM` or `DbM .write`, read through at most four nested definitions of it such as `abbrev AppTxn := TxnM Db String`, and a type behind more, or inside a structure, is not seen; `returnsHead` is that one reading, of an `App.Writes` and in the receipt too). rests on: that the IO an application gives `RouterOptions.call` (`App.Config.call`) and `App.BoundWorker.call` (`App.Config.workers`) writes to no table of the spec; that `App.start` runs the worker programs `App.Worker.workflow` builds, whose transactions are those of `App.Worker.handler` ("Serving with a store")
- limit: The store refuses SQL the schema does not admit before sending it (`Sql.Op.valid`: a row over `Table.rowBytes_max`, a key or index entry over `Table.indexBytes_max`, a text holding a zero byte, more than `Scan.in_max` (512) values in `Column.anyOf`, more keys than `Scan.limit_max` in `getMany`), and `DbM.run` does not. What the store commits or aborts, `DbM.run` commits or aborts, so invariants carry over; a claim about a response needs `DbM.refused` false for it.
- `TableRef.sumWhere` and `TableRef.avgWhere` are refused when the exact sum of what they read leaves `Int64` (`Sql.Op.overflows`, `ReadSpec.fails`), on every store: PostgreSQL sums `bigint` as `numeric` and its cast back answers `22003`; SQLite sums the high and low 32 bits apart, so a running sum past a bound that ends inside is answered, and its driver refuses a sum past `Int64` (`Sqlite.Sql.exactSum`); the store in memory runs `Sql.Op.exec`. tested: `LanesTests/DbM.lean`, `LanesTests/Sqlite/Sql.lean`, `LanesTests/StoreParity.lean`, at each bound and one past it. rests on: "Models of external services", "The typed store's driver"
- limit: On SQLite a `SUM` or `AVG` over more than 2^31 matching rows can fail where `Sql.Op.exec` answers, when a half's sum leaves `Int64`.
- limit: `patch` and `updateWhere` admit each value they set, not the bytes of the row that results; a row grown past `Table.indexBytes_max` is PostgreSQL's to refuse.
- `Postgres.Database` starts a schema only once its migrations have run and its tables and its store's sequence are as declared, by its driver on loops and on its runner. tested: `LanesTests/PostgresCores.lean`, `LanesTests/Worker.lean`, `LanesTests/AppRun.lean`. rests on: the driver ("The typed store's driver")
- PostgreSQL keeps the `SERIALIZABLE` contract of a durable store. rests on: "Models of external services"
- Pure retry and deadline flow (`Lanes/Db/CallFlow.lean`): a `DbM` call's retry decision ends committed only on a committed attempt, never retries an `unknown` post-`COMMIT` outcome, clamps retry waits to `Retry.backoff_le` and respects the call deadline, and records every fresh id allocated during an attempt. proved: `Lanes.Db.CallFlow.clampUInt32_le`, `Lanes.Db.CallFlow.decide_committed`, `Lanes.Db.CallFlow.decide_unknown`, `Lanes.Db.CallFlow.decide_wait_le`, `Lanes.Db.CallFlow.decide_respects_deadline`, `Lanes.Db.CallFlow.takeId_recordId`, `Lanes.Db.Retry.backoff_le`, `Lanes.Db.Retry.half_le_backoff`. rests on: "The typed store's driver", "The store in memory"
- limit: Because every write runs at `SERIALIZABLE` with default retry policy (`Lanes/Db/Retry.lean`: 5 attempts, 10–200 ms exponential backoff, then `503`), throughput on a single hot row falls off under heavy concurrent writes (`bench/README.md`, `lanes-db-contend`: on 1 server core, 343 req/s at 1 conn with 0 conflicts, 395 req/s at 16 conns with 1.65 conflicts/req and ~18% `503`, 485 req/s at 64 conns with 3.87 conflicts/req and ~62% `503`, matching `go-db-contend` at 418 req/s and 3.23 conflicts/req). Applications with hot counters or contended keys should keep independent keys apart (e.g., sharded counters or per-account rows) rather than updating one shared row on every request.
- DDL generation (`Lanes/Db/Ddl.lean`) emits one `CREATE TABLE` plus one `CREATE INDEX` per declared index for both PostgreSQL and SQLite, producing non-empty schema DDL for every non-empty table list. proved: `Lanes.Db.Ddl.postgresTableStmts_length`, `Lanes.Db.Ddl.sqliteTableStmts_length`, `Lanes.Db.Ddl.postgresCreateTable_mem_schemaStmts`, `Lanes.Db.Ddl.postgresCreateIndex_mem_schemaStmts`, `Lanes.Db.Ddl.sqliteCreateTable_mem_schemaStmts`, `Lanes.Db.Ddl.sqliteCreateIndex_mem_schemaStmts`, `Lanes.Db.Ddl.postgresSchemaDdl_nonempty`, `Lanes.Db.Ddl.sqliteSchemaDdl_nonempty`. tested: `LanesTests/DbM.lean`, `LanesTests/TypedDb.lean`
- A migration is a list of structured `MigrationOp` operations (`Db.Migration`), with `Db.Migration.ofSchema` deriving the Day-1 initial DDL migration directly from a declared `Schema` (`runSchema [ofSchema name schema] [] = schema`); its obligation, that every database the old invariant holds of is, migrated, one the new holds of, is `Migration.Keeps` (lifted end-to-end across Day-1 → Day-2 `App.Writes` schemas by `App.Writes.invariant_sql_after_migration`). A migrated database holds the tables it held and those the migration creates, preserves declared layouts through `applyLayoutAll`, and preserves rows through `addColumn`. proved: `Lanes.Db.Migration.runSchema_ofSchema`, `Lanes.Db.Migration.holds_apply`, `Lanes.Db.MigrationOp.holds_applyAll`, `Lanes.Db.Sql.State.holds_create`, `Lanes.Db.MigrationOp.tabled_applyLayoutAll`, `Lanes.Db.Migration.rows_addColumn`, `Lanes.App.Writes.invariant_sql_after_migration`. tested: `LanesTests/Migration.lean`, which proves `LanesTests.Migration.addStars_keeps` and a Day-1 → Day-2 `invariant_sql_after_migration` bridge
- The store in memory runs the migrations it is given in the order of their names, takes their tables, and holds every table it has taken. proved: `Lanes.Db.Memory.Held.migrate_tabled`. tested: `LanesTests/Migration.lean`, `LanesTests/MemoryStore.lean`
- limit: The store in memory does not check that a migration's rows fit the tables it takes; the search does (`Find.Migration.fitsClause`).
- limit: A migration's function is a function of the database, not of a store's SQL: that a store's own text for it does the same is checked against PostgreSQL on generated rows, not proved.
- `Db.Memory.Database` runs `DbM` calls through its `Db.Store` (`Database.store`), on loops and off them, every core on one state. tested: `LanesTests/MemoryStore.lean`, `LanesTests/StoreParity.lean`. rests on: "The store in memory"
- limit: The store in memory runs one call at a time. A long transaction makes every other thread that calls it wait, spinning.
- `Db.Choice.of`, which the `main` that `lanes new` writes asks, gives the store in memory only with `--memory`, SQLite only for a `sqlite:` URL with a path, and refuses none or two, naming the choices; `Postgres.Settings.named` takes a misspelt variable to name no database. tested: `LanesTests/MemoryStore.lean`, `LanesTests/PostgresSettings.lean`
- That the `main` that `lanes new` writes refuses to start on what `Db.Choice.of` refuses. not proved
- limit: The store in memory bounds no table's rows. A memory that fills crashes the process, and the store is lost with it.
- limit: The store model says nothing of a call's time and seed, so a theorem holds whatever they are. That the seed is drawn at random for each call is the store's word. What must not be guessed, such as a session's token, is made from it only where that is trusted.
- Live watches (`Db.Live`) number at most `watches_max`, at most `watches_per_conn_max` of a connection, of at most `conns_max` connections, and at most `log_max` commits are kept, after any input; each client of a known key holds at most its share (`Db.Live.Config.connsShare`, `Db.Live.Config.watchesShare`: a session `conns_per_session_max` connections and `watches_per_session_max` watches, an address the larger `conns_per_peer_max` and `watches_per_peer_max`; a client not known none), a connection past it refused `full` with the `Db.Live.Limit` it passed and a watch past it answered `share`, which asks for it again later; every watch is of an open connection; the indexed implementation (`Db.Live.Indexed`) refines `Db.Live` and keeps the same bounds; and every held watch is notified within `Config.interval` re-check cycles regardless of whether any commit notification was heard. One client cannot stop another: a connection of a client under its share is opened, and its watch held (the post-state holds it), whatever other clients hold, while the instance is under `conns_max` and `watches_max`. proved: `Lanes.Db.Live.step_bound`, `Lanes.Db.Live.init_bound`, `Lanes.Db.Live.opened_of_room`, `Lanes.Db.Live.watch_of_room`, `Lanes.Db.Live.tell_notifies`, `Lanes.Db.Live.recheckTick_advances`, `Lanes.Db.Live.recheck_notifies_within_interval`, `Lanes.Db.Live.Indexed.init_refines`, `Lanes.Db.Live.Indexed.step_refines`, `Lanes.Db.Live.Indexed.step_bound`. model-checked: `LanesTests/LiveClients.lean`, with connections dropped, notifications lost, commits and re-checks: no client passes its share, one client alone never stops another that holds nothing, a client not known is held only to the instance's limits, the indexed machine answers as the list one, and with shares as large as the instance's limits one client does stop another; and the stream table with the machine through an inbox of one, with streams let in by `POST` and from the cookie, their `.opened` or `.watch` finding the inbox full and let go, attached, disconnected (handle and all), refused for want of room, closed and expired, and `.gone` deferred and sent by request threads and the timer, each send its own steps (claim, send), so they race as the shell's threads do: the table accounts for each stream once against one client (`Http.Live.StreamTable.accounted`), `.gone` is sent for a connection at most once, and the machine, once it takes its inbox, holds no more of a client than the table counts, so it never answers a stream the table let in `full`; a shell that sends `.gone` without telling the table breaks the accounting, and one whose senders do not claim the connection first (`Http.Live.StreamTable.claim`) sends `.gone` twice.
- Live watches, on one instance whose clients refetch what they are told may have changed and watch again under what the response read and its version, with one fault a run (a notification lost silently or noticed lost, the instance crashing, or a connection dropped and opened again), notifications delayed but in the order of their commits, and watches arriving after their connection is gone: no client takes a response older than the one it shows; the first tick after a loss is noticed tells every watch; a watch made after a commit it missed, whose notification reached the instance or was noticed lost, is marked at once, as is one whose commit is still in the log; no watch is held of a closed connection; a watch held is told within `Config.interval` re-checks of a commit that touched what its client shows, or of when it was first watched if later, counting re-checks, with ticks that only tell between them; and no bound is passed. model-checked: `LanesTests/LiveWatch.lean`, three scenarios over every run (one client with a fault, one fetching twice at once, two over each bound), and in `LanesTests/Large.lean` two faults a run, and a fault with two fetches at once; the runs reach a re-check that tells, watches marked from the log and from a version read after a loss or a commit dropped from the log, a resync, refusals at each bound and after the connection was gone, an older response refused, two commits told once, a late and an evicted notification, and a watch waiting `interval - 1` re-checks
- limit: `Lanes.Db.Live.recheck_notifies_within_interval` proves bounded re-check notification assuming `(recheck; tick)` cycles occur without the watch being removed; interleavings with concurrent arrivals and faults are checked on the instances above.
- limit: The model answers a fetch at the last commit when it is sent, as a primary does: a replica behind is not modelled, and a client told of a commit that a replica's answer does not see waits for the next re-check.
- limit: A watch made after a commit it missed whose notification was lost and nobody noticed is told by the re-check, within `Config.interval` re-checks of being made. Before the instance has read a version after its start, every watch made is marked.
- A statement past `message_max`, or a reply past the connection's bounds, fails its call with `54000` after one attempt, which is rolled back. rests on: "The typed store's driver". tested: `LanesTests/Db.lean`, `LanesTests/PostgresStore.lean`
- A scan is by the primary key or an index its table declares. A scan by any other index is refused before anything is sent. tested: `LanesTests/Db.lean`
- A PostgreSQL `DbM` attempt that sent a request ends committed only by the reply `committed` to its `COMMIT` or `batchCommitted` to its commit-coalesced final batch / announcement (`Request.batch .commit` / `Request.batch (.beginCommit _)`). Conversely, `committed` ends a standalone `COMMIT` committed, `batchCommitted [r]` ends a coalesced announcement committed, and `batchCommitted rss` ends a coalesced final batch committed whenever its result count and rows validate and decode (`Sql.replyBatchCommitted`) and the terminal continuation succeeds (malformed result counts or decoding failures return `.unknown`; on a ready connection with queue capacity, submitting a committing batch while earlier requests are in flight or in an incompatible transaction state is refused pre-send with `.refused .invalid` — otherwise refused `.notReady` or `.busy` — and a wire `COMMIT` that leaves the connection `.idle` from an unexpected prior transaction state returns `.unknown`, never `.rolledBack`), on the pool's driver and on a core's loop alike: both drivers move an attempt only by `Postgres.LiveStage.next` on a reply and `Postgres.LiveStage.advance` on an id, and no stage either reaches waits for a `ROLLBACK` of an attempt that committed. An attempt with no operation sends nothing and ends committed. The first request of an attempt opens its transaction at the isolation the driver gives, `SERIALIZABLE` for a write and `SERIALIZABLE READ ONLY` for a query or a live query (`Postgres.isolationOf`). proved: `Lanes.Postgres.LiveStage.next_committed`, `Lanes.Postgres.LiveStage.next_commit`, `Lanes.Postgres.LiveStage.next_batchCommit`, `Lanes.Postgres.LiveStage.next_announce_commit`, `Lanes.Postgres.LiveStage.next_open`, `Lanes.Postgres.LiveStage.advance_committed`, `Lanes.Postgres.LiveStage.advance_open`, `Lanes.Postgres.LiveStage.advance_begins`, `Lanes.Postgres.Conn.outcome_batchCommitted`, `Lanes.Postgres.Conn.outcome_batchCommit_ne_rolledBack_of_commit`, `Lanes.Postgres.Conn.submit_batchCommit_idle_refused`, `Lanes.Postgres.Conn.submit_batchCommit_nonempty_refused`. model-checked: `LanesTests/PostgresAttempt.lean`, a write, a query and a live query under every reply to every request, with an attempt that commits, a conflict, a `COMMIT` not answered, an abort rolled back and an announcement reached. rests on: that each driver gives `Postgres.isolationOf` of the transaction's effect ("The typed store's driver")
- Two batches of reads or terminal writes side by side in a `DbM.both` go out as one request in left-to-right order when together they are at most `DbFrontier.batch_max` operations, and the left batch alone when they are more (or when the left branch has a monadic continuation after its first batch in `TxnM`). proved: `Lanes.Postgres.DbFrontier.collect_both_fits`, `Lanes.Postgres.DbFrontier.collect_bothK_final_fits`, `Lanes.Postgres.DbFrontier.collect_both_over`. tested: `LanesTests/PostgresAttempt.lean` (`batch_max` reads and writes, one fewer and one more, non-terminal left ordering, and tail `COMMIT` coalescing), `LanesTests/PostgresStore.lean` (live PostgreSQL write pipelining and abort rollback)
- On a core's loop the driver reaches PostgreSQL over TLS, with the certificates to trust read once a core, and refuses a server whose certificate chains to none of them or is for another name; a host given as a name is looked up once as the first core starts and then again every `resolve_ms` on one shared background thread per hostname across the pool's cores until the last core stops, and a lookup again that finds none keeps the address found before. tested: `LanesTests/PostgresCores.lean`, with `scripts/with-postgres --tls`; the lookups with a fake resolver. rests on: "The typed store's driver", "TLS"
- In every run of a name's lookups and a connection's TLS on a loop (`Dial.Lookups.step`, `Dial.Dialing.step`), where lookups find an address or none, the connection asks for TLS, a session is made or not, the socket reads and the handshake steps at any moment: a new connection goes to the address the last lookup that found one found, and to none only before any did; the connection is told `secured` or `insecure` once at most and neither before the handshake ends, `secured` only once the handshake is done and `insecure` once no session was made or the handshake failed, and no read of the socket goes to the connection as it came once it asked for TLS (bytes after the request for TLS in the same read are `Conn.beforeTls`'s). proved: `Lanes.Dial.Lookups.latest_run`, `Lanes.Dial.Dialing.sound_run`, `Lanes.Dial.resolved_found`, `Lanes.Dial.resolved_none`, `Lanes.Dial.route_shaking`, `Lanes.Dial.shaken_up`. model-checked: `LanesTests/Dial.lean`, with a session up, and `insecure` told for a session not made and for a handshake that fails, and an address kept through a lookup that found none. rests on: the driver routes, begins and steps as `Dial` decides ("The typed store's driver")
- SQL migrations leave the tables, columns, types, nullability, collations, primary keys, and declared secondary and unique indexes the schema declares, in a database encoded in UTF-8 (`Postgres.Sql.indexesDiff`, `Postgres.Sql.ddl`). differentially tested: `LanesTests/Oracle/Service/Db.lean`, `LanesTests/Oracle/Service/Edges.lean`, `LanesTests/TypedDb.lean`
- The SQL of five migrations written in the oracle leaves on PostgreSQL the tables (columns, types, nullability, keys, no others) and the rows their functions (`Db.Migration`) give, from every database of at most three candidate rows (two for two of them) at the edges of each type: a column added with a default, a nullable column added, `runs` added to a jobs table, a table made and filled from another, and rows rewritten where a condition holds. An application's own migrations are compared the same way by its checks. differentially tested: `LanesTests/Oracle/Service/Migrations.lean`, recorded in `oracles/postgres/migrations.jsonl`
- `Json.text` and `Json.ofText?` (`Lanes/Lib/Encoding/Json/Text.lean`), which `Jobs.Payload.json` (`Lanes/Db/Jobs.lean`) writes a job's work with and `Auth.Box` a sealed value, write a value with `Json.compress` and read it with `Json.parse`, the text's length serving for both of the parser's limits. They read back what they wrote for every `LawfulJson` type that is `PlainJson`: `toJson` gives objects with sorted fields and no key twice, and whole numbers. `lanes_data … deriving ToJson, FromJson` derives `PlainJson` when every field's type has it, and for an inductive type of constructors without arguments, such as an enum; `Json` and `JsonNumber` have no instance. proved: `Lanes.Json.ofText?_text`, `Lanes.Db.Jobs.Payload.json_lawful`, `Lanes.Json.parse_compress_plain`, `Lanes.Json.depth_le_compress_length`, `Lanes.Json.digits_le_compress_length`, `Lanes.Json.plain_mkObj`, `Lanes.Json.plain_tag`. tested: `LanesTests/TypedDb.lean`, `LanesTests/DbM.lean`, `LanesTests/Derive.lean`
- A payload's round trip is `Jobs.Payload.Lawful`, an instance beside each constructor in `Lanes/Db/Jobs.lean` and, for JSON, in `Lanes/Db/JobsSound.lean`. The theorems on jobs and keys that read a row back take it as an instance argument (`[q.payload.Lawful]`); a queue declared with `def` names its instance once, as `examples/payments/Proofs/Charged.lean` does.
- A migration run by `Postgres.runMigration` is rolled back: a statement that ends or opens a transaction, after any comments, is refused unsent, and a run whose schema outlived its rollback fails and the schema is dropped. differentially tested: `LanesTests/Oracle/Service/Migrations.lean`
- A store given counts counts, by the kind of each request, the calls begun, their attempts, the attempts a conflict rolled back, and the calls ended by outcome, within `Tallies.bounded`. proved: `Lanes.Db.Tallies.get_count`, `Lanes.Db.Tallies.bounded`. rests on: "The typed store's driver". tested: `LanesTests/Db.lean`, `LanesTests/PostgresStore.lean`
- A store runs each attempt of a read-only `DbM.QueryM` call as `BEGIN ISOLATION LEVEL SERIALIZABLE READ ONLY`, and the server refuses a write in such a transaction. rests on: "The typed store's driver". tested: `LanesTests/PostgresStore.lean`, `LanesTests/DbM.lean`
- Footprints and changes (`Lanes/Db/Footprint.lean`, `Lanes/Db/FootprintSound.lean`): `Value.compare` is total and antisymmetric, disjoint whole-table changes preserve table rows, and meeting or touching spans share a bucket for indexed matching. proved: `Lanes.Db.Sql.Value.compare_eq_iff`, `Lanes.Db.Sql.State.Changed.rows_eq_of_disjoint_wholeTable`, `Lanes.Db.Sql.State.Changed.tables_eq_of_disjoint_wholeTables`, `Lanes.Db.Change.meets_shares_bucket`, `Lanes.Db.Change.touches_shares_bucket`. tested: `LanesTests/Footprint.lean`, `LanesTests/PostgresLiveStore.lean`
- limit: A span that meets a change may still answer as before, which costs a refetch.
- A version (`Db.Version`) is a snapshot of commit ids, and one that is at least another sees every commit the other saw; a count of commits is one, ordered as numbers. proved: `Lanes.Db.Version.atLeast_sees`, `Lanes.Db.Version.atLeast_ofCount`, `Lanes.Db.Version.sees_ofCount`
- The store in memory answers a live query with its base (`HeardRing.base`) plus the count of its commits as the version and the spans it read, announces each commit that changed something, numbered, with changes that cover every row its step changed, in commit order, or `lost` to a listener more than `Database.heard_max` behind; it refuses a listener past `listeners_max`, and takes one stopped out of its list. tested: `LanesTests/LiveStore.lean`. rests on: "The store in memory"
- On PostgreSQL, a live query's attempt reads its snapshot with `BEGIN` and is answered with it, and a write whose changes touch a live table inserts one row of those changes before `COMMIT`, past `Live.changes_max` bytes its tables only, and sends no `NOTIFY`; a listener hears `lost` with a snapshot first, then the changes of the commits each read newly sees, at a snapshot a later live query's is at least and an earlier one's is not; a write to no live table writes none; by the driver on tasks and on a core's loop. tested: `LanesTests/PostgresLiveStore.lean`. rests on: "The typed store's driver"
- On PostgreSQL, a row's changes are at most `Live.changes_max` bytes, and every announced row with clean table names either decodes back to the exact changes written (within `changes_max`), decodes to table-level coarsened changes touching every span touched by the original changes, or is `unread`, which decodes to `none` and causes `Reader.heard` to emit `lost`; coarsening past `told_max` likewise preserves every touched span; writer-side pruning past `announced_max` never silently drops rows visible to active readers and never deletes a row another prune holds, as `Live.pruneExcessModel` says the statement `Live.pruneExcess` prunes, and an instance begins one such prune at a time, every `Live.pruneEvery` writes. proved: `Lanes.Postgres.Live.changes_size`, `Lanes.Postgres.Live.cell?_cell`, `Lanes.Postgres.Live.change?_change`, `Lanes.Postgres.Live.changes?_unread`, `Lanes.Postgres.Live.changes?_changes_exact`, `Lanes.Postgres.Live.changes?_changes_coarsened`, `Lanes.Postgres.Live.changes?_changes_sound`, `Lanes.Postgres.Live.Reader.told_touches`, `Lanes.Postgres.Live.Reader.heard_unread_lost`, `Lanes.Postgres.Live.pruneExcessModel_idempotent_within_keep`, `Lanes.Postgres.Live.pruneExcessModel_no_silent_drop`, `Lanes.Postgres.Live.pruneExcessModel_preserves_in_progress`, `Lanes.Postgres.Live.pruneExcessModel_reader_sound`, `Lanes.Postgres.Live.pruneExcessModel_keeps_held`, `Lanes.Postgres.Live.Reader.prune_safe_for_fresh`, `Lanes.Postgres.Live.Pruner.wrote_begins_only_idle`, `Lanes.Postgres.Live.Pruner.wrote_begins_at_interval`, `Lanes.Postgres.Live.Pruner.wrote_writes_le`. tested: `LanesTests/PostgresLiveStore.lean`, what PostgreSQL leaves after `Live.pruneExcess`, of rows below and above its snapshot's `xmin` and of a row a prepared transaction holds (skipped while held, not waited for), against the model
- An instance's reader of the commits' changes on PostgreSQL hears `lost` at its first read, after a read that finishes more than half of `keep_ms` after the previous read began, past `rows_max` (4,096) rows and for a row that does not read; else each read's changes at its snapshot, their tables past `told_max` (65,536) bytes; a read that failed changes nothing; and it lets go of rows only those a marked snapshot whose read finished at least `keep_ms` before this read began saw (with periodic writer-side pruning past `announced_max`, 16,384 rows, every 256 live writes when no listener runs). tested: `LanesTests/PostgresLiveStore.lean`, pure, and on PostgreSQL a read past `rows_max`, a read of one commit and rows let go of
- limit: Each instance reads the table every `Reader.Config.poll_ms` (50) on a connection of its pool, which it shares with the calls, and a change waits up to that long besides a tick.
- limit: A transaction open on the server for long keeps the rows' dead tuples from being vacuumed, and every read scans the rows of the transactions it holds open; rows go only once seen, so the table grows with the writes meanwhile.
- limit: The live machine's checks (`LanesTests/LiveWatch.lean`) number commits one by one; on PostgreSQL one read's commits are told as one, at the read's snapshot, and the readers' snapshots of one instance only grow, which no check covers.
- On SQLite and in memory, a live version is the boot's base (`HeardRing.base`) plus the commits it made since it began. On SQLite each boot of a file numbers itself in `lanes_ids` once its tables are ready (`Sqlite.Store.boot`, from `Sqlite.Database.prepareSchema`): the greater of the last boot's number plus one and the clock's milliseconds; the store in memory, and SQLite in memory, take the clock's milliseconds. The base is that number times `HeardRing.span` (2^64), past every version an earlier boot gave, of the file or of a store it replaced, so a page that shows one takes the new boot's answers, and no version a process gives names two states of what that process committed. model-checked: `LanesTests/LiveRestart.lean`, a page over a store that restarts twice under it and once starts on another file, every run: no version names two databases and a page behind comes to show the database; numbered from zero at each boot both fail, and numbered by the file's count alone both fail once the file is replaced. tested: `LanesTests/Sqlite/Store.lean` (two boots of one file), `scripts/live_browser_test.py` (chat on SQLite restarted under a page in Chromium, and in memory)
- limit: A boot is past one that began earlier on another file or in memory only while the clock goes forward between the two starts. Only a process's own commits are announced and counted: a commit another process makes on the same SQLite file (an instance, a CLI) changes what a version of this process names and is not heard until a page fetches again; and a page served by two processes on one file at once takes only the later boot's answers once it shows one of them, until the other process stops.
- An application served by `Http.Site.serve` with live tables answers a live query with its version, a token of its route, version and spans encrypted and authenticated with `Auth.box` under the first of its keys, and `lanes-rewatch` `0` exactly when the token it was fetched under names the route and covers the spans it read; clients subscribe via `POST /_lanes/live` (stateless across instances via an `HttpOnly`, `SameSite=Lax`, `/_lanes/live`-scoped signed handle cookie) and stream SSE events from `GET /_lanes/live`, told `changed` with a route's index after a write to what the route read, not after a write to another row, and by a re-check within `recheck_ms`; one naming more than `tokens_max` tokens, or a token that does not decrypt and verify under its keys, is `denied`; a live query whose token (even after coarsening spans to table-level ranges) would pass `token_max` is answered with no token and no `lanes-rewatch`; and an app with live tables and no key does not start. tested: `LanesTests/LiveServe.lean`, `examples/chat/Tests/Main.lean`, `scripts/live_browser_test.py` (2-instance PostgreSQL + Chromium). rests on: "Live routes served"
- A live route's watch kept because its token covers what a response read is touched by every commit that touches what the response read; what waits for a stream's pull is told by the event the pull sends or waits for the next, and a pull with something waiting sends an event; `SubRequest`, `SubResponse`, and `subHandle` round-trip and scope cookies to `/_lanes/live`. proved: `Lanes.Http.Live.covered_touches`, `Lanes.Http.Live.within_meets`, `Lanes.Http.Live.next_changed`, `Lanes.Http.Live.next_refused`, `Lanes.Http.Live.next_share`, `Lanes.Http.Live.next_some`, `Lanes.Http.Live.span?_wholeTable`, `Lanes.Http.Live.subHandle?_valid`, `Lanes.Http.Live.SubRequest.ofJson?_toJson`, `Lanes.Http.Live.SubResponse.ofJson?_toJson`, `Lanes.Http.Live.subCookie_scoped`
- limit: A stream not pulled for `lease_ms` is gone, and its watches with it. A stream whose socket closed is let go at once, its POST handle with it, so a client that drops its stream subscribes again, with the tokens its routes hold: it fetches again only the routes a commit since their tokens touched (`Db.Live.missed`), or every route when the instance heard nothing since them (a cold start). One subscribed with `POST` and never opened holds its share until its lease ends.
- limit: A client's share is per instance, as `conns_max` is: behind a load balancer a client may hold its share on each instance. A client is its session where `Live.Options.sessionOf` finds one, so one person with many sessions holds many shares; else its address (an IPv6 address by its `/64`, which one client is commonly given, so clients of one `/64` share one share), read through the router's trusted proxies (`TrustedProxyConfig`, none by default), so clients behind one public address (a NAT) share one share, the larger `conns_per_peer_max` and `watches_per_peer_max`. A request that says it was passed on by a peer the router does not list (`Live.unlistedProxy`) is counted by that peer's address, its forwarding headers not believed, and the server warns once naming `TrustedProxyConfig.trustedCidrs` (`Router.proxy`): a deployment behind an unlisted proxy or CDN keeps working, but all its clients share the proxy's one share; and so do the clients of a listed proxy that sends no `X-Forwarded-For`, of which the server warns once when a stream counted by its peer's own address, the peer on the host or a private network (`Ip.Addr.isPrivate`), is refused at `conns_per_peer_max`. A listed proxy is believed, the first address from the right it did not list taken as the client's, so hops a client writes before its own are never read: one that passes on the client's own `X-Forwarded-For` unchanged (nginx's `proxy_pass` unless it sets the header), or a tunnel to the host's own address when loopback is listed (`Ip.Prefix.loopback`), lets the client choose the address its live share and rate limits are counted by; `docs/DEPLOY.md` lists the proxy and sets the header. Only a request with no known address is of no known client, held only to `conns_max` and `watches_max`. Many clients together still fill `conns_max` and `watches_max`: a share bounds one client, not a crowd.
- An upsert to a POST subscription whose watches the live machine's inbox will not take is undone on its own connection only: what it wrote on its handle is taken back (the ids already unwatched erased, the rest set back), an id written since is left, and every other connection, handle, stream and pending event is as another request left it; on an SSE disconnect (`StreamTable.disconnect`), the stream's connection is let go at once (`.gone`), its handle with it, and once `.gone` is sent (`told`) its client's count is one less; a connection not active is not let go again, and a connection waiting for `.gone` is claimed by one sender only (`claim`); and a stream is let in only under `conns_max` and its client's share, and a client under its share is let in whatever other clients hold. proved: `Lanes.Http.Live.StreamTable.undoUpsert_other`, `Lanes.Http.Live.StreamTable.upsertSub_undo_other`, `Lanes.Http.Live.StreamTable.undoUpsert_index`, `Lanes.Http.Live.StreamTable.disconnect_releases`, `Lanes.Http.Live.StreamTable.evict_absent`, `Lanes.Http.Live.StreamTable.told_releases`, `Lanes.Http.Live.StreamTable.claim_once`, `Lanes.Http.Live.StreamTable.room_of_under`, `Lanes.Http.Live.StreamTable.room_share`, for every other connection, the index, disconnect, and admission. not proved: what is taken back on its own handle. tested: `LanesTests/LiveServe.lean`. rests on: "Live routes served"
- A live query is answered on the core's loop by the store (`Db.Store.backend`), through the gate of reads, with its token encrypted there; on PostgreSQL at one host by the core's own connections. tested: `LanesTests/LiveServe.lean`, on the store in memory, and `LanesTests/PostgresLiveStore.lean`, on PostgreSQL at one host. rests on: "Live routes served", "The typed store's driver"
- limit: Watch tokens are encrypted and authenticated with `Auth.box` and bound to the caller's session via `Live.Options.sessionOf` (`Request → Option String`); open streams re-check token expiry and the stateless `sessionOf` identity on each pull (while optional `Http.Router.liveCheckSession` polls database-backed session revocation for `some session` slots), and on public routes where `sessionOf` returns `none`, a token remains a bearer credential until it expires (though its payload is encrypted).
- limit: Live routes emit `lanes-version` and `data-lanes-version` in plaintext (carrying PostgreSQL's snapshot or the in-memory store's commit count), so viewers of a live route can observe that commits occurred elsewhere even when their own visible rows did not change (`Loopback.live_congr` requires equal commit counts, whereas non-live `Loopback.runProgram_read_congr` holds across distinct commit counts).
- limit: A stream is answered when its connection pulls, so a change reaches a client within a tick and a `poll_ms` of its announcement (issue #647).
- limit: A token is at most `token_max` (480 bytes); fine-grained spans past the bound are coarsened to table-level ranges (`Live.coarsen`), and a route whose coarsened token still exceeds `token_max` is not watched. A route the machine refuses to watch is not watched again until its page loads again.
- PostgreSQL answers every operation of the subset as its meaning says, on every column type, and behaves like the model at `SERIALIZABLE`: for transactions open at once, and for a call whose connection is lost. rests on: "Models of external services". differentially tested: `LanesTests/Oracle/Service/Db.lean`, `LanesTests/Oracle/Service/Edges.lean`, `LanesTests/Oracle/Service/Histories.lean`, `LanesTests/Oracle/Service/Faults.lean`, nightly on PostgreSQL 16.16, 17.12 and 18.7 (`oracles/README.md`, "The typed store against PostgreSQL")
- The model orders text as the UTF-8 bytes the driver sends, and bytes as the lists of their bytes, never after bytes they begin. proved: `Lanes.Db.Sql.Value.compare_text`, `Lanes.Db.Sql.Value.compare_bytes`, `Lanes.Db.Sql.Value.compare_bytes_prefix`. rests on: PostgreSQL orders `text COLLATE "C"` in a database encoded in UTF-8, and `bytea`, so; differentially tested: `LanesTests/Oracle/Service/Edges.lean`
- An update that keeps its row's values in a unique index holds no predicate lock on that index at `SERIALIZABLE`, and one that changes them holds a lock on that index alone. An upsert is not relieved so. tested: `LanesTests/PostgresStore.lean`
- At its start an application runs the migrations not yet run, each once even with instances started at once, and refuses to start when the tables it declares, or the sequence its ids come from, differ from the database's. rests on: "The typed store's driver". differentially tested: `LanesTests/AppRun.lean`, `examples/rookery/Tests/Live.lean`, `LanesTests/Oracle/Service/Db.lean`
- An application refuses to start, running no migration, when the text of a recorded migration is not the text whose SHA-256 was recorded for it, and names that migration; every instance decides alike, the decision being a pure function of the table and the files (`Db.Migration.plan`, which every store can use). A migration recorded without a hash, from a table before the hash column or by an instance of an earlier version during a deploy, records the hash of its text at the next start, unchecked. tested: `LanesTests/PostgresMigrations.lean`. rests on: "The typed store's driver"
- limit: The model has a call take effect in an order that follows real time. That PostgreSQL's `SERIALIZABLE` does so is tested, not documented: by 20 chosen interleavings of two or three transactions, which the check refuses at `REPEATABLE READ` for 12, and more weakly by 2,000 generated histories a version.
- limit: Key and index columns are never `NULL`.
- limit: Ids are not in the order of time, and are not dense: each instance holds as many blocks of a sequence as its pool has connections and takes from them in turn, and a call that uses none of its ids leaves a gap. What is newest is said by a time column.
- limit: Inserts at once under ids that belong on one page of the key's index may conflict. Two calls at once are given ids of one block when as many calls as the pool has connections began between them. The first ids of a block belong on the index's last page, with those of the blocks fetched beside it, until the rows under them fill that page, a few hundred keys. A larger block (`Sql.Sequence.block`) makes that share of its ids smaller.
- limit: A key's index filled with these ids is about 1.6 times as large as one filled in the order of the ids, 865 pages against 538 for 196,608 rows on PostgreSQL 17: PostgreSQL splits a full page in half unless it is the index's last.
- limit: A write that would take a key or a unique value already taken does nothing and answers `false`.
- limit: Two transactions that update one row conflict at `SERIALIZABLE`, also when each is a single statement such as an increment: the second fails with a serialization failure once the first commits, and is tried again. Rows inserted, or one writer, relieve a row every request writes.
- limit: A query's transaction is not `DEFERRABLE`: a serialization failure may still roll it back, the driver then tries it again, and it may be one of the transactions whose conflict rolls another back.
- limit: A query's call whose `COMMIT` is lost is answered unknown, as a transaction's is, though it changed nothing.
- limit: The model admits a value of any size. The driver sends at most `message_max` bytes a message (1 MiB), and PostgreSQL refuses a key or index value over a third of a page (about 2,692 bytes that do not compress). A write past either fails and writes nothing (#455).
- limit: What is assumed of PostgreSQL with no test behind it is listed in `Lanes/Services/Postgres/README.md`: durability across a crash or a failover, a server with nothing the schema does not declare, a backend ended inside `COMMIT`, more than three transactions at once.

## SQLite

- SQLite refuses to start, running no migration, when the text of a recorded migration is not the text whose SHA-256 was recorded for it, and names it, by `Db.Migration.plan` as PostgreSQL does. A file whose migrations ran before hashes were recorded gets the column, and the hash of each text as it is, unchecked, at its next start. tested: `LanesTests/Sqlite/Store.lean`. rests on: "SQLite as a store"
- A SQLite `DbM` attempt that sent `BEGIN` ends committed only by an answer of rows to its `COMMIT`, and no stage an attempt reaches waits for a `ROLLBACK` of an attempt that committed. proved: `Lanes.Sqlite.Stage.next_committed`, `Lanes.Sqlite.Stage.next_open`, `Lanes.Sqlite.Stage.begin_open`. rests on: "SQLite's binding"
- An attempt on SQLite whose `COMMIT` was sent is tried again only when SQLite answered the `COMMIT` busy; any other error then is `unknown`. proved: `Lanes.Sqlite.Sql.committed_retried`. rests on: "SQLite"
- A value's parameter decodes as the value of its column. proved: `Lanes.Sqlite.Sql.decode_param`, `Lanes.Sqlite.Sql.decodeRow_param`
- SQLite gives back each kind of value as it was bound: integers at both ends, text with `NUL` and beyond the BMP, bytes, `NULL`. rests on: "SQLite's binding". tested: `LanesTests/Sqlite/Binding.lean`
- Each `Sql.Op`, compiled to SQLite's SQL, answers on SQLite 3.52.0 what `Sql.Op.exec` answers, and leaves the tables `Sql.Op.exec` leaves, on generated calls over every column type, nullable columns, a composite key, a unique index, and a repeating non-unique index. tested: `LanesTests/Sqlite/Sql.lean`. rests on: "SQLite"
- A statement's reply stops past `rows_max` rows or `bytes_max` bytes where its Lean reference says. tested: `LanesTests/Sqlite/Binding.lean`. rests on: "SQLite's binding"
- SQLite's start, on a file (`.durable`) or `:memory:` (`.process`), refuses a schema whose tables differ from the file's in a column's name, type or nullability, in the key, or in an indexed column compared by a collation other than `BINARY`, as PostgreSQL's and the store in memory's refuse theirs. tested: `LanesTests/Sqlite/Store.lean`. rests on: "SQLite as a store"
- SQLite gives no id twice: not to calls of two databases on one file, nor across two lives of a file. tested: `LanesTests/Sqlite/Store.lean`. rests on: "SQLite as a store", "SQLite"
- The runs of the typed store on SQLite, one call at a time and three at once, recorded, are runs the model allows; every answer of a call made alone is the meaning's. differentially tested: `LanesTests/Oracle/Service/Sqlite.lean`, `oracles/sqlite/sqlite.jsonl`. rests on: "SQLite"
- `Sqlite.Database` serves `DbM` calls on loops: an application on a file says `lanes: serving on 2 loops` at its start, and 64 adds at once through two offload threads and its pool, like 32 on `:memory:` with its one connection, each commit once. A call that meets another writer's lock is tried again after its backoff and commits once the lock is let go. tested: `LanesTests/Sqlite/Store.lean`. rests on: "SQLite as a store", "The server on loops"
- On a core's loop a call on SQLite runs off the core's thread. It is answered committed only when it ran to its end and committed, and answered failed, which says it did not take effect, only when it was refused a thread, threw, or ran to its end failed, never while it may still run (past its deadline, or at the stop: `unknown`). proved: `Lanes.Sqlite.Offloaded.classify_committed`, `Lanes.Sqlite.Offloaded.classify_failed`. tested: `LanesTests/Sqlite/Store.lean`, an attempt that waits for a lock past its request's deadline is answered `504`, is tried once, and commits once. rests on: "SQLite as a store"
- limit: On loops SQLite's attempts run on the server's offload threads (`ServerConfig.offloadThreads`; at `0`, the default, started as needed up to `max 4 cores`), shared with routes' work off the core and within `offload_max`, and one writer runs at a time. An attempt that waits for another writer's lock holds its offload thread for up to `busy_ms` (5000 by default), and with one thread every route's work off the core and every attempt of every core waits behind it. An offload thread waits for a connection while every one is held, and one whose attempt's request was answered `504` runs on until the attempt ends. Each attempt has a deadline of its own, so a retry after its request was answered `504` still runs.
- That SQLite as a store keeps `SERIALIZABLE` linearizability. not proved; its runs are checked against the model above.
- limit: A column no index has may be given another collation by a migration and not be refused; `Sql.Op.countBy` explicitly applies `COLLATE BINARY` when grouping and ordering text columns so unindexed non-binary text columns still match `Value.compare` (tested: `LanesTests/Sqlite/Sql.lean`).
- limit: An instance whose start waits more than `busy_ms` for another's migration refuses to start.
- limit: A program that imports `Lanes.Services.Sqlite` compiles SQLite's 9.4 MB amalgamation once on a machine (about 22 s on one core of the machine it was measured on, then served by Lake's artifact cache), and its binary grows by about 1.4 MB.

## Jobs, the outbox and acting once

- Beside an application whose transactions keep every job of the table with its id and work (`Lease.Safe`, from `Queue.Keeps`), every call the lease workers make is for a job of the table, with its work, under one of its runs so far: no effect is sent for a job no transaction committed. This holds in every state of `Check.Service.model`, whatever crashes, fails, is not answered or commits late. proved: `Lanes.Db.Lease.calls_claimed`, `Lanes.Db.Lease.claimedOnly_oncePerRun`, `Lanes.Db.Lease.claimDue_has`, `Lanes.Db.Lease.claimDue_keeps`, `Lanes.Db.Lease.finish_keeps`, `Lanes.Db.Jobs.Queue.claim_keeps`, `Lanes.Db.Jobs.Queue.finishWith_keeps`, `Lanes.Db.Jobs.Queue.claim_has`. rests on: "Models of external services"
- With a receiver that honours idempotency keys (`Outside.Idempotent.Slotted`, which `Outside.Idempotent.server` is), each run of a job takes effect at most once, however often it is attempted: every effect the outside may have had is under a run's key, and no two under one. proved: `Lanes.Db.Lease.claimedOnly_oncePerRun`, `Lanes.Outside.Idempotent.slotted`, `Lanes.Outside.Idempotent.Slotted.read`. rests on: the adapter sends one key for every attempt of a run ("The worker of a jobs table")
- A run's key (`Run.key`) names its run, the job's id and the number of its runs that succeeded: two runs never share a run's key, under one name or under two, a name holding no colon. What is sent over HTTP may be a key the application names instead, which runs of one number share by design (the next line). proved: `Lanes.Db.Jobs.Run.key_inj`, `Lanes.Db.Jobs.Run.key_next_ne`. model-checked: `LanesTests/Lease.lean` (a schedule's second run is under another key, and a run attempted again after a crash is under its own). tested: `LanesTests/Worker.lean` (on PostgreSQL, a schedule's second run)
- Of one table name, two attempts over HTTP under one key are of one run, or of runs of one number whose works name one key: a key the application names holds no colon by its type, and is sent with the run's number after the first run. A key in a call's header that the application does not name is replaced. Two tables given one name share keys, since a run does not name its table. proved: `Lanes.Db.Jobs.Run.sentKey_inj`. rests on: `Jobs.http` sends `Run.sentKey` in its header ("The worker of a jobs table"). tested: `LanesTests/Worker.lean`
- limit: A run's number is an `Int64`: a periodic job fails cleanly (`runs_max`) once its successes reach `2^63 - 1`, so its run number never wraps.
- A worker has at most `batch_max` attempts in flight: a round starts only with none in flight and room left, and claims no more than the room (`Lease.next`). A round that starts has room for at least one job and at most `batch_max`. proved: `Lanes.Db.Lease.next_room`. model-checked: `LanesTests/Lease.lean` (`batches`, and `Lease.next` at `batch_max` and one below)
- Two workers on one table make no two attempts in flight of one job under one lease, so at most one attempt in flight holds the lease its job's pending row has (`Lease.LeasesApart`, `Lease.OneLease`). This holds in every state `Check.Service.model` reaches by runs whose leases stay within `Lease.lease_max` (`Lease.fits`), whatever crashes, fails, is not answered or commits late, under four premises. The application's transactions and the hook `onEnd` keep each row's id, keep rows apart by key and let no lease go back (`Queue.LeaseKeeps`): none deletes a job's row and inserts another under its id. A row written again under its id and key clashes with no row (`Queue.KeyNoClash` and the theorem's `hclash_same`), which a jobs table whose only unique index is its key (`Queue.KeyIndexed`) gives while its keys are distinct. The hook keeps every lease within a bound it was within (`Queue.BoundKeeps`). The table starts with its leases within `lease_max`. proved: `Lanes.Db.Lease.oneLease`, `Lanes.Db.Lease.finish_leaseSafe`, `Lanes.Db.Jobs.Queue.claim_lease_step`, `Lanes.Db.Jobs.Queue.finishWith_lease_step`, `Lanes.Db.Jobs.Queue.KeyIndexed.clash_same`, `Lanes.Db.Jobs.Queue.KeyIndexed.keyNoClash`. model-checked: `LanesTests/Lease.lean` (the exact checks, and `one_lease`, the theorem of the model they run)
- limit: `Lease.lease_max` is `2^63 - 2 - Scan.limit_max`, 9223372036854765806. A row's lease rises by one at each claim, each finish recorded and a cancel, and a round raises it at most once for each of the `Scan.limit_max` ids of its listing, so a lease within `lease_max` never passes `Int64.maxValue`. A job stays within it for its first 4.6 × 10^18 claims: at one claim of that job each millisecond, 146 million years. Past it an `Int64` lease wraps and two attempts can hold one lease: `Lease.OneLease` is false of such runs, and proved of none.
- Every job a round claims is under a lease past the one its row had before the round, no two jobs of one round are one job under one lease, and no claim, finish or transaction of such an application takes a lease back. So no two claims of one job are under one lease, in flight or ended, while the leases stay within `lease_max`. proved: `Lanes.Db.Lease.claimDue_leases`, `Lanes.Db.Lease.claimEach_leases`. not proved: as one theorem over a run's whole history of claims: `Check.Service.model` keeps no record of an attempt that ended, so `Lease.oneLease` is of the attempts in flight and `claimDue_leases` of each round.
- A job recorded done had the call of its run answered (`Lease.DoneAnswered`), in every state of `Check.Service.model`, also when the finish was not answered and commits late. The table starts with no job done, the application's transactions and the hook `onEnd` keep every job of the table (`Queue.Keeps`) and record none done (`Queue.KeepsDone`), and the outside records each answer the worker's `classify` reads as `ok` (`Lease.Records`): `Outside.Idempotent.server` records every answer that is not a refusal of a repeat. proved: `Lanes.Db.Lease.doneAnswered`, `Lanes.Db.Lease.records`, `Lanes.Db.Lease.Records.read`, `Lanes.Db.Lease.finish_done`, `Lanes.Db.Lease.claimDue_keepsDone`, `Lanes.Db.Jobs.Queue.finishWith_done`, `Lanes.Db.Jobs.Queue.claim_keepsDone`. model-checked: `LanesTests/Lease.lean` (the exact checks, and `done_answered`, the theorem of the model they run). rests on: "Models of external services"
- limit: A `classify` that reads a refusal of a repeat as `ok` records a job done with no answer recorded for its run. `Lease.doneAnswered` takes that it does not as a premise (`Lease.Records`). No type rules it out: which answers of a service refuse a repeat is a fact about that service, which the worker learns only from the application's adapter, so a reply tagged as a refusal before `classify` sees it would be tagged by that adapter and the premise would be of the tag. An application gives the premise from what its `classify` reads as `ok` (`Lease.records`, `Lease.Records.read`).
- A finish that met a serialization conflict or a store that could not serve, or whose `COMMIT` went unanswered, is sent again, `finish_retries_max` times; one the store refused or rejected, or a hook aborted, is not (`Lease.again`). When `finishWith` counts under the attempt's lease with a typed outside answer `some a`, `Lease.finish` runs `onAnswer` in the same `SERIALIZABLE` transaction (covered by `App.Worker.Preserves`); when `finishWith` returns `false` on a stale lease, `onAnswer` is skipped (`Lease.finish_uncounted`). A second record of one that committed changes nothing, whatever its verdict and hooks, when the first's hooks keep the leases from going back (`Queue.LeaseKeeps`): the row's lease is past the attempt's. A finish abandoned, or aborted by `onEnd` or `onAnswer`, leaves the job leased, and it is due again when the lease runs out. A fact of the database that every claim, every record and `onAnswer` keep, both worker transactions keep (`Lease.wp_cmdHandler`, from `Lease.wp_claimDue` and `Lease.wp_finish`), so an application's proof about its worker states those three and walks neither the round nor the finish. A fact that keeps the table's ids well, and that holds after the table's row at one id is written again under that id with the job it held after a claim or a finish (`Job.Same`) or no job where it held none (`Queue.Reworked`), after `onEnd` and after `onAnswer`, both worker transactions keep (`Lease.wp_cmdHandler_reworked`, from `Queue.wp_claim_reworked` and `Queue.wp_finishWith_reworked`). proved: `Lanes.Db.Jobs.Queue.finishWith_once`, `Lanes.Db.Lease.finish_uncounted`, `Lanes.Db.Lease.wp_claimEach`, `Lanes.Db.Lease.wp_claimDue`, `Lanes.Db.Lease.wp_finish`, `Lanes.Db.Lease.wp_cmdHandler`, `Lanes.Db.Jobs.Queue.wp_claim_reworked`, `Lanes.Db.Jobs.Queue.wp_finishWith_reworked`, `Lanes.Db.Lease.wp_cmdHandler_reworked`. model-checked: `LanesTests/Lease.lean` (`finishing`). tested: `LanesTests/Lease.lean` (`worker_creates_none`), `LanesTests/Worker.lean` (each outcome of a finish, stale-lease fencing and atomic rollback of `onAnswer`, and a worker on the store in memory whose first finish meets a serialization conflict)
- Every claim, finish and cancel that ends a job tells the hook `onEnd` how it ended, in the transaction that writes the row, and a write that leaves the row pending tells it nothing. The endings are `Ending.done`, `Ending.failed` (a fatal verdict, a retry with no attempts left, a claim with the attempts spent, a schedule whose runs reached the limit), `Ending.cancelled`, and `Ending.unreadable` (a due row whose payload does not read). A hook that aborts rolls the ending back. proved: `Lanes.Db.Jobs.Queue.claim_ends`, `Lanes.Db.Jobs.Queue.finishWith_ends`, `Lanes.Db.Jobs.Queue.cancel_ends`, `Lanes.Db.Jobs.Queue.claim_exhausts`, `Lanes.Db.Jobs.Queue.finishWith_tells`, `Lanes.Db.Jobs.Queue.cancel_tells`, `Lanes.Db.Jobs.Queue.claim_deadLetters_poison`, `Lanes.Db.Jobs.Queue.finishWith_abort`. tested: `LanesTests/Worker.lean` (each ending, and the writes that tell nothing)
- limit: A lease worker's `Lease.Config` holds a proof that `attempt_ms < lease_ms`, so a configuration whose attempt outlasts its lease does not build; the finish's time is not counted. A lease that runs out before the finish lets a second attempt of the job start while the first is in flight; the first's finish then finds another lease and records nothing, and the key makes the second call take no effect. An attempt's deadline is `attempt_ms` whenever it starts: the lease fences it, not a budget shrunk by the time since the claim. tested: `LanesTests/Worker.lean` (a configuration with a shorter lease does not elaborate)
- limit: A lease is written and judged by each claimer's own clock: a claim at `now_ms` leases until `now_ms + lease_ms` and takes a job due by its own `now_ms`. The clocks of the instances that work one table must differ by less than `lease_ms` less the longest attempt, or an instance whose clock is ahead claims a job another is still attempting. The key makes the second take no effect. `Check.Service.model` has one clock for every claimer, so its checks do not reach this.
- limit: An attempt counts at its claim: a worker that dies between a claim and the attempt spends one, and so does a claim that is not answered and commits. With `attempts_max := 1` such a job fails with no attempt made.
- limit: A worker keeps nothing between steps but the table's rows. A crash, a stop, or an attempt whose finish is not recorded leaves the job leased, and it is due again when the lease runs out.
- `DbM` jobs queue and idempotency keys (`Lanes/Db/Jobs.lean`, `Lanes/Db/Idempotency.lean`): `Queue.enqueueWithId` and `Queue.enqueue` add the job, answer the job that holds the key, or abort with `onErr` of a `Queue.EnqueueError`: `.noHeadroom` for a row that leaves no room for a failure note, `.idTaken` for a row the table does not take while no job holds its key; an enqueue at a free id of a row that fits and clashes with no row commits the job added (`Queue.wpTotal_enqueueWithId`), where a row fits when its bytes leave 800 below `Table.rowBytes_max` (`Queue.fitsHeadroom_iff`); `Queue.enqueueWithId` only grows the table, by a pending job under lease 0 at a free id under a key no other row has (`Queue.Grew`, `Queue.wp_enqueueWithId_grew`), and a transaction that only grows it keeps its ids, its keys apart, every lease and its bound, every job, and records no job done (`Queue.LeaseKeeps.of_grew`, `Queue.BoundKeeps.of_grew`, `Queue.Keeps.of_grew`, `Queue.KeepsDone.of_grew`); `Queue.claim` dead-letters unreadable poison-pill payloads, rejects stale/not-due claims without mutation, bounds attempts (`spent_zero_attempts_false`), and clamps leases via saturating `Config.addMsSat` (`addMsSat_ge`, `claimed_no_wrap`, `finished_no_wrap`); `Queue.finishWith` rolls back atomically when its `onEnd` hook aborts; `Queue.finishWith` counts each lease at most once; `Queue.pruneTerminalBefore` keeps all `.pending` jobs; `IdempotencyKeys.once` replays identical `(key, requestHash)` without re-running `body` and aborts on mismatched `requestHash`, and commits on a free key, recording the answer, when its body commits leaving the key free and an entry that clashes with no stored one (`IdempotencyKeys.wpTotal_once`, `wpTotalFresh_once` under an assumption on drawn ids; a body that records the key itself makes `once` abort), and a repeat commits the recorded answer (`wpTotal_once_replay`); in weakest-precondition form, a run that commits records its answer under the key (`wp_once_recorded`), after which a run of the same request commits that answer and changes nothing (`wpTotal_once_recorded`) and a run of another aborts with its `onMismatch` (`wpResult_once_mismatch`); `IdempotencyKeys.pruneBefore` preserves recent keys. proved: `Lanes.Db.Jobs.Queue.wpResult_enqueueWithId`, `Lanes.Db.Jobs.Queue.wpResult_enqueue`, `Lanes.Db.Jobs.Queue.wpTotal_enqueueWithId`, `Lanes.Db.Jobs.Queue.fitsHeadroom_iff`, `Lanes.Db.Jobs.Queue.wp_enqueueWithId_grew`, `Lanes.Db.Jobs.Queue.LeaseKeeps.of_grew`, `Lanes.Db.Jobs.Queue.BoundKeeps.of_grew`, `Lanes.Db.Jobs.Queue.Keeps.of_grew`, `Lanes.Db.Jobs.Queue.KeepsDone.of_grew`, `Lanes.Db.Jobs.Queue.addMsSat_ge`, `Lanes.Db.Jobs.Queue.spent_zero_attempts_false`, `Lanes.Db.Jobs.Queue.claimed_no_wrap`, `Lanes.Db.Jobs.Queue.finished_no_wrap`, `Lanes.Db.Jobs.Queue.claim_deadLetters_poison`, `Lanes.Db.Jobs.Queue.claim_stale`, `Lanes.Db.Jobs.Queue.claim_leases_no_wrap`, `Lanes.Db.Jobs.Queue.finishWith_abort`, `Lanes.Db.Jobs.Queue.finishWith_once`, `Lanes.Db.Jobs.Queue.pruneTerminalBefore_preserves_pending`, `Lanes.Db.IdempotencyKeys.once_replay`, `Lanes.Db.IdempotencyKeys.once_mismatch`, `Lanes.Db.IdempotencyKeys.wpTotal_check`, `Lanes.Db.IdempotencyKeys.wpTotal_record`, `Lanes.Db.IdempotencyKeys.wpTotalFresh_once`, `Lanes.Db.IdempotencyKeys.wpTotal_once`, `Lanes.Db.IdempotencyKeys.wpTotal_once_replay`, `Lanes.Db.IdempotencyKeys.wp_once_recorded`, `Lanes.Db.IdempotencyKeys.wpTotal_once_recorded`, `Lanes.Db.IdempotencyKeys.wpResult_once_mismatch`, `Lanes.Db.IdempotencyKeys.pruneBefore_preserves_recent`. tested: `LanesTests/DbM.lean`
- `Db.Pruner.start` (`Lanes/Db/IO/Prune.lean`) periodically runs `PruneTask.jobs` (`Queue.pruneTerminalBefore`) and `PruneTask.keys` (`IdempotencyKeys.pruneBefore`) as crash-only `SERIALIZABLE` transactions with explicit `interval_ms` and `retention_ms` (`docs/DEPLOY.md`, "Finished jobs and idempotency keys are pruned periodically"); `examples/payments/Shop/Domain.lean` declares a `PruneTask.keys` (`Shop.pruneTasks`). tested: `LanesTests/MemoryStore.lean`. rests on: "Serving with a store"
- `Auth.Rows` on `DbM` (`Lanes/Web/Auth/Rows.lean`): closing a session via `Sessions.close` makes both `accepts` and `holder` return `none` without mutation, and `Failures.failed` keeps every account's row `Auth.Attempts.Bounded`. proved: `Lanes.Auth.Rows.Sessions.close_refuses`, `Lanes.Auth.Rows.Failures.failed_bounded`. tested: `LanesTests/DbM.lean`, `LanesTests/Auth.lean`
- A pending job is in time done, failed or cancelled (`Lease.finishes`), in every fair run of `Check.Service.model`. model-checked: `LanesTests/Lease.lean`, with `Check.live` on two workers and one job with a crash and an unanswered store call, every answer of the outside, and a negative check that a store which fails for ever starves the job. not proved.
- The fairness `Lease.finishes` assumes is `Service.fairness`, weak fairness of three things: a round that may start does (one starts while a job is due and the worker has room), a task in flight that can take a step takes one, and the clock moves to the next time a pending job is due. A step it owes a task may be a fault. It assumes further that the faults are finitely many (`Service.Faults`: crashes, store calls failed or not answered, attempts not answered), that the outside offers an answer to every call in flight (the model's `answers` is never empty), and that every claimer reads one clock. It owes no crash, no late commit of a transaction not answered and no event of the outside.
- limit: The lease worker's checks cover two workers and at most three jobs, with no concurrent application writes; they establish no order among jobs and no real-time latency bound.
- PostgreSQL `FOR UPDATE SKIP LOCKED` job claiming (`Store.claimDue`, `Postgres.Database.claimSkipLocked`, `Postgres.Sql.claimSkipLockedStmt`, `Postgres.Sql.decodeClaimSkipLockedRows`, wired into `App.start` workers when the jobs table is not in `liveTables`): unspent pending due rows (`0 ≤ attempts < attemptsLimit` and `lease < Int64.maxValue`) are locked and leased in a single prepared autocommit `READ COMMITTED` `WITH picked AS (... FOR UPDATE SKIP LOCKED) UPDATE ... RETURNING` statement, eliminating `SERIALIZABLE` (`40001`) claim conflicts across concurrent claimers and enqueuers. Because `Config.leaseRaw` updates only fixed-width integer columns (`attempts`, `lease`, `due_ms`), it agrees with `Config.claimed` on every decodable unspent row, preserves row wire-byte size (`admits`), and satisfies `Queue.Reworked`. Filtering out held rows before `LIMIT` (`Queue.dueSkipRows`) selects a later eligible due row past arbitrarily many earlier held rows, and skipping any set of currently row-locked ids (`Queue.listDueSkip`, `Lease.claimDueSkip`) preserves `Queue.Keeps`, `Queue.Has`, `Queue.KeepsDone`, and never claims a held row; under `Queue.KeyNoClash`, `Queue.LeaseBound Lease.lease_max`, and hooks satisfying `Queue.LeaseKeeps` and `Queue.BoundKeeps`, `claimDueSkip_leases` preserves `Lease.Leased`, strict lease advancement, and pairwise `Lease.LeaseApart` (`OneLease`). Spent due rows (`attempts < 0` or `attempts ≥ attemptsLimit`) and rows at `lease = Int64.maxValue` (outside `LeaseBound Lease.lease_max`, routed to avoid PostgreSQL `22003` `bigint` overflow and match Lean's wrapping `Int64` arithmetic) are left untouched in `READ COMMITTED` and routed to `SERIALIZABLE` `Lease.claimEach`, with any newly-leased jobs appended to the returned batch, fallback errors preserved when no hot-path leases committed, and `onEnd` running inside `SERIALIZABLE`. Unreadable poison-pill rows have their `attempts`/`lease`/`due_ms` updated in the `READ COMMITTED` step (which preserves `Queue.Reworked` via `decodeJobRow_leaseRaw_none` and `leaseRaw_reworked` even if a crash occurs before dead-lettering) and are then dead-lettered in `SERIALIZABLE` via lease-fenced `Queue.deadLetterUnreadable` (which skips any concurrently repaired or re-leased row) so `onEnd` runs inside `SERIALIZABLE`. proved: `Lanes.Db.Jobs.Queue.spentRaw_eq_spent`, `Lanes.Db.Jobs.Queue.decodeJobRow_leaseRaw`, `Lanes.Db.Jobs.Queue.decodeJobRow_leaseRaw_none`, `Lanes.Db.Jobs.Queue.leaseRaw_rowBytes_eq`, `Lanes.Db.Jobs.Queue.leaseRaw_reworked`, `Lanes.Db.Jobs.Queue.listDueSkip_run`, `Lanes.Db.Jobs.Queue.listDueSkip_keeps`, `Lanes.Db.Jobs.Queue.dueSkipRows_length_le`, `Lanes.Db.Jobs.Queue.dueSkipRows_skips_held`, `Lanes.Db.Jobs.Queue.dueSkipRows_nonempty_of_unheld`, `Lanes.Db.Jobs.Queue.dueSkipRows_selects_after_held`, `Lanes.Db.Jobs.Queue.deadLetterUnreadable_keeps`, `Lanes.Db.Jobs.Queue.deadLetterUnreadable_skips_readable`, `Lanes.Db.Lease.wp_claimDueSkip`, `Lanes.Db.Lease.wp_claimDueSkip_reworked`, `Lanes.Db.Lease.claimDueSkip_keeps`, `Lanes.Db.Lease.claimDueSkip_has`, `Lanes.Db.Lease.claimDueSkip_run`, `Lanes.Db.Lease.claimDueSkip_leases`, `Lanes.Db.Lease.claimDueSkip_keepsDone`, `Lanes.Db.Lease.claimDueSkip_skips_held`, `Lanes.Postgres.Sql.claimSkipLockedStmt_prepare`, `Lanes.Postgres.Sql.decodeClaimSkipLockedRows_empty`, `Lanes.Postgres.Sql.claimSkipLockedAttempt_retried`. tested: `LanesTests/Contention.lean` (4 and 8 concurrent claimers on PostgreSQL 16 with zero claim conflicts, plus spent-job, poison-pill `onEnd`, and `lease = Int64.maxValue` fallback)
- limit: Under `Store.claimDue` on PostgreSQL, the hot-path lease update runs in `READ COMMITTED` with `FOR UPDATE SKIP LOCKED` on the single jobs table (not `SERIALIZABLE`), so cross-table `SERIALIZABLE` predicate locks that depend on `claim` not concurrently advancing `attempts`/`lease`/`due_ms` are not enforced; single-row exclusivity (`OneLease`) relies on PostgreSQL's `FOR UPDATE` row lock and `READ COMMITTED` predicate re-evaluation, and jobs tables in `liveTables` fall back to `SERIALIZABLE` `Lease.claimDue` so commit announcements remain atomic. Under `SERIALIZABLE` `Lease.claimDue` (or on `finish` and `enqueue` whose keys are neighbours), workers on one table can still roll back some of each other's transactions due to PostgreSQL page-level `SIREAD` locks; the conflicts for each job claimed, with 1, 2, 4 and 8 claimers, are measured in `LanesTests/Contention.lean` (from `LanesTests/Bounds.lean`).
- limit: Enqueues at once whose keys are neighbours in order may roll each other back: each reads that its key is free on the page of the key's index where its neighbour inserts. Keys far apart in order do not.
- limit: On a table PostgreSQL has no statistics for, a listing may read every job due, not only its limit. It is read only and a claim reads one job by its id, so it rolls back no claim.
- The lease worker (`Lanes/Db/Lease.lean`) is tasks with no state between them but the table's rows: a round claims the due jobs in one transaction (`Lease.claimDue`), and each attempt calls under the job's `Run` and records its verdict if the row still has its lease (`Lease.finish`). `Lanes/Web/IO/Jobs.lean` performs their steps. In `Check.Service.model`, with two workers on one table, a crash, an unanswered store call that commits late or never and an unanswered attempt, `Lease.OneLease`, `Lease.LeasesApart`, `Lease.ClaimedOnly`, `Lease.OncePerRun` and `Lease.DoneAnswered` hold, for a job that runs once and for a schedule. Each check is exact and reaches its witnesses: a lease that runs out while its attempt is in flight, a second call under the first one's key, a claim that commits late, attempts used with no call made, a finish sent again, a finish abandoned, and a schedule's second run. model-checked: `LanesTests/Lease.lean`. rests on: "The worker of a jobs table"
- A worker's tasks keep every invariant its claim and its finish preserve. proved: `Lanes.Db.Lease.program_preserves`

## The checker

- A complete PASS of `Check.search` means each `always` property holds in every reachable state of the model within its bounds, directly as a `Lanes.Model.Spec.Invariant` over `Machine.constrainedSpec`. proved: `Lanes.Check.search_sound`, `Lanes.Check.search_sound_of_lawful`, `Lanes.Check.search_ok_spec_invariant`
- An invariant written once (`Db.Invariant`) is what both checks test: the `always` property it makes (`Db.Invariant.always`) holds of a state exactly when the invariant holds of what the property reads of it, and the database search (`Find.Db`) takes the invariant itself. proved: `Lanes.Db.Invariant.always_holds`
- A report is `ok` exactly when it records no failure, a complete search and no fingerprinting; that the search records them rightly is the theorems above. proved: `Lanes.Check.Report.ok_iff`, `Lanes.Check.Report.passed_iff`, `Lanes.Check.Report.exitCode_eq_zero_iff`
- A test program exits 0 iff every result passed or was skipped (none failed or was bounded), 1 iff any failed, and 2 iff none failed and some check was bounded (`Testing.exitCode`). proved: `Lanes.Testing.exitCode_eq_zero_iff`, `Lanes.Testing.exitCode_eq_one_iff`, `Lanes.Testing.exitCode_eq_two_iff`
- A reported violation is a real run of the semantics, also from the random model fuzzer (`fuzzModel`) and weighted/swarm deterministic simulation (`Check.dstWithRole`, `Check.dstWithPolicy`), including after trace shrinking (`Check.shrinkTrace`), whose passes are not exhaustive; every witness `fuzzModel` or `dstWithRole` marks reached is likewise genuinely reachable in `Machine.toSpec`. proved: `Lanes.Check.search_violated`, `Lanes.Check.search_violated_spec`, `Lanes.Check.fuzzModel_failure_valid`, `Lanes.Check.fuzzModel_reached_sound`, `Lanes.Check.shrinkTrace_sound`, `Lanes.Check.dstWithRole_sound_spec`, `Lanes.Check.dstWithPolicy_sound_spec`
- A lasso the liveness search reports is an infinite run of the model, weakly fair to each obligation as `Lanes.Model.FairRun` is, in which a state where `p` holds is never followed by one where `q` does, for any equivalence relation `==` on states respected by transitions, fairness and the property (and in particular when `==` is equality). proved: `Lanes.Check.Lasso.check_sound`, `Lanes.Check.Lasso.check_sound_of_respects`, `Lanes.Check.live_starved`, `Lanes.Check.live_starved_sound`, `Lanes.Check.live_starved_spec_fair`
- A complete PASS of the liveness search means no constrained fair run of the instance leaves a leads-to waiting forever, for any equivalence relation `==` respected by transitions, fairness, the constraint and the properties (and in particular when `==` is equality), directly as `Lanes.Model.LeadsTo` over `Machine.constrainedSpec` and `Lanes.Model.FairRun`. proved: `Lanes.Check.live_sound`, `Lanes.Check.live_sound_of_lawful`, `Lanes.Check.live_ok_spec_fair`
- limit: The liveness search takes weak fairness (`Lanes.Model.FairRun`): an obligation due only now and then need not be taken, so a lasso may be one a strongly fair scheduler would not run.
- limit: An obligation whose step the constraint drops counts as never taken, so a cycle that leaves it owed is not reported.
- limit: A PASS is sound only when `==` on states is respected by the model, constraint, fairness and properties (in particular, when `==` is equality).
- limit: A bounded or DST/fuzzed pass is not a complete one. A pass finds bugs; a claim rests on a theorem.
- `Check.Service.model` (`Lanes/Check/Service.lean`) is a service as a transition system for `Check.search`, `Check.live` and `Check.dstWithRole`: tasks (`Db.Workflow` / `Service.Program`: queries, live queries, transactions, outside calls, and `RandomOp.bytes` draws stepped via `Service.RandomMode.stream` or nondeterministic `Service.RandomMode.branch`) take their steps in any order over one database and one outside service; a live query is answered with the count of commits as its version, which counts a commit whose run reaches a write or that announces a change, and the spans the store's own tracked run (`Db.Memory.runDbMTracked`) reads from the raw tables the application gives; a task crashes between steps, the whole process `restarts` (dropping in-flight tasks while keeping durable rows), or PostgreSQL `dbCrashes` (clearing `unlogged` tables via `DbState.clearUnlogged` and refining `Semantics.Step.crash`); a store call fails or is not answered, and an unanswered transaction commits late or never; the outside has events; the clock moves, and clock-aware `Setup.runProgram` / `Service.Scenario` stamps requests with `Request.arrived_ms` at the model's current clock. `Service.Routes.decide` and `Service.Routes.decideProgram` make a task of a request as a `Router` decides it, folding `Db.Workflow.Of.fold` (shared with `Http.Loopback` and `Db.Worker`, while `Serving.run` steps `Db.Workflow.Of.step` one ask at a time on the core loop), and `Service.ofApp` builds the model directly from a pure `App.Writes` (`writes.commands`, `writes.workers`, and `writes.prunes`), `Router`, and optional `Service.Scenario`. If every transaction a task can issue at any clock preserves `I` (`DbM.Preserves`) and `I` survives `DbState.clearUnlogged`, `I` holds of the database in every reachable state (across every possible `OffloadOp.randomBytes` draw and `.call` reply), and a route's task with no outside calls issues only its application's commands. Where every transaction is a command of a handler, the model refines `DbM.Semantics.spec` (`Service.refines_storeAt`, `Service.refines_store`): each step leaves the database as it was, crashes `unlogged` tables, or is a command sent, committed and answered, so what `Semantics.invariant` gives holds of every state. A proof given task by task (`Service.Tasks`: of the world, of each task in flight, of each two, and of each transaction that may commit, now or late, given the database and the outside) holds of every state, or of every state reached by runs whose databases fit a bound the proof names (`Tasks.fits`). proved: `Lanes.Check.Service.invariant`, `Lanes.Check.Service.invariantAt`, `Lanes.Check.Service.invariantProgram`, `Lanes.Db.Workflow.Of.fold_step`, `Lanes.Db.Workflow.Of.fold_bind`, `Lanes.Check.Service.Handler.preserves_of_cmd`, `Lanes.Check.Service.Routes.task_preserves`, `Lanes.Check.Service.Routes.program_preserves`, `Lanes.Check.Service.Routes.task_noCalls`, `Lanes.Check.Service.refines_store`, `Lanes.Check.Service.refines_storeAt`, `Lanes.Check.Service.invariant_of_store`, `Lanes.Check.Service.Tasks.invariant`. model-checked: `LanesTests/Service.lean` (a route that reads then writes loses an update; every fault is taken; `RandomMode.branch` catches token collisions missed by a distinct stream)
- `Check.Service.model` is bounded in its tasks and its faults. Where a finished task starts at most one, the tasks still to start are among those the application starts with, and with the tasks in flight they are at most `tasks_max` more (`Service.Within`), in every reachable state; an application that starts with none has at most `tasks_max` in flight. An event is taken when its tasks leave at most `tasks_max` in flight, what fairness owes a start is what a start step starts, and the clock moves only to a later time the application gives. No step adds to what the faults can still take (`Service.owed`: two for each fault left, one for each transaction that may yet commit late) and every fault step takes from it, so a run has at most `owed` of its first state fault steps. proved: `Lanes.Check.Service.within`, `Lanes.Check.Service.tasks_le`, `Lanes.Check.Service.next_owed`, `Lanes.Check.Service.startable_iff`, `Lanes.Check.Service.eventSteps_fits`, `Lanes.Check.Service.tickSteps_iff`, `Lanes.Check.Service.Routes.serving_mint`. model-checked: `LanesTests/Service.lean` (a task that starts again at `tasks_max`; a transaction that writes nothing, started again without end, in a complete search)
- A commit `Check.Service.model` does not count left the database as it was: its run reached no write, and it announces nothing. So a version names one database, and a transaction that only reads adds no state. proved: `Lanes.Check.Service.run_of_not_wrote`, `Lanes.Check.Service.commit_store`. model-checked: `LanesTests/Service.lean`, `LanesTests/Lease.lean`
- `Check.Service.Live.model` (`Lanes/Check/ServiceLive.lean`) is `Check.Service.model` with its live routes. The store numbers each commit and announces the changes its tracked run gives of a commit to a live table. Each instance's machine (`Db.Live.step` with the server's footprint, `Http.Live.footprint`) hears them in order, ticks at once as the machine's thread does, and keeps what it tells for each stream's pull (`Live.Pending`). A subscriber fetches its route through the router, takes a response no older than the one it shows (`Db.Live.accepts`), watches under the token of the response it shows, which its instance verifies as the server does (`Live.Shell.verifySubWatches`), and fetches again when told or when its stream opens again. A route's token is the one the server mints (`Live.Shell.mint`, `Service.Routes.serving`). Its faults are finitely many: a stream cut, an instance started again, an announcement its listener is told it lost, one dropped with nothing to say so, and re-checks. A step of it is a step of the service or leaves the service as it was, so every invariant of `Check.Service.model` holds of it. A subscriber shows what it showed or a response at a version at least the one it showed. Every live query a task was answered, which is every live query of a route through `Routes.decide`, read the database the store held at the version it was given, and each subscriber shows what its route's program answers to live queries that each did. proved: `Lanes.Check.Service.Live.base_step`, `Lanes.Check.Service.Live.invariant_of_served`, `Lanes.Check.Service.Live.shown_forward`, `Lanes.Check.Service.Live.recorded`, `Lanes.Check.Service.next_stepped`. model-checked: `examples/chat/Tests/Service.lean`
- limit: In `Check.Service.Live.model` a subscriber is a model of `Lanes/Web/IO/live.js` that shows one route and sends no `lanes-watching`, so it watches again after every fetch it takes. The instance runs the list machine, which the indexed one refines (`Lanes.Db.Live.Indexed.step_refines`). The stream table is not in it (`Live.StreamTable`: handles, the subscription cookie, leases, sessions, `inbox_max`), nor a token's expiry: these are tested (`LanesTests/LiveServe.lean`). The store is one that numbers every commit whose run reaches a write, also one that changed no row, and announces in commit order; the store in memory numbers the commits it announces, and PostgreSQL's versions are snapshots (`LanesTests/LiveStore.lean`, `LanesTests/PostgresLiveStore.lean`).
- limit: `Check.Service.model` gives each transaction the model's clock (which `Service.Scenario` advances across `ticks` and stamps onto `Request.arrived_ms`) and consecutive fresh ids, and a route no rate limit; its faults are finitely many (`Service.Faults`).

## The proof layer

- limit: A spec's deadlines pass as visible steps. How long a deadline lasts is not modelled.
- limit: Liveness theorems are about fair runs of the semantics. "Eventually" carries no bound.
- limit: No liveness holds across a process restart. A leads-to holds only from a position after which the process does not restart, and nothing obliges a run to stop restarting.

## Data and the standard library

- A type `lanes_data` derives JSON for reads back what it writes, and is never `null`, by construction. proved: `Lanes.Json.Codec.object`, `Lanes.Json.Codec.ofAlts`
- The JSON parser accepts exactly RFC 8259's grammar within its limits, and reads back what the printers write. proved: `Lanes.Json.parse_iff`, `Lanes.Json.parse_compress`
- Base64, Base32 and CSV read back as written, within their limits, and agree with Go's standard library on generated cases but for the differences `oracles/README.md` lists. proved: `Lanes.Base64.decode_eq_some_iff`, `Lanes.Base32.decode_eq_some_iff`, `Lanes.Csv.parse_write`
- DER is read exactly when it is what the writer writes for a tree within the limits of bytes and of depth, which are below 2^32 bytes; an INTEGER of at most `Der.maxIntegerBytes` bytes, an OBJECT IDENTIFIER of at most `Der.maxOidBytes`, a BIT STRING, a BOOLEAN, a UTCTime of 1950 to 2049 and a GeneralizedTime of the years 0 to 9999 are each read exactly from the node their writer gives; and it agrees with Go's `encoding/asn1` on generated cases but for the differences `oracles/README.md` lists. proved: `Lanes.Der.read?_eq_some_iff`, `Lanes.Der.read?_encode`, `Lanes.Der.int?_eq_some_iff`, `Lanes.Der.bits?_eq_some_iff`, `Lanes.Der.bool?_eq_some_iff`, `Lanes.Der.oid?_oid`, `Lanes.Der.oid_of_oid?`, `Lanes.Der.utcTime?_utcTime`, `Lanes.Der.utcTime_of_utcTime?`, `Lanes.Der.generalizedTime?_generalizedTime`, `Lanes.Der.generalizedTime_of_generalizedTime?`. differentially tested: `LanesTests/Oracle/Der.lean`
- limit: DER is read with one tag byte, so no tag number past 30, and a time in whole seconds and UTC, as RFC 5280 writes it.
- limit: DER is read through a list of its bytes, about 24 bytes of memory for each, within `Der.Limits.maxBytes`, 1 MiB unless given.
- `Der.read?` reads 1 MiB of elements beside one another, of INTEGERs of the limit of 2,049 bytes and of OBJECT IDENTIFIERs of the limit of 64 bytes within 10 s each, and 500,000 elements beside one another on the stack of a module's initialisation; `Der.int?` and `Der.oid?` refuse a content of 1 MiB within 1 s. Measured on a loaded machine: 0.2 s, 0.7 s and 0.9 s for each 1 MiB, 41 ms for the refusals. differentially tested: `LanesTests/Oracle/Der.lean`
- limit: `Der.int?` reads an INTEGER of at most 2,049 bytes and `Der.oid?` an OBJECT IDENTIFIER of at most 64, and neither bound can be raised: past them the arithmetic on one number takes time that grows with the square of its length.
- limit: `Der.write` uses stack for each element beside another.
- RFC 3339 and HTTP dates, IP addresses and CIDR prefixes, URI references and media types read back as printed, as in Go's standard library on generated cases. proved: `Lanes.TimeFormat.parseRfc3339_print`, `Lanes.TimeFormat.parseHttpDate_print`, `Lanes.Ip.parse_print`, `Lanes.Ip.Prefix.parse_print`, `Lanes.Url.parse_print`, `Lanes.MediaType.parse_format`
- A token bucket whose `period_ms` is above zero allows at most `burst + rate · w` in a window of `w`, of requests in the order of their times, and a table of buckets holds at most `keys_max`. proved: `Lanes.RateLimit.allowed_le`, `Lanes.RateLimit.Table.size_allow_le`
- A log record renders as one line of JSON with no control character, whatever it holds. proved: `Lanes.Log.render_oneLine`. rests on: "Writing log lines"
- The `multipart/form-data` parser refuses a body over its limits, and agrees with Go's `mime/multipart` on generated and edited inputs, but where Go is laxer. proved: `Lanes.Multipart.parse_tooLarge`. differentially tested: `LanesTests/Oracle/Multipart.lean`
- limit: A recursive type has no derived JSON: a codec is a value, and `lanes_data` cannot define one that refers to itself.
- limit: A table's columns are 64-bit: `Int` and `Nat` have no column, since a value that does not fit would not read back.
- limit: IPv6 zones (`fe80::1%eth0`) are refused, also in URLs, and a leap second (`23:59:60`) is not a time.
- limit: A multipart body is read whole, bounded by `ServerConfig.body_max`.
- limit: A part's header lines are read as RFC 5322 has them now: no folding, names that are tokens, values in UTF-8.

## Bound C

- `Bytes.same a b` holds exactly when `a = b`, of the Lean reference. proved: `Lanes.Bytes.same_iff`. rests on: "The C"
- Bound C computes what its Lean reference computes, on the references and published vectors. rests on: "The C". tested: `LanesTests/Crypto.lean`
- ChaCha20-Poly1305 decrypts what it encrypted under the same key, nonce and associated data, and what it encrypts is 16 bytes longer, of the Lean reference. proved: `Lanes.Aead.decrypt_encrypt`, `Lanes.Aead.size_encrypt`. rests on: "Authenticated encryption"
- AES-256-GCM and ChaCha20-Poly1305 encrypt and decrypt as the GCM specification's and RFC 8439's vectors and Project Wycheproof's say, and decrypt nothing whose key, nonce, associated data, ciphertext or tag was changed, on generated inputs. rests on: "Authenticated encryption". tested: `LanesTests/Aead.lean`, `LanesTests/Wycheproof.lean`
- HKDF gives as many bytes as asked, up to 8160, from a pseudorandom key of at least 32, and computes RFC 5869's test cases and Wycheproof's. It is Lean over the bound HMAC-SHA-256. proved: `Lanes.Hkdf.size_expand`. rests on: "The C". tested: `LanesTests/Hkdf.lean`, `LanesTests/Wycheproof.lean`
- A signature checks under an RSA or P-256 key as the published vectors say, and RSA's check agrees with its Lean reference. rests on: "The signature check". tested: `LanesTests/Signature.lean`
- An HTTPS call reaches only a server whose certificate chains to the trust store and is for the name or address called. rests on: "TLS". tested: `LanesTests/Tls.lean`
- A response framed by the end of the connection is taken only after the server's `close_notify`. rests on: "TLS". tested: `LanesTests/Tls.lean`
- A client session started from `Tls.Trusted` reads no file: the certificates are read once, and verify after their file is gone. rests on: "TLS". tested: `LanesTests/CoresTls.lean`
- limit: A nonce used twice under one key of `Aead` gives away the difference of the two messages and lets tags be forged. No type prevents it: the caller counts nonces, or draws each from `randomBytes` for fewer than 2^32 messages a key.
- limit: A key held as bytes in Lean (`Aead.Key`, HKDF's output) is not cleared when it is dropped.
- limit: HKDF calls the bound HMAC once for each 32 bytes: 1 µs for 32 bytes and 219 µs for the 8160 of its limit, where OpenSSL's HKDF took 30 µs. measured: once by hand, on an Apple M-series machine under load.
- limit: That the C files of `native/` declare OpenSSL's functions as the linked OpenSSL 4.1.0 does is checked only against the system's headers, 3.0 on Ubuntu 24.04 (`scripts/tls-declarations.py`).

## The test kit

- A counterexample that the database search for a `DbM` handler (`Lanes/Testing/FindDb.lean`) finds is a real one: from a typed database the invariant holds of, a `DbM` transaction of the handler commits one it does not hold of, so the handler does not preserve it. proved: `Lanes.Find.Db.Counterexample.refutes`
- A database search for a `DbM` handler that found no counterexample and hit no bound leaves none among the databases, requests, and contexts it tried. proved: `Lanes.Find.Db.Problem.search_none`
- limit: A pass says nothing of databases or requests beyond the search's candidate sets.
- A counterexample that the search for a migration (`Lanes/Testing/FindMigration.lean`) finds is a real one: a database the old invariant holds of, which the migration makes one the new does not hold of. proved: `Lanes.Find.Migration.Counterexample.refutes`
- A search for a migration that found no counterexample and hit no bound leaves none among the databases made of a sublist of each table's candidate rows, at most `rows_max` rows in all, whose keys are keys when `keyed`. proved: `Lanes.Find.Migration.Problem.search_none`
- A search for a migration (`Find.Migration.Problem.of`) also finds a migration whose rows do not fit the tables after it (a row a table does not admit, a key or unique value taken twice); it passes only if the migration changed some database the old invariant holds of (unless it changes only the schema) and each of its `reaches` held of some migrated database; and with more databases than `work_max` it tries none and stops at its bound. tested: `LanesTests/Migration.lean`
- limit: The candidate rows of a search for a migration are the pools' values for each column's type, or those given (`Find.Migration.Problem.of`).
- limit: The fake S3 checks signatures with the functions the client signs with, so it agrees with the client by construction. That they are S3's is tested against AWS's vectors (`LanesTests/SigV4.lean`).
- limit: Without the `openssl` command the fake provider issues no ID token.

## Tooling

- `partial`, `unsafe`, `axiom`, `panic!`, `unreachable!`, `implemented_by`, `extern`, `native_decide`, `bv_decide`, `+native`, `ofReduceBool` and C are only in files `TRUST.md` lists with a line count, and no file has `sorry`, `admit` or `sorryAx`. enforced: lint `unproved-listed`, `unproved-size`, `no-sorry`
- Pure `Lanes/` modules outside `**/IO/**` and `Testing` (except the 9 shell-handle interface and OS crypto binding files in `LanesCli/Lint.lean`) import neither `Std.Async` nor `IO/` modules and hold no `IO` (other than `IO.Error`), `BaseIO`, `EIO`, `Async`, `Mutex`, or `Promise` values; non-test modules outside the runtime/service concurrency allowlist in `LanesCli/Lint.lean` spawn no `.dedicated` tasks and use no `CloseableChannel`, `Std.Sync.Channel`, or `Std.Channel`; and `Lanes/` modules outside `Testing` define no `:= ... pure .unknown` silent adapter defaults. enforced: lint `pure-no-io`, `concurrency-surface`, `no-silent-adapter`
- No `.block` is made a `toBaseIO` or a `toIO'`, or caught by a handler that gives `()` on its line or the next: the shapes whose wait the compiler can drop when the value goes unused (#583). Some it flags wait: a `toBaseIO` whose result is used, and a `try` whose wait inlining kept. enforced: lint `block-discarded`, the tests `block-discarded: …` of `LanesTests/Lint.lean`
- limit: The check reads text, not types. It does not see `EIO.toBaseIO (x.block)`, `ETask.block t` called as a function, a `.block` more than a line below its `try`, or a `.block` passed to a function that drops it. The `catch` it reads is the first in the three lines after the `.block`, which may be another `try`'s
- No `(← …)` inside `do` sits in the right operand of `&&`/`||` or in a branch of a term-level `if`/`match`, where Lean lifts it to the start of the statement and runs it before the guard on its left is checked. enforced: lint `eager-lift`, the tests `eager-lift: …` of `LanesTests/Lint.lean`
- limit: The check reads tokens, not Lean's syntax tree, which needs a build of each file's imports for its syntax (HTML, SQL). It tells a term-level `if`/`match` from a statement by the token before it and pairs `then`/`else` and arms with their `if`/`match` by level and indentation; a lift on a line that continues an application from the line before without an operator is not seen. A bare `← a` in a branch of a term-level `if`/`match` (`let v := if c then x else ← a`) is lifted as eagerly and is not seen: only the parenthesised `(← a)` is checked, since a bare `←` is also the arrow of a statement: `let x ← e`, `let x : T ← e`, `let (a, b) ← e`, `x ← e` (a `let mut` set again), `if ← c then` (as in `Lanes/Db/Jobs.lean`), `unless ← c do`, `match ← e with`, `for x in ← e do` and `return ← e`.
- A seam, which is a file in a directory `IO`, has no arm and no `catch` (not ending in `throw e`) that takes every case (`LanesCli/Seams.lean`). `let some x := y | …` and `if let` are not seen. enforced: lint `seams`
- The core imports no service, nothing executable imports the proof layer, and the library uses no Mathlib. enforced: lint `layering`, `LanesCli/Layers.lean`
- A line of a `def`, other than a statement (`Prop`), that drops a record update, a `push`, an `erase` or an `insert`, or moves a bound by one, in a file whose theorems a claim names, is reported when no proof and no test fails on it; a failed build counts as a kill only at a Lean error at a line, and a timeout, a signal or a machine's failure is an error of the run. The report fails on an error or a missing shard, never on a survivor. checked nightly: `scripts/mutants.py --generated`, `.github/workflows/mutants.yml`
- Each listed mutant of an example application's production code (for each command a write dropped or changed, an answer that is not what was stored and a guard weakened; a migration's default; the shop's decision to send a charge; rookery's session and token checks) stops the application's axiom gate or a proof it imports from building, or, where the script's `TESTED` lists it with the reason no theorem is asked, fails the application's tests. The gate fails on a mutant nothing kills, on one only a test kills that is not listed, on a listed one a proof kills, and on an error of the run. checked nightly: `scripts/app_mutants.py`, `.github/workflows/mutants.yml`
- limit: The mutants are a list written by hand, not a measure of what the theorems cover. A proof that stops building may be one whose steps no longer fit the changed code, not one whose statement became false.
- Each example application's proofs build with a harmless endpoint added to each of its sub-routers (a read, and a write that runs the harmless command) and a harmless command, which reads and writes nothing, added to its command type: no proof counts endpoints or commands. checked nightly: `scripts/app_extensions.py`, `.github/workflows/mutants.yml`
- limit: The extensions are a list written by hand, one per sub-router and command type; an endpoint or command of another shape (one that writes, a new access or policy) is not tried.
- Application code (`examples/`, and every project `lanes lint` reads that is not Lanes) hand-rolls none of the forms `LanesCli/Superseded.lean` lists, each named with the helper that replaces it. enforced: lint `superseded`, the tests `lint superseded …` of `LanesTests/Lint.lean`
- limit: The check reads tokens, one line at a time, and knows only the forms its table lists: a hand-rolled form written another way, or over several lines, is not seen.
- An application's proofs (modules named `Proofs.…`) do not `unfold`, `delta`, `rw` or `simp` with a definition of a `Lanes` module other than those `Lanes.Proof.UnfoldsLibrary.unfoldExempt` lists: they use the library's lemmas. enforced: the linter of `Lanes/Proof/UnfoldsLibrary.lean`, which every module that imports `Lanes.Proofs` runs, as an error; tested: `LanesTests/ProofUnfolds.lean`
- limit: A definition opened another way (`show` with its body, `change`, `decide`, `rfl`, or a `simp` that unfolds it by its own `@[simp]` equation) is not seen, nor is a proof module that does not import `Lanes.Proofs`.

- An application's `SPEC.md`, when it has one, is the receipt of its build: its `App.Writes` values, its commands with the gated theorems that say they commit, its row-changing migrations with their `Migration.Keeps` theorems, each reached router's routes (method, path, who it serves: anonymous, a login optional, a login required, or one required with its role checked; and, for a method that changes data, whether its CSRF check is on) and the auth schemes its definition names, each gated theorem's statement, printed with notation, with the first paragraph of its docstring (`lanesReach --app` fails with `undocumented-gate` on a gated theorem whose docstring has none), each constant or kind of term in those statements that notation from outside Lean and Lanes prints, with the module that declares it, the propositions those statements name (the application's own, the definitions of its proofs they name, such as a list a statement compares with, and the library's `App.Writes.Always`, whose definition holds the SQL semantics and the empty database a headline starts from), and the names of the sections of this file that `main` reaches. The text has no timing, no count of lines and no path outside the application, every list is in a fixed order, and it is the same from the library's checkout and from the application's directory. `lake exe lanesReach --app <dir>` fails with `stale-receipt` when `SPEC.md` differs from it, at the first line that differs, and CI runs that on the six examples; `examples/counter/SPEC.md` is what `lanes new` writes. tested: `lake exe lanesReach --fixture` (the tests `receipt: …` and `undocumented-gate: …`), `LanesTests/New.lean`, `.github/workflows/ci.yml`
- limit: The receipt shows no model of an outside service, none of the IO an application gives its routes and workers, and nothing that is only model-checked or tested, which its header says. The gate compares `SPEC.md` only where the file exists. A router's routes are read by reducing its value with its arguments left as variables, and of the application's code only the modules' initializers run, and the unexpanders and delaborators that print its statements ("Loading built modules with their extensions"): a router whose list of endpoints depends on an argument is listed with its routes not read. A route's line says that a role is checked, not which role, and an endpoint's name that is not a literal is left out. Notation from outside Lean and Lanes is listed, not refused, and only an unexpander or a delaborator is: an application's `@[coe]` function prints as `↑` unlisted. Which theorems are the headline ones is not shown: every gated theorem is one (`docs/APP_LAYOUT.md`). `lanes new` writes the receipt of `counter` with the names replaced: for a name of another length its line breaks differ until `--receipt --write` is run once.

## Counter

- The count never passes its limit: in every state `Check.Service.model` reaches of any requests through the router as served, with crashes and store calls failed or not answered, and in every database the store may hold running as SQL every transaction the application writes with (`Counter.writes`). proved: `Counter.within_served`, `Counter.within_always`, `Counter.cmd_preserves`. tested: `examples/counter/Tests/Main.lean`, `examples/counter/Tests/Service.lean`. rests on: PostgreSQL at `SERIALIZABLE` behaves like the store's model
- An increment below the limit commits, answers the count of `"main"` plus one, stores it under `"main"` and leaves every other row as it was; one at the limit aborts with `atLimit`, the count read and the limit, and commits nothing. proved: `Counter.increment_adds_one`, `Counter.increment_refused_at_limit`
- `GET /` shows what is stored, in a region live on the page itself: run in `Http.Loopback` on any database, the page's handler for any request ends in a response, not a store fault, and its body is the page with the view of the count `readCount` reads from it, a query that cannot abort (`QueryM CounterDb Empty`), in the region `#counter` that watches the request's own route. proved: `Counter.Web.home_shows`
- A request of a state-changing method that is not from the application's origin is answered with no query and no transaction, whatever its path; a request whose path a route serves but not by its method is answered `405`, whatever its path; no two routes answer one request. proved: `Counter.Web.router_enforces_csrf`, `Counter.Web.router_405_on_wrong_method`, `Counter.Web.router_routesDisjoint`. tested: `examples/counter/Tests/Main.lean`
- The database with no count in it has every count within the limit, and at its start the application's migration makes that table. proved: `Counter.first_keeps`. tested: `examples/counter/Tests/Main.lean`
- limit: The theorems hold for one `COUNTER_LIMIT` from the empty database. Restarted with a lower limit than a count already stored, the stored count stays above it: every increment is refused, and the count is not within the limit.
- limit: An increment whose result is unknown is answered `504` and is not sent again by the application: the count may or may not have changed, and the client looks before it tries again. No idempotency key makes a second try safe.

## Site

- Store-less session preferences, a `lanes_data` value in a `SealedCookie`, `__Host-` over HTTPS, read back before expiry (`Lanes.Http.SealedCookie.read_make`); every mutating request failing `sameOrigin` on `Site.Web.router` is refused without running any handler, a request whose path a route serves but not by its method is answered `405`, and the home page is rendered in the preference a cookie the site sealed carries; the theme handler answers the redirect back with a cookie that a later request, before it expires, reads as the other theme; that it sets no cookie when one would pass `Lanes.Auth.box_max` bytes is tested, not proved. The theme form's `back` field, which the request gives, is read as a request's target and matched by the site's routes (`Site.Web.Here`), and the redirect is printed from that page's typed route; a `back` that names no page returns home. Served with `App.Writes.unit` (`Db.Choice.none`), `App.run` starts with no `--memory` and no `DATABASE_URL`, and `--export` writes each page of `Site.Web.Here.all`, the stylesheet and `404.html` into a new or empty directory with the bytes `Site.Web.exportRouter`, which mounts the same pages with no theme form, serves at its path in `Http.Loopback.ofUnit`. proved: `Site.Web.router_enforces_csrf`, `Site.Web.router_405_on_wrong_method`, `Site.Web.home_shows`, `Site.Web.theme_toggles`, `Site.Web.router_routesDisjoint`, `Site.Web.exportRouter_routesDisjoint`. tested: `examples/site/Tests/Main.lean`. rests on: HMAC-SHA-256 and ChaCha20-Poly1305 ("Cryptography", "Authenticated encryption")
- limit: Preferences kept in an encrypted client cookie cannot be revoked server-side before expiry, and a client may replay an earlier unexpired cookie of its own.

## Payments

- The payment service makes at most one payment for each order, in every state of `Check.Service.model` for the shop's charge workers beside any tasks that commit only the shop's commands, which every request through `Shop.Web.router` is, and the payment service's model, whose idempotency keys do not expire: whatever crashes, fails, is not answered, commits late, or is attempted again. proved: `Shop.charged_at_most_once`, `Shop.route_noCalls`, `Shop.cmdHandler_safe`. rests on: "Models of external services"
- Beside a Stripe whose idempotency keys expire, with time, the worker's send decision keeps each order to one payment. In every state of `Shop.Expiry.machine`, where Stripe's clock moves on, an order is placed with a stamp of the shop's clock, an attempt is decided by `Shop.Config.send` at a reading of the worker's clock and is sent or given up, and Stripe forgets a key any time from 24 hours (`Shop.Stripe.keyLifetime_ms`) after it first took a request under it, a later request under it being a payment of its own: Stripe has made at most one payment for each order, while `key_ms` plus twice `skew` is within the 24 hours. `skew` bounds how far each reading of the shop's clocks is from Stripe's clock: the stamp when the order is placed, and the worker's reading when Stripe receives the request it decided. A request the worker sends finds any key of its order still kept; within its key's time an attempt is sent and makes the payment; past it the attempt is given up with an answer that fails the charge. proved: `Shop.Expiry.charged_at_most_once`, `Shop.Expiry.kept_of_sent`, `Shop.Expiry.attempt_charges`, `Shop.Expiry.send_within`, `Shop.Expiry.send_past`. rests on: "Models of external services"
- With `key_ms` of 12 hours, the clocks six hours apart either way, two orders and Stripe's clock moving through the times around the key's 12 hours by either clock and around its 24: no order is charged twice, an order is charged, Stripe forgets a key and its order is still charged once, and an attempt past its key's time is given up. With the clocks one millisecond further apart an order is charged twice, and so it is without the guard of `Shop.Config.send`. model-checked: `examples/payments/Tests/Expiry.lean`
- not proved: that the two models are one. `Shop.charged_at_most_once` is of the lease workers, the database and their faults beside a payment service whose keys do not expire; `Shop.Expiry.charged_at_most_once` is of the send decision alone beside one whose keys do, with every attempt of an order under run 0 of the job of its id and an attempt decided and received in one step. `Check.Service.model` gives its outside no clock, so no model has the workers, the store's faults and expiring keys together.
- Every order has the charge of its id in every database the store may hold, whichever of the shop's transactions commit in whatever order: the router's commands (which sealed `App.withStore` `cli` commands also run), the charge worker's claims and finishes with `onChargeAnswered`, and the pruner's task, which together are pure `Shop.writes` (all that `main` starts, including in `--worker-only` mode, and modelled directly by `Check.Service.ofApp`). An order is placed with its charge, or not at all. proved: `Shop.cmd_preserves`, `Shop.writes_preserves`, `Shop.shopInv_always`, `Shop.shopInv_served`. tested: `examples/payments/Tests/Main.lean`
- The shop's pruner deletes placed keys and never a charge row: every transaction in `Shop.pruneTasks` preserves `ShopInv`. proved: `Shop.pruneTasks_preserve`
- limit: Charge rows are never pruned, so the charges table grows with the orders. Pruning a charge alone breaks `Charged`; pruning it with its order lets the order's id be placed and charged again, against `Shop.charged_at_most_once`.
- Replaying `placeOrder` under the same `Idempotency-Key` and payload on the database the first commit left is idempotent (a replay after other commits is not covered), reusing a key with a different payload aborts with `Shop.ShopError.keyPayloadMismatch`, and a stale-lease `finish` (`counted = false`) skips `onChargeAnswered` so a late worker never overwrites `orders`. proved: `Shop.placeOrder_idempotent`, `Shop.placeOrder_payload_mismatch`, `Shop.onChargeAnswered_fenced`
- limit: `Shop.placeOrder_payload_mismatch` assumes that the two payloads' fingerprints (`Shop.placeHash`) differ. That they differ whenever the order or the amount does is not proved; a key used again for another amount is answered `409` in `examples/payments/Tests/Main.lean`.
- At-least-once charge delivery is model-checked on the lease worker (`LanesTests/Lease.lean`, `Lease.finishes`); not proved.
- limit: A charge's id is its order's, and it is due when its order is placed. A database made when charges took ids from a sequence has orders whose charges have other ids; there, an order whose id an older charge holds is answered `409` every time and never placed.
- The database with no order in it keeps `ShopInv`. proved: `Shop.first_keeps`
- The shop's pinned migration (`Migration.ofOps` of literal tables) makes the tables `Shop.ShopDb.schema` declares (`Testing.migrationsDeclare`), and its SQL makes on PostgreSQL what the migration's function gives. tested: `examples/payments/Tests/Main.lean`
- A charge is failed at once when Stripe rejected it with a status other than `429`, and only then, and its job's note is the status and Stripe's error code; a `429`, a repeat refused and an uncertain answer are tried again. proved: `Shop.classify_rejected`, `Shop.classify_fatal`. tested: `examples/payments/Tests/Main.lean`
- A charge failed by a rejection is reached by the shop's model. model-checked: `examples/payments/Tests/Service.lean`
- With two charge workers, requests sent through `Shop.Web.router` (orders placed, and webhooks signed with the endpoint's secret) and the payment service behind keys in `Check.Service.model`: the invariant the proofs keep (`Shop.shopInv`, every order with its charge job under its own key, run once), no order is charged twice, an order paid has a payment that succeeded, and the lease worker's invariants hold; with a crash and an attempt not answered, where a second attempt calls under the first one's key and no second payment is made; with a store call not answered that commits late; and with a rejection. Simulated runs take two orders and every fault at once. Each exact check reaches its witnesses. model-checked: `examples/payments/Tests/Service.lean`
- The lease worker's invariants hold of the shop's charge workers, in every state `Check.Service.model` reaches beside any tasks that commit only what a request issues (an order placed, a webhook; `Shop.IsRequest`): no two attempts in flight are of one charge under one lease while the leases stay within `Lease.lease_max`, and a charge recorded done had the call of its run answered. Such a transaction only grows the charges table (`Queue.Grew`), and the payment service's model records each answer `classify` reads as `ok`. The model's workers are `Lease.beside` of the queue, the lease and the hooks of `Shop.chargeWorker`, the worker of `Shop.writes`. proved: `Shop.charges_oneLease`, `Shop.charges_doneAnswered`, `Shop.request_leaseKeeps`, `Shop.request_keeps`, `Shop.onChargeAnswered_leases`, `Shop.stripe_records`. not proved: that every task of `Shop.Web.router` commits only what a request issues: `Check.Service.Routes.task_noCalls` gives that its transactions are commands of the shop, the worker's claim and finish among them. model-checked: `examples/payments/Tests/Service.lean`, the invariants with the router's own tasks
- A webhook about the payment the shop made for a charge names that charge; one about another shop's payment, or without the shop's name, says nothing; and a webhook changes only an order of its payment's amount. proved: `Shop.hook?_create`, `Shop.hook?_other`, `Shop.hook?_named`, `Shop.settle_amount`
- Served on PostgreSQL with a fake Stripe, an order is charged once, under one key, `onChargeAnswered` records Stripe's `PaymentIntent` id (`stripe_charge_id`) on `orders` in the lease-fenced finish transaction before any webhook arrives, retries on `429` and lost answer reuse the same key, an order is paid by the webhook alone, and an expired charge is not sent. tested: `examples/payments/Tests/Main.lean`
- limit: At Stripe an order is charged at most once while Stripe keeps a key at least 24 hours, and every reading of the shop's clocks is within six hours of Stripe's clock: `Shop.Config.key_ms` (12 hours) plus twice the skew is within the 24. The readings are the stamp of an order when it is placed and the worker's clock when it decides an attempt, the second against Stripe's clock when the request arrives, so a worker that pauses between reading its clock and sending, or a request long on its way, counts against the six hours. Neither bound is checked at run time.
- Each of the shop's commands commits under the stated conditions and stores the rows its theorem names, leaving the other rows and tables as they were: placing a new order under a new key, saving the PaymentIntent's id when Stripe answers with a payment made (the only answer that ends a charge done), marking an order paid on a succeeded webhook of the right amount and a placed order declined on a declined one. An order that is stored is answered `refused` under a new key, which is recorded with that answer, with the orders and the charges as they were. proved: `Shop.placeOrder_places`, `Shop.onChargeAnswered_saves`, `Shop.webhookTxn_pays`, `Shop.webhookTxn_declines`, `Shop.placeOrder_refuses`
- limit: The webhook theorems are of a succeeded payment of an unpaid order and a declined one of a placed order; a webhook in another status, of another amount or about no order is covered by `Shop.writes_preserves` and `Shop.writes_stepPreserves_paid` alone.
- A webhook command is issued only for a request Stripe signed: whatever the request, every webhook command `Shop.Web.router` issues for it is of a request whose `Stripe-Signature` names a time within the tolerance of its arrival and carries the HMAC of that time and the body with the endpoint's secret. proved: `Shop.Web.router_webhook_signed`. tested: `examples/payments/Tests/Main.lean`, webhooks forged, late, early and with a body other than the one signed
- `Shop.Web.router` serves `GET /orders/<order>` by the endpoint whose handler is `Shop.Web.orderStatus` of the route's capture, and that handler answers, on any database, the status of the order stored under its id, or `404` when there is none, and never a store fault. proved: `Shop.Web.orderStatus_shows`
- A signed webhook is answered with what it did to its order (`Shop.Settled`: it entered paid or declined, or is unchanged), or `ignored` when it is about no payment of this shop's. tested: `examples/payments/Tests/Main.lean`
- not proved: that every request Stripe signed is acted on (`Stripe.verified` accepting what `Stripe.signature` makes); the webhook tests at the tolerance and one past it check it.

## Chat

- The room is `Valid`: every stored line is valid text (not empty, at most `line_max` UTF-8 bytes, with no newline or NUL byte) under its own id, and the room holds at most `Chat.Config.kept` lines (`CHAT_LINES_KEPT`). It holds in every state `Check.Service.model` reaches of the empty room under any requests through `Chat.Web.router`, with crashes and store calls failed or not answered, and in every database the SQL-executing store may hold running every transaction the room writes with (`Chat.writes`, which `main` starts). Saying a line stores it in the same `SERIALIZABLE` transaction. proved: `Chat.valid_served`, `Chat.valid_always`, `Chat.cmd_preserves`, `Chat.first_keeps`. rests on: PostgreSQL at `SERIALIZABLE` behaves like the store's model
- A line said is stored under its id, and every other line stored has a smaller id: the id is the latest line's plus one as integers, the latest being the first row of the scan by `id` descending. While an id is left, `Chat.sayLine` commits from a `Chat.Valid` room, answers the line with that id and the text given and stores it there, deletes every line with `id ≤ new - config.kept`, and leaves every other line's row; in any keyed room, even one over-bound after `CHAT_LINES_KEPT` was lowered, a committed say shrinks it back to at most `Chat.Config.kept` lines; when the latest line has the greatest `Int64`, it aborts with `full` and commits nothing, rather than wrap. proved: `Chat.say_above`, `Chat.say_commits`, `Chat.say_shrinks`, `Chat.say_refused_full`
- With requests sent through `Chat.Web.router` in `Check.Service.model`, in a room that keeps two lines, with a crash, a store call failed and one not answered: the room stays `Valid`, and a line answered as said is stored, or was deleted as the oldest of a full room. The search is exact and reaches two lines said, a line on two lines refused, a say the store fails, a say not answered that commits late and one that never commits, a say cut by a crash after it commits, and, without faults, a full room that keeps the lines of the two greatest ids of three said. A counterexample search from rooms of up to three lines, valid or not, finds no say that leaves a valid room invalid. model-checked: `examples/chat/Tests/Service.lean`. not proved over the model: that a line answered as said is stored or deleted as the oldest (`Chat.say_above` and `Chat.say_commits` are of the one transaction).
- The room's windows show its lines live in `Check.Service.Live.model`, each fetch a request through `Chat.Web.router` with the token the server mints: the room is `Valid` in every state it reaches. proved: `Chat.valid_live`, with `Lanes.Check.Service.Live.recorded` of the same model
- In `Check.Service.Live.model`, with a crash, a store call failed and one not answered, a stream cut, an instance started again, an announcement lost and one dropped, a re-check, and two windows on two instances: what a window shows is what `GET /` answers on the room at the version shown (`Service.Live.Honest`), and a window behind a commit is in time shown a version that saw it, in every fair run with no announcement dropped (`Service.Live.catchesUp`). The searches are exact and reach a window that shows both lines, a line whose say was not answered and committed late, a fetch the store failed and one a crash cut, a commit that waits for a pull as `changed`, a watch marked at once for a commit it did not see, a lost announcement that waits as `resync`, a window cut off that opens a stream again, an instance started again that holds the watch again, a window a dropped announcement leaves behind with nothing owed it, and a re-check that tells it; a dropped announcement with no re-check starves the window. model-checked: `examples/chat/Tests/Service.lean`. not proved: that a window shows the route's answer at the version shown, and that a window behind is in time shown the commit.
- `Chat.Line.parse` answers a line only with the text given, which is not empty. proved: `Chat.parse_ok`
- The router: no two routes answer one request; every state-changing request from another origin is answered before any query or transaction; a method no route of a path serves is answered `405`; and the page is the lines `Chat.recentLines` reads, in a region live on the page's own route, and the form. proved: `Chat.Web.router_routesDisjoint`, `Chat.Web.router_enforces_csrf`, `Chat.Web.router_405_on_wrong_method`, `Chat.Web.home_shows`
- A form whose text is not a line is answered `422` with why beside its field (`Chat.LineError`), and nothing is stored; a room with no id left answers `422` with why. To htmx the form alone, with no read, so a store that fails reads does not change the answer; to a browser without htmx (no script, or htmx not loaded yet) the page with the lines `GET /` shows, which is not live. A line said is `303` to the live page, or to htmx an empty form. A refused text with a line break is not given back in the field, whose `<input>` would drop the break. tested: `examples/chat/Tests/Main.lean`, `examples/chat/Tests/Service.lean`, `scripts/live_browser_test.py`
- Over HTTP on-loop (`Site.serve`), a line said is immediately readable on `GET /`, and the page's live region (`<Live>`, `live.js`) is told and refreshes from the page, on the store in memory and from one instance of one PostgreSQL to another. tested: `examples/chat/Tests/Main.lean`, `scripts/live_browser_test.py`
- limit: The page shows the last `shown_max` lines; older lines the room keeps are not shown.
- limit: Migration `0002` is proved to keep the raw rows of `lines` valid (`Chat.migration_0002_keeps`), not composed with `Chat.valid_always`: the room keeps no Day-1 commands. `LanesTests/Migration.lean` composes the two for a table of notes.

## Shelf

- A member is an identity whose provider verified its email address, which an entry of `SHELF_MEMBERS` admits, and no other; with no entry no one is; a domain entry admits an address at the domain only from an account the provider says the domain administers (`Lanes.OAuth.Identity.hostedDomain`, Google's `hd`), so a personal account that kept a verified work address is not admitted, and a provider that attests no domain (GitHub) is admitted by address entries only. Signing in as an identity that is not a member writes no session row and answers a page that sets no cookie; a member's sign-in issues `Shelf.ShelfCmd.openSession` (committing a session row in `Shelf.ShelfDb.sessions` for every fresh id) and, when session creation commits and the cookie seals, sets the cookie sealing its id and member (returning `503` on `.idTaken` or `422` if the claim exceeds the cookie limit); two identities are one member only when both their issuers and their subjects are equal. proved: `Shelf.admits_iff`, `Shelf.admits_nil`, `Shelf.domain_needs_attestation`, `Shelf.Web.signedIn_refuses`, `Shelf.Web.signedIn_admits`, `Shelf.Web.memberOf_inj`, `Shelf.openSession_stores`
- A command changes only the uploads of the member it is made as, and every command the shelf's own routes issue for a request, past every answer a store may give a read (`RouteM.Answers`), comes from a verified session cookie (`Shelf.Web.shelfAuth`), is made as no one but that cookie's member, and closes no session other than that cookie's. proved: `Shelf.commands_isolated`, `Shelf.Web.commands_as_caller`
- An upload's id is one member's (`Shelf.OneOwner`), the shelf holds at most `maxFiles` uploads (`Shelf.Bounded`), and each member holds at most `pendingMax` pending uploads (`Shelf.PendingBounded`, for every member via `Shelf.PendingBounded.of_member`), for the `maxFiles` and `pendingMax` its database has always run with: every command, the S3 delete outbox worker (`Shelf.deleteWorker`), and the prunes of expired pending uploads and expired sessions keep all three, and so does every database the store reaches in SQL and every state of `Check.Service.model` whose tasks are requests through `Shelf.Web.router`, prunes, session opens, and outside calls, with crashes, store calls failed or not answered, and any answer of S3 or none. The prunes take off exactly the pending uploads and sessions begun before their cutoffs, and no prune of `Shelf.writes` run before an upload's form expires and the grace after it (`Shelf.Config.upload_s`, `Shelf.Config.prune_grace_s`) changes the upload. proved: `Shelf.cmd_preserves`, `Shelf.deleteWorker_preserves`, `Shelf.prunePending_preserves`, `Shelf.pruneSessions_preserves`, `Shelf.shelfInv_always`, `Shelf.shelfInv_served`, `Shelf.PendingBounded.of_member`, `Shelf.prunePending_takes`, `Shelf.pruneSessions_takes`, `Shelf.writes_prunes_pending`, `Shelf.writes_prunes_sessions`, `Shelf.pendingPrune_spares`
- limit: Lowering `SHELF_MAX_FILES` hides no file (the page lists one scan, at least any `maxFiles`), but a shelf already holding more uploads stays over the new bound, refusing every upload, until files are deleted or pruned; lowering `SHELF_MAX_PENDING` likewise refuses new uploads from a member already over the new bound until their pending uploads are listed, deleted, or pruned.
- With a member's upload, its listing, two members' deletes, sign-in + sign-out, and a prune sent through `Shelf.Web.router` in `Check.Service.model`, a crash and a call not answered: no request of the other member's deletes the file, sign-out deletes the session row and rejects a subsequent request with the revoked cookie, and seeded bugs (a delete that takes a file off whoever asks, or listing without a `head` check) are caught. model-checked: `examples/shelf/Tests/Service.lean`
- Each of the shelf's commands commits under the stated conditions and stores and answers what its theorem names: deleting an upload atomically enqueues a pending S3 `DELETE` job decoding to `Shelf.DeleteJob.mk file` for its object key (`Shelf.deleteKey`) in `Shelf.ShelfDb.deletesQueue` scheduled at `Shelf.deleteDueMs` (after form expiry + grace), `Shelf.seen` refuses an upload that is already stored without mutating it, every web command only grows `Shelf.ShelfDb.deletesQueue` without tampering with existing jobs or leases, and the page lists only files S3 said it holds and the member's own pending uploads, and is the files `Shelf.listed` reads. proved: `Shelf.begin_full`, `Shelf.begin_tooManyPending`, `Shelf.begin_stores`, `Shelf.seen_lists`, `Shelf.seen_refuses_already_stored`, `Shelf.seen_missing`, `Shelf.seen_unknown`, `Shelf.delete_removes`, `Shelf.delete_queues_object_delete`, `Shelf.delete_queues_fresh`, `Shelf.delete_refused`, `Shelf.cmd_deletes_grew`, `Shelf.listed_stored`, `Shelf.claimOAuthState_once`, `Shelf.claimOAuthState_replay` (the library's `Lanes.Auth.Rows.OAuthStates.claim_once` on the shelf's table), `Shelf.openSession_stores`, `Shelf.closeSession_commits`, `Shelf.Web.home_shows`
- A write to `Shelf.Web.router` with no session cookie, from another origin, or without a form token that checks against its session is answered without a query, a transaction or a call; every admitted request has an open, live session row in `Shelf.ShelfDb.sessions`; `POST /sign-out` deletes the caller's session row and clears the cookie, immediately revoking any previously copied cookie; a method a path does not take is `405`; no two routes answer one request. proved: `Shelf.Web.router_requires_session`, `Shelf.Web.shelfAuth_session_open`, `Shelf.closeSession_revokes`, `Shelf.Web.signOut_revokes_cookie`, `Shelf.Web.signOut_closes_session`, `Shelf.Web.router_enforces_csrf`, `Shelf.Web.router_405_on_wrong_method`, `Shelf.Web.router_routesDisjoint`
- Served against the test kit's fake OIDC provider and fake S3, in memory and on PostgreSQL: an identity that is not a member, and a personal account with a verified address at the members' domain, are refused with no session, two members sign in, one uploads a file the other fetches, a second `uploaded` on an already-stored file is refused (`409`), a file over the policy's size is not listed, a member at `pendingMax` pending uploads is refused (`429`) while another member can still begin, the prunes of `Shelf.writes` keep that pending upload through its form's life and the grace after it and then take it off (keeping the stored file and freeing the member's pending slot), after a restart its uploader deletes the file and the outbox delete worker removes the object from S3, and after `POST /sign-out` a copied session cookie is immediately rejected; when S3 gives no answer the shelf answers `504`. tested: `examples/shelf/Tests/Main.lean`
- limit: Membership is checked at sign-in: taking an address off `SHELF_MEMBERS` keeps out its next sign-in, not an open session until that session is signed out or expires.

## rookery

- A command changes only the rows of the account it is made as, so only a post's author deletes it, and of the failed log-ins only the row of the visitor a log-in comes from, none for any other command. The router's routes commit nothing but these commands (`Rookery.Cmd`), which every backend runs with `Rookery.cmdHandler`. proved: `Rookery.others_kept`
- No window holds more than `maxPerWindow` posts, no visitor more than `maxFailures` failed log-ins, and every post and follow names members: in every state `Check.Service.model` reaches of requests through `Rookery.Web.router`, whatever the requests, with crashes and store calls failed or not answered; in every database the store may hold; and in every database it holds running as SQL every transaction rookery writes with (`Rookery.writes`). proved: `Rookery.valid_served`, `Rookery.valid_always`, `Rookery.cmd_preserves`, `Rookery.first_keeps`. model-checked: `examples/rookery/Tests/Service.lean`, three posts at a window of two, a sign-up beside a follow of the account, and two failed log-ins at a bound of two, with a crash, a failed and an unanswered store call. rests on: "Models of external services"
- Whatever the sign-up handler `Rookery.Web.signUp` commits, under any 16-byte salt the hash draws, each member row it adds or changes holds the Argon2id encoding of the request's password, and a hash the log-in's check says to store again is that encoding. proved: `Rookery.signUp_stores_hash`, `Rookery.check_stored`. not proved: through `Rookery.Web.router`, whose `signup` endpoint has `Rookery.Web.signUp` as its handler behind its policy checks.
- A log-in's transaction that commits read, for the log-in's name, the hash the request says its password was checked against, or no member where the request says none was stored; and what the log-in route commits once it has read the stored hash, it commits on a database where the member's hash is still the one read. proved: `Rookery.logIn_against`, `Rookery.logInAgainst_current`
- Two log-ins of one account whose hash has an older cost, as `Rookery.Web.router` decides them (the query of the stored hash, the check, then the transaction), in every interleaving of their steps: a session is open only once the hash is stored at the present cost, the log-in whose check went stale is answered `503` and opens no session, and one that reads the hash after it was stored again is let in; also with a crash, a failed and an unanswered store call. model-checked: `examples/rookery/Tests/Service.lean`
- The check verifies a password against the stored hash it is given (`Rookery.Web.check`), and on PostgreSQL a log-in at a new cost stores the hash again. tested: `examples/rookery/Tests/Web.lean`, `examples/rookery/Tests/Live.lean`
- A request with no credential that opens, to a route of `Rookery.Web.router` that needs a log-in, is answered before the database or the password work; so is a browser form of a mutating method that is not of the page's origin, or whose cookie names a session and whose form token is missing or not that session's (`Auth.checkForm`). proved: `Rookery.Web.router_requires_auth`, `Rookery.Web.router_enforces_csrf`
- A request whose path a route of `Rookery.Web.router` serves, but by none of its method, is answered `405` at once, without a query or a transaction. proved: `Rookery.Web.router_405_on_wrong_method`
- Every command any `/api` endpoint of `Rookery.Web.router` runs, behind `Rookery.Web.apiAuth` and past every answer a store may give a read, names the member the request's token names, never one its body names, and carries the token's generation, which its transaction checks is still the member's current one; and whoever that scheme lets in, by a store that may fail or not answer a read, is that member while the token is their current one, so a replaced token lets no bot in on any route of the API. proved: `Rookery.Web.api_commands_as_token`, `Rookery.Web.api_admits_token_member`
- Each of the rookery's commands commits under the stated conditions and stores the rows its theorem names, leaving the other rows and tables as they were: signing up a free name, logging out, issuing a bot's token (a person's account is refused one), and following, deleting and unfollowing from the browser and from the API. proved: `Rookery.signUp_commits`, `Rookery.logOut_commits`, `Rookery.newToken_commits`, `Rookery.newToken_person`, `Rookery.webAct_follow_commits`, `Rookery.webAct_delete_commits`, `Rookery.webAct_unfollow_commits`, `Rookery.api_follow_commits`, `Rookery.api_delete_commits`, `Rookery.api_unfollow_commits`
- On any database, a log-in with the right password from a visitor not locked out, and a post from the browser or the API by an account under its rate limit in its current window (`Rookery.Window.step`), commit with the result and rows their theorems name for every drawn id no stored row of its kind holds (`DbM.wpTotalFresh`: no stored session for a log-in, none of the account's posts for a post). proved: `Rookery.logIn_commits`, `Rookery.webAct_post_commits`, `Rookery.api_post_commits`
- limit: these three assume the drawn id is one no stored session, or none of the account's posts, holds (`DbM.wpTotalFresh`, backed by `TableRef.insertFresh_never_collides_sql` and `Memory.idAt_inj` in "The typed store", with PostgreSQL/SQLite sequence uniqueness resting on the driver). Every session's and post's id is drawn via `Auth.Rows.Sessions.createFresh` / `TableRef.insertFresh`. `Rookery.logIn_commits` says the new session is stored only while the account holds fewer than `maxSessions`: at the limit the log-in closes sessions of the account's, and that the new one is not among them is not proved.
- A log-in past `maxSessions` closes the account's oldest session and keeps the newer ones: three sessions opened in three seconds at a limit of two leave the second and the third. tested: `examples/rookery/Tests/Web.lean`
- A log-in from a visitor whose lock holds is refused and writes nothing, whatever the password and the account; a right log-in leaves every failed log-in row as it was, so a visitor's own account does not reset its count; the failures table holds at most `maxVisitors` rows, part of `Rookery.Valid`; and its prune takes off exactly the windows begun before its cutoff. proved: `Rookery.logIn_locked`, `Rookery.logIn_right_keeps_failures`, `Rookery.pruneFailures_takes`, `Rookery.pruneFailures_preserves`, `Rookery.valid_always`
- Failed log-ins, a wrong password or a name with no account, lock out the visitor that made them, not an account: its client address as the router resolves it behind its trusted proxies, an IPv6 one by its `/64` and an IPv4-mapped one as IPv4, or with no address known the name logged in as (`Rookery.Visitor`). At `maxFailures` in a window of `lockout_s` from the first, that visitor's log-ins are refused (`429`), its right password included, until the window ends, while another visitor logs the same member in. A visitor with no row is refused (`503`) while the table holds `maxVisitors` rows, before its password is used, and the prune of windows run out (every `lockout_s`) makes room. tested: `examples/rookery/Tests/Web.lean`, `examples/rookery/Tests/Live.lean`
- limit: a client that sends from many `/64`s or IPv4 addresses is locked out at each separately, so the lock slows guessing at one and not a client with many; clients behind one address (a NAT, or a proxy that is not listed as trusted) share one count. A client with more than `maxVisitors` networks failing within one window fills the table, and new visitors are refused until windows run out. With no address known, a guess at a member's name counts against that name, as an account lock would.
- A browser's session cookie lets in, on every route of `Rookery.Web.router` (`Rookery.Web.browserAuth` resolves it against the `sessions` table), only the member and session it names while that session's row is stored, the member's, and live when the request arrived: a session logged out, closed or expired lets no kept cookie in, on the routes that only show more to a member as on those that need one. proved: `Rookery.Web.browser_session_open`
- A session logged out, closed or expired has its `/_lanes/live` streams ended and a new subscription refused (`401`): the router's `liveCheckSession` is `Rookery.Web.liveSessionQuery`, and the home page's own query (`Rookery.watchTimelineQuery`) answers no timeline once its session is logged out. And a store that fails the session read answers a page that needs no log-in as to no one. tested: `examples/rookery/Tests/Live.lean`, `examples/rookery/Tests/Web.lean`
- A read of a profile (`GET /u/<name>`, `GET /api/u/<name>`), of the live home page (`GET /`, on stores with equal `commits`, via `Http.Loopback.liveRead_confidential`), or of a bot's timeline (`GET /api/timeline`) through `Rookery.Web.router` answers with the same `Http.Response` on two `Http.Loopback` states serving the router alike (`Http.Loopback.Alike`: same request time, random counter, outside-call counter/handler, and live-token minter) whose databases agree on what the reader may see, their stores failing or not answering a read by one rule of the moment, the query and its outcome (`Http.Loopback.FaultsBy`): the profile's posts and whether its account is there (nothing else of its `members` row, its hash and token included), and for the browser's profile the row of the session the request's cookie names; for the home page, the session row the cookie names and `Rookery.SameTimeline`; for the bot's timeline, the member's row its token names, the follow rows and the posts of the reader and the accounts followed (`Rookery.SameTimeline`) — whatever the other rows and tables hold. The home page's timeline query (`Rookery.watchTimelineQuery`) answers alike on two databases that agree on the session's row and, when the session is open, on `Rookery.SameTimeline`. proved: `Rookery.Web.profile_confidential`, `Rookery.Web.api_profile_confidential`, `Rookery.Web.home_confidential`, `Rookery.Web.timeline_confidential`, `Rookery.Web.api_timeline_confidential`
- limit: the rows agreed on are compared in stored order (`TableMap.filter`), which the answers do not depend on; and `Rookery.Web.home_confidential` requires equal `commits` on both stores so the rendered live token matches. What the page shows is proved of its handler: run in `Http.Loopback`, a member's home page is `HomePage` of exactly the posts `Rookery.watchTimelineQuery` reads. proved: `Rookery.Web.home_shows`
- The home page, whose timeline is a region live on the page itself (`GET /`, a page of older posts kept with its cursor), is a read-only query (`Endpoint.read`), leaving the session row as it was (`Sessions.holder`), and is judged at the time the server read it; on PostgreSQL, over HTTP, the page's stream says it changed once a bot posts, and it then shows the post. tested: `examples/rookery/Tests/Web.lean`, `examples/rookery/Tests/Live.lean`
- limit: Because the home page is a read-only query (`Sessions.holder`), browsing or watching the timeline without making a state-changing request lets the session end `idle_s` after its last write.
- A profile no account has is answered `404`, its page saying so (`GET /u/<name>`) and in JSON (`GET /api/u/<name>`), and a path that is no name (`Rookery.Name.ofSlug?`) matches no route (`404`); a full page of the home timeline (`GET /`) links the older page, inside the live region so the link follows the posts shown; a refused form is shown again (`422`, or `429` at the rate limit) with why beside its field, and a refused follow on the profile it was asked from, with why as its notice; and a password rule raised after sign-up locks no member out, since log-in checks only the stored hash. tested: `examples/rookery/Tests/Web.lean`
- limit: a name with no account is refused without Argon2id work, so a log-in says by its time whether a name has an account, as `GET /u/<name>` already does. Such a log-in counts against its visitor as a wrong password does. Each log-in counts the failures table's rows, a scan of at most `maxVisitors` rows.
- limit: A log-in that arrives while another log-in stores the member's hash again at a new cost, or while the name's sign-up commits, is answered `503` and succeeds when sent again. No request changes a password.

## Every application

- Every store is one interface, `Db.Store`, with one constructor a database (`Postgres.Database.store`, `Memory.Database.store`, `Sqlite.Database.store`) and one outcome type, `Db.Outcome`, whose `failed` carries a `Db.Failure`. A server runs its calls directly on per-core loops (`Site.serve`) and the lease worker runs the same store's `txn` and `query` (`Db.Worker.start`). tested: `LanesTests/MemoryStore.lean`, `LanesTests/PostgresCores.lean`, `LanesTests/Sqlite/Store.lean`. rests on: "Serving with a store", "The server on loops"
- limit: On loops each core reads the certificates to trust once, at its start, so a new authority needs a restart; hostname lookups share one background thread per host across the pool's cores (`Client.Config.resolve_ms`), so existing connections stay on their backend until closed while new connections use the latest resolved address. A connection over TLS is closed without `close_notify`.
- limit: On loops a connection stays on the core it was given to, and each core has its own share of the gate's `pending_max` and of the pool. A core at its share refuses or waits while another has room.
- limit: On loops a transaction that runs long in the handler's pure code holds up every connection of its core.
- limit: A reply answers the request that waits under its id. That it is the reply to that request's own call rests on the server giving each request an id of its own.
- limit: None of this holds across a restart of the process, which forgets every waiting request.
