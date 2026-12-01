# Trusted code

Everything Lanes trusts and does not prove is listed here (rule 5.5). A property of an
application is only as strong as this list. Add an entry in the same change that adds trusted
code.

## Trusted by every Lean program

The Lean kernel, compiler and runtime, `Std.Async`, `Std.Sync`, `Std.Net`, libuv, the C
toolchain, the operating system and the hardware.

## Trusted in Lanes

Lanes uses one cryptography library: the OpenSSL that Lean's toolchain ships and links into
every executable.

Trusted of every C file (`native/`):

- It declares OpenSSL's functions and constants as the linked OpenSSL 4.1.0 does: thirteen
  functions in `native/sign.c`, eight in `native/verify.c`, sixteen in `native/lanes.c`, ten
  and two constants in `native/aead.c`, twenty and one constant in `native/curve.c`, and
  those of
  `native/tls.c`. `scripts/tls-declarations.py` checks them in CI against the system's
  headers only (3.0 on Ubuntu 24.04, which lacks `OSSL_PARAM_clear_free`). So a declaration
  that 4.1 changed and 3.0 did not would pass.
- It reads its arguments without taking them over, and frees what it makes.

Trusted of every entry that performs IO: it performs what its pure module decides, in order
and unchanged, and reports each event when it happened. The pure modules and the tests are found
from the code, and the theorems from `docs/CLAIMS.md`.

Each entry names its files with their line counts, which `lake exe lanes lint --fix` writes
and `lanes lint` checks (rule `trusted-size`). Then it says:

- **Does:** what the code is, where the heading does not say.
- **Trusted:** what more a reader takes on trust.
- **Not tested:** the gaps.

### Actors on loops

`Lanes/Web/IO/Actors.lean`, 125 lines

- **Does:** `Http.App.actors` makes each loop's thread a core of "Actors on cores" too: a host
  whose wake is the loop's pipe.
- **Trusted:**
  - *The gate.* Each core is one `Http.Front.World` with its own gate and ids: the gate does what
    `Gate.Pending` decides, and only an input it admitted, decoded with the bridge's `decode`,
    enters the system. A response the bridge reads from an output answers the request its id
    names, once.
  - An admitted input goes to its actor's core by `Cores.Host.input`, on the thread of the core
    whose gate admitted it. One for an actor of that core arrives at once, with no bound but the
    gate's (`Cores.Step.input`, #554); one for another core is posted, and refused at
    `inbox_max`, its request then answered `503`.
  - A host's times are the wall clock at the start plus the monotonic clock since; the loop is
    told them on its monotonic clock.
  - `onStart` is given `Cores.Shared.offer`, which posts an input from any thread as an input
    another core posts, and is refused at `inbox_max` and after the stop, which waits for every
    offer under way.
  - A response, or a push to a connection that switched protocols, goes to the core whose gate
    waits for its id, `Cores.coreOf` of the id: on the same core at once, on another through
    that core's mailbox of answers, which holds `answers_max` and is drained at each turn of its
    loop. One past that is put in that core's set of lost ids, and the core is woken. At its
    next turn the core takes its lost ids, then its answers, and gives its gate the answers and
    then the lost ids (`Place.lost`), so the `101` of a connection posted before its lost push
    is there first: a connection that switched protocols is broken, its client seeing the
    connection end without a close frame (1006), and a request is answered `504` at its
    deadline. The set counts requests' ids too, at most `answers_max`; one more is told to
    `Cores.Config.onOverflow`, a restart by default.
  - An output that answers no request goes to `onOutput` on the thread of the core that put it
    out. Of the boot's outputs, those that answer a request are dropped: none is waiting.
  - Nothing is recorded, so an actor at rest is let go of ("Actors on cores").
  - A request `view` names asks `Cores.Shared.tryPeek` for the actors it reads; the response is
    made on the thread of the core that reads last, before that core steps its actors again, and
    goes through the asking core's mailbox of answers, from any core. A read is answered `503`
    when nothing was asked: the cores are stopping, or a core holds `reads.maxPending` reads.
- **Not tested:** a full set of lost ids; a push lost before its connection's `101` is taken;
  timers on loops; `onOutput`; a
  stop while actors are at work.

### Actors on cores

`Lanes/Runtime/IO/Cores.lean`, 575 lines

- **Does:** `Cores.Runtime` runs a system's actors on threads, a core each: every actor on the
  core `Cores.Plan.home` names, stepped by that core's thread alone, with the timers of its
  actors on an agenda of the core's.
- **Trusted:**
  - It performs the transitions of `Cores.Step` (`Lanes/Runtime/Cores.lean`): the boot by
    `Sched.Slot.boot` before any core runs, a drain of the whole inbox, a step by
    `Sched.Slot.take` and `Sched.Slot.put`, each message to another core posted before the core
    steps again, and a timer rung only while its actor has it pending.
  - A step that sends to another core holds the process's lock shared from its write-back to
    its last post, and a step that stops holds it alone and drains its core's inbox first, so
    `Model.Clear` holds when it commits. What that drain pushes between `take` and `put`
    commutes with both (`Sched.Slot.take_push`, `Sched.Slot.put_push`).
  - A post that overflows, or a push that puts more than `held_max` items in the mailboxes of a
    core's actors, is told to `onOverflow`, which by default ends the process with status 75:
    the spec's restart. A handler that returns, or throws, lets the core go on past the bound,
    outside `Cores.Step`: it is for tests. A core counts its items as it pushes one, takes one
    whose work consumes it (`Work.consumes`: a start leaves its message), and as a stop drops
    what its actor's mailbox held (`Commit.dropped`); the count starts at what the boot left,
    which is checked against `held_max` as the core starts.
  - With `record`, a transition's events are appended to one shared log as it commits. The
    order is a run of the semantics because a core records a step before it posts what the step
    sent, records an input as it drains it, and records a stop under the lock taken alone.
  - `idle` reads counts each core publishes, busy at the start of a turn and its counts at the
    end, twice a millisecond apart; an input is counted before it is posted. It may answer
    before a timer that rang meanwhile is handled.
  - `stop` refuses inputs, waits for every `tryInput` under way, and only then lets the cores
    drain once more and end, so an input taken is in its actor's mailbox.
  - `Shared.tryPeek` asks every core, each of which answers at the start of its turn, and on its
    last drain, with the states of the actors named that live there and of its started actors
    `every` holds of; the last to answer puts the peek together (`Peek.collect`). It is counted in
    `offering`, so `stop` answers every read asked before it. It asks nothing once a core holds
    `asks_max` reads, a read given up by its asker included; two asking at once may each find
    room, so a core holds at most `asks_max` and one more for each other thread that asks.
  - A read of an actor that has no slot gives its initial state and makes no slot.
  - Beyond the model: an actor at rest (`Actor.fresh`), with no mail and no timer,
    leaves its core's table, unless steps are recorded. Its next message starts it from `init`,
    which recovers to the same state (`Actor.fresh_recover`). A timer entry of an actor let go
    of is stale and makes no slot.
  - `startWith` gives each output to a handler with `Shared.offer`; the handler runs on the
    core's thread until its first wait (`EAsync.toBaseIO`), so an adapter does its work in
    `background`. An error the handler throws is written to standard error.
  - `ended` returns once every core's thread has ended, which happens only after `stop`.
  - The number of cores is the hardware's threads (`System.Platform.Internal`) unless given.
  - Each step is told the wall clock read at the start plus the monotonic clock since, and a seed
    from its core's SplitMix64 generator, seeded from `IO.getRandomBytes`.
- **Not tested:** an overflow; a step that runs long (no watchdog stops it); `stop` racing `tryInput`; `idle`'s timing; a stopping core
  that waits long for the lock under steady posts (`Std.BaseSharedMutex` may favour readers);
  an actor that has a slot and is not started, left out of a peek's others.

### The mailbox between cores

`Lanes/Runtime/IO/Mailbox.lean`, 47 lines

- **Does:** `Lanes.Mailbox` keeps a `Mailbox.Box` in a reference that any thread posts to
  (`send`) and one thread drains (`take`), and calls the wake it was given when `Mailbox.post`
  says the post owes one.
- **Trusted:**
  - A post's decision and its change of the box are one atomic update of the reference, and so
    is a drain: Lean's reference takes its value out while one thread holds it, and others wait.
  - The wake a core is given reaches it: a write to a pipe its loop waits for, which the loop
    reads before it drains (`Tests/Mailbox.lean` checks that protocol with a pipe of one byte).
    A wake that finds the pipe full is dropped, since a byte already waits.
  - Each post is shared with the drainer's thread, so Lean counts its references atomically
    for its life.
- **Not tested:** a wake that fails for another reason than a full pipe.

### The server on loops

`Lanes/Web/IO/Cores.lean`, 1342 lines\
`Lanes/Web/IO/ServerConfig.lean`, 137 lines\
`Lanes/Lib/Net/IO/Loop.lean`, 118 lines\
`Lanes/Lib/Net/IO/Channel.lean`, 63 lines\
`native/loop.c`, 345 lines

- **Does:** `Http.serveWith` serves on threads, each on a CPU of its own with a loop over its
  sockets, and one more that accepts, what stands behind each core's gate (`Cores.Behind`):
  for `Http.Cores.serveRelay` an application whose logic is a handler, for `Http.App.actors` a host
  of actors. The C binds
  non-blocking TCP sockets, their readiness (epoll, or kqueue) and a pipe. The Lean does what
  `Acceptor.next`, `Acceptor.decide`, `Acceptor.offered`, `Acceptor.settle`, `Conn.step`,
  `Gate.Pending.admit`, `Gate.Pending.receive`, `Gate.Pending.expire`, `Direct.admitted`,
  `Direct.replied`, `Ops.front`, `Streaming.ask`, `Streaming.sentDue` and `Offload`'s functions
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
    its operators, and what `Cores.serveRelay` was given.
  - *The acceptor.* One thread accepts on the one listening socket. It decides on what
    `Feed.held` reads, which counts no core to hold fewer than it does: the acceptor alone
    writes a core's count, `offered` before the pipe has the connection and what `settle`
    returns when the pipe refused it, as a taken connection keeps the count
    (`Acceptor.settle_taken`); a core alone writes what it closed. A connection reaches its
    core as its socket's number
    through the core's pipe, whole (a write of 4 bytes, under `PIPE_BUF`), once. The acceptor
    and the cores are a run of `Acceptor.step`. At each wake, at most `tick_ms` apart, the
    acceptor accepts until none waits, the system gives none or it took `accepts_max`.
  - *Prepare.* `Bridge.prepare` is applied to every request before it has an id or reaches
    what stands behind the gate, a read included, so what it removes (a password, a cookie)
    never enters the system.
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
    jobs and the server to let it go, and the server lets go once every core has ended, since
    every core's actors may wake every other core: no write reaches a closed or reused
    descriptor. The core starts,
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
  - *The path.* Each core is one `Http.Direct.World`: it has its own gate, with an equal share
    of `maxPending`, and its own ids, a stride of 2^48 apart (`Cores.idSpan`). Each call it
    starts is the one `Direct.admitted` returned, and each reply it hands the gate is that
    call's, once, as `Direct.replied` reads it.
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
  - *Start.* `Cores.serveRelay` listens once every core has started, and throws what a core that
    could not start threw, after the cores that did have ended. A system's actors boot before
    the cores start, so readiness waits for no recovery.
- **Not tested:** a client that does not take what is written (`write_ms`), the wait of
  `linger_ms`, a socket still readable after 16 reads in a turn, an answer for an earlier use
  of a socket's number, a process with no file left for a connection, and
  that a core's count is published before, not after, its pipe has the connection.

### Waiting for a stop signal

`Lanes/Runtime/IO/Signal.lean`, 51 lines

- **Trusted:** `awaitStopSignal` returns at SIGTERM, SIGINT or the end of the action it was
  given. Then it stops both waiters, so a second signal ends the process.
  `Cores.Runtime.stopOnSignal` then stops the cores, unless they had ended.

### Writing log lines

`Lanes/Runtime/IO/Log.lean`, 77 lines

- **Trusted:** A line is written whole, with its newline. The clock read is the wall clock. A
  write that fails is dropped.

### What the server tells its operators

`Lanes/Web/IO/Ops.lean`, 161 lines

- **Trusted:** `front` answers an operator's request without handing it on, and hands every
  other request on unchanged but for its `traceparent`, which names the server's span when
  `OpsConfig.telemetry` is set. With nothing configured it returns what it was given, so a
  system is the same with observability on as off.

### The OpenTelemetry exporter

`Lanes/Web/IO/Otel.lean`, 271 lines

- **Trusted:** It sends what `Otlp.Batch.step` emits and tells it what came back, deciding
  nothing. `record` and `log` put an item in a bounded inbox, a step of constant time under its
  reference, or count it dropped, and never wait on the network; only the exporter's thread steps
  the machine. Nothing runs and nothing is kept until `Exporter.start`. A secret of
  `OTEL_EXPORTER_OTLP_HEADERS` is not written in a complaint.
- **Tested:** `Tests/Otel.lean`, against a fake collector: the spans' links, the exports of
  metrics and log records, a collector that refuses, and a queue that overflows.

### The clock adapter's handler

`Lanes/Outside/IO/Clock.lean`, 48 lines

- **Trusted:** It hands back the wall clock's time, never earlier than one it gave, nor
  earlier than the floor it was started with.

### The HTTP client adapter's handler

`Lanes/Web/IO/Client.lean`, 288 lines

- **Trusted:**
  - Over `https` an answer is ended only by the server's `close_notify`, never by the end of
    the connection, which an attacker can cause.
  - A call given up on leaves no socket, task or thread behind. Each call reads its response on
    a thread of its own, blocked on one read at a time. This rests on `close` failing the read
    still pending, which is `Std`'s.
- **Not tested:** A connection that never opens.

### A deadline on network work

`Lanes/Lib/Net/IO/Deadline.lean`, 51 lines

- **Trusted:**
  - `Async.within` rests on `Std`'s race and sleep. The loser is left running, so each caller
    closes what the work holds, whoever wins.
  - `Deadline.watch`, the one watcher of a connection's requests, sleeps no shorter than asked.
    A timer that cannot be had closes the connection.

### Signature Version 4's IO

`Lanes/Web/IO/SigV4.lean`, 30 lines

- **Trusted:** The wall clock that `SigV4.now` reads is within the fifteen minutes of the
  service's that AWS allows. Every signed call rests on this.
- **Not tested:** `credentialsFromEnv`'s reading of the environment. A test could see it only
  in a process started with its own environment. Its parts, `Environment.vars` and
  `credentialsOf?`, are each tested.

### The S3 client's IO

`Lanes/Services/S3/IO/Client.lean`, 101 lines

- **Trusted:**
  - It formats and logs no secret. `SigV4.Secret` makes that hard (it prints as `<secret>`) but
    does not prevent it.
  - It catches nothing: what reading the source and the client give or throw is a value
    (`observing`), classed by `SigV4.Outcome.ofSource` and `ofClient` (`Tests/SigV4.lean`).
- **Not tested:** A real store (AWS, MinIO).

### The AWS credentials' IO

`Lanes/Services/Aws/IO/Credentials.lean`, 133 lines

- **Trusted:**
  - It ticks `Aws.Refresh.step` at least once a second, and holds a fetch to its deadline on
    the monotonic clock, which does not go back.
  - It prints nothing and keeps no value in a failure's reason.
  - It catches nothing: what the client gives or throws is a value (`observing`), classed by
    `Imds.classify`. A token file that cannot be read throws from `origin`.
  - The wall clock is right to within `skew_ms`.
- **Not tested:**
  - AWS's metadata service and ECS's endpoint themselves.
  - That it ticks at least once a second, and that the fetch's deadline is on the monotonic
    clock. These matter only when the wall clock is stepped, which a test cannot do.
  - The jitter it draws, which no test can tell from another draw.
  - `origin`'s reading of the environment and the token file. A test could see it only in a
    process started with its own environment.

### The SES adapter's IO

`Lanes/Services/Aws/IO/Ses.lean`, 67 lines

- **Trusted:**
  - It prints and logs no message, address or secret.
  - It makes one call for each send or attempt.
  - It catches nothing: what reading the source and the client give or throw is classed as the
    S3 client's is (`SigV4.Outcome`).
  - SES takes no key, so the job's run is not sent. An email is sent at most once only when its
    job has one attempt (`Worker.callPort`).
- **Not tested:** SES itself.

### The Stripe adapter's IO

`Lanes/Services/Stripe/IO/Client.lean`, 44 lines

- **Trusted:**
  - It prints and logs no request and no secret key.
  - It makes one call for each attempt, under the key `Stripe.jobKey` gives the run, and none
    when `Stripe.sendable` says no of the wall clock's time. A clock that cannot be read sends
    nothing.
  - It hands back what `Stripe.interpret` reads of the response, or `none` when there is none
    by the attempt's deadline.
- **Not tested:** Stripe itself. The handler runs against a fake (`Tests/Stripe.lean`) and
  stripe-mock (`oracles/stripe/run.sh`).

### The Anthropic adapter's IO

`Lanes/Services/Anthropic/IO/Client.lean`, 45 lines

- **Trusted:**
  - It prints and logs no request, no response and no key.
  - It sends nothing of a request `Anthropic.admitted` refuses.
  - It makes the call again only after the wait `Anthropic.again` names, and hands back the last
    answer `Anthropic.interpret` reads, or `none` when there is none: by the deadline, from a
    connection that failed or ended early, or within `responseBytes_max`.
- **Not tested:** the API itself, unless `ANTHROPIC_API_KEY` names a key. The handler runs
  against a fake written from the API's documentation (`Tests/Anthropic.lean`).

### The SMTP client's IO

`Lanes/Lib/Mail/IO/Smtp.lean`, 179 lines

- **Trusted:**
  - When the session's deadline passes or the connection fails, the answer is `failed` before
    the message's end was sent and `uncertain` after.
  - It prints and logs no message, address or credential.
  - It writes bytes to the socket only through TLS once TLS is up.
  - It opens one session per send.
  - It catches nothing but the error of closing the socket at the end: what each socket call
    gives or throws is a value (`observing`), told to
    the machine as the event `Handshake.event`, `receivedEvent` or `failedEvent` makes of it
    (`Tests/Smtp.lean`).
- **Not tested:** A real provider's relay.

### The signing key

`native/sign.c`, 114 lines\
`Lanes/Lib/Crypto/Sign.lean`, 83 lines

- **Does:** The C reads a private key from PEM, gives its public half as DER, and signs over
  SHA-1 or SHA-256 with OpenSSL.
- **Trusted:**
  - OpenSSL's PEM, RSA and ECDSA code, with PKCS #1 v1.5 padding for RSA.
  - A signature is a function of the key and the message, which makes signing pure in Lean.
    For ECDSA this is the nonce of RFC 6979 (OpenSSL 3.2 and later).
  - It does no IO and chooses nothing.
  - The password callback fails, so an encrypted key is refused and no password is asked for.
  - Nothing about the key leaves the C but the public half. A failure is `none` with no
    reason, and `SigningKey` prints as `<signing key>`.
- **Not tested:**
  - The comparison with `openssl` is skipped where there is no `openssl` command.
  - The password callback has no mutant. Without it OpenSSL asks the terminal for a password.
    A callback that gives an empty password still fails to decrypt the test's key. So no
    change to it is both safe to run and caught.

### A server connection's bytes

`Lanes/Web/IO/Transport.lean`, 123 lines

- **Does:** The reads and writes of a connection the HTTP server accepted, through its TLS
  session when it has one.
- **Trusted:**
  - The session is used by one task at a time, under its lock.
  - What the session gives is handed to the socket under the same lock, so records go out in
    the order it made them. This needs libuv to send in the order asked.
  - Nothing reaches the server's loop that the session did not decrypt.

### TLS

`native/tls.c`, 321 lines\
`Lanes/Lib/Net/IO/Tls.lean`, 189 lines

- **Does:** The C binds OpenSSL's TLS. A session does no IO: it is fed the bytes that arrived
  and gives the bytes to send.
- **Trusted, server sessions:**
  - An identity is the certificate chain and an unencrypted private key, read once from two
    PEM files. OpenSSL checks that the key is the certificate's. An encrypted key is refused,
    as in the entry "The signing key".
  - The C asks OpenSSL for these settings. At least TLS 1.2. Of TLS 1.2's suites, only ECDHE
    with AES-GCM or ChaCha20-Poly1305. TLS 1.3's suites as OpenSSL has them. ALPN `http/1.1`
    when the client offers it, `no_application_protocol` when it offers only others, and
    service when it offers none. One certificate whatever the SNI. No client certificate.
  - It writes a key, or anything else, only into OpenSSL. An error is OpenSSL's reason.
- **Trusted, client sessions:**
  - OpenSSL's TLS and X.509 code.
  - The C asks OpenSSL for what it says: peer verification, the name or the address unless the
    flag of `require` is given, SNI, at least TLS 1.2, the ALPN offer.
  - The server's certificate is verified against the certificates of one file: the one given,
    else the one `SSL_CERT_FILE` names, which is trusted as the environment sets it, else the
    first of `Tls.systemFiles` there is. `Tls.Trusted` reads that file once, and its sessions
    share what it read, on any thread, as OpenSSL shares a context.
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

`native/verify.c`, 51 lines\
`Lanes/Lib/Crypto/Verify.lean`, 32 lines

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

`native/aead.c`, 114 lines\
`Lanes/Lib/Crypto/Aead.lean`, 85 lines

- **Does:** The C encrypts and decrypts with OpenSSL's AES-256-GCM and ChaCha20-Poly1305: the
  ciphertext, then a 16-byte tag.
- **Trusted:**
  - OpenSSL's code for both, and that its time depends on the lengths of its inputs only.
  - The C reads 32 bytes of a key and 12 of a nonce, which the types of `Aead.Key` and
    `Aead.Nonce` give it.
  - For ChaCha20-Poly1305 the C computes what its Lean reference does
    (`Lanes/Lib/Crypto/ChaCha20Poly1305.lean`). Theorems are about the reference.
  - AES-256-GCM has no reference: that it is AES-256-GCM, that it decrypts what it encrypted
    and that the result is 16 bytes longer are OpenSSL's.
  - Decryption gives a message only when OpenSSL's check of the tag passes. A message
    shorter than a tag is refused before OpenSSL sees it.
  - It does no IO and chooses nothing. The process ends when OpenSSL cannot encrypt.
- **Not tested:**
  - A message over 2^30 bytes, which goes to OpenSSL in pieces.
  - That the plaintext of a message whose tag fails is cleared before its memory is given
    back. No test reads memory that was freed.
  - The time taken.

### Ed25519, X25519 and P-256

`native/curve.c`, 180 lines\
`Lanes/Lib/Crypto/Ed25519.lean`, 51 lines\
`Lanes/Lib/Crypto/X25519.lean`, 47 lines\
`Lanes/Lib/Crypto/P256.lean`, 70 lines

- **Does:** The C computes a public key from a secret one, signs and checks with OpenSSL's
  Ed25519, and computes the shared secret of X25519 and of ECDH on P-256.
- **Trusted:**
  - OpenSSL's code for the three, and that its time does not depend on a secret key. None
    has a Lean reference.
  - The C reads 32 bytes of each key and gives 32 bytes for a public key. A key's structure,
    bytes and a proof of their length, is the bytes to C, as Lean's compiler represents a
    structure of one field that is not a proof.
  - A signature is 64 bytes and a function of the key and the message (RFC 8032), which makes
    signing pure in Lean.
  - A signature is checked as OpenSSL checks it: `S` below the group's order, the equation
    without the cofactor, and a public key of small order taken.
  - X25519's shared secret is 32 bytes. It is `none` when OpenSSL refuses it, which it does
    for the secret of all zeros, and when OpenSSL cannot allocate.
  - For P-256 the C reads 32 bytes of a secret key and 65 of a point, and writes them as the
    DER OpenSSL reads: RFC 5915's `ECPrivateKey` and RFC 5480's `SubjectPublicKeyInfo`, each
    on `prime256v1`.
  - The public key OpenSSL gives for a P-256 secret key is a point of the curve in full, as the
    type of `P256.PublicKey` says.
  - OpenSSL takes every secret key and every point that `P256.isScalar` and `P256.isPoint`
    take, and the shared secret is the 32 bytes of the product's `x`. The process ends when
    OpenSSL refuses one.
  - OpenSSL's decoder copies the DER of a P-256 secret key and frees its copy without
    clearing it (`OPENSSL_free(der)` in `decode_der2key.c`, read at OpenSSL 4.0.0). The key
    OpenSSL builds from it is cleared when freed.
  - It does no IO and chooses nothing. The process ends when OpenSSL cannot sign or compute
    a public key.
- **Not tested:**
  - That X25519's refused secret and the C's own copy of a P-256 secret key's DER are cleared
    before their memory is given back. No test reads memory that was freed.
  - The time taken.
  - RFC 8032's vector of 1023 bytes and RFC 7748's million chained multiplications.

### The sign-in's IO

`Lanes/Web/IO/SignIn.lean`, 124 lines

- **Trusted:**
  - It prints nothing.
  - It drops identity headers a client sent.
  - Its key and the state of each sign-in begun are 32 random bytes.
  - It calls the URLs of the provider it was configured with.
  - A callback's request enters only through `withIdentity`, without its query.
  - It gives each stage of `Lanes/Web/Auth/Callback.lean` what the stage before gave and the
    answer of the call it asked for, and decides nothing between them:
    - `arrived` the provider's name, the states used as the callback arrives, and the time it
      arrived;
    - the token endpoint the form `arrived` gave, and `exchanged` its answer;
    - `known` the ticket `arrived` gave, the time the callback arrived, the issuers `exchanged`
      named, and the keys `Keys.claim` and `Keys.put` gave under the provider's name;
    - the user API the URLs `Callback.next` names, in turn, until it names none, and `told`
      their answers;
    - `done` the ticket `arrived` gave and a time read after the identity was known.
  - The claim of a state and each decision on a provider's keys is one `modifyGet`.
  - A call that fails for a reason other than no answer from the provider is the server's
    `500`.
  - That nobody without the key makes a ticket is HMAC-SHA-256's (`Auth.sign`).
  - The key and the states used are in memory. A restart refuses the callbacks of sign-ins
    begun before it.
- **Not tested:** Two callbacks of one state at once, which only the `modifyGet` keeps apart; a
  provider that does not answer; a fetch of the keys that fails while keys are held; a restart
  between a sign-in's start and its callback. `Tests/OAuth.lean` runs the flow end to end
  against a fake provider, one callback at a time.

### The PostgreSQL client's IO

`Lanes/Services/Postgres/IO/Client.lean`, 442 lines

- **Trusted:**
  - `Session.exec` starts the send and does not wait for it. A send that fails, or cannot
    start, is told as a broken socket. A send started after another on one socket fails if the
    earlier one failed, so only the last send started is waited for.
  - The read is started on the event loop's thread, in the continuation of the send's promise.
    That thread may take the loop's lock while it holds it, as Lean's runtime does when a
    callback frees a socket.
  - A request has `timeout_ms` from its start. The session's watcher (`Deadline.watch`) closes
    the socket of a request past its deadline. The read or send in progress then fails, the
    connection is told `broken`, and the request is answered `unknown`. Connecting and
    authenticating have one deadline, through `Async.within`.
  - `verifyFull` uses `Tls.Session.start`, and `verifyCa` uses `startChain`. The connection is
    told `secured` only once the handshake is done, with `Certificate.endPoint` of the
    session's certificate. From then on every byte goes through the session.
  - An answer of `Store.handler` that finds the inbox full is dropped, which the store model
    allows as a lost answer.
  - The server behaves like the store model (`Lanes/Outside/Store/Basic.lean`) at the
    isolation level asked for. This is a premise of every theorem proved against the model.
  - A file's mode is read from the output of `stat -L -c %f` (GNU) or `stat -L -f %p` (BSD),
    trusted to report what `stat(2)` gives. A file whose mode `stat` cannot give is taken as
    readable by all.
- **Not tested:**
  - A send that fails while its read stays open.
  - A run in which the event loop's thread could not take its lock again would hang in the
    first request, and fail no test but the one that names it (`Tests/PostgresPool.lean`).

### The PostgreSQL pool's IO

`Lanes/Services/Postgres/IO/Pool.lean`, 100 lines

- **Trusted:**
  - It numbers connections and clients from one counter, so no number is used twice. This is
    the premise of `Pool.never_again`.
  - A connection is reported opened only once it is.
  - A client given a connection after its deadline passed gets it.
  - A client answered at once, with a connection or a refusal, has no deadline started. One
    that waits has its deadline through `Async.within`.
- **Not tested:** No mutant covers the numbering from one counter. A number given twice
  replaces one client's promise with another's, and the client whose promise was dropped
  waits forever. So a run with such a mutant hangs and fails no test.

### The Redis client's IO

`Lanes/Services/Redis/IO/Client.lean`, 174 lines\
`Lanes/Services/Redis/IO/Pool.lean`, 133 lines\
`Lanes/Services/Redis/IO/Subscriber.lean`, 125 lines

- **Does:** A TCP socket, TLS through `Tls.Session` when the configuration names a trust, and
  the connection (`Redis.Conn.step`), the pool's policy (`Pool.step`) and the subscriber
  (`Redis.Subscriber.step`) told what happened and obeyed.
- **Trusted:**
  - A session is used by one task at a time: `Session.exec` sends a command and reads until its
    reply, and nothing else reads the socket meanwhile.
  - Connecting and authenticating have `timeout_ms`, and each command its deadline, through
    `Async.within`. When one passes, the connection is told `broken`, the socket is closed, and
    the reply is `unknown`. A pool's command has its call's deadline in all, waiting for a
    connection included.
  - A send that fails is told as a broken socket, and so is a read that fails or gives no bytes.
  - TLS uses `Tls.Session.start`: the server's certificate must chain to the trust and be for
    `host`. From then on every byte goes through the session.
  - The pool numbers connections and clients from one counter, so no number is used twice (the
    premise of `Pool.never_again`). A connection is handed back whatever its command does, and
    a command is not sent when checking out took the whole deadline. A reply of `Pool.handler` that finds the inbox full is
    dropped, which the model of a call allows as a lost one.
  - The subscriber's one task reads its connection, sends on it and tells it, so its TLS and its
    `Conn` have one thread. A read in progress is kept across the probe's sleeps, not started
    again. It hands on what the pure subscriber answers, in order, and opens the connection
    again after the delay it answers, until it is stopped; a stop while a connection opens
    closes it.
  - A connection made by `connect` that cannot have a socket, or whose connecting throws, is
    `none`: the pool is told it failed, and the subscriber tries again.
  - `Session.exec` drops the pushes a pooled connection holds: no command the pool sends
    subscribes, so none comes but by a server's own choice.
- **Not tested:** A send that fails while its read stays open; a TLS session through the pool
  or the subscriber (the live test of TLS connects one session); the probe against a connection
  dropped without a word (its decisions are tested pure); a socket that cannot be had.

### The PostgreSQL listener

`Lanes/Services/Postgres/IO/Listen.lean`, 155 lines

- **Does:** A session of its own, outside the pool, runs `LISTEN` on one channel and wakes a
  waiter at each notification, and once it listens, since what was written while it did not
  goes unannounced. A waiter otherwise comes back after its time. A lost session is taken
  again `retry_ms` later, until the listener is stopped; why the last one did not listen is
  kept in `failure` until one does. It sends a probe (`SELECT 1`) and closes the session as
  `Listen.Probe.wake` decides (`Lanes/Services/Postgres/Probe.lean`).
- **Trusted:**
  - A notification is a hint and no more: what was written is read from the rows, and a waiter
    woken late or not at all only waits for its time. So a hint that comes after a wait's time
    is dropped, and notifications read with the `LISTEN`'s answer are covered by the hint the
    `LISTEN` gives.
  - One read at a time: each read starts after the last has been told, and one loop reads,
    sends the probe and tells the connection, so the session's TLS and its connection are used
    by one thread at a time. A read in progress is kept across a sleep, not started again.
  - Anything read is heard, and the clock it is heard at is read after the read ends.
  - A read that has ended is told before the probe is decided on, so an answer that came as
    its time ran out is heard.
  - One waiter at a time: a second `wait` while one is blocked takes its place.
  - A hint between the waiter's arrival and its wait is not lost: it is read again once the
    waiter is set.
  - A stop while a session opens closes it: the session is kept before `stopped` is read.
  - `heard` is told each notification's payload in the order the session read them, which is the
    order their transactions committed, and `listening` is told once a `LISTEN` took effect,
    before any notification of that session (`Tests/PostgresLiveStore.lean`).
- **Not tested:** The probe over TLS: the live test of a path that dies runs in the clear. A notification that arrives
  with the session's close in one read is told, and the close found by the next read; no test
  sends the two together.

### The typed store's driver

`Lanes/Services/Postgres/IO/Db.lean`, 302 lines\
`Lanes/Services/Postgres/IO/Core.lean`, 585 lines\
`Lanes/Services/Postgres/IO/Database.lean`, 145 lines\
`Lanes/Services/Postgres/IO/Migration.lean`, 52 lines

`IO/Db.lean` is the driver on tasks, and `IO/Core.lean` the driver on a core's loop. Both run
an attempt as `Stage.begin` and `Stage.next` say. `IO/Database.lean` is `Postgres.Database`,
the store `main` chooses, which makes a driver of each program started on it. `IO/Migration.lean`
runs a migration's SQL from given rows in a transaction it rolls back, for the oracle and an
application's checks only (`Lanes.Services.Postgres.Testing`).

- **Trusted:**
  - An attempt is `BEGIN ISOLATION LEVEL SERIALIZABLE`, one statement per operation, `COMMIT`,
    and `ROLLBACK` when it ended otherwise. Each attempt runs from the start, at the call's one
    context: the wall clock, 8 random bytes and the ids the supply gives.
  - On a core's loop, TLS to PostgreSQL is OpenSSL's session (`Tls.Session.startTrusted`) on
    the core's thread, with the certificates read once a core at its start. The socket's bytes go
    where `Dial.route` says, the phase is `Dial.begin`'s and `Dial.shaken`'s, and `secured` is
    told only with the session's peer and protocol.
  - A host given as a name is looked up with `getaddrinfo` as the core starts, then on a thread
    of its own every `resolve_ms` (at least 100 ms) until the core stops, into one reference the core reads when it opens a
    connection, as `Dial.resolved` says.
  - On a core's loop, the driver tells `Lanes.Pool.step` each checkout, opening, failure,
    checkin and expiry, and does what it answers. A connection's number is never used again. A
    connection that closed is handed back as not reusable. Each tick it looks at the deadlines
    of connections that open, of requests without their reply and of calls without a connection.
  - `BEGIN` goes with the first operation's statement as one request (`Request.beginThen`).
    After an error in a batch PostgreSQL skips every message up to the `Sync`, so a statement
    sent with a `BEGIN` that failed is not run. An attempt whose first reply is an error sends
    `ROLLBACK` whichever of the two failed.
  - An attempt of a transaction with no operation sends nothing and takes no connection
    (`Sql.start`). The call's ids are drawn before it, as for any call.
  - It takes ids only as `Ids.Supply.take` and `Ids.Supply.refill` say, with as many lanes as
    the pool has connections at most. A `nextval` on a sequence of increment `block` answers a
    value no other caller is given within `block`.
  - A call whose request the program names `ordered` takes no held id: its ids are of a block
    fetched for it, and its order (`Handler.Ctx.order`) is the block's first. `nextval` on a
    sequence with `CACHE 1`, which `prepare` requires, answers each caller a larger value than any
    it answered before, so a call that began after another committed has the larger order
    (`Tests/PostgresSequenced.lean`). Without a source of ids such a call is answered
    `unavailable`.
  - PostgreSQL at `SERIALIZABLE` behaves like the model (`Lanes/Db/Model.lean`). This is a
    premise of every theorem proved against the model.
  - A live query's attempt sends `SELECT pg_current_snapshot()` with `BEGIN`, so its text is the
    snapshot every later statement of the attempt reads at, since the attempt runs at
    `REPEATABLE READ` or above (`Sql.isolation true`). A write's attempt sends what
    `Live.announcement` makes of the changes its operations' answers give (`Op.changes`) as one
    statement before `COMMIT`: `pg_notify` with `pg_current_xact_id()`, which PostgreSQL delivers
    only if the transaction commits, after it does, and in commit order. A snapshot sees a
    transaction exactly when its id is below `xmin`, or below `xmax` and not in progress
    (`Tests/PostgresLiveStore.lean`).
  - `Database.listen` reads the floor of `lost` with a session of the pool after `LISTEN` took
    effect, so it sees every commit whose notification the session may have missed. It reads
    on a task of its own until a snapshot reads or the listener stops, and tells no `lost`
    without one.
  - An attempt begins `READ ONLY` when `Sql.isolation` says so. PostgreSQL gives such a
    transaction the reads the model gives a transaction that only reads. By its documentation
    they are valid once it has committed.
  - `migrateOnce` runs the pending migrations in one transaction under an advisory lock, and
    does what `Sql.plan` decides: it refuses, rolled back and running nothing, when a recorded
    migration's text changed (`Tests/PostgresMigrations.lean`).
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
  fetch of ids that fails, and SCRAM. `Tests/PostgresCores.lean` runs only beside a PostgreSQL.
  On tasks, no mutant covers these three.
  - That an attempt is `SERIALIZABLE`. Read committed differs only when two calls interleave so
    that each writes what the other read. A test cannot arrange that through handlers whose
    transactions run whole, and the oracle's three calls at once find it only by chance.
  - `migrateOnce`'s advisory lock, which matters only when instances start at once.
  - The `ROLLBACK`. Without it the connection goes back in a failed transaction, which
    `Conn.reusable` refuses, so the pool closes it and no test can tell.

  A `BEGIN` that fails with its statement is not tested against PostgreSQL: a primary refuses
  none the driver sends. `Tests/PostgresConn.lean` checks the connection against a model of
  the server that refuses one.

### Serving with a store

`Lanes/Web/IO/Store.lean`, 237 lines

- **Trusted:** `Db.Calls.handler` runs each call the port reads on a task of its own and hands
  its result back as an input, once. A call that throws is answered unknown. `Http.App.store`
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

`Lanes/Web/IO/Live.lean`, 214 lines\
`Lanes/Web/IO/live.js`, run by the browser, which `lanes lint` does not count

- **Does:** One thread steps the live machine (`Db.Live.step`) on the inputs that wait in one
  queue of at most `inbox_max`: the store's announcements, a stream's opening and watches, a
  tick every `tick_ms` and up to `jitter_ms` more, a re-check every `recheck_ms`, and a stream
  gone when it was not pulled for `lease_ms`. Each output waits for its stream's next pull,
  which `Live.render` answers. A live query is answered in `arrive` by the store's
  `Calls.watch`, with the headers of `docs/LIVE.md`.
- **Trusted:**
  - The machine's state is on its thread alone, and each input is one step.
  - An announcement is sent blocking, so none is dropped for a full queue. A stream's opening, a
    watch, a tick and a re-check are refused when it is full: an opening or a watch ends the
    stream as `busy`, after `gone` is sent for it if it had opened; a tick waits for the next;
    and a re-check is sent again at the next tick.
  - An output is kept for a stream the runner holds, and dropped for one it has let go of; a
    stream is held before the machine hears it opened, and let go of before `gone` is sent.
  - The tokens' keys are the application's, the same on every instance (`docs/DEPLOY.md`).
  - The browser runs `live.js` as written: it keeps the client's rules of `docs/LIVE.md`, which
    `Tests/LiveWatch.lean` checks as a model, not as this script.
- **Tested:** `Tests/LiveServe.lean`, on the store in memory and on PostgreSQL: the headers of a
  live route, a write told on the stream and one to another row not told, a re-check, a token
  not signed and too many tokens denied, the script served, and a start with no key refused.
- **Not tested:** A full queue, a lease that ends, and `live.js` in a browser. A full queue
  depends on how fast the machine's thread takes its inputs, which a test cannot fix.

### Hot rows served

`Lanes/Web/IO/HotRows.lean`, 178 lines

- **Trusted:** it performs each `HotRows.Act` that `HotRows.State.arrive` and
  `HotRows.State.finish` give, once, and steps a key's state only with what the store answered
  its running batch. A key's state is stepped by its owner core's thread
  alone (`HotRows.owner`), a store's reply is taken up only after its call, `ready` or `tick`
  has returned, and a call or an answer for another core crosses through that core's
  `Lanes.Mailbox` of calls or of answers, one past `maxPending` refused (a call answered
  `failed unavailable`) or dropped (an answer, whose request the gate answers `504`).
- **Tested:** `Tests/HotRowsLive.lean`: on two loops, with a store that holds each call until its core's tick, that every batch of a
  key runs on its owner core, that queued calls run as one batch and that a full queue refuses;
  and requests at once for one row on the store in memory and on PostgreSQL. A mailbox past its
  bound is not tested.

### The store in memory

`Lanes/Web/IO/Memory.lean`, 188 lines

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
  - `written` is given after each call that committed and is not one of its program's
    queries, so a waiter that reads with queries is not woken by its own reads.
  - A commit that changed something is numbered, and announced with its changes, in the same
    `modifyGet` as its call, so listeners hear commits in their order; a listener more than
    `heard_max` behind hears `lost`. A listener stopped is taken out of the list, which holds
    at most `listeners_max`. A live query reads the tables and the count of
    commits at one `get`.
  - A call's order (`Handler.Ctx.order`) is its number plus one, and a call is numbered at its
    step, which is also its commit, so a call that began after another committed has the larger.
- **Tested:** `Tests/MemoryStore.lean`: tables taken and refused, numbers from the beginning
  given and apart at random, calls on loops by its driver and on offload threads.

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

### SQLite's binding

`native/sqlite.c`, 229 lines\
`Lanes/Services/Sqlite/IO/Binding.lean`, 69 lines\
`Lanes/Services/Sqlite/IO/Session.lean`, 61 lines

- **Does:** `native/sqlite.c` binds a connection, a statement prepared on it and a run of the
  statement. `IO/Session.lean` keeps a connection's statements prepared and runs an attempt as
  `Stage.begin` and `Stage.next` say (`Lanes/Services/Sqlite/Attempt.lean`).
- **Trusted:**
  - The C reads its arguments without taking them over, and frees what it makes. A prepare and
    a run hold the connection's mutex until their error is copied. A connection
    is opened with SQLite's full mutex, so a statement may be finalized on any thread, and a
    connection closed while statements of it live is closed when the last is finalized.
  - A run binds the parameters in order, steps the statement to its end, and reads each value
    as SQLite holds it: text through `lean_mk_string_from_bytes`, which replaces UTF-8 that is
    not valid, so such text another program wrote reads, and is written back, otherwise (Lanes
    writes none), and a float, which no table Lanes declares holds,
    as its text. It stops where `Answer.bounded` says, past `rows_max` rows or `bytes_max`
    bytes.
  - One attempt at a time runs on a session.
  - `Session.attempt` is `partial`: each answer moves its stage on, and a transaction has
    finitely many operations.
- **Not tested:** an answer of `SQLITE_IOERR`, `SQLITE_FULL` or `SQLITE_NOMEM` from a real
  disk; `Tests/Sqlite/Sql.lean` checks what an attempt does with each at `BEGIN`, at an
  operation and at `COMMIT`, as a value. A `ROLLBACK` that fails.

### SQLite as a store

`Lanes/Services/Sqlite/IO/Database.lean`, 386 lines

- **Does:** `Sqlite.Database`, the store an application's `main` gives a server for a `sqlite:`
  URL (`Tests/Sqlite/Todo.lean` chooses it so; what `lanes new` writes refuses it): its connections,
  each attempt on a free one off the thread that asked, its start, its calls and its ids. On
  tasks an attempt runs on a thread of its own; on loops on an offload thread of the server
  (`Cores.Seat.offload`), and the core's driver (`Database.Core`) waits out each backoff.
- **Trusted:**
  - A connection is given back only once its attempt has ended, so no two attempts share one. A
    file's connection whose attempt threw is replaced by a new one, as it may hold a
    transaction open.
  - On loops the core's driver is used by the core's thread alone. An attempt's job writes what
    it ran to a reference of its own before the core is told, and the core reads it only when
    told `done`: what it is told of the attempt is `Offloaded.classify`'s, and an attempt is
    tried again only as `Retry.next` says of that, so one that may still run is never tried
    again. An attempt still queued for a thread past its deadline is skipped and so `unknown`
    too, though it never ran. An offload thread waits for a connection while every one is held:
    the holders are attempts, each of which ends.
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

### The fan-out's runner and its hint

`Lanes/Web/IO/Fanout.lean`, 148 lines\
`Lanes/Lib/Net/IO/Hint.lean`, 49 lines

- **Does:** One thread steps the hub (`Db.Hub.step`) on the inputs that wait in one queue of
  at most `inbox_max`: the transports' connects, pulls and drops, the wakes, and the store's
  answers. It does what each step returns: a read of the feed in the background, whose answer
  comes back as an input if `Feed.answer` takes it, and a send, close or resync handed to the
  `Delivery`. When `wait` says something was written, and every `wake_ms` by a clock of its
  own, the waking loop runs the sequencer, then queues a hint or a wake; one already queued is
  not queued again. The sequencer (`Fanout.sequencer`) asks with a read whether an event waits
  (`Feed.waits`), and only then calls `Feed.sequence` for one batch; what that numbers hints the
  loop again, so a backlog is numbered a batch a turn. A delivery that
  throws is logged, every connection the hub held is closed, and the hub starts again empty;
  of that step's outputs after the one that threw, a close or resync is a close and the rest
  are not performed.
- **Trusted:**
  - The hub's state is on its thread alone, and each input is one step.
  - A read runs as work of `Async` in the background, and no thread of the pool waits on it:
    one that waited could hold the threads the read needs (issue #583).
  - An input that finds the queue full is refused: a transport's is answered `false`, and a
    store's answer is dropped, which the hub's patience covers.
  - The `Delivery`'s functions run on the hub's thread, so they hand their work on.
  - The sequencer runs on the waking loop, before the hint it answers is queued, so that the
    hub's read finds what it numbered.
  - `Hint` wakes its one waiter at a hint since its last wait, or after its time; a hint
    between the waiter's arrival and its wait is not lost, and one after its time is dropped.
- **Not tested:** A full queue; a store answer that is lost or late, which the model of
  `Tests/Hub.lean` covers for the hub's step.

### The worker of a jobs table

`Lanes/Web/IO/Jobs.lean`, 110 lines

- **Trusted:**
  - An attempt's answer, or `unknown` when it throws or gives none, is handed back with the
    job and lease it was emitted with.
  - An input that finds the inbox full is dropped, which the model allows. A job whose answer
    is lost is due again when its lease runs out.
  - Every tick carries the worker's salt, 8 random bytes drawn once at its start.
  - An attempt over HTTP (`Jobs.http`) carries `Run.sentKey` in a header, in place of any
    value the call has there.
  - With `telemetry`, an attempt whose work names a span (`trace`) is recorded as its child,
    after the attempt and before its answer is handed back.
- **Not tested:** That two workers draw different salts. With one salt they claim the same
  jobs of a listing first, which costs claims that find their job taken and breaks no claim
  (`Tests/Worker.lean`, two workers with one salt).

### The HTTP wire format

`Lanes/Web/Http/Wire.lean`, 537 lines\
`Lanes/Web/Http/Grammar.lean`, 72 lines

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

### The file system's binding

`Lanes/Outside/IO/FileSystem.lean`, 102 lines

- **Trusted:**
  - A call that succeeds does and answers what `Fs.step` says. A call refused with an error
    the model names changes nothing. A call failing with any other error leaves what
    `Fs.failures` allows.
  - The model's assumptions about a loss of power. Linux's ext4 gives them and POSIX does not
    promise them:
    - `fsync` of a file and of a directory is honoured, and a rename is atomic.
    - A file's changes since its last `fsync` survive a crash as their first few, in order,
      the next torn to a prefix of its bytes. This is true of appends on ext4 with
      `data=ordered`, its default. XFS may leave zeros. Pages written in place may reach the
      disk in any order.
    - A directory's changes survive as their first few, in order, each whole.
    - After an `fsync` that failed, the file is as a crash may leave it.
- **Not tested:** A loss of power.

### Reading the environment

`Lanes/Outside/IO/Environment.lean`, 39 lines

- **Trusted:** `IO.getEnv` gives the value the process was started with. Nothing sets a
  variable while it reads.

### The C

`native/lanes.c`, 228 lines\
`Lanes/Lib/Crypto/Native.lean`, 76 lines\
`Lanes/Runtime/IO/Park.lean`, 59 lines\
`Lanes/Outside/IO/FileSystem.lean`, 102 lines

- **Does:** The C binds what Lean cannot express or check: `fsync`, a write at an offset and a
  truncation; OpenSSL's SHA-256, HMAC-SHA-256, `CRYPTO_memcmp`, Argon2id and
  `RAND_bytes`; and a thread's wait with a timeout (`Lanes.Parker`).
- **Trusted:**
  - OpenSSL's code for those five. Its generator seeds itself from the operating system and is
    a CSPRNG by its documentation.
  - The C computes what its Lean reference does (`Sha256.reference`, `Hmac.reference`,
    `Bytes.sameReference`). Theorems are about the reference, and hold
    of the binary only as far as the C computes the same.
  - Argon2id has no reference: that it is Argon2id is OpenSSL's. The process ends when OpenSSL
    cannot run it.
  - `CRYPTO_memcmp`, SHA-256 and HMAC-SHA-256 take a time that depends on the lengths of their
    inputs only.
  - `fsync` waits for the disk on Linux. On macOS it does not empty the drive's own cache.
  - `writeAt` never creates the file. It writes every byte or returns the error, some bytes
    perhaps written.
  - A parker returns once `unpark` has been called since it last returned, or its time is up,
    or earlier.
  - `randomBytes` never returns fewer bytes than asked. It throws on a request of more than
    `INT_MAX` bytes, or when the generator cannot be seeded.
- **Not tested:** That an `fsync` reaches the disk. Only a loss of power would show it.

### The template macro

`Lanes/Web/Html/Syntax.lean`, 113 lines

- **Trusted:** It produces the `Html` element the template shows. What it produces is
  type-checked, but this is not proved.

### What pure code decides is not listed

The decisions the entries above perform are pure Lean, proved or tested, so no entry holds
them. MD5 and PBKDF2 (`Lanes/Lib/Crypto/Md5.lean`, `Lanes/Lib/Crypto/Pbkdf2.lean`) are tested
against their RFCs' vectors and libpq's answers, not proved.

## Assumptions the runtime makes

- **The cores.** Assumed: their threads take the transitions of `Cores.Step` as the entry
  "Actors on cores" says. Then every run is a run of the semantics (`Cores.refines`).
- **Progress.** No statement about time is proved. Assumed: each core's thread runs and wakes,
  and pushes each timer of its actors when the clock reaches it. A core steps an actor on at
  most `budget` items before it goes on to the next, and no bound is proved. Liveness theorems
  are of fair runs (`System.Run.Fair`). That the runtime's runs are fair is assumed. On loops
  (`Http.Cores.serveRelay`), they are of runs of `Http.Direct.World` in which a core's ticks pass
  each deadline that stays armed, the gate is given each result of a call, and each call is
  started and each answer written (`Run.Expires`, `Run.Takes`, `Run.Leaves`). That a core's
  runs are such is assumed. So is that the store answers every call
  (`Db.Answers`).
- **A jobs table's time.** Assumed: a lease (`lease_ms`) outlasts an attempt (`attempt_ms`) on
  the worker's clock, so a job is not attempted twice at once. With instances' clocks apart by
  more than the difference it may be, and the idempotency key makes the second attempt take no
  effect.
- **The gate.** The theorems are about `served sys`: the gate in front of `sys`, with requests
  its only inputs and responses its only outputs. They hold of the server as far as the entries
  "The server on loops" and "Actors on loops" do.
  - *At most once* (`Http.served_answered_le_arrived`) needs a link from outside to the gate
    that does not duplicate.
  - *At least once* (`Http.served_pending_answered`) is proved of fair runs, for a request the
    gate has admitted, in an environment that does not crash the gate.
  - An arrival is answered when that link also loses nothing.
- **Volatile state.** Actor state is lost with the process, and every start is a boot. A
  handler that throws is not called again for its output.
- **Environment model.** One process stays within an environment whose links are reliable and
  ordered (`Sched.Reliable`). Its only crashes are an actor stopping itself and the process
  restarting. An application's proofs cover a restart only if its environment allows restarts
  (`EnvModel.mayRestart`). Properties proved under a stronger model do not apply to a running
  system.
- **Bounded mail.** The mail between actors is bounded a core at a time: past
  `Cores.Config.mail_max` messages waiting in one core's inbox, or `held_max` items in its
  actors' mailboxes, the process restarts by default.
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
  - Moto, which the S3, multipart, SES and SQS models are checked against, is a reference, not
    AWS.
  - The Anthropic model assumes the API bills no request it answers with a limit (`429`, `529`)
    or a refusal (another `4xx`), and sends no reply longer than its request's `max_tokens`. It
    is tested only against a fake.
  - The payment model is tested only against a fake Stripe and runs written by hand.
    stripe-mock reads no idempotency key, runs no payment and sends no webhook, so no run of
    the model is recorded from it. A payment service's idempotency keys expire after 24 hours, and the
    model's do not.
  - SES takes no idempotency key, so the model gives every send an effect of its own.
  - The object store's model assumes read-after-write, as S3 has promised since December 2020
    and MinIO gives.
  - The multipart model assumes that S3 makes the object of exactly the parts a Complete
    lists, that an ETag names a part's content (an MD5, unless the bucket encrypts with KMS),
    and that a Complete sent again with the same listing is answered as the first. It is not
    tested against S3.
  - The models `Queue`, `Clock.wall`, `Http.SharedCache` and `Throttle` assume properties of
    SQS, the host's clock, RFC 9111 and a rate limit. None is tested against a real system.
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
- The fake Messages API (`Lanes/Services/Anthropic/Testing.lean`) reads a request with the
  client's own `Request`, and writes its streams from the API's documentation, not recorded from
  the API.
- The fake Stripe (`Lanes/Services/Stripe/Testing.lean`) takes only the form the client writes,
  and signs a webhook with the client's own function. Its idempotency keys and its events are
  written from Stripe's documentation, not recorded from Stripe.

## Not trusted

Lean checks actor `step` functions and `SysState.step`, the kernel (`Kernel.run1_sound`), the
model checker (`Check.search_sound`, `Check.system_sound`, `Check.refines_sound`), the
refinement theory and every theorem in `Lanes/`, `Tests/` and `examples/`.

The checker's theorems hold for states whose `==` is equality, or a driver state whose `==` is
an equivalence with a matching hash that the driver respects, and for properties that do not
tell merged worlds apart. The refinement theorems hold under a monitored driver.

No `sorry`, `axiom`, `unsafe` or `@[implemented_by]` appears in them. `@[extern]` appears only
in the files of the entries "The C", "TLS", "The signing key" and "The signature check".
