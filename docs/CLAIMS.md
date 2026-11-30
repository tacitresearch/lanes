# Claims

Each item is one thing Lanes claims, or one thing it does not: a sentence, a status word, then the evidence. The file holds what a person building on Lanes relies on, and what they must not assume. A theorem that is a step toward another is in its axiom gate only. The status words:

- **proved**: theorems, each in an axiom gate, which stops compiling when a `sorry` or a new axiom reaches it. **trusts**, after them, names trusted code the claim also rests on.
- **checked**: a model check on a small instance, or a rule of `lanes lint`.
- **tested**: a test.
- **trusted**: an entry of `TRUSTED.md`, named by its heading.
- **measured**: a benchmark, in the file that has the numbers.
- **not proved**: stated so that nobody reads it into another claim.
- **limit**: something the design accepts.

`lanes lint` (rule `claims`) fails when a name given as proved is not, in full, a name an axiom gate checks. The gates are the files of `Tests/Axioms/` and each example's own, such as `examples/bank/Bank/Proofs/Axioms.lean`. A new claim or limit is added here in the change that makes it true. A claim whose evidence says less than its sentence is a defect (`SECURITY.md`).

## Actors and the semantics

- A per-actor invariant holds in every reachable state of every system, under every fault model, restarts included, and history variables (ghosts) erase. proved: `Lanes.System.invariant_of_actor`, `Lanes.System.Invariant.of_ghost`
- A system reaches the same states with process restarts as without, so an invariant proved without restarts holds with them. proved: `Lanes.System.reachable_withoutRestarts`, `Lanes.System.Invariant.restarts`
- limit: What relates two moments does not survive a process restart in general: a refinement whose value lives in actors, acting once on a memo, liveness. Each such theorem assumes no restart.
- limit: A process restart puts every actor back at its initial state and loses messages in flight, timers and outputs not yet handed over.
- limit: The clock a step is told may go back between steps: concurrent workers read it in no global order. The checker ticks only forward.

## The kernel and the runtime

- Every run of the free-running scheduler is a run of the semantics the checker explores, on reliable links, and the one-threaded kernel stays in a state the semantics reaches, whatever its driver does. proved: `Lanes.Sched.Run.reachable`, `Lanes.Kernel.exec_reachable`. trusts: "The runtime shell"
- An input is taken only while the ledger's counts are below the inbox's capacity and the mail's high-water mark. proved: `Lanes.Sched.Ledger.offer_taken`. trusts: the shell keeps the counts equal to what waits in the mailboxes ("The runtime shell")
- The ledger's counts are what waits in the mailboxes, and an input is taken when there is room. not proved
- The spec of actors on cores (`Cores.Step`: an actor on one core for its life, a bounded inbox between cores) keeps every run inside the semantics on reliable links, on 3 actors and 2 cores with 3 inputs and a restart. checked: `Tests/Cores.lean`
- Every run of the cores is a run of the semantics: `Cores.Refines` is stated, and no code runs actors on cores yet. not proved
- A timer pending after a step or a boot was pending before it, or has the deadline its `after` asks: its delay past the clock reading the step or the boot is written back with. That the agenda pushes it then is trusted. proved: `Lanes.Sched.Slot.put_timers`, `Lanes.Sched.Slot.boot_timers`. tested: `Tests/Runtime.lean`. trusts: "The runtime shell"
- The last timer a step that does not stop arms is pending with that deadline. proved: `Lanes.Sched.Slot.put_arms_last`
- limit: Actor state, timers included, is lost with the process: a restart is a boot.
- limit: A turn's first step copies the state it updates and the write-back walks it: about two copies of a million-number state when each message is a turn (`Tests/Scale.lean`).
- limit: A peek of several actors is not a consistent cut: their states are not read at one moment.
- limit: Mail between actors is bounded as a whole: an actor far behind holds up every input, and past `mailCapacity` the process ends with status 75, losing every actor's state.
- limit: A step that arms `n` different timers takes time quadratic in `n`, since messages have only `DecidableEq`.
- limit: Every turn updates one shared ledger and every push may look up a shared table of slots: contention on many cores.
- limit: That a queued actor is eventually stepped and a due timer pushed rests on the workers and the agenda's thread running (`TRUSTED.md`, "Progress"). No bound is proved.
- limit: A step that runs past `stepLimitMs` (30 s) ends the process with status 75, and the same request sent again ends it again.
- limit: A stack overflow or exhausted memory in a step aborts the process, unreported by the runtime. A panic returns `default` and the step goes on.
- limit: The boot's recoveries are told the moment `{}`: no tick comes before `SysState.init`. Issue #488.

## Composition: joins

- What is proved of either side of a join, with a link from outside that may lose, repeat and reorder, holds of it in the join: of its states, its runs and its fair runs, the right side's states up to `SysState.Equiv`. A leads-to carries over from a state read without the messages from outside in flight, to a property of the actors' states. proved: `Lanes.System.Reachable.left`, `Lanes.System.Reachable.right`, `Lanes.System.LeadsTo.join_left`, `Lanes.System.LeadsTo.join_right`
- In a fair run in which the process does not restart, what one side of a join emits in every context is handled by the other, on a link that loses nothing, by an actor that is not crashed and whose step and recovery never stop. proved: `Lanes.System.Run.Fair.routed_right`, `Lanes.System.Run.Fair.routed_left`, `Lanes.System.Run.Fair.handled`
- limit: The routing theorems cover outputs a sender emits as it handles a message, not as it starts.
- limit: `System.join` leaves the inputs it wires open to the outside, and keeps the outputs it wires in its signature, until `mapIO` or `filterMapIO` hides them. `Http.fronted` hides both.
- limit: A system runs in one process. There is no clustering across processes.

## The gate and the HTTP server

- The server answers no request more often than it arrived: it hands each request to the gate itself, once. proved: `Lanes.Http.Front.World.answered_le_arrived`, `Lanes.Http.Direct.World.answered_le_arrived`, `Lanes.Http.Waiting.exec_handed_nodup`. trusts: the server does what the models say ("The HTTP adapter's IO", "The server on loops")
- Of a system placed behind another link, no request is answered more often than it arrived where that link does not duplicate, with crashes, loss, reordering and duplication elsewhere. proved: `Lanes.Http.served_answered_le_arrived`, `Lanes.Http.fronted_answered_le_arrived`
- In a fair run in which the gate does not crash, every request the gate admits is answered, by the system or with `504`. proved: `Lanes.Http.served_pending_answered`, `Lanes.Http.fronted_pending_answered`. trusts: the runtime's runs are fair ("Progress")
- Every run of the server's models, `Http.Front.World` and, with no runtime, `Http.Direct.World`, is a run of `Http.served sys`, or of `Http.fronted` over the relay, with the same requests and answers in the same order. proved: `Lanes.Http.Front.World.refines`, `Lanes.Http.Direct.World.refines`. trusts: the server does what `Gate.step`, `Direct.admitted` and `Direct.replied` decide ("The HTTP adapter's IO", "The server on loops")
- Every request the server hands on carries the wall clock time the server read it (`Request.arrived_ms`), on tasks and on loops, also the head of a request that streams and each of its pieces and pulls. `Http.Loopback` gives a request its own time. Each pull is a request at its own time, so an application that judges a session on each pull counts an open stream as use of it. tested: `Tests/Web.lean`, `Tests/CoresLive.lean`, `Tests/Loopback.lean`, but for a piece; `examples/rookery/Check.lean`, a pull's time judges its token and its row. trusts: "The HTTP adapter's IO", "The server on loops"
- At most `maxPending` requests wait at the gate, with a runtime behind it and with none. On loops each core has a gate with an equal share of them. proved: `Lanes.Http.Front.run_bounded`, `Lanes.Http.Direct.World.run_bounded`. trusts: the server does what the models say ("The HTTP adapter's IO", "The server on loops")
- On loops one thread accepts, and a new connection goes to a core that holds the fewest, so cores that differ by at most one connection still do after it. It is given to a core whenever the cores hold fewer than `connections_max` by the acceptor's count. proved: `Lanes.Http.Acceptor.place_fewest`, `Lanes.Http.Acceptor.place_balanced`, `Lanes.Http.Acceptor.place_some`, `Lanes.Http.Acceptor.decide_refuse`. tested: `Tests/CoresLive.lean`. trusts: the acceptor does what `Acceptor.decide` and `Acceptor.Handed.kept` return ("The server on loops")
- In every run of the acceptor's spec (`Acceptor.step`), where a core closes a connection at any moment, the acceptor decides on what it last read of a core's closes, a pipe answers full or broken when it will and the server stops at any moment, the cores have at most `connections_max` connections open between them, and every connection counted for a core is in its pipe, served by it or closed. A connection its pipe did not take is counted for no core. proved: `Lanes.Http.Acceptor.run_sound`, `Lanes.Http.Acceptor.step_sound`. checked: `Tests/Accept.lean`, with a stop that leaves no connection open and a server that did not start. trusts: the acceptor and the cores are a run of the spec ("The server on loops")
- limit: The acceptor refuses a connection while its count of what the cores closed is behind theirs and says the cores are full, and when the pipe to the chosen core is full, which it is while that core has not read some thousands of connections. A connection that waits while the process has no file for it is tried again within `tick_ms`, and is not counted as refused.
- limit: On loops one thread accepts every connection. Measured with a connection a request on 32 cores: 103,451 connections a second at 64 at a time and 104,513 at 256, where Go's `net/http` serves 61,227 and 60,912, with the server on 7.4 cores (`bench/run.sh` with `CLOSE=1`). The rate does not grow with the connections, so one thread or the kernel's listening socket is the limit; which is not measured. A core's connections that close do not move the others: after closes two cores can differ by more than one until new connections fill the emptier.
- On loops, a deadline that passes while a request's transaction runs answers the request `504`, and the request waits no longer. proved: `Lanes.Http.Direct.World.expire_answers`
- On loops, `serveCores` with `arrive` runs each request's work off its core's thread, so a core answers other requests while the work blocks. A request is answered `503` before its work begins while `arriving_max` calls' work runs across the cores. Work that answers is that answer, work that throws is `500`, a request whose work runs past `requestTimeout_ms` is answered `504` and its late result reaches no store, a stop answers each request whose work runs `503` at the core's next tick and does not wait for the work, and a result wakes its core between ticks. tested: `Tests/CoresOffload.lean`, on one core and on two. trusts: "The server on loops"
- In every run of a core's calls of work (`Offload.step`), where requests arrive while the other cores run any number of calls, a call's work ends with any outcome for any number, running or not, the core takes its result later, a request's deadline passes for any number, and the server stops, at any moment: at most `arriving_max` calls' work runs; a request arriving after the stop is refused; every request that reached the core is refused, waits, entered, was answered or expired; each call has its own number; each request is served once at most, with its own call's result; and after the stop no request waits for a call and none enters. proved: `Lanes.Http.Offload.World.sound_run`, `Lanes.Http.Offload.World.step_stopsEntry`, `Lanes.Http.Offload.take_isSome`, `Lanes.Http.Offload.finish_start`, `Lanes.Http.Offload.finish_lookup`, `Lanes.Http.Offload.classify_enter`. checked: `Tests/Offload.lean`, with each answer reached, a refusal while the other cores' calls fill the bound, and the end of every call's work freeing every slot. trusts: the cores count the calls running in one shared count, and a core starts, finishes, drops and classifies as `Offload` decides ("The server on loops")
- limit: Every request of a server with `arrive` runs its work off the core, on a thread of its own, also one whose work does nothing, as on tasks. A thread whose request was answered `504` or `503` runs on, and holds its place within `arriving_max`, until its work ends (issue #547).
- A request that arrives while `maxPending` wait is answered `503`, which is `Gate.step`'s definition (`Lanes/Web/Http/Gate.lean`) and no theorem. checked: `Tests/Gate.lean`, `Tests/Fronted.lean`. tested: `Tests/Direct.lean`
- The server keeps the requests waiting as an ordered set, which decides what the gate decides on a list of the same ids, and holds no more than `maxPending`. proved: `Lanes.Http.Gate.Pending.admit_holds`, `Lanes.Http.Gate.Pending.receive_holds`, `Lanes.Http.Gate.Pending.expire_holds`, `Lanes.Http.Gate.Pending.Holds.size_le`. trusts: "The HTTP adapter's IO"
- An arrival and its answer cost the gate time logarithmic in the requests waiting, also under the server's lock, where Lean updates nothing in place. tested: `Tests/GatePending.lean`
- A connection writes responses in the order requests were read, each once, within `message_max` buffered and `inflight_max` in flight. proved: `Lanes.Http.Conn.run_writes`, `Lanes.Http.Conn.run_buffer`, `Lanes.Http.Conn.run_slots`. trusts: "The HTTP adapter's IO"
- A request whose head asks for `100 Continue` is sent it once every earlier response is written, also when its head was read behind a request not yet answered. checked: `Tests/HttpConn.lean`
- What a connection remembers of a request that is not whole stays true of its bytes: how far it looked for the end of the head, and where reading a chunked body stopped. At the head it looks no further exactly when the head is not whole, and at a chunked body exactly when the request is not. Where it looks no further, the strict reader needs more of the request, and the connection waits as it does when it reads the request from its start. Every request it hands on is read by the strict reader from the bytes it holds. proved: `Lanes.Http.Conn.run_remembers`, `Lanes.Http.Conn.look_more_iff`, `Lanes.Http.Conn.look_more`, `Lanes.Http.Conn.look_rest`, `Lanes.Http.Conn.step_submit_read`. checked: `Tests/HttpConn.lean`
- A connection's steps do not read a request again from its start as its bytes arrive: a head or a chunked body received a byte at a time costs them time linear in its bytes. tested: `Tests/HttpPieces.lean`
- The strict reader of requests reads back what `Request.wire` writes, and refuses a length beside a coding, two lengths, obs-fold, a blank in a field's name, a bare CR, a bare LF and a chunk size that is no number. proved: `Lanes.Http.Request.read_wire`, `Lanes.Http.Request.read_lengthAndCoding`, `Lanes.Http.Request.read_twoLengths`, `Lanes.Http.Request.read_fold`, `Lanes.Http.Request.read_blankInName`, `Lanes.Http.Request.read_bareCR`, `Lanes.Http.Request.read_bareLF`, `Lanes.Http.Request.read_badChunkSize`
- On a corpus of 130 requests the reader is stricter than or alike Go's, Node's and h11's parsers. tested: `oracles/go/requests/requests.py`, run by hand and not in CI; `lake test` replays the corpus against the reader's own recorded verdicts (`Tests/ReadRequest.lean`)
- The reader accepts exactly the requests RFC 9112 allows. not proved
- Each step of a streamed response gives the client its head and the system's parts in order, for a body under 10^18 bytes. proved: `Lanes.Http.Conn.read_streamed`. trusts: "The HTTP adapter's IO"
- Everything a WebSocket writes after the `101` is frames a client reads back, none longer than `Session.Config.cap`, which is `frame_max` kept between 125 and 2^62; its codec agrees with Python's websockets on generated byte streams. proved: `Lanes.WebSocket.Session.start_inv`, `Lanes.WebSocket.Session.step_writes`, `Lanes.WebSocket.decode_encode`. trusts: "The HTTP adapter's IO". tested: `Tests/Oracle/WebSocket.lean`
- A message the system sends on a WebSocket that may still send, with room for its frames within `outbox_max`, is written whole and in order after everything sent before it, by that step or left waiting for a later one; a message with no room ends the socket `1008`. proved: `Lanes.WebSocket.Session.step_pushed`, `Lanes.WebSocket.Session.fragments_carries`, `Lanes.WebSocket.Session.step_pushed_full`. tested: `Tests/WebSocket.lean`
- The bytes a WebSocket holds waiting to be written are bounded. not proved
- A client cannot send a piece or a pull of a stream, a message of a WebSocket or word that one closed: every request a connection hands on has only headers whose names are tokens, and the server names these with a colon. The server's own, numbered below 10^18, are read as what they are. proved: `Lanes.Http.Conn.run_handed`, `Lanes.Http.Stream.msg?_of_tokens`, `Lanes.WebSocket.msg?_of_tokens`, `Lanes.Http.Stream.msg?_piece`, `Lanes.Http.Stream.msg?_pull`, `Lanes.WebSocket.msg?_message`, `Lanes.WebSocket.msg?_closed`. trusts: "The HTTP adapter's IO". tested: `Tests/ReadRequest.lean`
- HTTP requests a second at 1, 16 and 64 connections, beside Go `net/http`. measured: `bench/README.md`
- Readiness answers `200` exactly when the runtime has booted and the server is not stopping or draining. proved: `Lanes.Http.Ops.answer_ready`
- The metrics page is answered to a peer on a loopback address or one `metricsAccess` lets in, and to no other, which gets the answer of no page; liveness and readiness are the same to every peer. proved: `Lanes.Http.Ops.route?_allowed`, `Lanes.Http.Ops.route?_metrics`, `Lanes.Http.Ops.route?_metrics_loopback`, `Lanes.Http.Ops.route?_hidden`, `Lanes.Http.Ops.route?_peer`. trusts: "What the server tells its operators"
- limit: The metrics page's rule reads the TCP peer. Behind a reverse proxy on the same machine every client is a loopback peer, so a proxy that forwards the metrics path opens the page to its clients.
- What a bridge takes out of a request, such as a password or a cookie, never enters the system. trusted: "The HTTP adapter's IO"
- Nothing of the operators' pages, ids and logs reaches a system, and the access log holds no query, header or body. trusted: "What the server tells its operators". tested: `Tests/Ops.lean`
- The server counts a connection's own refusals by status. trusted: "What the server tells its operators". tested: `Tests/Ops.lean`
- The metrics page holds, after the server's own counts, the metrics `OpsConfig.metrics` reads, such as the typed store's counts. trusted: "What the server tells its operators". tested: `Tests/Ops.lean`
- With `ServerConfig.tls` the server is reached over TLS 1.3 and 1.2 only, with forward-secret AEAD suites and ALPN `http/1.1`, and serves requests, WebSockets, its limits and its stop as in the clear. trusted: "TLS", "A server connection's bytes". tested: `Tests/TlsServer.lean`
- A TLS connection that does not finish its handshake is closed at its deadline. trusted: "A server connection's bytes". tested: `Tests/TlsServer.lean`
- On loops, `serveCores` with `ServerConfig.tls` serves HTTPS on each core's thread: requests, several on a connection, the handshake's alerts, `reloadTls`, and its stop with a connection open, which is sent `close_notify`. tested: `Tests/CoresTls.lean`. trusts: "The server on loops", "TLS"
- In every run of a connection's reading on a loop (`Channel.Reading.step`), in the clear or over TLS, where the peer sends any number of bytes at any moment and each read asks for at least one, a connection that waits for the loop to say its socket is readable has no byte waiting in its socket or its session; every byte sent is given or waiting; and the session holds less than one read of the socket and one record more. proved: `Lanes.Channel.Reading.sound_run`, `Lanes.Channel.drained_iff`, `Lanes.Channel.next_socket`. checked: `Tests/Channel.lean`, with a short read of a session while the socket holds more, and every byte given after any six events. trusts: a core reads as `Channel.next` and `Channel.drained` decide, and a record is decrypted once it is whole ("The server on loops", "TLS")
- In every run of a connection's end on a loop (`Channel.Ending.step`), where the connection and its session write bytes when they will, the socket takes bytes, breaks, and the client ends when they will, every byte written is taken, waiting or dropped by a broken socket; the socket is shut or closed only once the connection is over and the socket took every byte written, the session's handshake, alerts and `close_notify` among them, but what a broken socket dropped; over TLS only after `close_notify`, which is written once, also when the client ended first; and it is shut once. proved: `Lanes.Channel.Ending.sound_run`, `Lanes.Channel.settle_ready`, `Lanes.Channel.settle_farewell`, `Lanes.Channel.settle_clear`. checked: `Tests/Channel.lean`, with closes at the client's end and after the linger, over TLS after `close_notify`. tested: `Tests/CoresTls.lean`. trusts: a core ends a connection as `Channel.settle` decides ("The server on loops")
- A read answered from actors' states by a `view` answers what the request would if it entered the system. not proved
- limit: `Http.Front.World` does not model reads from actors' states: that the server does what the gate of reads decides is trusted.
- limit: On loops the gate does not bound the transactions running at once: a request answered `504` leaves the gate while its transaction runs on. The pool does: at most `max` connections and `waiting_max` calls waiting, and a call beyond them fails, which the bridge renders.
- limit: The server answers `501` for a method it does not know (#314).
- limit: Lean has one libuv loop a process, which every read and write of every connection goes through.
- limit: A server has one certificate. `Server.reloadTls`, or SIGHUP under `stopOnSignal`, reads its files again for the connections accepted after it.
- limit: There is no WebSocket client and no extension (permessage-deflate), and `Http.Loopback` ends its exchange at a protocol switch.
- limit: A request is judged at the time the server read it (`Request.arrived_ms`), not when its transaction runs, which can be later by its wait at the gate and in the store's queue. On loops the time is the core's wall clock, read once a turn.
- limit: A wall clock the server cannot read gives a request the time `0`, at which a signed token that has expired still verifies and a row session is judged at its last use.

## Pages, sessions and sign-in

- A link printed from a route is matched by that route's handler. A link written by hand is not covered. proved: `Lanes.Http.dispatch_link`
- Rendered HTML is read by a model of the browser's tokenizer as the tree it was rendered from, and sanitized HTML holds only the policy's elements, attributes and URL schemes. proved: `Lanes.Html.lex_render`, `Lanes.Html.sanitize_safe`
- Cookies and forms read back as written. proved: `Lanes.Http.setCookie_read`, `Lanes.Http.parseCookies_cookieHeader`, `Lanes.Http.parseForm_encodeForm`
- A form's origin check passes exactly when `Origin`, if any, is the form's origin and `Sec-Fetch-Site`, if any, is `same-origin` or `none`. proved: `Lanes.Http.Request.sameOrigin_iff`
- A token is accepted exactly when it was signed for its purpose and session and is before its expiry, and another's only through an HMAC collision; a purpose's type holds no zero byte. proved: `Lanes.Auth.verify_eq_some`, `Lanes.Auth.verify_sign_other`, of the Lean references. trusts: HMAC-SHA-256 is a pseudorandom function ("Cryptography"), and the C computes the references and compares in constant time ("The C")
- From unlocked, an account whose failures are kept in an actor's state is locked exactly once it has failed its limit of times in a row. proved: `Lanes.Auth.Attempts.locked_unlock_repeat`
- Failures kept as rows stay within their limit, which the configuration's type keeps below 2^63. proved: `Lanes.Auth.Rows.Failures.bounded`
- A failure leaves in the account's row the count before it, failed once more. proved: `Lanes.Auth.Rows.Failures.failed_run`
- Transactions that write no row of an account's failures leave its count and its lock as they were. proved: `Lanes.Auth.Rows.Failures.kept`
- From unlocked, an account whose failures are kept as rows is locked exactly once it has failed its limit of times, whatever transactions on other rows and tables commit between the failures. proved: `Lanes.Auth.Rows.Failures.locked_unlock_failed`
- A locked account whose failures are kept as rows stays locked across a failure and a success. proved: `Lanes.Auth.Rows.Failures.locked_stays`
- A session kept in an actor's state ends after an idle or absolute lifetime, and one that is over or closed is never let in again. proved: `Lanes.Auth.Sessions.Ended.run`, `Lanes.Auth.Sessions.accepts_iff`
- A session kept as a row is let in exactly when its row is live at the later of the request's time and its last use, and its row is kept then. proved: `Lanes.Auth.Rows.Sessions.accepts_run`. tested: `Tests/Auth.lean`, at each lifetime and a second before
- A session kept as a row, once closed or refused, is refused at every time after any transactions that insert no row of its id: a later `open` of the id is the application's to rule out. proved: `Lanes.Auth.Rows.Sessions.closed_run`, `Lanes.Auth.Rows.Sessions.over_refused`
- A row session's lifetimes are natural numbers of seconds compared with its times as integers, so none is negative and no sum wraps. tested: `Tests/Auth.lean`, at 0, at 2^63 - 1 and at 2^63
- A sign-in's callback is accepted only with its browser's ticket, for its state and its provider and not expired, and no state twice. proved: `Lanes.OAuth.check_ok`, `Lanes.OAuth.Used.accepted_once`. trusts: "The sign-in's IO"
- A sign-in by an ID token is accepted only with the ticket of its browser's cookie, for the callback's state and provider, at a time `done` is given that is before the ticket expires, and with a token that one of the keys `known` is given signed and whose claims pass for the client, the issuers `known` is given and the ticket's nonce. The theorem is about the callback's stages (`Lanes/Web/Auth/Callback.lean`) given one ticket; that the IO passes each stage the ticket and the answers of the one before is trusted. proved: `Lanes.OAuth.Callback.accepted`. trusts: "The sign-in's IO"
- `arrived` gives a form to exchange exactly when the answer has a code and a state, the ticket passes, and a claim of its state in the states used it is given would pass then, and the form carries the ticket's PKCE verifier; `known` checks an ID token against exactly the client, the ticket's nonce and the issuers it is given; `done` gives an identity exactly when its claim of the state passes, and a refusal keeps the states used as that claim leaves them. proved: `Lanes.OAuth.Callback.arrived_ok_iff`, `Lanes.OAuth.Callback.known_ok_iff`, `Lanes.OAuth.Callback.done_ok_iff`, `Lanes.OAuth.Callback.done_used`
- A provider's error is told exactly when the callback names the ticket of its browser's cookie, for its provider and not expired. proved: `Lanes.OAuth.Callback.arrived_denied`
- The callback's stages accept no state more often than it was issued, and only from its browser, with two browsers, two callbacks of one state at the provider at once, a provider that does not answer or answers after the ticket expired, and a restart. checked: `Tests/OAuth.lean`
- After a callback is told to fetch a provider's keys, none is told so within `minRefresh_ms`, whether or not the fetch has answered. proved: `Lanes.OAuth.Keys.claim_once`
- A sign-in whose provider has a URL that cannot be called does not start. tested: `Tests/OAuth.lean`
- An ID token is accepted only when a key of the provider's set checks its RS256 or ES256 signature and every claim passes; `Jose.verify` agrees with jwcrypto 1.6.2 on generated tokens. proved: `Lanes.OAuth.IdToken.verify_accepted`. trusts: "The signature check", and that the provider's set holds only its keys ("Identity providers"). tested: `Tests/Oracle/Jose.lean`
- A client cannot send the identity headers, in a server whose `arrive` is the sign-in's. proved: `Lanes.OAuth.identity?_strip`. trusts: "The sign-in's IO"
- The template macro produces the element the template shows. trusted: "The template macro". tested: `Tests/Html.lean`
- No code, token or client secret of a sign-in reaches the system. trusted: "The sign-in's IO". tested: `Tests/OAuth.lean`
- limit: Failed attempts and sessions kept in an actor's state are lost at a restart. What must survive one is kept as rows (`Lanes/Web/Auth/Rows.lean`).
- limit: `form` is the purpose of form tokens, and no purpose for an application to sign with.
- limit: Templates take no inline `<script>` or `<style>` text. URL attributes take only relative, `http`, `https`, `mailto` and `tel` URLs. `onclick`, `srcdoc` and `style` take their value as given, escaped.
- limit: `Html.sanitize` nests elements as the input does and does not repair a table or a paragraph as a browser's tree builder does. It keeps no `style` attribute and no CSS.
- limit: Templates take text children as string literals (`<p>"text"</p>`), not bare text.
- limit: A session kept as a row may end up to `touch_s` before `idle_s` after its last use.
- limit: A row session's refusal deletes its row, so one instance whose clock runs ahead by a session's remaining lifetime ends it for every instance.
- limit: A row session past its lifetime is let in by a request judged at an earlier time until a request past it has refused it: one judged by another instance whose clock lags, or by this instance after its own clock stepped back.
- limit: The browser model of `Html.lex_render` is the tokenizer's data and double-quoted-attribute states. It has no lowercasing of names, no duplicate attributes and no raw text elements (`title`, `textarea`, `noscript`).

## Adapters and models of external services

- The HTTP client reads a response a server writes at its last byte and not before, and writes its own framing headers and no caller's. proved: `Lanes.Http.Response.read_wire`, `Lanes.Http.Request.fields_framing`
- What the HTTP client remembers of a response that is not whole stays true of its bytes as more arrive: how far it looked for the end of a head or a trailer, where a body with a length ends, and where the next chunk starts. With it the client is answered what reading the bytes from their start answers. Within `maxResponseBytes` it reads them from their start exactly when that needs no more. proved: `Lanes.Http.Response.Seen.holds_start`, `Lanes.Http.Response.resume_holds`, `Lanes.Http.Response.resume_read`, `Lanes.Http.Response.look_more_iff`. trusts: "The HTTP client adapter's handler"
- In whatever pieces a response arrives, at each piece the HTTP client is answered what reading all the bytes so far from their start answers. proved: `Lanes.Http.Response.Reader.receive_read`. tested: `Tests/HttpClient.lean`. trusts: "The HTTP client adapter's handler"
- The client's reader, which is pure, does not read a response again from its start as its bytes arrive: a head, a body with a length, a chunked body or a trailer received a byte at a time costs it time linear in its bytes. On a live socket each piece also copies the bytes received before it (issue #522). tested: `Tests/HttpPieces.lean`, `Tests/HttpClient.lean`
- A request always sent under one idempotency key has at most one effect in every run a model of a service behind keys allows. proved: `Lanes.Idempotent.at_most_once`
- In the models of services a call is answered at most once, an event delivered at most `maxDeliveries` times, and a get of an object or a cached value answered only with one sent under its key. proved: `Lanes.Rpc.answered_le_called`, `Lanes.Events.deliveries_le`, `Lanes.ObjectStore.read_sent`, `Lanes.Cache.read_sent`
- The clock adapter gives a time never earlier than one given before, nor than the floor it was started with. trusted: "The clock adapter's handler". tested: `Tests/Clock.lean`
- A real email service does only what its model allows. Its sends are tested against moto; its bounces, complaints and webhooks only against runs written by hand. trusted: "Models of external services". tested: `oracles/moto/ses.jsonl`, `Tests/Outside.lean`
- A real payment service does only what its model allows. No run is recorded from one: the model is tested against a fake Stripe and runs written by hand (issue #411). trusted: "Models of external services". tested: `Tests/Outside.lean`, `Tests/Stripe.lean`
- limit: The HTTP client makes one request per connection.
- limit: The payment model's idempotency keys do not expire, and its webhooks stay within `maxDeliveries`.
- limit: The cache, the throttling service, webhooks, idempotency keys, the shared cache and the wall clock have no run recorded from a real system (`oracles/README.md`).

## The core and the services

- limit: The sign-in presets and AWS's role credentials are clients only, with tests and no model or oracle of their own (`Lanes/Services/README.md`). CloudFront's links are compared with botocore and SQS's calls run against moto (`oracles/README.md`).
- limit: The network and DNS, and standard input and output, have no model.

## The platform: the file system

- In the file system's model, after a crash at any point of `Replace.plan`, or an `io` error that stops it, the file holds its old bytes or the new, and the new once the plan has run. proved: `Lanes.FileSystem.Replace.crash`, `Lanes.FileSystem.Replace.failed`, `Lanes.FileSystem.Replace.done`
- After a crash, or an `io` error after which its program stops appending, an append-only log reads as a prefix of everything appended and holds everything appended before the last `fsync`. proved: `Lanes.FileSystem.Log.crash`, `Lanes.FileSystem.Log.failed`
- A loss of power leaves what the model says: `fsync` of a file and of a directory is honoured, a rename is atomic, and unsynced changes survive as their first few in order, the next torn. trusted: "The file system's binding"
- limit: The crash rules are ext4's, with its default `data=ordered`. POSIX does not promise them.
- limit: XFS may leave zeros where an append did not reach the disk, so a log's reader should check each entry's length and checksum.
- limit: The model has no links, permissions, file times, space limit or concurrent writers. Calls take effect in the order they are sent.
- limit: After a failed `fsync` Linux may keep serving the lost pages from memory, where the model lets the file be as after a crash. A program should stop and recover from the disk.
- limit: A loss of power cannot be tested: the crash rules are trusted, and only their consequences are checked against the model.

## The platform: the environment and signals

- A reader lists every problem it finds and reads only the variables it asks for. A variable read with `secret`, or a `field` marked secret, puts no value in a problem; a `Secret` prints as `<secret>`. proved: `Lanes.Environment.Reader.run_bind`, `Lanes.Environment.Reader.run_congr`, `Lanes.Environment.secret_problems`, `Lanes.Environment.field_secret_problems`, `Lanes.Secret.toString_eq`
- A draining server stops only when nothing is in flight or its deadline has passed, and once. proved: `Lanes.Http.Shutdown.step_stop`, `Lanes.Http.Shutdown.step_deadline`, `Lanes.Http.Shutdown.step_stopping`. trusts: `Server.stopOnSignal` performs what the step says and looks every ten milliseconds ("Waiting for a stop signal")
- `Environment.load` reads the process's environment as the model reads `Vars`. trusted: "Reading the environment". tested: `Tests/Environment.lean`
- limit: Lean cannot list the environment, so a reader names its variables. One built from another's value (`{NAME}_CLIENT_ID`) is listed by `describe` only under the values it was given.
- limit: The model of the environment allows every list of variables, so there is nothing to record against it.
- limit: Signals other than SIGTERM and SIGINT keep their default actions, but for SIGHUP in a server with TLS. The rest of the configuration is read once.
- limit: A second stop signal ends the process at once. SIGKILL and a loss of power are the semantics' restart.
- limit: A key, token or nonce is never made from a step's seed: 64 bits, recorded in a trace, not cryptographic. It comes from `Crypto.randomBytes`, in an adapter or at start.

## S3 and Signature Version 4

- A request signed by `SigV4.sign` sends the canonical path and query as its target. proved: `Lanes.SigV4.target_sign`
- The signature is over that target and is the one AWS computes, on AWS's test suite and against botocore 1.44.12 on generated requests. tested: `Tests/SigV4.lean`, `Tests/Oracle/SigV4.lean`
- A file `Post.check` admits under a form's policy is within the policy's size range and posted before its expiry, at most seven days after signing. proved: `Lanes.S3.Post.admitted_bounded`, `Lanes.S3.Post.check_holds`
- A multipart plan has at most 10,000 parts, each but the last of the part size and at least 5 MiB, together the body in order. proved: `Lanes.S3.Multipart.Plan.count_le`, `Lanes.S3.Multipart.Plan.range_full`, `Lanes.S3.Multipart.Plan.range_next`, `Lanes.S3.Multipart.Plan.range_last`
- A multipart upload is reported done only on a Complete answered `completed`, or, after a Complete whose answer was lost, on a `HEAD` that answers the ETag a Complete of that manifest gives; checked against the model with another object of the plan's size at the key. proved: `Lanes.S3.Multipart.Flow.done_completed`, `Lanes.S3.Multipart.Flow.checking_sent`, `Lanes.S3.Multipart.Flow.aborting_sent`. tested: `Tests/Multipart.lean`
- A multipart upload is reported failed only when no Complete of it was sent; one that sent a Complete ends done or `unknown`, and only such a one ends `unknown`. proved: `Lanes.S3.Multipart.Flow.failed_unsent`, `Lanes.S3.Multipart.Flow.sent_ends`, `Lanes.S3.Multipart.Flow.answer_unsent`
- After a multipart upload reported failed, every object read was there before it, in every run the model allows where the flow's calls and reads are the only ones; checked with the flow's code beside the model, where a Complete sent before an abort may take effect at any time, its abort answered or not. proved: `Lanes.S3.Multipart.Flow.failed_makes_nothing`, `Lanes.Multipart.read_unsent`. tested: `Tests/Multipart.lean`
- limit: An upload whose Complete S3 refused for good (a part wrong, access denied) is reported `unknown`, with what a `HEAD` then found, also where that Complete was the first and only one sent, which made nothing (issue #525).
- The reader of the XML S3 writes refuses a document type and every entity it does not know, as Go's `encoding/xml` reads. tested: `Tests/Oracle/Xml.lean`
- A real object store does only what its model allows: a read sees the last write answered, unless a write that timed out, was refused or overlapped it came after. trusted: "Models of external services". tested: `Tests/S3.lean`, `oracles/moto/s3.jsonl`
- A real store's multipart uploads do only what the model allows. trusted: "Models of external services". tested: `Tests/Multipart.lean`, `Tests/S3Upload.lean`, `oracles/moto/s3-multipart.jsonl`
- limit: Bodies are whole, in memory. A presigned put cannot bound an upload's size; a form under a policy does.
- limit: Nothing of S3 is run against AWS. The fake checks signatures with the client's own functions, and moto checks no signature and no policy.

## AWS

- The AWS service never hands out credentials within `skew_ms` of their expiry, nor any that no answer gave. proved: `Aws.Refresh.current_fresh`, `Aws.Refresh.current_answered`. trusts: "The AWS credentials' IO", and a wall clock right to within `skew_ms`
- A link or a form signed with credentials that expire ends no later than they do, and no later than asked. proved: `Lanes.S3.expiryWithin_le`. trusts: the source gives the true expiry and the wall clock is right ("The S3 client's IO")
- A message sent through SES carries exactly the recipients given, if SES reads the document as `Json.parse` does. proved: `Aws.Ses.toAddresses_json`, `Aws.Ses.json_parse`
- SES does only what the email model allows. trusted: "Models of external services". tested: `Tests/Aws/Ses.lean`, `oracles/moto/ses.jsonl`
- limit: SES takes no idempotency key, so each send is a request without one. An email that must be sent once goes through an outbox with one attempt.
- limit: SQS's calls (`Aws.Sqs`) are data, with no handler.
- limit: Nothing of AWS is run against AWS: SES and SQS run against moto, CloudFront is compared with botocore, and the metadata service is a fake.

## Stripe

- The request that makes a payment is a form that reads back as exactly the payment's fields, under the idempotency key given; it is the request Stripe's Python library sends, and one stripe-mock's validator takes. proved: `Lanes.Stripe.call_form`, `Lanes.Stripe.call_key`. tested: `Tests/Oracle/Stripe.lean`, `oracles/stripe/stripe-mock.jsonl`
- Two runs never share an idempotency key at Stripe, of one job or of two, of one application or of two, and every attempt of a run carries the run's. proved: `Lanes.Stripe.jobKey_injective`. trusts: "The Stripe adapter's IO"
- A `4xx` other than a `402` that carries Stripe's error object is read as a repeat refused or as rejected under its status, never as uncertain; and only such an answer is read as rejected. A `401`, a `400` and a `429` of Stripe's are rejected with its error code, and a `4xx` that is not Stripe's is uncertain. proved: `Lanes.Stripe.interpret_4xx`, `Lanes.Stripe.interpret_rejected`. tested: `Tests/Stripe.lean`
- limit: A rejection says its own request made no payment. An earlier attempt under the same key may have made one, as when the secret key is rolled after an answer was lost.
- An attempt is sent only before Stripe forgets a key first sent when the job's work was made. proved: `Lanes.Stripe.sendable_live`. trusts: the wall clocks of the instances that wrote and attempt the job ("The Stripe adapter's IO")
- A webhook is taken only when its header carries the HMAC, under the endpoint's secret, of its body and a time no more than the tolerance ago; the check agrees with Stripe's Python library on generated headers. proved: `Lanes.Stripe.verified_signed`. trusts: HMAC-SHA-256 is a pseudorandom function ("Cryptography"). tested: `Tests/Oracle/Stripe.lean`
- An event read from a webhook is one the payment model reports, and a status reads back from Stripe's name for it. proved: `Lanes.Stripe.event?_reported`, `Lanes.Payments.Status.ofWire?_wire`
- limit: Nothing of Stripe is run against Stripe. A repeat under a key, a `402`, a payment's moves and a webhook's event are tested against the fake only (issue #411).

## Mail and SMTP

- No text given, such as a subject or a name, can add a header field or end the header, and Bcc is in no header field; Python's `email` reads a generated message as it was written, but for two known differences. proved: `Lanes.Mail.Message.header_fields`, `Lanes.Mail.Message.header_bcc`. tested: `Tests/Oracle/Message.lean`
- The SMTP client sends a credential only on a connection whose TLS was up, whatever the configuration, and says `sent` only to a `250` after the message's end; with TLS configured it sends only `EHLO`, `STARTTLS` and `QUIT` before TLS is up, and a server reads what `DATA` sends, up to the line `.`, as the message's lines. proved: `Lanes.Smtp.Conn.step_secret`, `Lanes.Smtp.Conn.step_sent`, `Lanes.Smtp.Conn.step_private`, `Lanes.Smtp.dataLines_stuff`. trusts: "The SMTP client's IO"
- A mailbox or a list of them is read with its name exactly when the grammar of RFC 5322's `mailbox` says it is one, with RFC 2047's encoded words and RFC 6532's UTF-8, and what is read holds no control character of ASCII, so no line break, and none past ASCII of general category Cc, Cf, Zl or Zp but U+200C and U+200D; Go's `net/mail` reads the same but for thirteen known differences. proved: `Lanes.Mail.NameAddr.read?_iff`, `Lanes.Mail.NameAddr.readList?_iff`, `Lanes.Mail.NameAddr.read?_clean`, `Lanes.Mail.NameAddr.readList?_clean`. tested: `Tests/Oracle/NameAddr.lean`
- An address `NameAddr.address?` gives, of any value, is read as that value's local part and domain, and every mailbox that was read has one, its local part quoted again when it is no dot-atom. proved: `Lanes.Mail.NameAddr.address?_reads`, `Lanes.Mail.NameAddr.read?_address?`, `Lanes.Mail.NameAddr.readList?_address?`. tested: `Tests/Oracle/NameAddr.lean`
- Five lists at the bound of 65 536 characters, of the most words, encoded words, quoted characters, mailboxes and commas, are read in 41 ms, and `lake test` fails at 2 s; a text one character longer is refused before it is lexed. tested: `Tests/Oracle/NameAddr.lean`
- `Mail.separatorFormRanges` is every code point past ASCII whose NFKD, as Python's `unicodedata` gives it, holds a character of ASCII that no atom holds, a dot or U+3002. tested: `oracles/unicode/separators.jsonl`, `Tests/Oracle/NameAddr.lean`
- What the message writer writes for a mailbox reads back as its name and address, and every address the strict check takes is read as itself. tested: `Tests/Oracle/NameAddr.lean`
- limit: The reader of mailboxes refuses comments, groups, domain literals, folded lines and encoded words in a character set other than UTF-8, US-ASCII and ISO-8859-1. It refuses every format character but U+200C and U+200D: a mark of direction (U+200E, U+200F), a soft hyphen, and the tag characters of three flags. It reads letters that look alike and private-use and unassigned characters as given.
- limit: A local part and a domain take neither U+200C nor U+200D, so a Persian or Indic word spelled with one is refused there: such a domain goes as punycode, and such a local part has no other form. They take no space past ASCII, and no character whose compatibility decomposition (NFKD) holds a separator of an address, such as U+FF20 for `@` and U+2024 for `.`, nor U+3002, which UTS 46 makes `.`; the spacing accents (U+00A8, U+00B4) are among them. They do take the default-ignorable characters outside those classes, such as the Hangul fillers (U+115F, U+1160, U+3164, U+FFA0), U+034F, the variation selectors and U+2065, and U+2800.
- limit: SMTP has no idempotency key. A job with one attempt is sent at most once; with more, a message is sent twice only after an attempt whose answer was lost.
- limit: The SMTP client is not run against a provider's relay.
- limit: A reply is read within `Smtp.Limits`, and a server that says more than the reply to the command it was sent is left.
- limit: One message a session, one command at a time: no pipelining (RFC 2920), no `SIZE` checked before sending, no `HELO` after an `EHLO` refused.
- limit: No `SMTPUTF8`: a message is ASCII, its text encoded.
- limit: A message is sent to all its recipients or to none: a refused `RCPT` ends the session.
- limit: No direct delivery to recipients' domains (MX lookup): mail goes through a relay.
- limit: A name's blanks are written as given, which Python's reader collapses to one space.

## PostgreSQL and the store model

- PostgreSQL's messages read back as written, within their bounds. proved: `Lanes.Postgres.Backend.read_encode`, `Lanes.Postgres.Frontend.decode_encode`
- A connection answers requests in the order sent, never reports a failed transaction committed, and answers every request in flight `unknown` when it ends or breaks. proved: `Lanes.Postgres.Conn.run_fifo`, `Lanes.Postgres.Conn.outcome_committed`, `Lanes.Postgres.Conn.step_lost`. trusts: "The PostgreSQL client's IO"
- A request in flight keeps at most `rows_max` rows of its reply, of at most `replyBytes_max` bytes. A reply past either is read to its `ReadyForQuery`, its other rows dropped, and answered too large, and the connection stays open. proved: `Lanes.Postgres.Conn.run_kept`. tested: `Tests/Postgres.lean`, `Tests/PostgresStore.lean`
- The server answers a request's messages with one `ReadyForQuery`, after the last of them. `BEGIN` sent with a transaction's first statement is one request: `BEGIN`'s `Parse`, `Bind` and `Execute`, then the statement as it is sent alone, with one `Sync`. proved: `Lanes.Postgres.Conn.messages_ends`, `Lanes.Postgres.Conn.messages_beginThen`
- A connection binds a statement to a name only when it holds the statement's text under that name, parses one under a name only with no request in flight, under the digest of its text, and holds at most `prepared_max`. What it holds only grows at its end, each text under its digest. proved: `Lanes.Postgres.Conn.use_prepared`, `Lanes.Postgres.Conn.use_prepare`, `Lanes.Postgres.Conn.run_prepared`, `Lanes.Postgres.Conn.step_grows`, `Lanes.Postgres.Conn.run_named`
- A statement's name is `lanes_` and 24 bytes of the SHA-256 of its text, so a name holds another text only if two texts share those 24 bytes, or something else prepared a statement under a name of that form. This rests on SHA-256 cut to 192 bits having no collision anyone can find. tested: `Tests/PostgresLive.lean`
- The server has parsed every text a connection holds, under its name; it is never asked to bind a name it does not hold or to parse under one it holds, unless the session's statements were changed under the connection. A `Parse` that fails, is refused in a failed transaction, or is skipped after a refused `BEGIN` leaves the text not held, and a statement whose `Bind` fails is held. checked: `Tests/PostgresConn.lean`. tested: `Tests/PostgresLive.lean`, but for a refused `BEGIN`
- A request that used a name and is answered that the name is not its statement (`26000` after `DISCARD ALL`, `0A000` after a column's type changed, `42P05` for a name the session held) is answered `stale`, the connection closes, and the driver tries the attempt again on another connection. It is a statement's reply, so no `COMMIT` was sent. checked: `Tests/PostgresConn.lean`. tested: `Tests/PostgresLive.lean`
- limit: Behind a pooler that gives one session's statements to another connection, a statement bound to a name the backend lacks costs one attempt and one connection each time. Set `prepared_max` to 0 there (`LANES_DB_PREPARED_MAX=0`).
- limit: A scan's `LIMIT` is in its text, so each limit a caller asks for is a text of its own among the `prepared_max` a connection holds. Texts past the bound are parsed at each use.
- Rows answer a `BEGIN` sent with a statement only when the server ran the statement in a transaction. A `BEGIN` the server refuses is answered its error, and its statement is not run. A statement that fails leaves the transaction failed, and its `COMMIT` is answered rolled back. checked: `Tests/PostgresConn.lean`. tested: `Tests/PostgresLive.lean`, but for a refused `BEGIN`
- A request to PostgreSQL is due `timeout_ms` after its start and has a watcher. The watcher sleeps exactly to the deadline of the request in flight, closes the connection only for a request past its deadline, after which the connection takes no request, and leaves only when no request is in flight. proved: `Lanes.Deadline.Watch.start_due`, `Lanes.Deadline.Watch.start_watcher`, `Lanes.Deadline.Watch.start_late`, `Lanes.Deadline.Watch.start_watched`, `Lanes.Deadline.Watch.finish_watched`, `Lanes.Deadline.Watch.wake_watched`, `Lanes.Deadline.Watch.wake_sleep`, `Lanes.Deadline.Watch.wake_close`, `Lanes.Deadline.Watch.wake_leave`. trusts: "A deadline on network work", "The PostgreSQL client's IO". tested: `Tests/PostgresLive.lean`
- With a watcher that wakes when its sleep ends, no request is in flight past its deadline, the connection is closed only at the deadline of the request in flight, and there is one watcher exactly while the watch says so. checked: `Tests/Deadline.lean`
- With a password, the client trusts the server only once it proved by SCRAM that it knows the password, unless `requireScram` is off. proved: `Lanes.Postgres.Conn.onMessage_requireScram`, `Lanes.Postgres.Conn.onMessage_saslFinal`
- With TLS, the client sends only `SSLRequest` before the handshake is done, and with `channelBinding := .require` SCRAM binds the hash of the certificate the handshake gave. proved: `Lanes.Postgres.Conn.tls_first`, `Lanes.Postgres.Conn.choose_require`. trusts: "The PostgreSQL client's IO", "TLS"
- Unless asked otherwise, the client uses no TLS to this machine and full verification to any other host. proved: `Lanes.Postgres.SslMode.defaultFor_disable`, `Lanes.Postgres.SslMode.defaultFor_remote`
- The client reads connection strings, URIs and service files as libpq 18 does, but for bytes that are not UTF-8. tested: `Tests/Oracle/Libpq.lean`, `Tests/PostgresSettings.lean`
- The pool never has more than `max` connections open or being opened, nor more than `waiting_max` clients waiting. proved: `Lanes.Pool.run_size`, `Lanes.Pool.run_waiting`. trusts: "The PostgreSQL pool's IO"
- The store model allows write skew and lost updates at read committed and refuses them at serializable; a lost `COMMIT` may or may not have taken effect. proved: `Lanes.Store.write_skew`, `Lanes.Store.lost_update`, `Lanes.Store.lost_commit_either`
- PostgreSQL behaves like the store model at the isolation level chosen. trusted: "Models of external services". tested: `Tests/Oracle/Service/Postgres.lean`, `oracles/postgres/store.jsonl`
- limit: Without channel binding, SCRAM shows that the server knows the password, not that it is the server meant.
- limit: That PostgreSQL behaves like the store model is a premise tested on a few recorded runs. The model keeps at most `history_max` transactions in its serial order while one is open.
- limit: At read committed, the store model checks `append` for a free key at its answer only.

## The typed store

- A store's contract (`Db.Keeps`) is of a record of the calls and replies of every caller and every process. A record that keeps it has an order of some of the calls, each once, in which each call answered committed has its answer, run one after another from the start: of every process's calls for a durable store, of each process's for one that ends with its process. No call answered failed is in the order, it follows real time, and a call answered aborted aborts so on a database some first part of it leaves. proved: `Lanes.Db.Keeps.orders`. tested: `Tests/Contract.lean`, what it takes and refuses
- Under the contract no id is given twice, not in another process and not after a restart, whatever the store's lifetime. It is `Db.FreshIds`, part of `Db.Keeps`. tested: `Tests/Contract.lean`
- An invariant that every transaction keeps holds in every database a store that keeps the contract may come to, whoever calls it, and a call answered committed has the answer its transaction gave on such a database. proved: `Lanes.Db.Runs.invariant`, `Lanes.Db.Keeps.answered`
- `Postgres.Database` starts a program only once its migrations have run and its tables and its store's sequence are as declared, and refuses a program whose call takes more ids than a block of the store's one source, on tasks and on loops. tested: `Tests/PostgresCores.lean`, `Tests/Worker.lean`, `examples/counter/Check.lean`. trusts: the driver ("The typed store's driver")
- What callers record keeps their calls apart when each numbers its own apart, however they interleave. proved: `Lanes.Db.Record.numbered`
- Of a record no reply of which is an abort, the contract's runs are the runs the model's checker explores. proved: `Lanes.Db.Runs.allowed`, `Lanes.Db.Runs.of_allowed`
- A loop's part of a record is the part of the relay behind the gate on tasks. proved: `Lanes.Http.Direct.World.record_refines`
- PostgreSQL keeps the contract of a durable store. trusted: "Models of external services"
- The store in memory, as a step of one state (`Lanes/Db/Memory.lean`), keeps the contract of a store that ends with its process, whatever tasks and cores call it at once and over all its processes, when no two processes have numbers of calls in common and every process's calls end by `Memory.next_max`, 2^55 − 8. That no call is given more than 256 ids is in the type `Memory.step` takes. proved: `Lanes.Db.Memory.keeps`. trusts: each step is made alone, and the IO to come (issue #532 step 3) chooses each process's beginning so that processes do not meet and end by `Memory.next_max`
- A call numbered `Memory.next_max` or later is answered `unavailable` and given no ids, so ids never wrap. proved: `Lanes.Db.Memory.step_past`. tested: `Tests/Memory.lean`
- A call sent to the store in memory can run whenever it is next, and below `Memory.next_max` gives what the model's call gives: it commits unless its transaction aborts. A request named as a query is run as one, with the same answer. proved: `Lanes.Db.Memory.runs_next`, `Lanes.Db.Memory.step_eq`. tested: `Tests/Memory.lean`
- limit: The contract gives every call ids, one refused too, so `Lanes.Db.Memory.keeps` covers a process only while its calls end by `Memory.next_max`.
- limit: The store in memory bounds no table's rows. A memory that fills crashes the process, and the store is lost with it.
- A store commits a call whose transaction does not abort; the contract allows one that answers every call unavailable. not proved
- limit: The contract constrains a call answered `Failure.error` only in that it did nothing. That trying the call again could not help is the store's word, on which a worker drops a batch until its leases run out.
- limit: The contract says nothing of a call's time and seed, so a theorem holds whatever they are. That the seed is drawn at random for each call is the store's word. What must not be guessed, such as a session's token, is made from it only where that is trusted.
- An invariant of the database that every transaction of a handler keeps, at every context, holds in every database the model allows after every run, with lost `COMMIT`s, failures, calls taking effect late, and whatever moment and ids each call is given. proved: `Lanes.Db.invariant`. trusts: PostgreSQL behaves like the model ("Models of external services")
- A call that committed after retries answers what one run of its transaction answers on the state it committed against, and leaves that run's state. proved: `Lanes.Db.Retry.loop_committed`. trusts: "The typed store's driver"
- An attempt whose `COMMIT` was sent is tried again only when the server answered the `COMMIT` with a conflict. A server that says it cannot serve now (SQLSTATE classes `08` and `53`, `57P01`, `57P02`, `57P03`) drops an attempt before its `COMMIT`, which is tried again, and leaves it unknown after. proved: `Lanes.Postgres.Sql.committed_retried`. tested: `Tests/Db.lean`
- A statement past `message_max`, or a reply past the connection's bounds, fails its call with `54000` after one attempt, which is rolled back. trusts: "The typed store's driver". tested: `Tests/Db.lean`, `Tests/PostgresStore.lean`
- A scan is by the primary key or an index its table declares. A scan by any other index is refused before anything is sent. tested: `Tests/Db.lean`
- An attempt of a transaction with no operation sends nothing: it ends as the transaction's run on any database ends, and that run leaves the database as it was. Any other attempt begins with `BEGIN` and the statement of the transaction's first operation, which the schema admits. proved: `Lanes.Postgres.Sql.start_done`, `Lanes.Postgres.Sql.start_committed`, `Lanes.Postgres.Sql.start_aborted`, `Lanes.Postgres.Sql.start_first`. trusts: "The typed store's driver". tested: `Tests/PostgresStore.lean`
- An attempt ends committed only by the reply `committed` to its `COMMIT`, on tasks and on a core's loop alike: both drivers run the one `Stage.next`, and no stage a driver reaches waits for a `ROLLBACK` of an attempt that committed. proved: `Lanes.Postgres.Stage.next_committed`, `Lanes.Postgres.Stage.next_open`, `Lanes.Postgres.Stage.begin_open`. trusts: "The typed store's driver"
- A query's type has no write: its transaction leaves the database as it was and keeps every invariant of the database. proved: `Lanes.Db.Query.txn_reads`, `Lanes.Db.Query.keeps`
- A handler keeps an invariant when each request's transaction, at each context and from every database that satisfies it, has it as a postcondition. proved: `Lanes.Db.Preserves.of_wp`
- A supply of ids gives no id to two calls, whatever its calls, its fetches of a block and the number of blocks it may hold, when no call takes more than a block and the blocks fetched are disjoint. proved: `Lanes.Db.Ids.Supply.given_nodup`. trusts: a PostgreSQL sequence gives each block once, and the driver follows the supply ("The typed store's driver"). tested: `Tests/Oracle/Service/Db.lean`
- On a core's loop the driver reaches PostgreSQL over TLS, with the certificates to trust read once a core, and refuses a server whose certificate chains to none of them or is for another name; a host given as a name is looked up as the core starts and then again on a thread of its own until the core is done, and a lookup again that finds none keeps the address found before. tested: `Tests/PostgresCores.lean`, with `scripts/with-postgres --tls`; the lookups with a fake resolver. trusts: "The typed store's driver", "TLS"
- In every run of a name's lookups and a connection's TLS on a loop (`Dial.Lookups.step`, `Dial.Dialing.step`), where lookups find an address or none, the connection asks for TLS, a session is made or not, the socket reads and the handshake steps at any moment: a new connection goes to the address the last lookup that found one found, and to none only before any did; the connection is told `secured` or `insecure` once at most and neither before the handshake ends, `secured` only once the handshake is done and `insecure` once no session was made or the handshake failed, and no read of the socket goes to the connection as it came once it asked for TLS (bytes after the request for TLS in the same read are `Conn.beforeTls`'s). proved: `Lanes.Dial.Lookups.latest_run`, `Lanes.Dial.Dialing.sound_run`, `Lanes.Dial.resolved_found`, `Lanes.Dial.resolved_none`, `Lanes.Dial.route_shaking`, `Lanes.Dial.shaken_up`. checked: `Tests/Dial.lean`, with a session up, and `insecure` told for a session not made and for a handshake that fails, and an address kept through a lookup that found none. trusts: the driver routes, begins and steps as `Dial` decides ("The typed store's driver")
- A supply holds what is left of at most as many blocks of ids as its pool has connections. A process on tasks has one supply, and on loops one a core, with that core's share of the pool. proved: `Lanes.Db.Ids.Supply.move_bounded`. trusts: the driver follows the supply ("The typed store's driver")
- A process takes ids from the blocks it holds in turn, so as many calls in a row as its pool has connections take ids of different blocks. tested: `Tests/Db.lean`, `Tests/PostgresStore.lean`
- SQL migrations leave exactly the tables, columns, types, nullability, collations and primary keys the schema declares, in a database encoded in UTF-8. Indexes are not compared. tested: `Tests/Oracle/Service/Db.lean`, `Tests/Oracle/Service/Edges.lean`
- A store given counts counts, by the kind of each request, the calls begun, their attempts, the attempts a conflict rolled back, and the calls ended by outcome. trusted: "The typed store's driver". tested: `Tests/Db.lean`, `Tests/PostgresStore.lean`
- A store runs each attempt of a request its `queries` names as `BEGIN ISOLATION LEVEL SERIALIZABLE READ ONLY`, and the server refuses a write in such a transaction. trusted: "The typed store's driver". tested: `Tests/PostgresStore.lean`, `Tests/ReadOnly.lean`
- PostgreSQL answers every operation of the subset as its meaning says, on every column type, and behaves like the model at `SERIALIZABLE`: for transactions open at once, and for a call whose connection is lost. trusted: "Models of external services". tested: `Tests/Oracle/Service/Db.lean`, `Tests/Oracle/Service/Edges.lean`, `Tests/Oracle/Service/Histories.lean`, `Tests/Oracle/Service/Faults.lean`, nightly on PostgreSQL 16.16, 17.12 and 18.7 (`oracles/README.md`, "The typed store against PostgreSQL")
- The model orders text as the UTF-8 bytes the driver sends, and bytes as the lists of their bytes, never after bytes they begin. proved: `Lanes.Db.Value.compare_text`, `Lanes.Db.Value.compare_bytes`, `Lanes.Db.Value.compare_bytes_prefix`. trusts: PostgreSQL orders `text COLLATE "C"` in a database encoded in UTF-8, and `bytea`, so; tested: `Tests/Oracle/Service/Edges.lean`
- An update that keeps its row's values in a unique index holds no predicate lock on that index at `SERIALIZABLE`, and one that changes them holds a lock on that index alone. An upsert is not relieved so. tested: `Tests/PostgresStore.lean`
- At its start an application runs the migrations not yet run, each once even with instances started at once, and refuses to start when the tables it declares, or the sequence its ids come from, differ from the database's. trusted: "The typed store's driver". tested: `examples/counter/Check.lean`, `examples/rookery/Rookery/Live.lean`, `Tests/Oracle/Service/Db.lean`
- limit: The store's model requires no reply: a call may stay outstanding for ever. A theorem that needs a reply assumes `Db.Answers` of its run.
- limit: The model has a call take effect in an order that follows real time. That PostgreSQL's `SERIALIZABLE` does so is tested, not documented: by 20 chosen interleavings of two or three transactions, which the check refuses at `REPEATABLE READ` for 12, and more weakly by 2,000 generated histories a version.
- limit: No SQL arithmetic, `LIKE`, floats, JSON, joins or ids assigned inside a statement: that logic is in Lean, and an id is an input of the handler. Key and index columns are never `NULL`.
- limit: Ids are not in the order of time, and are not dense: each instance holds as many blocks of a sequence as its pool has connections and takes from them in turn, and a call that uses none of its ids leaves a gap. What is newest is said by a time column.
- limit: Inserts at once under ids that belong on one page of the key's index may conflict. Two calls at once are given ids of one block when as many calls as the pool has connections began between them. The first ids of a block belong on the index's last page, with those of the blocks fetched beside it, until the rows under them fill that page, a few hundred keys. A larger block (`Sql.Sequence.block`) makes that share of its ids smaller.
- limit: A key's index filled with these ids is about 1.6 times as large as one filled in the order of the ids, 865 pages against 538 for 196,608 rows on PostgreSQL 17: PostgreSQL splits a full page in half unless it is the index's last.
- limit: A write that would take a key or a unique value already taken does nothing and answers `false`.
- limit: Two transactions that update one row conflict at `SERIALIZABLE`, also when each is a single statement such as an increment: the second fails with a serialization failure once the first commits, and is tried again. Rows inserted, or one writer, relieve a row every request writes.
- limit: A query's transaction is not `DEFERRABLE`: a serialization failure may still roll it back, the driver then tries it again, and it may be one of the transactions whose conflict rolls another back.
- limit: A query's call whose `COMMIT` is lost is answered unknown, as a transaction's is, though it changed nothing.
- limit: The test kit's in-memory store runs a query's request as its transaction. That an attempt begins read only is tested on PostgreSQL only.
- limit: The model admits a value of any size. The driver sends at most `message_max` bytes a message (1 MiB), and PostgreSQL refuses a key or index value over a third of a page (about 2,692 bytes that do not compress). A write past either fails and writes nothing (#455).
- limit: What is assumed of PostgreSQL with no test behind it is listed in `Lanes/Services/Postgres/README.md`: durability across a crash or a failover, a server with nothing the schema does not declare, a backend ended inside `COMMIT`, more than three transactions at once.

## Jobs, the outbox and acting once

- Where every transaction of the application keeps every job of the table, with its id and work (`Queue.Keeps`), and the table starts with no id twice, no effect is sent for a transaction that did not commit, for every environment, restarts included. proved: `Lanes.Db.Worker.committed_only`
- With a receiver that honours idempotency keys, each run of a job takes effect at most once, however often it is attempted, whatever more than the model's answers the adapter's say. proved: `Lanes.Db.Worker.once_each`, `Lanes.Rpc.outside_read`. trusts: the adapter sends one key for every attempt of a run ("The worker of a jobs table")
- A run's key (`Run.key`) names its run, the job's id and the number of its runs that succeeded: a claim and a failure keep the run, a counted success of a job with a period moves it to the next, and two runs never share a run's key, under one name or under two, a name holding no colon. What is sent over HTTP may be a key the application names instead, which runs of one number share by design (the next line). proved: `Lanes.Db.Jobs.Queue.claimed_run`, `Lanes.Db.Jobs.Queue.finish_run`, `Lanes.Db.Jobs.Run.key_inj`, `Lanes.Db.Jobs.Run.key_next_ne`. checked: `Tests/Worker.lean` (`scheduledNoCrash`, with answers lost, and `scheduledCrashNoLoss`, with a crash and a restart: a schedule behind a receiver that honours keys takes effect at its second run, and a run attempted again after a crash is under its key). tested: `Tests/Worker.lean` (on PostgreSQL, a schedule's second run)
- Of one table name, two attempts over HTTP under one key are of one run, or of runs of one number whose works name one key: a key the application names holds no colon by its type, and is sent with the run's number after the first run. A key in a call's header that the application does not name is replaced. Two tables given one name share keys, since a run does not name its table. proved: `Lanes.Db.Jobs.Run.sentKey_inj`. trusts: `Jobs.http` sends `Run.sentKey` in its header ("The worker of a jobs table"). tested: `Tests/Worker.lean`
- Where no job of a table runs again, at most one effect a service that honours keys may have had is of each job. proved: `Lanes.Db.Worker.once_per_job`
- limit: A run's number is an `Int64` that wraps: a schedule's key repeats after 2^64 successes.
- With one attempt per job (`attempts_max := 1`, no period), a service that takes no key has each effect at most once. checked: `Tests/Worker.lean`
- A job is leased to one claim: a claim of a job that is not pending, or not yet due, changes nothing and answers no job. proved: `Lanes.Db.Jobs.Queue.claim_stale`
- In a table with one job per key, a claim that answers a job leaves every job of its id due `lease_ms` after the claim's time (in `Int64`, as the row holds it) with its lease counted once more, and a claim of that job before that time changes nothing and answers no job. proved: `Lanes.Db.Jobs.Queue.claim_leases`, `Lanes.Db.Jobs.Queue.claim_held`, `Lanes.Db.Jobs.Queue.one_per_key`
- A claim of a pending job due, with attempts left, answers it with one more attempt counted. proved: `Lanes.Db.Jobs.Queue.claim_takes`, `Lanes.Db.Jobs.Queue.claim_attempts`
- A finish that counted leaves the job the next lease, so a second answer to the same attempt changes nothing and is not counted. proved: `Lanes.Db.Jobs.Queue.finish_counted`, `Lanes.Db.Jobs.Queue.finish_once`
- A claim out holds one of the worker's `batch_max` places and the attempt at its job takes the place over: the answer to a claim the worker holds, committed with a job, starts the attempt in the step that reads it, and the places taken never pass `batch_max`. proved: `Lanes.Db.Worker.claimed_runs`, `Lanes.Db.Worker.within`. checked: `Tests/Worker.lean` (`held`)
- A listing short of its limit lists every pending job due, and a worker claims the earliest jobs of a listing whenever its salt plus its count of listings is a multiple of `spread`. proved: `Lanes.Db.Jobs.Queue.listDue_all`, `Lanes.Db.Worker.chosen_earliest`
- Two workers on one table make no attempt at one job under one lease, also when both claim the same job of a listing. checked: `Tests/Worker.lean`
- The answers of several attempts are recorded in one transaction: an answer whose lease is not its job's changes nothing, and the rest of the batch is recorded as without it. proved: `Lanes.Db.Jobs.Queue.finishAll_skips`, `Lanes.Db.Jobs.Queue.finishAll_stale`
- A worker keeps an answer until a transaction that records it commits or is refused for good: a batch that conflicted, found no connection, has an unknown result or no reply in time is written again, and the second record changes nothing. checked: `Tests/Worker.lean` (`failed` with a store that fails calls, `lost`, `late`)
- limit: A batch of answers the store refuses with an error it reports as permanent is dropped. Its jobs stay leased and are attempted again when the lease runs out.
- Acting once: on the database a committed run of `once key body` left, a run of `once key body'`, of any body, changes nothing and answers the same. proved: `Lanes.Db.Keys.once_again`
- A run under a key that committed stays a no-op after other transactions have run: that needs every one of them to keep the key's row. not proved
- limit: A lease (`lease_ms`) must outlast an attempt (`attempt_ms`) and the wait of its answer for its batch, on the worker's clock, or a job may be attempted twice at once. The key makes the second take no effect.
- limit: A lease is written and judged by each claimer's own clock: a claim at `now_ms` leases until `now_ms + lease_ms` and takes a job due by its own `now_ms`. The clocks of the instances that work one table must differ by less than `lease_ms` less the longest attempt, or an instance whose clock is ahead claims a job another is still attempting. The key makes the second take no effect.
- limit: A claim not answered within `lease_ms` of its sending, by the worker's clock, loses its place, and its answer is dropped: the job it leased is due again, with that attempt counted.
- limit: An attempt counts at its claim: a worker that dies between a claim and the attempt spends one.
- limit: A claim or an attempt lost, or a restart of the worker, which loses the answers it holds, leaves the job leased. It is due again when the lease runs out.
- limit: That a job is attempted until it is done or given up, in every fair run, is not one theorem: the store's model may fail every call.
- limit: Workers on one table still roll back some of each other's claims and batches of answers. Jobs whose ids, keys or due times are neighbours share a page of an index, and PostgreSQL locks what a `SERIALIZABLE` transaction read by page. A call rolled back is tried again, and a batch is open for two round trips an answer, so several workers that never rest roll back more batches than single answers (`Worker.Config.finish_max`).
- limit: Enqueues at once whose keys are neighbours in order may roll each other back: each reads that its key is free on the page of the key's index where its neighbour inserts. Keys far apart in order do not.
- limit: On a table PostgreSQL has no statistics for, a listing may read every job due, not only its limit. It is read only and a claim reads one job by its id, so it rolls back no claim.

## Behaviours: servers and acting once

- `Server.system spec` implements its spec, in an environment that loses, duplicates, crashes and restarts nothing. proved: `Lanes.Server.implements`
- A request to `Server.system spec` is answered. not proved
- A server behind `Once.actor` implements `once` of its service in every environment without process restarts, links duplicating included. proved: `Lanes.Once.server_implements`
- limit: `Once.actor`'s memo is lost at a restart, as every actor's state is. A request whose effect is in the database is acted on once under a stored key (`Keys.once`).

## The checker

- A complete PASS means each `always` property holds in every reachable state of the instance, within its bounds, process restarts included. proved: `Lanes.Check.system_sound`, `Lanes.Check.system_sound_of_respects`
- A report is `ok` exactly when it records no failure, a complete search and no fingerprinting; that the search records them rightly is the theorems above. proved: `Lanes.Check.Report.ok_iff`, `Lanes.Check.Report.passed_iff`, `Lanes.Check.Report.exitCode_eq_zero_iff`
- A failure that `Check.fuzz` reports is a real run of the semantics. not proved
- A test program exits 0 only when every result passed (`Testing.exitCode`). not proved
- A reported violation is a real run of the semantics, also from the fingerprinted checker, whose pass is not exhaustive. proved: `Lanes.Check.system_violated`, `Lanes.Check.fingerprint_violated`
- A complete PASS of a refinement check means every run's inputs and outputs are a trace of the spec, of the instance only. proved: `Lanes.Check.refines_sound`, `Lanes.Check.refines_traces`
- A complete PASS of a refinement check against `once` of a service (`Service.onceMonitored`) means every run is a trace of that spec. not proved
- limit: A PASS is sound only when `==` on actor states is equality. A property that reads the order of messages on an unordered link makes it unsound.
- limit: A bounded or fingerprinted pass is not a complete one. A pass finds bugs; a claim rests on a theorem.

## The proof layer

- Every run of a system that implements a service has a sequential history of the service that produces each output, takes each input after it arrives, and orders an output handed over earlier before that input's effect. proved: `Lanes.System.Implements.history`, `Lanes.System.Implements.produced`
- A leads-to proved where the process never restarts holds where it may, in a fair run, from any position after which it does not restart. proved: `Lanes.System.LeadsTo.unlessRestart`
- `System.Implements`, weak simulation to `Service.spec`, is linearizability as Herlihy and Wing define it. not proved
- limit: A timer is obliged to fire only if it stays pending and no step arms it again: a watchdog that is pinged forever never barks in a fair run.
- limit: A spec's deadlines pass as visible steps. How long a deadline lasts is not modelled.
- limit: Liveness theorems are about fair runs of the semantics. That the runtime's runs are fair is not proved, and "eventually" carries no bound.
- limit: No liveness holds across a process restart. A leads-to holds only from a position after which the process does not restart, and nothing obliges a run to stop restarting.

## Data and the standard library

- A type `lanes_data` derives JSON or CBOR for reads back what it writes, and is never `null`, by construction. proved: `Lanes.Json.Codec.ofAlts`, `Lanes.Cbor.Codec.ofAlts`
- The JSON parser accepts exactly RFC 8259's grammar within its limits, and reads back what the printers write. proved: `Lanes.Json.parse_iff`, `Lanes.Json.parse_compress`
- The CBOR decoder reads back what the encoder writes within its limits and refuses an input over its size; the deterministic encoding is canonical; both read and write as RFC 8949 and cbor2 do. proved: `Lanes.Cbor.decode_encode`, `Lanes.Cbor.decode_tooLarge`, `Lanes.Cbor.encodeDeterministic_eq_of_equiv`. tested: `Tests/Cbor.lean`, `Tests/Oracle/Cbor.lean`
- Base64, Base32, PEM, quoted-printable, UTF-16, varints and CSV read back as written, within their limits, and agree with Go's standard library on generated cases but for the differences `oracles/README.md` lists. proved: `Lanes.Base64.decode_eq_some_iff`, `Lanes.Base32.decode_eq_some_iff`, `Lanes.Pem.decode_write`, `Lanes.QuotedPrintable.decode_quotedPrintable`, `Lanes.Utf16.decode_eq_some_iff`, `Lanes.Varint.readU_encodeU`, `Lanes.Csv.parse_write`
- A binary64's bits, but a NaN's, are written as a decimal that reads back as the same bits; no decimal that rounds to them has fewer digits, and none with as few digits is nearer them; and digits with a power of ten are rounded to the nearest binary64, ties to even. proved: `Lanes.Binary64.parse_format`, `Lanes.Binary64.shortest_minimal`, `Lanes.Binary64.shortest_nearest`, `Lanes.Binary64.nearest_iff`
- The float parser reads exactly the texts of its grammar (`Binary64.Text`) that are 4,096 bytes or shorter, each as the binary64 nearest the number written, ties to even, whatever the size of its exponent, and as an infinity from the midpoint above the largest finite number on; it refuses every other text. The grammar is Go's `strconv`'s and wider than JSON's: it reads `+5`, `.5`, `5.`, `0005`, `Inf`, `+Inf` and `NaN`. The JSON reader does not call it and refuses those (`Tests/Json.lean`). proved: `Lanes.Binary64.parse_iff`, `Lanes.Binary64.ofDecimal_iff`, `Lanes.Binary64.nearest_iff`
- The float grammar and the decimal written are Go's `strconv`'s on generated cases, at and beside the midpoints, at the longest text and at exponents of 8,191 to 8,193, but for the differences `oracles/README.md` lists. tested: `Tests/Oracle/Float.lean`
- Of two shortest decimals equally near a binary64, the one with an even last digit is written, as Go writes; no theorem says which. tested: `Tests/Oracle/Float.lean`
- `Float.shortest` and `Float.parse?` are `Binary64.format` and `Binary64.parse` on the bits `Float.toBits` gives and `Float.ofBits` takes. Lean defines neither, so no theorem says they are a `Float`'s IEEE 754 bits; they are on the machine's own zeros, smallest and largest subnormal, smallest normal, largest finite number, infinities and a NaN. tested: `Tests/Oracle/Float.lean`
- limit: The float parser's time grows with a text's bytes, 10% faster than in proportion at the bound: 4,096 bytes of digits took 2.2 ms compiled and 2,048 took 1.0 ms. `lake test` fails over 50 ms, or when 4,096 bytes take three times as long as 2,048 (`Tests.Oracle.Float.timeTests`).
- DER is read exactly when it is what the writer writes for a tree within the limits of bytes and of depth, which are below 2^32 bytes; an INTEGER of at most `Der.maxIntegerBytes` bytes, an OBJECT IDENTIFIER of at most `Der.maxOidBytes`, a BIT STRING, a BOOLEAN, a UTCTime of 1950 to 2049 and a GeneralizedTime of the years 0 to 9999 are each read exactly from the node their writer gives; and it agrees with Go's `encoding/asn1` on generated cases but for the differences `oracles/README.md` lists. proved: `Lanes.Der.read?_eq_some_iff`, `Lanes.Der.read?_encode`, `Lanes.Der.int?_eq_some_iff`, `Lanes.Der.bits?_eq_some_iff`, `Lanes.Der.bool?_eq_some_iff`, `Lanes.Der.oid?_oid`, `Lanes.Der.oid_of_oid?`, `Lanes.Der.utcTime?_utcTime`, `Lanes.Der.utcTime_of_utcTime?`, `Lanes.Der.generalizedTime?_generalizedTime`, `Lanes.Der.generalizedTime_of_generalizedTime?`. tested: `Tests/Oracle/Der.lean`
- limit: DER is read with one tag byte, so no tag number past 30, and a time in whole seconds and UTC, as RFC 5280 writes it.
- limit: DER is read through a list of its bytes, about 24 bytes of memory for each, within `Der.Limits.maxBytes`, 1 MiB unless given.
- `Der.read?` reads 1 MiB of elements beside one another, of INTEGERs of the limit of 2,049 bytes and of OBJECT IDENTIFIERs of the limit of 64 bytes within 10 s each, and 500,000 elements beside one another on the stack of a module's initialisation; `Der.int?` and `Der.oid?` refuse a content of 1 MiB within 1 s. Measured on a loaded machine: 0.2 s, 0.7 s and 0.9 s for each 1 MiB, 41 ms for the refusals. tested: `Tests/Oracle/Der.lean`
- limit: `Der.int?` reads an INTEGER of at most 2,049 bytes and `Der.oid?` an OBJECT IDENTIFIER of at most 64, and neither bound can be raised: past them the arithmetic on one number takes time that grows with the square of its length. So `PublicKey.ofSpki?` reads an RSA key of at most 16,384 bits.
- limit: `Der.write` uses stack for each element beside another.
- RFC 3339 and HTTP dates, IP addresses and CIDR prefixes, URI references and media types read back as printed, as in Go's standard library on generated cases. proved: `Lanes.TimeFormat.parseRfc3339_print`, `Lanes.TimeFormat.parseHttpDate_print`, `Lanes.Ip.parse_print`, `Lanes.Ip.Prefix.parse_print`, `Lanes.Url.parse_print`, `Lanes.MediaType.parse_format`
- `Path.under` gives the root followed by names that are none of `.`, `..` or empty. proved: `Lanes.Path.under_names`
- File types by extension and by content, public suffixes and Unicode case folding agree with Go's `mime` and `http.DetectContentType`, the Public Suffix List's tests and Python's `str.casefold`, at pinned versions. tested: `Tests/Oracle/FileType.lean`, `Tests/Oracle/Sniff.lean`, `Tests/PublicSuffix.lean`, `Tests/Oracle/CaseFold.lean`
- A token bucket whose `period_ms` is above zero allows at most `burst + rate · w` in a window of `w`, of requests in the order of their times, and a table of buckets holds at most `maxKeys`. proved: `Lanes.RateLimit.allowed_le`, `Lanes.RateLimit.Table.size_allow_le`
- A log record renders as one line of JSON with no control character, whatever it holds. proved: `Lanes.Log.render_oneLine`. trusts: "Writing log lines"
- The `multipart/form-data` parser refuses a body over its limits, and `Inflate`, gzip and zlib decoding never give more output than their `max`, gzip over all the members of a body, by the bounds inside their loops, and a literal at the bound is refused; they agree with Go's `mime/multipart` and `compress/flate` on generated and edited inputs, but where Go is laxer. proved: `Lanes.Multipart.parse_tooLarge`, `Lanes.Inflate.size_le`, `Lanes.Inflate.symbols_refuses_literal`, `Lanes.Gzip.size_le`, `Lanes.Zlib.size_le`. tested: `Tests/Oracle/Multipart.lean`, `Tests/Oracle/Compress.lean`
- limit: Case folding does not normalize: fold the `Unicode.nfc` of a text, and normalize what folding gives.
- A code point's Unicode general category is the one its run of the generated table gives, whatever the table holds, and is the one Python's `unicodedata.category` gives for every code point of Unicode 15.1.0. proved: `Lanes.Unicode.RunTable.get_ofRuns`, `Lanes.Unicode.generalCategoryOf_eq_runs`. tested: `Tests/Oracle/GeneralCategory.lean`
- `Unicode.nfc` and `Unicode.nfd` leave text below U+00C0 unchanged, whatever their tables hold, and return it without building it again, which is what the tables would give; they give the normal forms of Unicode 15.1.0 on every line of `NormalizationTest.txt`, and Python's `unicodedata.normalize` gives the same on generated text. proved: `Lanes.Unicode.nfc_of_lt`, `Lanes.Unicode.nfd_of_lt`, `Lanes.Unicode.nfc_eq`, `Lanes.Unicode.nfd_eq`. tested: `Tests/Oracle/Normalize.lean`
- A normal form is its own normal form, and composing does not change what a text decomposes to: `nfc (nfc s) = nfc s`, `nfd (nfd s) = nfd s`, `nfd (nfc s) = nfd s` and `nfc (nfd s) = nfc s` for every text, by three facts about the tables that `Unicode.Normalization` carries as proofs and its reader keeps true by leaving out a line that breaks one. proved: `Lanes.Unicode.nfc_nfc`, `Lanes.Unicode.nfd_nfd`, `Lanes.Unicode.nfd_nfc`, `Lanes.Unicode.nfc_nfd`. tested: `Tests/Oracle/Normalize.lean` (no line of Unicode 15.1.0's data is left out)
- `Unicode.nfc` and `Unicode.nfd` give the forms UAX #15 defines. not proved
- `Unicode.nfcWithin` and `Unicode.nfdWithin` refuse a text of more bytes than the caller allows; a megabyte below U+00C0 is read in under a quarter of the time a megabyte of marks takes to compose, and that one is composed and decomposed within five seconds each. tested: `Tests/Oracle/Normalize.lean`
- limit: `Unicode.nfc` and `Unicode.nfd` take a text of any size: text from outside goes through `Unicode.nfcWithin` or `Unicode.nfdWithin`.
- A code point's Bidi_Class and its marks (Default_Ignorable_Code_Point and the other properties of `Lanes/Lib/Unicode/Marks.lean`) are the ones their runs of the generated tables give, whatever the tables hold; for every code point of Unicode 15.1.0, the Bidi_Class is the one Python's `unicodedata.bidirectional` gives, and the PRECIS derived property (RFC 8264 §8), the properties its rules read and the width and lowercase mappings are the ones `precis_i18n` 1.1.0 and Python give. proved: `Lanes.Unicode.bidiClassOf_eq_runs`, `Lanes.Unicode.marks_eq_runs`. tested: `Tests/Oracle/Precis.lean`
- What `Precis.Profile.enforce` gives under RFC 8265's UsernameCaseMapped, UsernameCasePreserved or OpaqueString is at most `maxBytes` of UTF-8, not empty, left alone by the profile's mappings, allowed by its string class with RFC 5892's contextual rules, and within the Bidi Rule; it is what the profile's mappings settle the input to; enforced again it is itself, whatever the tables hold; and it is what `precis_i18n` 1.1.0 gives on RFC 8265's examples and on generated strings, but for final sigma and halfwidth Hangul, in the limits below. `Precis.Profile.equivalent` holds of two strings exactly when both are enforced to the same one, so a refused string is no account's. proved: `Lanes.Unicode.Precis.Profile.enforce_conforms`, `Lanes.Unicode.Precis.Profile.enforce_of_conforms`, `Lanes.Unicode.Precis.Profile.enforce_enforce`, `Lanes.Unicode.Precis.Profile.settle_of_enforce`, `Lanes.Unicode.Precis.Profile.equivalent_iff`. tested: `Tests/Oracle/Precis.lean`
- limit: PRECIS case mapping reads no neighbours: U+03A3 becomes U+03C3 wherever it stands, where Unicode's Final_Sigma, and Python's `str.lower`, give U+03C2 at the end of a word.
- limit: A user name profile refuses a halfwidth Hangul letter: its decomposition mapping (RFC 8264 §5.2.1) is a compatibility jamo, which the IdentifierClass does not allow. `precis_i18n` maps it by NFKC, to a conjoining jamo.
- limit: PRECIS checks the string class after the mappings and NFC, in RFC 8264 §7's order, in every profile. RFC 8265 checks it before them (§3.3.2, §3.4.2, §4.2.1), and so refuses names and passwords this order takes and changes: U+212B, the jamo U+1100 U+1161 (becoming U+AC00), U+037E (becoming `;`), U+1FEF and `l` U+0387 `l`.
- limit: PRECIS does not compare letters that look alike: `аdmin` with the Cyrillic U+0430 is accepted by all three profiles and is not `admin`.
- limit: A PRECIS user name is one userpart, with no space (RFC 8265 §3.1). A name of several parts is the application's to split.
- limit: A recursive type has no derived JSON or CBOR: a codec is a value, and `lanes_data` cannot define one that refers to itself.
- limit: A CBOR value holds no float width: the encoder writes the shortest that holds the value.
- limit: The CBOR decoder does not refuse a map with a key twice, does not check what a tag holds, and reads one item, not a sequence.
- limit: A table's columns are 64-bit: `Int` and `Nat` have no column, since a value that does not fit would not read back.
- limit: `Path.under` reads text, not the file system: a symbolic link below the root can lead outside it.
- limit: IPv6 zones (`fe80::1%eth0`) are refused, also in URLs, and a leap second (`23:59:60`) is not a time.
- A stored stream, which `Deflate` writes for data the fixed code would make larger, is read back by `Inflate` as the data and ends where the stream ends, whatever follows it; gzip and zlib read back such data of 65534, 65535, 65536 and 131070 bytes. proved: `Lanes.Inflate.inflateFrom_stored`. tested: `Tests/Compress.lean`
- limit: `Deflate` has no code of its own per block, so it compresses text less than zlib does. That `Inflate` reads back what `Deflate` writes with the fixed code is tested, not proved.
- limit: A multipart body is read whole, bounded by `ServerConfig.maxBodyBytes`. A streamed upload is not parsed as a form.
- limit: A part's header lines are read as RFC 5322 has them now: no folding, names that are tokens, values in UTF-8.
- limit: The server compresses only whole responses, not streamed ones, on the connection's thread.
- limit: Compression is off by default: a compressed page that holds a secret and text an attacker chose leaks the secret through its size (BREACH).

## Bound C

- A key is signed with only if its public half, read back from OpenSSL's DER, is a valid RSA or P-256 key. proved: `Lanes.PublicKey.ofSpki?_spki`. trusts: "The signing key". tested: `Tests/Sign.lean`
- `Bytes.same a b` holds exactly when `a = b`, of the Lean reference. proved: `Lanes.Bytes.same_iff`. trusts: "The C"
- Bound C computes what its Lean reference computes, on the references and published vectors. trusted: "The C". tested: `Tests/Crypto.lean`
- ChaCha20-Poly1305 decrypts what it encrypted under the same key, nonce and associated data, and what it encrypts is 16 bytes longer, of the Lean reference. proved: `Lanes.Aead.decrypt_encrypt`, `Lanes.Aead.size_encrypt`. trusts: "Authenticated encryption"
- AES-256-GCM and ChaCha20-Poly1305 encrypt and decrypt as the GCM specification's and RFC 8439's vectors and Project Wycheproof's say, and decrypt nothing whose key, nonce, associated data, ciphertext or tag was changed, on generated inputs. trusted: "Authenticated encryption". tested: `Tests/Aead.lean`, `Tests/Wycheproof.lean`
- HKDF gives as many bytes as asked, up to 8160, from a pseudorandom key of at least 32, and computes RFC 5869's test cases and Wycheproof's. It is Lean over the bound HMAC-SHA-256. proved: `Lanes.Hkdf.size_expand`. trusts: "The C". tested: `Tests/Hkdf.lean`, `Tests/Wycheproof.lean`
- Ed25519 signs and checks as RFC 8032's vectors and Wycheproof's say, and X25519 computes RFC 7748's vectors and Wycheproof's. trusted: "Ed25519, X25519 and P-256". tested: `Tests/Curve.lean`, `Tests/Wycheproof.lean`
- ECDH on P-256 computes RFC 5903's vector and Wycheproof's. A secret key is a number from 1 to the group's order less one, and a public key a point of the curve written in full: the point at infinity, a compressed point and a point off the curve are no key. trusted: "Ed25519, X25519 and P-256". tested: `Tests/Curve.lean`, `Tests/Wycheproof.lean`
- A signature made with a private key is the one OpenSSL's command and Python's `cryptography` make, ECDSA's as RFC 6979 makes it. trusted: "The signing key". tested: `Tests/Sign.lean`
- A signature checks under an RSA or P-256 key as the published vectors say, and RSA's check agrees with its Lean reference. trusted: "The signature check". tested: `Tests/Signature.lean`
- An HTTPS call reaches only a server whose certificate chains to the trust store and is for the name or address called. trusted: "TLS". tested: `Tests/Tls.lean`
- A response framed by the end of the connection is taken only after the server's `close_notify`. trusted: "TLS". tested: `Tests/Tls.lean`
- A client session started from `Tls.Trusted` reads no file: the certificates are read once, and verify after their file is gone. trusted: "TLS". tested: `Tests/CoresTls.lean`
- limit: A nonce used twice under one key of `Aead` gives away the difference of the two messages and lets tags be forged. No type prevents it: the caller counts nonces, or draws each from `randomBytes` for fewer than 2^32 messages a key.
- limit: An Ed25519 public key of small order is taken, and a signature is checked without the cofactor, as OpenSSL does. A protocol that needs one signature to check for one key and message only checks the key itself.
- limit: A key held as bytes in Lean (`Aead.Key`, a secret key of `Ed25519`, `X25519` or `P256`, HKDF's output) is not cleared when it is dropped. Nor is the copy OpenSSL's decoder makes of a P-256 secret key on each `publicKey` and `shared`.
- limit: `P256.SecretKey.ofBytes?` compares the key with the group's order as a Lean `Nat`, in a time that may depend on the key. It runs once a key.
- limit: HKDF calls the bound HMAC once for each 32 bytes: 1 µs for 32 bytes and 219 µs for the 8160 of its limit, where OpenSSL's HKDF took 30 µs. measured: once by hand, on an Apple M-series machine under load.
- limit: P-256 reads the secret key and computes its public key again on every call: `publicKey` takes 24 µs and `shared` 78 µs, against 32 µs and 64 µs for X25519; `P256.PublicKey.ofBytes?` takes 23 µs and `P256.SecretKey.ofBytes?` 14 µs, in Lean's `Nat`. measured: once by hand, on the same machine.
- limit: That the C files of `native/` declare OpenSSL's functions as the linked OpenSSL 4.1.0 does is checked only against the system's headers, 3.0 on Ubuntu 24.04 (`scripts/tls-declarations.py`).

## The test kit

- A counterexample that the search for a handler (`Lanes/Testing/FindDb.lean`) finds is a real one: from a database the invariant holds of, a transaction of the handler commits one it does not hold of, so the handler does not preserve it. proved: `Lanes.Find.Counterexample.refutes`
- A search for a handler that found no counterexample and hit no bound leaves none among the requests and contexts it tried, from every database of at most `rows_max` of its candidate rows, whose keys are keys when `keyed`. proved: `Lanes.Find.Problem.search_none`
- limit: The candidate rows of a search for a handler are the pools' values for each column, the values the requests name on the empty database, and the keys they name and one row a key they write on each database of one candidate row (`Find.Problem.of`). A key or a value reached only from a database of two rows is not tried, and a pass says nothing of databases of other rows.
- A counterexample that the search for an actor (`Lanes/Testing/FindActor.lean`) finds is a real one: the invariant fails at `init`, or a step or a restart from a state it holds of leaves one it does not, so it is not an inductive invariant (`Actor.Inductive`, what `actor_invariant` proves). proved: `Lanes.Find.Actor.Counterexample.refutes`
- A search for an actor that found no counterexample and hit no bound leaves none among what it tried: the invariant holds at `init`, and from each state of its `states` it holds of, each step of a message of `messages` at a context of `contexts`, and each restart at a moment of `moments`, keeps it. proved: `Lanes.Find.Actor.Problem.search_none`
- limit: The states of a search for an actor are `init`, the pools' values of the state's type and the states given, with those that one step or restart reaches from them (`Find.Actor.Problem.of`, `harvest` times); its contexts are, by default, each sender (the actors `ids` names among them) at two times with two seeds, and its restarts two moments (`Find.Actor.contextsOf`). A pass says nothing of other states, of a message no pool makes, or of a context or moment not tried.
- limit: The fake S3 checks signatures with the functions the client signs with, so it agrees with the client by construction. That they are S3's is tested against AWS's vectors (`Tests/SigV4.lean`).
- limit: Without the `openssl` command the fake provider issues no ID token.

## Tooling

- `partial`, `unsafe`, `axiom`, `panic!`, `unreachable!`, `implemented_by`, `extern`, `native_decide`, `bv_decide`, `+native`, `ofReduceBool` and C are only in files `TRUSTED.md` lists with a line count, and no file has `sorry`, `admit` or `sorryAx`. checked: lint `trusted-listed`, `trusted-size`, `no-sorry`
- A seam, which is a file in a directory `IO` or a declaration named `classify`, `answer`, `interpret` or `again`, gains no arm and no `catch` that takes every case. The ones it had are counted by file in `LanesCli/seams-baseline.txt` (#468), which `lanes lint --fix` only lowers. A pure classifier of another name, `let some x := y | …` and `if let` are not seen. checked: lint `seams`
- The core imports no service, nothing executable imports the proof layer, and the library uses no Mathlib. checked: lint `layering`, `LanesCli/Layers.lean`
- A line of a `def`, other than a statement (`Prop`), that drops a record update, a `push`, an `erase` or an `insert`, or moves a bound by one, in a file whose theorems a claim names, is reported when no proof and no test fails on it; a failed build counts as a kill only at a Lean error at a line, and a timeout, a signal or a machine's failure is an error of the run. The report fails on an error or a missing shard, never on a survivor. checked nightly: `scripts/mutants.py --generated`, `.github/workflows/mutants.yml`

## Counter

- The count never passes its limit, in every database the store may hold. proved: `Counter.within_always`, `Counter.preserves`. trusts: PostgreSQL at `SERIALIZABLE` behaves like the store's model
- limit: An increment whose result is unknown is answered `504` and is not sent again by the application: the count may or may not have changed, and the client looks before it tries again. No idempotency key makes a second try safe.

## Bank

- No balance is ever negative, and money is conserved, for any number of accounts, in an environment that loses, duplicates and crashes nothing, also when the process restarts. proved: `Bank.balance_nonneg`, `Bank.money_conserved`, `Bank.money_conserved_restarts`

## Key-value store

- It implements the map spec for all keys, values and front ends, on links that do not duplicate and without process restarts; with a read cache it does not, in any environment, for any instance with a key, a value and a front end. proved: `KV.implements`, `KV.caching_not_implements`

## Watchdog

- There is a fair run in which the keeper pings forever, the dog's timer is pending at every position and the dog never barks. proved: `Watchdog.exists_fair_run_never_barks`

## Payments

- The service makes at most one payment for each order, in every run, under every fault the payment model allows, with retries, lost commits and process restarts. proved: `Shop.charged_at_most_once`. trusts: "Models of external services"
- A charge is failed at once when Stripe rejected it with a status other than `429`, and only then, and its job's note is the status and Stripe's error code; a `429`, a repeat refused and an uncertain answer are tried again. proved: `Shop.classify_rejected`, `Shop.classify_fatal`. tested: `examples/payments/Check.lean`
- A charge failed by a rejection may have its order paid, and the shop's model reaches both. checked: `examples/payments/Check.lean`
- A webhook about the payment the shop made for a charge names that charge; one about another shop's payment, or without the shop's name, says nothing; and a webhook changes only an order of its payment's amount. proved: `Shop.hook?_create`, `Shop.hook?_other`, `Shop.hook?_named`, `Shop.settle_amount`
- Served on PostgreSQL with a fake Stripe, an order is charged once, under one key, when the first attempt is refused and when its answer is lost, is paid by the webhook alone, and is not charged once its key's time is past. tested: `examples/payments/Check.lean`
- limit: `Shop.charged_at_most_once` is of the model, whose keys do not expire. At Stripe it holds while wall clocks are right to within the 12 hours between `Config.key_ms` and Stripe's 24.

## Reminders

- A reminder is delivered only once every database the store may hold has it, and at a service that honours keys none takes effect twice. proved: `Reminders.delivered_committed`, `Reminders.delivered_once`. trusts: "Models of external services"
- limit: A reminder due while no process runs is late: nothing delivers it until a process runs.
- limit: Reminders that are over stay in the table: nothing removes them.
- limit: That no more than `maxReminders` reminders wait is checked on a small instance (`examples/reminders/Reminders/Check.lean`), not proved.

## To-do list

- Every transaction keeps a user's to-dos unique by title and to-dos unique by id, so every database the store model allows after every run does. proved: `TodoDb.preserves`, `TodoDb.unique_always`. trusts: "Models of external services"

## Uploads

- No more uploads are under way than the bound. proved: `Upload.system_uploads_le`
- The system is `Server.system` of its service, the function the proof also takes as the spec, so it implements it in an environment that loses, duplicates, crashes and restarts nothing. proved: `Upload.implements`

## Sign-in

- The same person signing in again is the same member, a member being the issuer and subject the sign-in verified. proved: `SignIn.register_again`
- Two people are two members. not proved

## Chat

- The chat room stays within its bound in every reachable state. proved: `Chat.system_bounded`
- The system is `Server.system` of its service, the function the proof also takes as the spec, so it implements it in an environment that loses, duplicates and crashes nothing. proved: `Chat.implements`

## rookery

- A request changes only the rows of the account it is made as, so only a post's author deletes it. proved: `Rookery.others_kept`, `Lanes.Db.Txn.All.others`
- No window holds more than `maxPerWindow` posts and no account more than `maxFailures` failed log-ins, in every database the store may hold. proved: `Rookery.bounded_always`. trusts: "Models of external services"
- A log-in's transaction that commits read, for the log-in's name, the hash the request says its password was checked against, or no member where the request says none was stored. proved: `Rookery.logIn_against`
- A log-in checked against a hash that was stored again since opens no session, on one script beside the store's model. checked: `examples/rookery/Check.lean`
- The bridge checks a log-in's password against the stored hash it is given, and on PostgreSQL a log-in at a new cost stores the hash again. tested: `examples/rookery/Check.lean`, `examples/rookery/Rookery/Live.lean`
- The hash a log-in's password is checked against is the one `arrive` read in a transaction of its own (`examples/rookery/Rookery/Serve.lean`), and a log-in whose transaction aborts is answered `503`. not proved
- Its bridge reads the relay (`Http.Direct.Reads`), so what "Every application" claims of a handler's application holds of it. proved: `Rookery.bridge_reads`
- limit: A log-in that arrives while another log-in stores the member's hash again at a new cost, or while the name's sign-up commits, is answered `503` and succeeds when sent again. No request changes a password.

## Shared expenses

- Each group's balances add up to zero in every reachable state, for every environment, restarts included. proved: `Expenses.balanced`

## Every application

- A request that waits at the gate of an application whose logic is a handler is answered with the bridge's reading of a reply of the store under its id, or with `504` after its deadline passed, in a fair run in which the gate does not crash and the process does not restart, for a bridge that reads the relay (`Http.Direct.Reads`). proved: `Lanes.Db.Relay.fronted_pending_answered`. trusts: the runtime's runs are fair ("Progress"). checked: `Tests/Direct.lean`
- On loops, as such an application is served where a loop can serve it, the same holds of a run in which the process does not restart, the core's ticks pass each deadline that stays armed and what waits to leave leaves. proved: `Lanes.Http.Direct.World.Run.pending_answered`. trusts: a core's ticks and loop do so ("Progress"). checked: `Tests/Direct.lean`
- The store's reply to a request the gate admits is handed to the gate, which answers with it a request that still waits, so only a deadline that passes first makes the answer `504`: in a fair run in which the store answers every call (`Db.Answers`), neither the gate nor the relay crashes, the process does not restart, and nothing is lost from the gate to the relay, from the store to the relay and from the relay to the gate. proved: `Lanes.Db.Relay.fronted_admitted_replied`. trusts: the runtime's runs are fair and the store answers every call ("Progress")
- On loops the same holds of a run in which the store answers every call, the process does not restart, the gate is given each output of the relay that waits for it and what waits to leave leaves. proved: `Lanes.Http.Direct.World.Run.admitted_replied`. trusts: a core's loop does so and the store answers every call ("Progress")
- The bridge of the counter, and so of what `lanes new` writes, reads the relay (`Http.Direct.Reads`). not proved
- limit: An application whose logic is a handler is served on loops only when PostgreSQL is at one host whatever kind of server it is, and it has no streams (`Http.loopsServe`, `Postgres.Database.address`). Several hosts and `targetSessionAttrs` are served on tasks. `Http.serveCalls` says which at its start.
- limit: On loops each core reads the certificates to trust once, at its start, and looks a name up on its own: a new authority needs a restart, and after a failover cores can connect to different addresses for up to `resolve_ms`. A connection over TLS is closed without `close_notify`.
- limit: On tasks such an application is the relay behind the gate on a runtime. A call's result that finds the runtime's inbox full is dropped, so a request that committed may be answered `504`. Measured against the path with no runtime that this replaced: 5% fewer reads a second at 64 connections and 27% more server CPU a read (`bench/README.md`). `examples/rookery`, `examples/reminders` and `Tests/Shelf` are served so.
- limit: On loops a connection stays on the core it was given to, and each core has its own share of the gate's `maxPending` and of the pool. A core at its share refuses or waits while another has room.
- limit: On loops a transaction that runs long in the handler's pure code holds up every connection of its core.
- A request to an application whose system is more than the relay is answered by that system. Only the gate's part holds: an admitted request is answered, at the latest with `504`. not proved
- limit: A reply answers the request that waits under its id. That it is the reply to that request's own call rests on the server giving each request an id of its own.
- limit: None of this holds across a restart of the process, which forgets every waiting request.
