# Claims

Each item below is one thing Lanes claims, or one thing it does not: a sentence, a status word, then the evidence. The status words:

- **proved**: theorems, each in an axiom gate, which stops compiling when a `sorry` or a new axiom reaches it. **trusts**, after them, names trusted code the claim also rests on.
- **checked**: a model check on a small instance, or a rule of `lanes lint`.
- **tested**: a test.
- **trusted**: an entry of `TRUSTED.md`, named by its heading.
- **measured**: a benchmark, in the file that has the numbers.
- **not proved**: stated so that nobody reads it into another claim.
- **limit**: something the design accepts.

`lanes lint` (rule `claims`) fails when a name given as proved is in no axiom gate. The gates are the files of `Tests/Axioms/` and each example's own, such as `examples/bank/Bank/Proofs/Axioms.lean`. A new claim or limit is added here in the change that makes it true. A claim whose evidence says less than its sentence is a defect (`SECURITY.md`).

## Actors and the semantics

- The step function that runs is the one the checker explores and the proofs are about: one semantics, `SysState.step`. proved: `Sched.Run.reachable`, `Kernel.exec_reachable`. trusts: "The runtime shell"
- A per-actor invariant holds in every reachable state of every system, under every fault model, restarts included. proved: `System.invariant_of_actor`, `System.invariant_of_inductive`
- A system reaches the same states with process restarts as without, so an invariant proved without restarts holds with them. proved: `System.reachable_withoutRestarts`, `System.Invariant.of_withoutRestarts`, `System.Invariant.restarts`
- History variables (ghosts) erase: an invariant proved with them holds without them. proved: `System.Invariant.of_ghost`
- An invariant about states and messages in flight takes five cases, not eight, and holds under loss, duplication, reordering and crashes. proved: `System.Inductive.of_monotone`, `System.Monotone.and_net`
- A kind of message that only the outside sends is handled no more often than it is put in, on links from outside that do not duplicate. proved: `System.handled_le_put`
- A system behind hidden inputs and outputs does what it does in the open, event for event. proved: `SysState.run_filterMapIO`, `System.Invariant.filterMapIO`
- Every finite run extends to a fair run, the one the fair scheduler makes by taking the event owed longest. proved: `System.exists_fair_run_of_run`. tested: `Tests/Fair.lean`
- limit: What relates two moments does not survive a process restart in general: a refinement whose value lives in actors, acting once on a memo, liveness. Each such theorem assumes no restart.
- limit: A process restart puts every actor back at its initial state and loses the messages in flight, the timers and the outputs not yet handed over.
- limit: The clock a step is told may go back between steps, since concurrent workers read it in no global order. The checker ticks only forward.

## The kernel and the runtime

- Every run of the free-running scheduler is a run of the semantics that interleaves per-actor steps, and its outputs are that run's, on reliable links. proved: `Sched.Run.reachable`, `Sched.Step.sound`, `Sched.Step.inv`. trusts: "The runtime shell"
- In the scheduler's model an actor runs on at most one worker, and no mail waits for a worker that will never come. proved: `Sched.Step.inv`. trusts: "The runtime shell"
- Recorded runs replay through the semantics, on one worker and on several, with actors that stop and timers. tested: `Tests/Runtime.lean`
- The kernel stays in a state the semantics reaches, and its events are a run reaching it, for any sequence of operations, inputs and clock readings. proved: `Kernel.exec_reachable`, `Kernel.exec_outputs`
- A message costs the same at 1,000 and 100,000 actors, on a four-core machine. tested: `Tests/Scale.lean`
- A step's write-back is the fold the soundness proofs are about. proved: `Sched.Slot.put_eq`, `Kernel.performAll_eq`
- A step's write-back costs time linear in the step's effects, at 10^3, 10^4 and 10^5 outputs and sends. tested: `Tests/Scale.lean`
- An input is taken only while the inbox has room and the mail between actors is below its high-water mark, and one refused leaves no trace. proved: `Sched.Ledger.offer_taken`, `Sched.Ledger.offer_refused`, `Sched.Ledger.offer_of_mail`, `Sched.Ledger.done_wakes`. trusts: "The runtime shell". tested: `Tests/Runtime.lean`
- An actor at rest (up, no timers, no mail, in a state a start gives it) leaves the kernel's table, and 100,000 identities touched leave none behind. proved: `Kernel.exec_visible`. tested: `Tests/Release.lean`
- Pushes by other threads to a slot a worker holds commute with its take and put, so the step function runs outside the lock. proved: `Sched.Slot.take_push`, `Sched.Slot.put_push`
- The kernel's agenda holds exactly the pending timers, and neither due timers nor queued messages starve the other. proved: `Kernel.exec_wellFormed`, `Kernel.WellFormed.step_of_queued`, `Kernel.WellFormed.step_of_due`
- On mixed step costs, free-running workers give a lower p50 and more answers a second than one worker. measured: `bench/README.md`
- limit: Actor state, timers included, is lost with the process: a restart is a boot.
- limit: The first step of a turn copies the state it updates and the write-back walks it: about two copies of a million-number state when each message is a turn (`Tests/Scale.lean`).
- limit: A peek of several actors is not a consistent cut: their states are not read at one moment.
- limit: Mail between actors is bounded as a whole: an actor far behind holds up every input, and past `mailCapacity` the process ends with status 75, losing every actor's state.
- limit: A step that arms `n` different timers takes time quadratic in `n`, since messages have only `DecidableEq`.
- limit: Every turn updates one shared ledger and every push may look up a shared table of slots: points of contention on many cores.
- limit: That a queued actor is eventually stepped and a due timer pushed rests on the workers and the agenda's thread running (`TRUSTED.md`, "Progress"). No bound is proved.
- limit: A step that runs past `stepLimitMs` (30 s) ends the process with status 75, and the same request sent again ends it again.
- limit: A stack overflow or exhausted memory in a step aborts the process, unreported by the runtime. A panic returns `default` and the step goes on.
- limit: The boot's recoveries are told the moment `{}`: no tick comes before `SysState.init`.

## Composition: joins

- What is proved of the left side of a join holds of it in the join: of its states, its runs and its fair runs, so leads-to of its actors' states carries over. proved: `System.Reachable.left`, `SysState.run_left`, `System.Run.Fair.left`, `System.LeadsTo.join_left`
- The same holds of the right side, its states up to `SysState.Equiv` since it boots second. proved: `System.Reachable.right`, `System.Run.Fair.right`, `System.LeadsTo.join_right`
- In a fair run, what one side of a join sends the other through the wiring is handled, on a link that loses nothing, by an actor that is not crashed and never stops. proved: `System.Run.Fair.routed_right`, `System.Run.Fair.routed_left`, `System.Run.Fair.handled_right`, `System.Run.Fair.handled_left`, `System.Run.Fair.handled`
- An invariant of a system under every environment is an invariant of it inside any join. proved: `System.Invariant.join_left`
- limit: The routing theorems cover outputs a sender emits as it handles a message, not as it starts.
- limit: `System.join` leaves the inputs it wires open to the outside, and keeps the outputs it wires in its signature, until `mapIO` or `filterMapIO` hides them. `Http.fronted` hides both.
- limit: A system runs in one process. There is no clustering across processes.

## The gate and the HTTP server

- No request is answered more often than it arrived, where the link from outside to the gate does not duplicate, with crashes, loss, reordering and duplication elsewhere. proved: `Http.served_answered_le_arrived`, `Http.Front.World.answered_le_arrived`
- With distinct request ids, no id is answered twice. proved: `Http.served_answered_nodup`. trusts: the server takes its ids from `Http.Waiting` ("The HTTP adapter's IO")
- A waiting request keeps its deadline armed. proved: `Http.served_deadlines_armed`
- In a fair run in which the gate does not crash, every request the gate admits is answered, by the system or with `504`. proved: `Http.served_pending_answered`, `Http.served_pending_leaves`. trusts: the runtime's runs are fair ("Progress")
- In a fair run in which the gate does not crash and its link from outside loses nothing, every request that arrives is answered; exactly once with distinct ids and no duplication. proved: `Http.served_arrival_answered`, `Http.fronted_arrival_answered`, `System.Run.Fair.delivered`, `Http.served_answered_nodup`. trusts: the runtime's runs are fair ("Progress"). checked: `Tests/Gate.lean`
- The same holds of `Http.fronted sys` for every `sys`, by projection from the gate alone: at most once, deadlines armed, admitted requests answered in a fair run. proved: `Http.fronted_answered_le_arrived`, `Http.Gate.answered_le_handled`, `Http.fronted_deadlines_armed`, `Http.fronted_pending_leaves`, `Http.fronted_pending_answered`, `Http.Gate.pending_leaves`, `Http.Gate.pending_answered`
- Every run of the server's model, `Http.Front.World`, is a run of `Http.served sys`, with the same requests arriving and the same answers handed over in the same order. proved: `Http.Front.World.refines`. trusts: the server does what `Gate.step` decides ("What the gate guarantees, and under what")
- The front alone answers no request more often than it arrived, keeps its waiting list within `maxPending`, and answers every waiting request whose armed deadline is passed to it. proved: `Http.Front.run_answered_le`, `Http.Front.run_bounded`, `Http.Front.pending_answered`
- Every run of `Http.Direct.World`, the model of the path that serves a handler with no runtime, is a run of `Http.fronted` over the relay under `Direct.env`, with the same requests and store replies coming in and the same answers and store calls going out in the same order, restarts of the process included. proved: `Http.Direct.World.refines`, `Http.Direct.sim_step`. checked: `Tests/Direct.lean`. trusts: the server does what `Gate.step`, `Direct.admitted` and `Direct.replied` decide ("Serving with the typed store")
- On that path no request is answered more often than it arrived, and at most `maxPending` requests wait, none twice; a request that arrives beyond them is answered `503`. proved: `Http.Direct.World.answered_le_arrived`, `Http.Direct.World.run_bounded`
- On that path a deadline that passes while a request's transaction runs answers the request `504`, and the transaction's answer, when it comes, is taken by the gate and dropped. proved: `Http.Direct.World.expire_answers`, `Http.Direct.World.late_answer_dropped`. checked: `Tests/Direct.lean`, where a transaction commits after its request's `504`
- `Http.Loopback` runs a handler by that path's decisions, each transaction at once on a database in memory. tested: `Tests/Direct.lean`
- A database request served with no runtime, beside the same application on the runtime: requests a second, server CPU and context switches a request. measured: `bench/README.md`
- `Http.Waiting` hands out each id once, and each is answered at most once and to its own waiter. proved: `Http.Waiting.exec_handed_nodup`, `Http.Waiting.exec_answered`
- What a bridge takes out of a request, such as a password or a cookie, never enters the system: the server prepares each request before the runtime. trusted: `TRUSTED.md`, "The HTTP adapter's IO"
- Each server connection writes responses in the order requests were read, each once, with its buffer within `message_max` and its requests in flight within `inflight_max`. proved: `Http.Conn.run_writes`, `Http.Conn.run_buffer`, `Http.Conn.run_slots`. trusts: "The HTTP adapter's IO"
- A connection hands on only requests the strict reader reads, and writes what the client's reader reads back. proved: `Http.Conn.step_submit_read`, `Http.Conn.read_encode`
- A connection takes nothing once closed or no longer reading, and stops reading at a deadline. proved: `Http.Conn.step_closed`, `Http.Conn.step_notReading`, `Http.Conn.step_reading`, `Http.Conn.step_tick`
- A connection that reads no more requests still watches for its end while a streamed response is at the front, so a client that leaves ends a stream of events. proved: `Http.Conn.wantsInput_watching`, `Http.Conn.step_ended_events`
- A stream that opens after the server stops or the client leaves ends at once. proved: `Http.Conn.step_stop_ending`, `Http.Conn.step_ending`, `Http.Conn.step_responded_ending_events`, `Http.Conn.step_responded_ending_bytes`
- A connection behaves against a client that sends in any pieces, pipelines and leaves, with `100 Continue`, keep-alive, deadlines for a slow head or body and a bound on connections. checked: `Tests/HttpConn.lean`
- The strict reader of requests is final once it answers, waits only within its limits and answers within them. proved: `Http.Request.read_append`, `Http.Request.read_more`, `Http.Request.read_done`
- The strict reader reads back what `Request.wire` writes wherever it starts and whatever follows, at its last byte and not before. proved: `Http.Request.read_wire`, `Http.Request.read_wire_extract`
- The strict reader refuses a length beside a coding, two lengths, a blank before a colon, obs-fold, a bare CR or LF and a malformed chunk size. proved: `Http.Request.read_lengthAndCoding`, `Http.Request.read_twoLengths`, `Http.Request.read_blankInName`, `Http.Request.read_fold`, `Http.Request.read_bareCR`, `Http.Request.read_bareLF`, `Http.Request.read_badChunkSize`
- On a corpus the strict reader is stricter than or alike Go's, Node's and h11's parsers on every case. tested: `oracles/go/requests/requests.py`
- Each step of a streamed response gives the client its head and the parts the system gave, in order, as its body, for a body under 10^18 bytes. proved: `Http.Conn.read_streamed`, `Http.Conn.pulled_part`, `Http.Conn.flushStream_ended`. trusts: "The HTTP adapter's IO"
- A whole run of a streamed response is read back by the client as its head and its parts in order. checked: `Tests/HttpStream.lean`
- Each piece of a streamed request body is what the strict reader reads at the connection's position, in order, one with the system at a time. proved: `Http.Conn.pump_piece`, `Http.Conn.gather_length`. trusts: "The HTTP adapter's IO"
- A whole run of a streamed request body, framed by its length or in chunks, gives the body the strict reader reads. checked: `Tests/HttpStream.lean`
- A streamed connection holds at most one piece and one part of a stream, and pulls only once what it wrote was sent. proved: `Http.Conn.flushStream_going`, `Http.Conn.pulled_large`. trusts: "The HTTP adapter's IO". checked: `Tests/HttpStream.lean`
- The client's reader of Server-Sent Events reads back the events a stream writes, in order, each once, against a model of the WHATWG reader. proved: `Http.Sse.parse_written`, `Http.Sse.Event.ofResponse_valid`
- A connection that switches protocols hands itself over once every earlier response is written. proved: `Http.Conn.flushSwitch_switch`, `Http.Conn.respond_upgrading`
- Everything a WebSocket writes after the `101` is frames a client reads back: unmasked, none longer than `frame_max`, every control frame whole and at most 125 bytes, a close's reason cut to fit. proved: `WebSocket.Session.step_writes`, `WebSocket.Conn.receive_sends`, `WebSocket.size_closePayload`, `WebSocket.decode_encode`. trusts: "The HTTP adapter's IO". tested: `Tests/WebSocket.lean`
- A WebSocket holds at most one place among the gate's pending requests: it hands the system at most one request in a step, and none while one is with it. proved: `WebSocket.Session.step_submits`, `WebSocket.Session.step_withSystem`, `Http.Gate.receive_absent`. trusts: "The HTTP adapter's IO"
- The WebSocket codec and a server's side of a connection (fragments, pings, closes, UTF-8, close codes) agree with Python's websockets on generated byte streams. tested: `Tests/Oracle/WebSocket.lean`
- Readiness answers `200` exactly when the runtime has booted and the server is not stopping or draining. proved: `Http.Ops.answer_ready`
- A request id is taken from a client only when bounded and plain. proved: `Http.Ops.RequestId.accept?_eq_some`
- A line of the access log is the JSON text of its record. proved: `Http.Ops.Access.parse_line`
- Nothing of the operators' pages, ids and logs reaches a system: the same inputs enter it with all of it on as off, and the access log holds no query, header or body. trusted: `TRUSTED.md`, "What the server tells its operators". tested: `Tests/Ops.lean`
- No request is the operators' with nothing configured; the metrics page is answered only to a loopback peer unless configured otherwise; liveness and readiness answer every peer. proved: `Http.Ops.route?_default`, `Http.Ops.route?_metrics`, `Http.Ops.route?_peer`
- With `ServerConfig.tls` the server is reached over TLS 1.3 and 1.2 only, with forward-secret AEAD suites and ALPN `http/1.1`, and serves requests, WebSockets, its limits and its stop as in the clear. trusted: `TRUSTED.md`, "TLS", "A server connection's bytes". tested: `Tests/TlsServer.lean`
- A TLS connection that does not finish its handshake is closed at its deadline. trusted: `TRUSTED.md`, "A server connection's bytes". tested: `Tests/TlsServer.lean`
- HTTP requests a second at 1, 16 and 64 connections, beside Go `net/http`. measured: `bench/README.md`
- A read answered from actors' states by a `view` answers what the request would if it entered the system. not proved
- A request the gate does not pass on, as busy with `503` or as `decode` answers it, leaves the waiting list as it was. proved: `Http.Gate.admit_refused`
- A request a connection refuses itself (`400`, `408`, `413`, `414`, `431`, `501`, `505`) never reaches the gate, and its status is noted at most once. proved: `Http.Conn.step_refused`
- The log line of a refused request is the JSON text of its record, with its status alone. proved: `Http.Ops.Refused.parse_line`
- The server counts a connection's own refusals by status. trusted: `TRUSTED.md`, "What the server tells its operators". tested: `Tests/Ops.lean`
- The metrics page holds, after the server's own counts, the metrics `OpsConfig.metrics` reads, such as the typed store's counts. trusted: `TRUSTED.md`, "What the server tells its operators". tested: `Tests/Ops.lean`
- limit: `Http.Front.World` does not model reads from actors' states: that the server does what the gate of reads decides is trusted.
- limit: On the path with no runtime the gate does not bound the transactions running at once: a request answered `504` leaves the gate while its transaction runs on. The pool does: it opens at most `max` connections and lets `waiting_max` calls wait, and a call beyond them fails, which the bridge renders.
- limit: On the path with no runtime, that an admitted request is answered, by its transaction or with `504`, is not proved: it rests on the ticker passing each armed deadline to the gate, as `Http.Front.pending_answered` states of the front alone.
- limit: The server answers `501` for a method it does not know (#314).
- limit: Lean has one libuv loop a process, which every read and write of every connection goes through.
- limit: A server has one certificate. `Server.reloadTls`, or SIGHUP under `stopOnSignal`, reads its files again for the connections accepted after it.
- limit: There is no WebSocket client and no extension (permessage-deflate), and `Http.Loopback` ends its exchange at a protocol switch.

## Pages, sessions and sign-in

- A link printed from a route is matched by that route's handler. A link written by hand is not covered. proved: `Http.dispatch_link`, `Route.match?_link`, `Route.link_target`
- Rendered HTML is read by a model of the browser's tokenizer as the tree it was rendered from, so text stays text and attribute values are as given. proved: `Html.lex_render`
- The template macro produces the element the template shows. trusted: `TRUSTED.md`, "The template macro". tested: `Tests/Html.lean`
- HTML from a user, sanitized, holds only the elements and attributes of the policy, and URL attributes only URLs `safeUrl` passes of the policy's schemes. proved: `Html.sanitize_safe`, `Html.lex_sanitize`. tested: `Tests/Oracle/Html.lean`
- A URL attribute's scheme, however spaced or cased, is `http`, `https`, `mailto` or `tel`. proved: `Html.safeUrl_scheme`
- Character references are decoded as the WHATWG standard decodes them, every name of its table, as Go's `html.UnescapeString` does. tested: `Tests/Oracle/Html.lean`
- The request htmx makes from an attribute taken from a route is matched by that route, and a rendered trigger holds no `[`, `,` or `{`, so no script filter. proved: `Hx.request_match?`, `Hx.render_plain`
- A browser stores a cookie with exactly the attributes it names, and cookies read back. proved: `Http.readSetCookie_header`, `Http.setCookie_read`, `Http.parseCookies_cookieHeader`
- The origin check of a form passes exactly when the request's `Origin` header, if any, is the form's origin and its `Sec-Fetch-Site`, if any, is `same-origin` or `none`. proved: `Http.Request.sameOrigin_iff`
- A form reads back as it was encoded. proved: `Http.parseForm_encodeForm`
- Signed tokens and form tokens name the key they are checked with, so keys rotate. proved: `Auth.verify_rotate`
- A token is accepted exactly when it was signed for its purpose and session and is before its expiry, and another's only through an HMAC collision. proved: `Auth.verify_eq_some`, `Auth.verify_expired`, `Auth.checkForm_iff`, `Auth.verify_sign_other`, `Auth.checkForm_other`. trusts: HMAC-SHA-256 is a pseudorandom function ("Cryptography")
- A PHC string carries its cost and salt and reads back as written; a password is checked under what its hash carries and asked to be hashed again at a new cost. proved: `Auth.Phc.parse?_encode`, `Auth.Password.verify_phc`
- From unlocked, an account is locked exactly once it has failed its limit of times in a row. proved: `Auth.Attempts.locked_unlock_repeat`
- A session ends after an idle or absolute lifetime, judged at the time a request arrived and no earlier than its last use, so one that is over is never let in again. proved: `Auth.Sessions.accepts_iff`, `Auth.Sessions.Ended.run`
- When a user has too many sessions the oldest is closed: the sessions kept are the newest up to the limit. proved: `Auth.Sessions.ids_starts`
- Failed log-ins kept as rows stay within their limit, an account with that many locked, under every transaction of `Failures`. proved: `Rows.Failures.bounded`. tested: `Tests/Auth.lean`
- A closed session's id, kept as a row, lets nobody in again. proved: `Rows.Sessions.closed_refused`. tested: `Tests/Auth.lean`
- A use of a session within `touch_s` of the use last written writes nothing, so requests of one session at once do not conflict. proved: `Rows.Sessions.accepts_reads`. tested: `Tests/Auth.lean`
- A sign-in's callback is accepted only with its browser's ticket, for its state and its provider and not expired, and no state twice, among at most `maxUsed` states kept. proved: `OAuth.check_ok`, `OAuth.Used.accepted_later`, `OAuth.Used.accepted_once`, `OAuth.Used.length_claim`. trusts: "The sign-in's IO". tested: `Tests/OAuth.lean`
- An ID token is accepted only when its header names RS256 or ES256, a key of the provider's set of that algorithm and `kid` checks its signature, and every claim passes. proved: `OAuth.IdToken.verify_accepted`, `OAuth.IdToken.check_ok_iff`, `Jose.verify_ok`. trusts: "The signature check", and that the provider's set holds only its keys ("Identity providers"). tested: `Tests/OAuth.lean`
- `Jose.verify` agrees with jwcrypto 1.6.2 on generated tokens, valid and tampered. tested: `Tests/Oracle/Jose.lean`
- A provider's JWK Set is cached and fetched again at most once a minute. proved: `OAuth.Keys.no_fetch_within`
- A client cannot send the identity headers: the identity reaches the system in headers a client's are dropped from. proved: `OAuth.identity?_strip`, `OAuth.identity?_withIdentity`
- No code, token or client secret of a sign-in reaches the system. trusted: `TRUSTED.md`, "The sign-in's IO". tested: `Tests/OAuth.lean`
- The name a provider gives for a user is at most 64 characters, none of them a control or reordering mark, by its type. proved: `OAuth.DisplayName.length_le`
- limit: Failed attempts and sessions kept in an actor's state are lost at a restart. What must survive one is kept as rows (`Lanes/Web/Auth/Rows.lean`).
- limit: A purpose of `Auth.sign` must have no zero byte, and `form` is the purpose of form tokens.
- limit: Templates take no inline `<script>` or `<style>` text. URL attributes take only relative, `http`, `https`, `mailto` and `tel` URLs. `onclick`, `srcdoc` and `style` take their value as given, escaped.
- limit: `Html.sanitize` nests elements as the input does and does not repair a table or a paragraph as a browser's tree builder does. It keeps no `style` attribute and no CSS.
- limit: Templates take text children as string literals (`<p>"text"</p>`), not bare text.
- limit: A session kept as a row may end up to `touch_s` before `idle_s` after its last use, never after.
- limit: The browser model of `Html.lex_render` is the tokenizer's data and double-quoted-attribute states. It has no lowercasing of names, no duplicate attributes and no raw text elements (`title`, `textarea`, `noscript`).

## Adapters and models of external services

- The HTTP client reads a response written as a server writes it, as soon as its last byte is there and not before, stays within its limit and ends. proved: `Response.read_wire`, `Response.read_wire_extract`, `Response.read_more`, `Response.read_some`, `Response.read_append`
- What the HTTP client's reader makes of responses in forms `Response.wire` does not write, and what it refuses. tested: `Tests/HttpClient.lean`
- Of the headers that frame a request, the client's writer writes its own and no other, whatever the caller's headers are. proved: `Request.fields_framing`
- The clock adapter gives a time never earlier than one given before, nor than the floor it was started with. trusted: `TRUSTED.md`, "The clock adapter's handler". tested: `Tests/Clock.lean`
- A request always sent under one idempotency key has its effect at most once in every run a model of a service behind keys allows, counting an effect from the moment its request is sent. proved: `Idempotent.at_most_once`, `Idempotent.keys_nodup`, `Effects.at_most_once`
- In a model of a service each call is answered at most once. proved: `Rpc.answered_le_called`
- In a model of a service that sends events, each event is delivered at most `maxDeliveries` times. proved: `Events.deliveries_le`
- A real email service does only what its model allows. trusted: `TRUSTED.md`, "Models of external services". tested: `oracles/moto/ses.jsonl`
- A real payment service does only what its model allows. Payments are tested only against runs written by hand, not against a service. trusted: `TRUSTED.md`, "Models of external services". tested: `Tests/Outside.lean`
- A get from the object store's model is answered only with an object a put sent under that key, in every run the model allows. proved: `ObjectStore.read_sent`
- A head of the object store's model says a key holds an object only when a put, the system's or one it granted someone else, sent one under it. proved: `ObjectStore.held_sent`
- A queue's model gives each message at most `maxReceives` times a copy, at most `maxReceives` times from a FIFO queue, and never again once deleted with its latest receipt unless it is sent again. proved: `Queue.received_le`, `Queue.fifo_received_le`, `Queue.deleted_not_received`
- A run of moto's SQS through `Aws.Sqs` is one the queue's model allows. tested: `oracles/moto/sqs.jsonl`
- A consumer that applies every message it receives applies one twice; one with a table of the ids it applied applies each once, through redeliveries, a crash and a FIFO queue. checked: `Tests/Queue.lean`
- A cache's model answers a get only with a value a write sent under its key, and never stores a fill sent when its token was not the key's lease. proved: `Cache.read_sent`, `Cache.fill_unleased`
- A read-through cache whose fill lands after the write's invalidation leaves the old value for later readers. checked: `Tests/Cache.lean`
- With a lease every read begun after the update gives the new value, however the cache evicts; a cache that may answer stale values breaks that. checked: `Tests/Cache.lean`
- The wall clock's model is never set back by more than twice its skew, and the monotonic clock's never goes back. proved: `Clock.wall_back_le`, `Clock.wall_latest_le`, `Clock.outside_ge`
- An expiry worked out from two wall-clock readings comes back after the clock is set back; one worked out from the latest time seen does not. checked: `Tests/WallClock.lean`
- A throttled answer leaves the service's model as it was, the model never asks for a wait of more than `maxRetryAfter`, and within a limit of `burst` a call is not throttled. proved: `Throttle.throttled_inner`, `Throttle.wait_le`, `Throttle.within_not_throttled`
- A caller that retries a `429` at once calls while told to wait and may give up; one that waits as told calls only when it may and gets through. checked: `Tests/Throttle.lean`
- A shared cache's model serves nothing `private` or `no-store`, and only to a request whose varying headers are the stored one's. proved: `SharedCache.serve_storable`, `SharedCache.serve_reuses`
- With no `leaks` among some exchanges, the shared cache's model gives each of their requests what the origin gave it. proved: `SharedCache.serve_of_leaks`
- A page that shows a session's records, sent without `Cache-Control`, is served to another client; sent `no-store` it is not. checked: `Tests/SharedCache.lean`
- Every output of every run is one some actor's step or start emits. proved: `System.Emits.outputs`
- limit: The HTTP client makes one request per connection.
- limit: The payment model's idempotency keys do not expire, and its webhooks stay within `maxDeliveries`.
- limit: The cache, the throttling service, webhooks, idempotency keys, the shared cache and the wall clock have no run recorded from a real system (`oracles/README.md`).

## The core and the services

- The core never imports a service, and an application builds only the services it imports. checked: lint `layering`, `LanesCli/Layers.lean`
- limit: The sign-in presets, AWS's role credentials, CloudFront and SQS are clients only, with tests and no model or oracle of their own (`Lanes/Services/README.md`).
- limit: The network and DNS, and standard input and output, have no model.

## The platform: the file system

- After a crash at any point of `Replace.plan`, or an `io` error that stops it, the file holds what it held before or the new bytes, in the file system's model. proved: `Replace.crash`, `Replace.failed`
- Once `Replace.plan` has run the file holds the new bytes through any crash, and the plan may run again. proved: `Replace.done`
- After a crash at any point, an append-only log reads as a prefix of everything appended and holds everything appended before the last `fsync`. proved: `Log.crash`
- After an `io` error the same holds of a log whose program stops appending. proved: `Log.failed`
- With no crash the log reads as everything appended. proved: `Log.read`
- Every crash the model allows is one `Fs.crashes` lists. proved: `Fs.crash_mem_crashes`
- Without faults the file system outside is a function of the calls. proved: `FileSystem.server_same`
- Both patterns hold at every crash point and after every error of small runs, and a rewrite in place fails the same check. checked: `Tests/FileSystem.lean`
- The binding answers as the model, errors included, on the local file system. tested: `Tests/FileSystem.lean`
- A loss of power leaves what the model says: `fsync` of a file and of a directory is honoured, a rename is atomic, and unsynced changes survive as their first few in order, the next torn. trusted: `TRUSTED.md`, "The file system's binding"
- limit: The crash rules are ext4's, with its default `data=ordered`. POSIX does not promise them.
- limit: XFS may leave zeros where an append did not reach the disk, so a log's reader should check each entry's length and checksum.
- limit: The model has no links, permissions, file times, space limit or concurrent writers. Calls take effect in the order they are sent.
- limit: After a failed `fsync` Linux may keep serving the lost pages from memory, where the model lets the file be as after a crash. A program should stop and recover from the disk.
- limit: A loss of power cannot be tested: the crash rules are trusted, and only their consequences are checked against the model.

## The platform: the environment and signals

- A reader lists every problem it finds: those of each part, in order, whatever an earlier part found. proved: `Environment.Reader.run_bind`. tested: `Tests/Environment.lean`
- A reader reads only the variables it asks for. proved: `Environment.Reader.run_congr`
- A secret's value, and what its parser said of it, never reach a problem. proved: `Environment.secret_problems`, `Environment.field_secret_problems`
- A `Secret` prints as `<secret>`. What an application does with `reveal` is its own. proved: `Secret.toString_eq`
- `Environment.load` reads the process's environment as the model reads `Vars`. trusted: `TRUSTED.md`, "Reading the environment". tested: `Tests/Environment.lean`
- A draining server stops only when nothing is in flight or its deadline has passed, at the first look past the deadline, and once. proved: `Http.Shutdown.step_stop`, `Http.Shutdown.step_deadline`, `Http.Shutdown.step_signal`, `Http.Shutdown.step_stopping`. trusts: `Server.stopOnSignal` performs what the step says and looks every ten milliseconds ("Waiting for a stop signal"). tested: `Tests/Signal.lean`
- At SIGTERM a server answers the request in flight, or `503` at the deadline, and exits 0. tested: `Tests/Ops.lean`
- A runtime alone stops at SIGTERM with every input it took taken. tested: `Tests/Signal.lean`
- limit: Lean cannot list the environment, so a reader names its variables. One built from another's value (`{NAME}_CLIENT_ID`) is listed by `describe` only under the values it was given.
- limit: The model of the environment allows every list of variables, so there is nothing to record against it.
- limit: Signals other than SIGTERM and SIGINT keep their default actions, but for SIGHUP in a server with TLS. The rest of the configuration is read once.
- limit: A second stop signal ends the process at once. SIGKILL and a loss of power are the semantics' restart.
- limit: A key, token or nonce is never made from a step's seed: 64 bits, recorded in a trace, not cryptographic. It comes from `Crypto.randomBytes`, in an adapter or at start.

## S3 and Signature Version 4

- A real object store does only what its model allows: a read sees the last write answered, unless a write that timed out, was refused or overlapped it came after. trusted: `TRUSTED.md`, "Models of external services". tested: `Tests/S3.lean`, `oracles/moto/s3.jsonl`
- A request signed by `SigV4.sign` sends the target that was signed: the canonical path and query, the query sorted by escaped name and value, the signed headers in lowercase, strictly in order. proved: `SigV4.target_sign`, `SigV4.sortQuery_sorted`, `SigV4.sortQuery_perm`, `SigV4.canonicalHeaders_sorted`, `SigV4.canonicalHeaders_lower`, `SigV4.mem_canonicalHeaders`, `SigV4.encode_chunks`, `SigV4.decodePath_canonicalPath`
- The signature is the one AWS computes, on AWS's Signature Version 4 test suite and against botocore 1.44.12 on generated requests. tested: `Tests/SigV4.lean`, `Tests/Oracle/SigV4.lean`
- The S3 client's calls are accepted by a fake store that checks signatures as S3 does, and its answers read; moto's S3 answers each call. tested: `Tests/S3.lean`, `Tests/Oracle/Service/S3.lean`
- The policy of an upload form reads back, as `Post.decode?` reads it, as exactly the conditions and the expiry given, in well-formed base64 of JSON within the reader's limits. proved: `S3.Post.form_policy`, `S3.Post.decode?_encode`, `S3.Post.expiration_parse`
- A file `Post.check` admits under a form's policy is within the policy's size range and posted before its expiry, at most seven days after signing. proved: `S3.Post.admitted_bounded`, `S3.Post.check_holds`
- S3 reads a policy as `Post.decode?` does and checks a form as `Post.check` does, on AWS's documented example and a fake S3, not against S3. tested: `Tests/S3Upload.lean`
- A policy is signed as AWS signs it, on AWS's documented example and botocore 1.44's `generate_presigned_post`. tested: `Tests/S3Upload.lean`
- A multipart plan has at most 10,000 parts, each but the last of the part size and at least 5 MiB, together the body in order. proved: `S3.Multipart.Plan.count_le`, `S3.Multipart.Plan.range_full`, `S3.Multipart.Plan.range_next`, `S3.Multipart.Plan.range_last`
- In the multipart model an object read is exactly the parts a Complete of its key listed, in order, each sent as that part with its tag, whatever was lost, retried, out of order or completed twice. proved: `Multipart.read_listed`, `Multipart.completed_sent`
- A real store's multipart uploads do only what the model allows. trusted: `TRUSTED.md`, "Models of external services". tested: `Tests/S3Upload.lean`, `oracles/moto/s3-multipart.jsonl`
- The server's multipart flow lists exactly the plan's parts in order, is done only when the store may hold that object and failed only when no Complete was answered, on three parts and two attempts. checked: `Tests/Multipart.lean`
- The reader of the XML S3 writes refuses a document type and every entity it does not know, as Go's `encoding/xml` reads. tested: `Tests/Oracle/Xml.lean`
- limit: Bodies are whole, in memory. A presigned put cannot bound an upload's size; a form under a policy does.
- limit: Nothing of S3 is run against AWS. The fake checks signatures with the client's own functions, and moto checks no signature and no policy.

## AWS

- The AWS service never hands out credentials within `skew_ms` of their expiry, nor any that no answer gave. proved: `Aws.Refresh.current_fresh`, `Aws.Refresh.current_answered`. trusts: "The AWS credentials' IO", and a wall clock right to within `skew_ms`. checked: `Tests/Aws/Refresh.lean`
- Credentials held are fetched again at the margin before they expire, and an answer within the deadline replaces them while they are still handed out. proved: `Aws.Refresh.refresh_in_time`, `Aws.Refresh.accept_due`. trusts: "The AWS credentials' IO". tested: `Tests/Aws/Imds.lean`
- The wait between failed fetches of credentials stays within `maxBackoff_ms`, and a failed fetch is tried again within it. proved: `Aws.Refresh.backoff_le`, `Aws.Refresh.retry_within`
- Credentials come from the environment's keys first, then a container's endpoint, and the metadata service is asked only when neither is there and it is not turned off. proved: `Aws.Imds.chain_keys`, `Aws.Imds.chain_container`, `Aws.Imds.chain_instance`. trusts: "The AWS credentials' IO". tested: `Tests/Aws/Imds.lean`
- A link or a form signed with credentials that expire ends no later than they do, and no later than asked. proved: `S3.expiryWithin_le`, `Refresh.currentHeld_creds`. trusts: the source gives the true expiry and the wall clock is right ("The S3 client's IO"). tested: `Tests/Aws/Imds.lean`
- A message sent through SES carries exactly the recipients given, if SES reads the document as `Json.parse` does. proved: `Aws.Ses.toAddresses_json`, `Aws.Ses.json_parse`. tested: `Tests/Aws/Ses.lean`
- SES does only what the email model allows. trusted: `TRUSTED.md`, "Models of external services". tested: `Tests/Aws/Ses.lean`, `oracles/moto/ses.jsonl`
- An email sent from an outbox whose jobs have one attempt is sent at most once; with two attempts it may be sent twice. checked: `Tests/Worker.lean`
- A CloudFront canned policy is byte for byte the document AWS gives for the URL and the time. proved: `Aws.CloudFront.cannedPolicy_eq`
- CloudFront's base64 reads back, and every parameter and cookie of a signed link needs no escaping, so every cookie is set, for a path and a domain that need no escaping. proved: `Aws.CloudFront.decode_encode`, `Aws.CloudFront.fields_safe`, `Aws.CloudFront.cookies_valid`
- A CloudFront signed URL is the one botocore 1.44.12 writes, signature included: canned and custom, RSA and P-256, SHA-1 and SHA-256. tested: `Tests/Aws/CloudFront.lean`
- limit: SES takes no idempotency key, so each send is a request without one. An email that must be sent once goes through an outbox with one attempt.
- limit: SQS's calls (`Aws.Sqs`) are data, with no handler.
- limit: Nothing of AWS is run against AWS: SES and SQS run against moto, CloudFront is compared with botocore, and the metadata service is a fake.

## Mail and SMTP

- A message as written is lines ended by CR LF, with no CR or LF in a line and none over 998 octets, whatever its text. proved: `Mail.Message.wellformed`, `Mail.Message.lines_fit`
- No text given, such as a subject or a name, can add a header field or end the header: the fields are exactly those the message's shape names, and no header line is empty. proved: `Mail.Message.header_fields`, `Mail.Message.header_ne_nil`
- Bcc is in no header field. proved: `Mail.Message.header_bcc`
- Python's `email` reads a generated message as it was written: its mailboxes, subject and bodies, with no defect, but for two known differences. tested: `Tests/Oracle/Message.lean`
- An address is checked as Go's `net/mail` checks one, for SMTP and SES alike; Go takes more forms, each a known difference. tested: `Tests/Aws/Mail.lean`
- The SMTP client sends a credential only on a connection whose TLS was up, whatever the configuration; with TLS configured, nothing but `EHLO`, `STARTTLS` and `QUIT` before it. proved: `Smtp.Conn.step_secret`, `Smtp.Conn.step_private`, `Smtp.Conn.start_inv`, `Smtp.Conn.step_inv`. trusts: "The SMTP client's IO"
- The client says a message may have been sent only once it sent the message's end; after that, it says not sent only when the server refused it; `sent` only to a `250` after the end. proved: `Smtp.Conn.step_uncertain`, `Smtp.Conn.step_failed_content`, `Smtp.Conn.step_sent`, `Smtp.Conn.step_content`. trusts: "The SMTP client's IO"
- A server that reads as RFC 5321 §4.5.2 says reads what `DATA` sends as the message's lines, up to the line `.`. proved: `Smtp.dataLines_stuff`
- The client holds the sessions of RFC 5321, 3207 and 4954 and those recorded from aiosmtpd 1.4.6, and sends through it with `STARTTLS`, `AUTH PLAIN`, `AUTH LOGIN` and implicit TLS. tested: `Tests/Smtp.lean`
- limit: SMTP has no idempotency key. A job with one attempt is sent at most once; with more, a message is sent twice only after an attempt whose answer was lost.
- limit: The SMTP client is not run against a provider's relay.
- limit: A reply is read within `Smtp.Limits`, and a server that says more than the reply to the command it was sent is left.
- limit: One message a session, one command at a time: no pipelining (RFC 2920), no `SIZE` checked before sending, no `HELO` after an `EHLO` refused.
- limit: No `SMTPUTF8`: a message is ASCII, its text encoded.
- limit: A message is sent to all its recipients or to none: a refused `RCPT` ends the session.
- limit: No direct delivery to recipients' domains (MX lookup): mail goes through a relay.
- limit: A name's blanks are written as given, which Python's reader collapses to one space.

## PostgreSQL and the store model

- PostgreSQL's messages read back as written, within their bounds: every backend message in a frame wherever it starts and whatever follows, and every frontend message. proved: `Backend.read_encode`, `Frontend.decode_encode`
- The decoders read what PostgreSQL 16 and libpq 16 send in recorded sessions, and the encoders write the same bytes again. tested: `Tests/Postgres.lean`
- A PostgreSQL connection answers requests in the order sent, sends one only when open and as submitted, and never reports a failed transaction committed. proved: `Conn.run_fifo`, `Conn.step_query`, `Conn.valid_decode`, `Conn.step_committed`, `Conn.outcome_committed`. trusts: "The PostgreSQL client's IO". checked: `Tests/PostgresConn.lean`
- A connection that ends or breaks answers every request in flight `unknown`. proved: `Conn.step_lost`
- With a password, the client trusts the server only once it proved by SCRAM that it knows the password: an `AuthenticationOk` before that, MD5 and cleartext close the connection unless `requireScram` is off. proved: `Conn.onMessage_requireScram`, `Conn.onMessage_saslFinal`, `Conn.onMessage_sasl_authOk`. checked: `Tests/PostgresConn.lean`
- The SCRAM computation is SCRAM-SHA-256, on RFC 7677's example and against libpq. tested: `Tests/Postgres.lean`
- With TLS, the PostgreSQL client sends only `SSLRequest` before the handshake is done, closes on `N`, starts the handshake only on an `S` alone, and sends the start-up only with the ALPN protocol allowed. proved: `Conn.tls_first`, `Conn.run_beforeTls`, `Conn.step_refusedTls`, `Conn.step_startTls`, `Conn.step_secured`. trusts: "The PostgreSQL client's IO", "TLS". checked: `Tests/PostgresConn.lean`
- SCRAM over TLS binds the hash of the certificate the handshake gave (`SCRAM-SHA-256-PLUS`, `tls-server-end-point`), always with `channelBinding := .require`. proved: `Conn.run_bound`, `Conn.onMessage_binds`, `Conn.choose_endPoint`, `Conn.choose_require`, `Scram.respond_binds`, `Scram.Binding.data_endPoint`. trusts: "TLS". checked: `Tests/PostgresConn.lean`
- The hash bound is RFC 5929's for the certificate, by `openssl dgst` and PostgreSQL 16 accepting it for a certificate signed with SHA-384. tested: `Tests/PostgresTls.lean`
- A PostgreSQL 16 server reached through a relay that holds another valid certificate refuses a client that binds, as it refuses libpq. tested: `Tests/PostgresTls.lean`
- The PostgreSQL pool never has more than `max` connections open or being opened, nor more than `waiting_max` clients waiting, and never hands out again a connection handed back broken. proved: `Pool.run_size`, `Pool.run_waiting`, `Pool.never_again`. trusts: "The PostgreSQL pool's IO". checked: `Tests/PostgresPool.lean`
- Unless asked otherwise, the PostgreSQL client uses no TLS to this machine and full verification to any other host, and goes without TLS only to a loopback address, or with several hosts only when all are. proved: `SslMode.defaultFor_disable`, `SslMode.defaultFor_loopback`, `SslMode.defaultFor_remote`, `SslMode.defaultForAll_disable`. trusts: "The PostgreSQL client's IO". tested: `Tests/PostgresSettings.lean`
- A password file is read only when it grants nothing to its group or to others. proved: `PassFile.ownerOnly_bits`
- The PostgreSQL client reads connection strings, URIs and service files as libpq 18 does, but for bytes that are not UTF-8. tested: `Tests/Oracle/Libpq.lean`, `Tests/PostgresSettings.lean`
- The client works against a real PostgreSQL 16. tested: `Tests/PostgresLive.lean`
- The store model allows write skew and lost updates at read committed and refuses them at serializable; a lost `COMMIT` may or may not have taken effect, and later. proved: `Store.write_skew`, `Store.lost_update`, `Store.lost_commit_either`, `Store.lost_commit_later`
- PostgreSQL behaves like the store model at the isolation level chosen. trusted: `TRUSTED.md`, "Models of external services". tested: `Tests/Oracle/Service/Postgres.lean`, `oracles/postgres/store.jsonl`
- limit: Without channel binding, SCRAM shows that the server knows the password, not that it is the server meant.
- limit: That PostgreSQL behaves like the store model is a premise tested on a few recorded runs. The model keeps at most `history_max` transactions in its serial order while one is open.
- limit: At read committed, the store model checks `append` for a free key at its answer only.

## The typed store

- An invariant of the database that every transaction of a handler keeps, at every context, holds in every database the model allows after every run, with lost `COMMIT`s, failures, calls taking effect late, and whatever moment and ids each call is given. proved: `Db.invariant`. trusts: PostgreSQL behaves like the model ("Models of external services")
- The relay, the system of an application whose logic is a handler, hands over nothing of its own in any run under every environment model: a call is of a request that came in before, under its id; an answer is a reply's that committed under that id; a failure is of a reply that failed, whose call did not take effect; an unknown is of a reply whose result is not known. proved: `Relay.output_relayed`, `Relay.call_requested`, `Relay.answered_committed`, `Relay.failed_replied`, `Relay.unknown_replied`. checked: `Tests/Relay.lean`
- A call that committed after retries answers what one run of its transaction answers on the state it committed against, and leaves that run's state. proved: `Retry.loop_committed`. trusts: "The typed store's driver"
- Before each new attempt the driver waits at least half of `backoff_ms` doubled once for each attempt before, and at most `backoffMax_ms`. proved: `Retry.half_le_backoff`, `Retry.backoff_le`. trusts: "The typed store's driver"
- A call that conflicts with a transaction that is committing commits after it. tested: `Tests/PostgresStore.lean`
- A store given counts counts, under the kind its `kind` gives each request, the calls begun, their attempts, the attempts a conflict rolled back, and the calls ended by outcome: committed, failed at `attempts_max` by a conflict or without a connection, aborted, refused with an error, or unknown. trusted: `TRUSTED.md`, "The typed store's driver". tested: `Tests/Db.lean`, `Tests/PostgresStore.lean`
- What is counted of a call changes the counts of its kind, or of `other` once `kinds_max` kinds are counted, and of no other kind. proved: `Postgres.Typed.Tallies.get_count`. trusts: "The typed store's driver"
- A store's counts hold at most `kinds_max` kinds, by their type, and one tally more, `other`, for the calls of every kind past them. proved: `Postgres.Typed.Tallies.bounded`
- A query is a program over the operations that read: its type has no write, so a write in a query does not compile. Its transaction runs to the query's answer, leaves the database as it was, and only reads. proved: `Query.run_txn`, `Query.txn_reads`. tested: `Tests/ReadOnly.lean`
- A query keeps every invariant of the database, and a handler keeps an invariant when its requests that are not queries have it as a postcondition. proved: `Query.keeps`, `Preserves.of_queries`
- In the store's model a call takes effect as one run of its request's transaction on the database of that moment, so a query's call is one read of that database, and a call that changes a world's database is of a request that is not a query. proved: `World.mem_effects`, `World.effects_queries`. checked: `Tests/ReadOnly.lean`
- A store runs each attempt of a request its `queries` names as `BEGIN ISOLATION LEVEL SERIALIZABLE READ ONLY`, and the server refuses a write in such a transaction. The request's transaction is the query's, by the type of `queries`. trusted: `TRUSTED.md`, "The typed store's driver". tested: `Tests/PostgresStore.lean`, `Tests/ReadOnly.lean`
- A transaction answered operation by operation with their meanings is its meaning. proved: `Txn.interp_apply`. trusts: "The typed store's driver"
- A derived table reads a value back from its row, and a row that reads back is the row of what it read. proved: `Columns.table`, `Columns.toRow_of_ofRow`
- A value of its column's type reads back from the text the driver sends it as. proved: `Postgres.Sql.decode_param`, `Postgres.Sql.decodeRow_param`
- PostgreSQL answers every operation of the subset as its meaning says, and behaves like the model at `SERIALIZABLE`. trusted: `TRUSTED.md`, "Models of external services". tested: `Tests/Oracle/Service/Db.lean`, `oracles/postgres/db.jsonl`
- A transaction that branches on an insert's answer commits no write skew with a delete of the row the insert found: the insert reads its key in the statement's snapshot. tested: `Tests/Oracle/Service/Db.lean`, `oracles/postgres/db.jsonl`
- The operations' meaning, their SQL, the reading of replies, the retry decision and the model's litmus runs pass their tests. tested: `Tests/Db.lean`
- A transaction each of whose operations writes a table only under keys of a set leaves every row of that table whose key is outside it as it was. proved: `Txn.All.others`
- A transaction's weakest precondition, defined by recursion on the transaction, holds of a database exactly when every run from it that commits ends in the postcondition. proved: `Txn.wp_iff`
- A handler keeps an invariant when each request's transaction, at each context and from every database that satisfies it, has it as a postcondition. proved: `Preserves.of_wp`
- A process gives no id to two calls, whatever its calls and its fetches of a block, when no call takes more than a block and the blocks fetched are disjoint. proved: `Ids.Supply.given_nodup`. trusts: a PostgreSQL sequence gives each block once, and the driver follows the supply ("The typed store's driver")
- Two stores on one sequence, 48 calls at once and 4 calls to a block, give every call ids that were free on PostgreSQL 17; a sequence that is missing or of another increment is found. tested: `Tests/Oracle/Service/Db.lean`
- The model runs a call at any context it is given, two calls at one context included, and the supply's moves and the sequence's SQL pass their tests. tested: `Tests/Db.lean`
- The weakest precondition of a `bind` is that of its parts, and that of a read is a statement about the table's rows at a database left as it was. proved: `Txn.wp_bind`, `Txn.wp_get`, `Txn.wp_scan`, `TableOf.wp_get`, `TableOf.wp_scan`, `TableOf.wp_lookup`
- A property of every row of a typed table holds of what a read of the table answers, and is kept by a write of a value that has it, by a delete, and by an operation on a table of another name. proved: `TableOf.Every.get`, `TableOf.Every.scan`, `TableOf.Every.insert`, `TableOf.Every.update`, `TableOf.Every.upsert`, `TableOf.Every.delete`, `TableOf.Every.other`
- `txn_wp` rewrites the weakest precondition of every operation, typed and untyped, to a goal about rows that `grind` closes for a property of every row. tested: `Tests/Wp.lean`
- A query's transaction is the transaction built the same way, so `txn_wp` rewrites its weakest precondition too; taken whole, its postcondition is about the query's answer at the database left as it was. proved: `Query.txn_bind`, `QueryOf.txn_get`, `QueryOf.txn_scan`, `QueryOf.txn_lookup`, `Query.wp_txn`. tested: `Tests/ReadOnlyProofs.lean`
- At its start an application runs the migrations not yet run, each once even with instances started at once, and refuses to start when the tables it declares, or the sequence its ids come from, differ from the database's. trusted: `TRUSTED.md`, "The typed store's driver". tested: `examples/counter/Check.lean`, `examples/rookery/Rookery/Live.lean`, `Tests/Oracle/Service/Db.lean`
- SQL migrations leave exactly the tables, columns, types, nullability and primary keys the schema declares. Indexes are not compared. tested: `Tests/Oracle/Service/Db.lean`
- limit: The model has a call take effect in an order that follows real time. That PostgreSQL's `SERIALIZABLE` does so for transactions that do not overlap is tested on recorded runs, not documented.
- limit: No SQL arithmetic, `LIKE`, floats, JSON, joins or ids assigned inside a statement: that logic is in Lean, and an id is an input of the handler. Key and index columns are never `NULL`.
- limit: Ids are not in the order of time across instances, and are not dense: each instance holds a block of a sequence, and a call that uses none of its ids leaves a gap. What is newest is said by a time column.
- limit: A write that would take a key or a unique value already taken does nothing and answers `false`.
- limit: A query's transaction is not `DEFERRABLE`. A serialization failure may still roll it back, and the driver tries it again as it does a transaction. It may still be one of the transactions whose conflict rolls another back.
- limit: A query's call whose `COMMIT` is lost is answered unknown, as a transaction's is, though it changed nothing.
- limit: The in-memory store of the test kit runs a query's request as its transaction, which is the query's. That an attempt begins read only is tested on PostgreSQL only.
- limit: A lost `COMMIT` is not in the recorded runs of the typed store. The key-value store's runs record one at the protocol.

## Jobs, the outbox and acting once

- No effect is sent for a transaction that did not commit: every attempt the worker hands over is of a job in every database the store's model may hold, for every environment, restarts included. proved: `Worker.committed_only`. checked: `Tests/Worker.lean`
- With a receiver that honours idempotency keys, each job takes effect at most once, however often it is attempted. proved: `Worker.once_each`, `Idempotent.keys_nodup`. trusts: the adapter sends one key for every attempt of a job ("The worker of a jobs table")
- A claim answers jobs of the table, at most its limit and `batch_max`, each for one more attempt of a job whose attempts were not spent. proved: `Queue.claimed_has`, `Queue.claim_length`, `Queue.claim_attempts`
- A claim whose scan finds no more jobs due than its limit leases every one whose attempts are not spent, and answers it for an attempt. proved: `Queue.claim_takes`
- The worker hands every job of a committed claim to its adapter in the step that reads it. proved: `Worker.stored_runs`
- At most one job per key, and only the current attempt's answer counts. proved: `Queue.one_per_key`, `Queue.finish_stale`, `Op.unique_apply`
- Acting once: a run under a key that committed makes every later run under it, of any body, a no-op that answers the same. proved: `Keys.once_again`
- Behind a service that honours keys, every effect the service may have had is under the key of a job, and of its work, in every database the store may hold. proved: `Worker.slots_held`
- An application's transaction that only adds jobs (`Queue.Adds`), as `enqueue` does, keeps the table, is on it, and keeps any property of each job it adds that no claim or finish changes. proved: `Queue.keeps_of_adds`, `Queue.onTable_of_adds`, `Queue.fixed_of_adds`, `Queue.handler_fixed`, `Queue.enqueue_adds`, `Queue.enqueue_keeps`
- A job done had an attempt the service took, beside the store's model and an idempotent service, with crashes and lost answers. checked: `Tests/Worker.lean`
- With one attempt per job (`attempts_max := 1`, no period), each job is attempted at most once, so a service that takes no key has each effect at most once. checked: `Tests/Worker.lean`
- The worker on PostgreSQL 16 performs three effects, one written twice under one key, one refused once: each attempt under its job's id, every job done. tested: `Tests/Worker.lean`
- limit: A lease (`lease_ms`) must outlast an attempt (`attempt_ms`) on the worker's clock, or a job may be attempted twice at once. The key makes the second take no effect.
- limit: An attempt counts at its claim: a worker that dies between a claim and the attempt spends one.
- limit: A claim, an attempt or a finish lost, or a restart, leaves the job leased. It is due again when the lease runs out.
- limit: That a job is attempted until it is done or given up, in every fair run, is not one theorem: the store's model may fail every call.

## Behaviours: servers and acting once

- `Server.system spec` implements its spec, in an environment that loses, duplicates, crashes and restarts nothing. proved: `Server.implements`
- A server behind `Once.actor` implements `once` of its service in every environment without process restarts, links duplicating included. proved: `Once.server_implements`
- limit: `Once.actor`'s memo is lost at a restart, as every actor's state is. A request whose effect is in the database is acted on once under a stored key (`Keys.once`).

## The checker

- A complete PASS of the checker means each `always` property holds in every reachable state of the instance, within its bounds. proved: `Check.search_sound`, `Check.system_sound_of_respects`, `Check.system_sound`
- A report is a complete pass exactly when nothing failed, every reachable state was explored and the search was not fingerprinted. A bounded pass says `PASS (bounded)` and exits 2. proved: `Check.Report.ok_iff`
- A reported violation is a real run of the semantics. proved: `Check.system_violated`
- The checker lists exactly the enabled events of a state. proved: `SysState.mem_successors_iff`
- A violation, deadlock or witness the fingerprinted checker reports is real. Its pass is not exhaustive, and its report says "fingerprinted". proved: `Check.fingerprint_violated`, `Check.fingerprint_deadlock`, `Check.fingerprint_witness`, `Check.systemFingerprinted_violated`, `Check.fingerprint_fingerprinted`
- Computing successors in tasks changes nothing: the fingerprinted search in tasks stores the same states in the same order and gives the same report. proved: `Fingerprint.Search.runParallel_eq`, `Check.fingerprint_tasks`. tested: `Tests/Election.lean`
- The exact search with `Options.tasks` is the same function as without, so its report does not depend on timing. proved: `Check.Search.explore_eq`
- A complete PASS of a reduced check is a PASS of the check, for invariants, refinement checks and deadlocks. proved: `Check.search_reduce_sound`, `Check.search_reduce_deadlock_free`, `Check.search_reduce_unreached`, `Check.systemReduced_sound`, `Check.World.Reduction.ofDriver`
- States the checker merges have one hash, which tells apart orders of the messages on an ordered link. proved: `Check.Node.trafficHash_eq`
- A complete PASS of a refinement check means every run's inputs and outputs are a trace of the spec, of the instance only. proved: `Check.refines_sound`, `Check.refines_traces`
- The spec monitor accepts exactly what the spec allows, deadlines included, and a monitored driver respects `==`. proved: `Check.Monitor.ok_iff`, `Service.monitored_respects`
- The checker explores process restarts where the environment model allows them, at most `Scenario.maxRestarts` times in a run, and a complete pass covers them. proved: `Check.system_sound_of_respects`. checked: `Tests/Restart.lean`
- A complete PASS of a refinement check against `once` of a service (`Service.onceMonitored`) means every run is a trace of that spec. not proved
- limit: A PASS is sound only when `==` on actor states is equality. A property that reads the order of messages on an unordered link makes it unsound.
- limit: A bounded or fingerprinted pass is not a complete one. A pass finds bugs; a claim rests on a theorem.

## The proof layer

- A request named by its client takes effect at most once, under every fault but a process restart, which forgets the memo. proved: `KV.implements_once`
- `System.Implements`, weak simulation to `Service.spec`, is linearizability as Herlihy and Wing define it. not proved
- A leads-to proved where the process never restarts holds where it may, in a fair run, from any position after which it does not restart. proved: `System.LeadsTo.unlessRestart`
- Every run of a system that implements a service has a sequential history of the service that produces each output, takes each input after it arrives, and orders an output handed over earlier before that input's effect. proved: `System.Implements.history`, `System.Implements.produced`
- Leads-to has a proof rule from an invariant, and is transitive. proved: `System.LeadsTo.ensures_of_invariant`, `System.LeadsTo.trans`
- A view under which each step of one system is a finite run of another, with matching obligations, carries fair runs to fair runs and leads-to with them. proved: `System.View.Projects.fair_run`, `System.View.Projects.leadsTo`
- Fair runs and leads-to carry over to a system behind hidden inputs and outputs, when the output map is injective where it shows. proved: `System.underView_projects`, `System.LeadsTo.filterMapIO`
- A refinement carries through hiding outputs the spec allows at any time. proved: `System.Refines.filterMapIO`
- A refinement proved from a relation that reads messages in flight as a set holds in every environment, whatever the links duplicate. proved: `System.Refines.of_handles`
- With the standard simulation of a service behind actors (`Account`), an application proves only what each step of an actor does, deadlines included. proved: `Account.implements`, `Account.implements_timed`, `System.traced`, `System.Refines.of_timed_events`, `System.Refines.of_events`
- A refinement map gives a refinement, and refinements compose. proved: `Refines.of_map`, `Refines.trans`
- Nothing executable imports the proof layer, and the library uses no Mathlib. `examples/expenses` proves with Mathlib from its proof files only. checked: lint `layering`, `LanesCli/Layers.lean`
- limit: A timer is obliged to fire only if it stays pending and no step arms it again: a watchdog that is pinged forever never barks in a fair run.
- limit: A spec's deadlines pass as visible steps. How long a deadline lasts is not modelled.
- limit: Liveness theorems are about fair runs of the semantics. That the runtime's runs are fair is not proved, and "eventually" carries no bound.
- limit: No liveness holds across a process restart. A leads-to holds only from a position after which the process does not restart, and nothing obliges a run to stop restarting.

## Data and the standard library

- A type `lanes_data` derives JSON for reads back what it writes, and is never `null`, by construction. proved: `Json.Fields.readObject_object`, `Json.Codec.ofAlts`
- In derived JSON a structure is an object of its fields, `null` fields left out, and a constructor is its name, or an object of its name holding its arguments. tested: `Tests/Derive.lean`
- Derived decoders read what Lean's own derived encoders write. tested: `Tests/Derive.lean`
- The JSON parser accepts exactly RFC 8259's grammar within its limits, and reads back what the printers write. proved: `Json.parse_iff`, `Json.parse_compress`. tested: `Tests/Json.lean`
- The CBOR decoder reads back what the encoder writes, for every value within its limits, in any mode. proved: `Cbor.decode_encode`
- The deterministic CBOR encoding is canonical: values equal but for the order of their maps' entries have the same bytes. proved: `Cbor.encodeDeterministic_eq_of_equiv`
- The deterministic decoder takes each deterministic encoding, and a strict decoder takes one encoding of each value. proved: `Cbor.decode_encodeDeterministic`, `Cbor.eq_of_decode_strict`
- The CBOR decoder refuses an input over its size, and what it reads is within its depth and length. proved: `Cbor.decode_tooLarge`, `Cbor.size_of_decode`, `Cbor.fits_of_decode`
- A type `lanes_data` derives CBOR for reads back what it writes, and is never `null`, by construction. proved: `Cbor.Fields.readObject_object`, `Cbor.Codec.ofAlts`
- CBOR reads and writes as RFC 8949 and cbor2 do: Appendix A written and read, Appendix F refused, a type's CBOR in its JSON's shape. tested: `Tests/Cbor.lean`, `Tests/Oracle/Cbor.lean`
- Each byte string has exactly one Base64 spelling (RFC 4648), as in Go's standard library on generated cases. proved: `Base64.decode_eq_some_iff`. tested: `Tests/Oracle/Base64.lean`
- Base64 encodes and decodes in constant stack, by loops proved equal to the definitions. proved: `Base64.encodeList_eq_encodeListTR`, `Base64.decodeList_eq_decodeListTR`
- Each byte string has exactly one Base32 spelling (RFC 4648 §6), with and without padding, as in Go's standard library on generated cases. proved: `Base32.decode_eq_some_iff`. tested: `Tests/Oracle/Base32.lean`
- `Pem.decode` reads back what `Pem.write` writes (RFC 7468, any label), and reads as Go's `pem.Decode` does but for RFC 1421's headers. proved: `Pem.decode_write`. tested: `Tests/Oracle/Pem.lean`
- The quoted-printable reader (RFC 2045 §6.7) reads back what Mail writes, each line break as CR LF; Go's `mime/quotedprintable` is laxer. proved: `QuotedPrintable.decode_quotedPrintable`. tested: `Tests/Oracle/QuotedPrintable.lean`
- `Utf16.length` counts code units, and `decode` reads back exactly what `encode` writes, so a lone surrogate is refused. proved: `Utf16.length_eq_size`, `Utf16.decode_eq_some_iff`. tested: `Tests/Oracle/Utf16.lean`
- Varints, unsigned and zigzag-signed, read back as written, as Go's `encoding/binary` writes them. proved: `Varint.readU_encodeU`, `Varint.readS_encodeS`. tested: `Tests/Oracle/Varint.lean`
- The media type of a file by its extension agrees with Go's `mime.TypeByExtension` over a pinned FreeDesktop database, each difference decided. tested: `Tests/Oracle/FileType.lean`
- The type of a body by its first 1445 bytes follows WHATWG MIME Sniffing with Go's additions, as Go's `http.DetectContentType` gives it. tested: `Tests/Oracle/Sniff.lean`
- Public suffixes follow the Public Suffix List's algorithm over the list at a pinned commit, on the list's own tests. tested: `Tests/PublicSuffix.lean`
- Unicode's full case folding agrees with Python's `str.casefold` of the same version on every code point that folds. tested: `Tests/Oracle/CaseFold.lean`
- limit: case folding does not normalize.
- CSV (RFC 4180) reads back as written for every table of fields within the limits, as Go's standard library reads it on generated cases. proved: `Csv.parse_write`. tested: `Tests/Oracle/Csv.lean`
- Civil dates and day numbers convert both ways. proved: `Civil.ofDays_toDays`, `Civil.toDays_ofDays`
- RFC 3339 and HTTP dates read back as printed, as in Go's standard library on generated cases. proved: `TimeFormat.parseRfc3339_print`, `TimeFormat.parseHttpDate_print`. tested: `Tests/Oracle/Time.lean`
- IP addresses and CIDR prefixes read back as printed, and a prefix contains exactly its addresses, as in Go's standard library on generated cases. proved: `Ip.parse_print`, `Ip.Prefix.parse_print`, `Ip.Prefix.contains_iff`. tested: `Tests/Oracle/Ip.lean`
- URI references (RFC 3986) read back as printed, resolution leaves no dot segment, and normalization is idempotent, as in Go's standard library on generated cases. proved: `Url.parse_print`, `Url.dotFree_resolve`, `Url.normalize_normalize`. tested: `Tests/Oracle/Url.lean`
- Media types (RFC 9110 §8.3.1) read back as formatted, whatever their case, as in Go's standard library on generated cases. proved: `MediaType.parse_format`, `MediaType.parse_format_eq`. tested: `Tests/Oracle/MediaType.lean`
- `Path.clean` is idempotent, and `Path.under` gives the root followed by names that are none of `.`, `..` or empty. Paths and globs match Go's `path` on generated cases. proved: `Path.clean_clean`, `Path.under_names`. tested: `Tests/Oracle/Path.lean`
- A histogram's buckets count the observations at or below their bounds, and a reader reads label values and help text back as written, as Prometheus's `expfmt` parses them. proved: `Metrics.Histogram.observeAll_eq`, `Metrics.readLabelValue_escapeLabel`, `Metrics.readHelp_escapeHelp`. tested: `Tests/Oracle/Metrics.lean`
- A token bucket allows at most `burst + rate · w` in a window of `w`, as Go's x/time/rate does on generated cases. proved: `RateLimit.allowed_le`, `RateLimit.allow_after_reserve`. tested: `Tests/Oracle/RateLimit.lean`
- A table of buckets per key holds at most `maxKeys` and limits each key as one bucket does. A new key that finds no room is refused. proved: `RateLimit.Table.size_allow_le`, `RateLimit.Table.allowed_le`
- A log record renders as one line of JSON with no control character, whatever it holds, and the JSON parser reads it back as the record. proved: `Log.render_oneLine`, `Log.parse_render`. trusts: "Writing log lines"
- The `multipart/form-data` parser refuses a body over its limits on size, parts and header lines, and reads back what `Multipart.write` writes for valid parts clear of the delimiter. proved: `Multipart.parse_tooLarge`, `Multipart.length_le_of_parse`, `Multipart.headers_le_of_parse`, `Multipart.parse_write`, `Multipart.name?_field`, `Multipart.filename?_file`
- The multipart parser agrees with Go's `mime/multipart` on generated and edited bodies, but where Go is laxer. tested: `Tests/Oracle/Multipart.lean`
- `Inflate`, gzip and zlib decoding never give more output than their `max`. proved: `Inflate.size_le`, `Gzip.size_le`, `Zlib.size_le`
- `Inflate` agrees with Go's `compress/flate`, `gzip` and `zlib` on streams the encoder writes, on dynamic blocks with random codes, and on those edited. tested: `Tests/Oracle/Compress.lean`
- The server compresses responses with gzip when `ServerConfig.compression` is set, and the client decodes gzip and `deflate` within `maxResponseBytes`. tested: `Tests/Compress.lean`
- Hex reads back as written. proved: `Bytes.unhex?_hex`
- Every parser, encoder and model of a service has an oracle named in `oracles/README.md`, or the reason it has none. checked: lint `oracles`
- limit: A recursive type has no derived JSON or CBOR: a codec is a value, and `lanes_data` cannot define one that refers to itself.
- limit: A CBOR value holds no float width: the encoder writes the shortest that holds the value.
- limit: The CBOR decoder does not refuse a map with a key twice, does not check what a tag holds, and reads one item, not a sequence.
- limit: A table's columns are 64-bit: `Int` and `Nat` have no column, since a value that does not fit would not read back.
- limit: `Path.under` reads text, not the file system: a symbolic link below the root can lead outside it.
- limit: IPv6 zones (`fe80::1%eth0`) are refused, also in URLs, and a leap second (`23:59:60`) is not a time.
- limit: `Deflate` has no code of its own per block, so it compresses text less than zlib does. That `Inflate` reads back what `Deflate` writes is tested, not proved.
- limit: A multipart body is read whole, bounded by `ServerConfig.maxBodyBytes`. A streamed upload is not parsed as a form.
- limit: A part's header lines are read as RFC 5322 has them now: no folding, names that are tokens, values in UTF-8.
- limit: The server compresses only whole responses, not streamed ones, on the connection's thread.
- limit: Compression is off by default: a compressed page that holds a secret and text an attacker chose leaks the secret through its size (BREACH).

## Bound C

- A signature made with a private key is the one OpenSSL's command and Python's `cryptography` make, ECDSA's as RFC 6979 makes it. trusted: `TRUSTED.md`, "The signing key". tested: `Tests/Sign.lean`
- A key is signed with only if its public half, read back from OpenSSL's DER, is a valid RSA or P-256 key. proved: `PublicKey.ofSpki?_spki`. trusts: "The signing key". tested: `Tests/Sign.lean`
- Bound C computes what its Lean reference computes, on the references and published vectors. trusted: `TRUSTED.md`, "The C". tested: `Tests/Crypto.lean`
- An HTTPS call reaches only a server whose certificate chains to the trust store and is for the name or address called. trusted: `TRUSTED.md`, "TLS". tested: `Tests/Tls.lean`
- A response framed by the end of the connection is taken only after the server's `close_notify`. trusted: `TRUSTED.md`, "TLS". tested: `Tests/Tls.lean`
- A signature checks under an RSA or P-256 key as the published vectors say, and RSA's check agrees with its Lean reference. trusted: `TRUSTED.md`, "The signature check". tested: `Tests/Signature.lean`
- `Bytes.same a b` holds exactly when `a = b`, of the Lean reference. proved: `Bytes.same_iff`. trusts: "The C"
- limit: That `native/tls.c`, `native/sign.c` and `native/verify.c` declare OpenSSL's functions as the linked OpenSSL 4.1.0 does is checked only against the system's headers, 3.0 on Ubuntu 24.04 (`scripts/tls-declarations.py`).

## The test kit

- The fake S3 checks every signature as S3 would, presigned links' included, takes a browser's form only under its signed policy, and refuses one over its size (`EntityTooLarge`). tested: `Tests/Testing.lean`
- The fake S3 takes multipart uploads with S3's part sizes, order and ETags, and keeps the objects. tested: `Tests/Testing.lean`
- The scripted browser keeps cookies by name, domain and path until they expire, a `Secure` one only over a secure channel, sends forms from its origin, and follows redirects within its site when asked. tested: `Tests/Testing.lean`
- limit: The fake S3 checks signatures with the functions the client signs with, so it agrees with the client by construction. That they are S3's is tested against AWS's vectors (`Tests/SigV4.lean`).
- limit: Without the `openssl` command the fake provider issues no ID token.

## Tooling

- `TRUSTED.md` gives each trusted file's line count, and trusted code cannot grow without it changing. checked: lint `trusted-size`
- Each known way of breaking trusted code fails a test. The list is of known mutants, not a measure of coverage. tested: `scripts/mutants.py`
- No module of `Lanes/` imports a module of a package its own does not require, and a file in no package is reported. checked: lint `layering`, `LanesCli/Layers.lean`, `Tests/Lint.lean`
- `partial`, `unsafe`, `axiom`, `panic!`, `implemented_by`, `extern` and C are only in files `TRUSTED.md` names, and no file has `sorry` or `admit`. checked: lint `trusted-listed`, `no-sorry`

## Counter

- The count never passes its limit, in every database the store may hold. proved: `Counter.within_always`, `Counter.preserves`. trusts: PostgreSQL at `SERIALIZABLE` behaves like the store's model
- Two instances started at once run the migrations once and both start; it refuses to start when the database's tables differ from the declared ones; a restart keeps the count. tested: `examples/counter/Check.lean`
- The metrics page counts the store's calls by kind of request, an increment or a read. tested: `examples/counter/Check.lean`
- limit: An increment whose result is unknown is answered `500` and is not sent again by the application: the count may or may not have changed, and the client looks before it tries again. No idempotency key makes a second try safe.

## Bank

- Under lossy links the checker finds the credit the bank loses. checked: `examples/bank/Check.lean`
- No balance is ever negative. proved: `Bank.balance_nonneg`
- Money is conserved, for any number of accounts, in an environment that loses, duplicates and crashes nothing. proved: `Bank.money_conserved`
- Money is conserved when the process may also restart, back to the opening balances. proved: `Bank.money_conserved_restarts`
- Money is conserved on 2 accounts. checked: `examples/bank/Check.lean`
- The bank runs on the runtime and over HTTP. tested: `examples/bank-web/Check.lean`

## Key-value store

- It implements the map spec for all keys, values and front ends, on links that do not duplicate and without process restarts. proved: `KV.implements`
- With a read cache it does not implement the map spec, in any environment, for any instance with a key, a value and a front end. proved: `KV.caching_not_implements`
- The checker finds the stale read of a read cache, with one front end already. checked: `examples/kv-cache/Check.lean`
- It refines the map spec on one key, two values and two front ends, also with links that lose and reorder and a crash; a duplicating link breaks it, whichever of the three. checked: `examples/kv-cache/Check.lean`
- With the store behind `Once.actor` it refines `once` of the map spec with every link losing, reordering and duplicating and a crash. checked: `examples/kv-cache/Check.lean`

## Watchdog

- There is a fair run in which the keeper pings forever, the dog's timer is pending at every position and the dog never barks; an impatient run barks. proved: `Watchdog.exists_fair_run_never_barks`, `Watchdog.impatient_barks`
- Under the fair scheduler a dog whose keeper keeps pinging never barks, and one whose keeper rests barks. checked: `examples/watchdog/Check.lean`

## Payments

- The service makes at most one payment for each order, in every run, under every fault the payment model allows, with retries, lost commits and process restarts. proved: `Shop.charged_at_most_once`, `Shop.shop_adds`. trusts: the payment service and PostgreSQL behave like their models ("Models of external services")
- An order paid has a payment that succeeded, made for it, on one order with webhooks in any order and a restart. checked: `examples/payments/Check.lean`

## Reminders

- Every transaction keeps the jobs table. proved: `Reminders.keeps`
- A reminder is delivered only once every database the store may hold has it, for every environment. proved: `Reminders.delivered_committed`. trusts: PostgreSQL behaves like the model ("Models of external services")
- At a service that honours keys, no reminder takes effect twice. proved: `Reminders.delivered_once`
- No more than `maxReminders` wait, and a reminder sent was taken, with a reminder refused and sent on a retry, a cancel and a second reminder. checked: `examples/reminders/Reminders/Check.lean`
- A reminder refused twice is sent on its third attempt, under one key, and one that waits is cancelled. tested: `examples/reminders/Test.lean`
- After a restart on the same database the reminders are as they were and none is delivered again. tested: `examples/reminders/Test.lean`
- A request without a member's session, a form without the member's token, and a sign-in of an address not listed are refused; a session outlives a restart. tested: `examples/reminders/Test.lean`
- limit: After a start the sweep runs at once, and a reminder due while the process was down is late.

## To-do list

- Every transaction keeps a user's to-dos unique by title and to-dos unique by id, so every database the store model allows after every run does. proved: `TodoDb.preserves`, `TodoDb.unique_always`. trusts: PostgreSQL behaves like the model ("Models of external services")
- Adding without looking the title up, and retrying a lost answer, stores a title twice; the checked handler never does, with failures and lost answers, for one user and up to three requests. checked: `examples/todo-db/Check.lean`
- The answers are the same on a real PostgreSQL 16. tested: `examples/todo-db/Live.lean`

## Uploads

- No more uploads are under way than the bound. proved: `Upload.system_uploads_le`
- The piece an upload waits for is taken and the next goes on from it, and pieces taken one after another leave the size and the checksum of their bytes together. proved: `Upload.step_piece`, `Upload.take_take`, `Upload.start_take`
- The system implements its spec, in an environment that loses, duplicates, crashes and restarts nothing. proved: `Upload.implements`
- The service takes pieces in any order, and the whole front end with no socket takes bodies framed by their length and in chunks. checked: `examples/upload/Check.lean`
- A `curl -T` of 20 MB is answered with zlib's checksum. tested: by hand, against `examples/upload/Main.lean`

## Sign-in

- The same person signing in again is the same member, a member being the issuer and subject the sign-in verified. proved: `SignIn.register_again`, `SignIn.register_lookup`
- What the bridge and the steps make of requests, with no socket. tested: `examples/sign-in/Check.lean`

## Chat

- The chat room implements its spec, in an environment that loses, duplicates and crashes nothing. proved: `Chat.implements`
- The room stays within its bound and holds each member once, in every reachable state. proved: `Chat.system_bounded`

## rookery

- A request changes only the rows of the account it is made as, so only a post's author deletes it. proved: `Rookery.others_kept`, `Txn.All.others`
- No window holds more than `maxPerWindow` posts and no account more than `maxFailures` failed log-ins, in every database the store may hold. proved: `Rookery.bounded_always`. trusts: PostgreSQL at `SERIALIZABLE` behaves like the store's model ("Models of external services")
- A response names the account its request was made as, the only one a session or token is signed for. proved: `Rookery.handler_name`
- An API change sent again with its `seq` writes nothing while its key is stored. proved: `Rookery.api_again`
- A deleted post is in no later read and a retried change is answered the same, beside the store's model with lost answers and a restart. checked: `examples/rookery/Check.lean`
- A lock and the oldest session are closed where due, and accounts, posts kept, follows and sessions stay within their bounds, at small bounds. checked: `examples/rookery/Check.lean`
- A request is made as the account its cookie or token verifies, and no password, cookie or token reaches the system. tested: `examples/rookery/Check.lean`
- Passwords are checked against the stored PHC hash and stored again at a new cost. tested: `examples/rookery/Check.lean`
- A log-in's password is checked where the request arrives, against a hash read in a transaction of its own, and the log-in's transaction commits only where the hash it reads is that one; where another is stored by then it aborts, writes nothing, and the log-in is answered `503`. proved: `Rookery.logIn_against`. checked: `examples/rookery/Check.lean`
- limit: A log-in that arrives while another log-in stores the member's hash again at a new cost, or while the name's sign-up commits, is answered `503` and succeeds when sent again. No request changes a password.
- After SIGKILL and a restart on PostgreSQL everything is as it was. tested: `examples/rookery/Rookery/Live.lean`

## Shared expenses

- Each group's balances add up to zero in every reachable state, for every environment, restarts included. proved: `Expenses.balanced`, `Expenses.sum_share`
- Paying as the settle-up plan says leaves every member square, with at most one payment fewer than there are members. proved: `Expenses.settles`, `Expenses.settle_plan`, `Expenses.length_plan_le`
- Through the front, an expense split three ways shows exact thirds, and the plan, paid, squares the group. tested: `examples/expenses/Check.lean`

## Every application

- Every request to an application is answered by the application's own logic. Only the gate's part holds: an admitted request is answered, at the latest with `504`. not proved
