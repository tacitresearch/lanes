# Architecture

What Lanes is made of, how a request goes through it, and, area by area, what each part is, what is
claimed of it with the evidence, and its limits. The rules are in `AGENTS.md`. What is trusted, and
why, is in `TRUSTED.md`. A claim that is not here, or whose evidence does not say what its sentence
says, is a defect (`SECURITY.md` treats a theorem that states less than its docs claim as one). A
limit here is one the design accepts; a limit that can be fixed is an issue labelled `known-limit`.

This page names the headline theorems. `import Lanes` gives the API. The soundness theorems named
here are in `Lanes.Proofs` (`Lanes/Proofs.lean`), which `Lanes.Semantics` imports, and the services'
in `Lanes.Services` (`Lanes/Services.lean`). They are gated in `Tests/Axioms/`, which stops
compiling if a `sorry` or a new axiom reaches them.

The status of a claim is one of:

- **proved**: a theorem, checked by Lean, with an axiom gate (`Tests/Axioms/`, or the example's
  `Proofs/Axioms.lean`) that stops compiling if a `sorry` or a new axiom reaches it;
- **checked**: a model check on a small instance, or a check of `lanes lint`;
- **tested**: a test run by `lake test`, a CI job or by hand, as the claim says;
- **trusted**: listed in `TRUSTED.md`, with how it is checked;
- **not proved**: stated here so that nobody reads it into another claim.

The idea in one line: all logic is pure step functions, the semantics is one executable function
over them, and the code that runs, the checker that explores and the proofs that cover are all about
that function. IO happens only in a few small shells, each of which performs what a pure, proved
function tells it to.

## The model, and how a request goes through it

An application is a process that keeps nothing it cannot lose. Its actors are volatile: a restart
puts every one back at its initial state, as in Go, Tokio or Erlang. What must outlive the process
lives in services outside, each with a model in Lanes: PostgreSQL through the typed store, S3 for
objects, email and payments.

A request to a web application goes like this, in what `lanes new` writes (`examples/counter`) and
in `examples/rookery`:

1. The server reads it (`Http.Conn`) and does what it needs in IO on the request's own task
   (`arrive`). The bridge takes out what must not enter the system and parses the rest into an input
   (`Bridge.prepare`, `Bridge.decode`). The gate admits it, or answers `503` (`Http.served`).
2. The front, an actor that keeps nothing, sends it to the store as a call under the request's id.
3. The store runs the application's handler, a pure function from the request to one transaction
   (`Handler`, `Txn`), on PostgreSQL at `SERIALIZABLE`, and tries it again on a conflict
   (`Postgres.Typed.Store.call`). The transaction is all the request does, so trying it again
   repeats nothing.
4. The answer comes back to the front as an input, out as an output, and the bridge renders it.

What follows from that shape:

- An effect or work for later is a row written by that transaction: a job of an outbox, performed by
  a worker under the row's id as the idempotency key. A key a client sends to act once is a row
  (`Keys.once`). So an effect is performed only for a transaction that committed.
- What is claimed of the application's data is proved per transaction (`Db.invariant`,
  `Txn.All.others`). That PostgreSQL behaves like the model is a premise, checked against runs
  recorded from PostgreSQL (`oracles/postgres/`).
- Whatever several instances must agree on lives in the database, so an instance can be replaced,
  scaled or restarted at any moment. Each instance runs the migrations not yet run at its start and
  refuses to start on tables other than the declared ones (`Postgres.Typed.prepare`).
  `docs/DEPLOY.md` says how.
- Actors with state of their own are the tool for what lives in one process: a cache, a protocol in
  progress, a coordination (`examples/bank`, `examples/kv-cache`).

## Actors and the semantics

An actor (`Actor`, `Lanes/Core/Actor.lean`) is `init`, `step` and `recover`. A step is a pure, total
function from a state and one message to a new state and a list of effects. The semantics is one
function, `SysState.step` in `Lanes/Core/World.lean`. The scheduler, the checker, the kernel's
proofs and `Lanes/Semantics/` all use it, so there is no second model.

- A step is told its context (`Ctx`): the moment (`now_ms`, `seed`) and who sent the message
  (`Sender`). An actor that reads it gives `stepAt` and `recoverAt`.
- A `Signature` names a system's actors, inputs and outputs. Identities may be infinite families:
  every identity names an actor that always exists and starts on its first message.
- The effects (`Effect`) are `send`, `emit`, `after`, `cancel` and `stop`. A `System` adds which
  actors boot and `accept`, the actor an input goes to.
- A tick is an `Event` that sets the clock steps are told (`SysState.clock`). Ticks may move the
  clock either way, since concurrent workers read it in no global order. The checker ticks only
  forward, along the moments a scenario lists (`Scenario.moments`, none by default).
- What may go wrong is an `EnvModel`: each link may lose, reorder and duplicate (`Link.network` does
  all three), actors may crash, and the process may restart (`EnvModel.mayRestart`).
- A restart puts the whole system back at `SysState.init`. The messages in flight, the timers and
  the outputs not yet handed over are lost. The outside keeps what it sent and saw, so an answer it
  waits for may never come.
- Restarts are off unless an environment model allows them. `EnvModel.Faultless` rules them out, and
  `EnvModel.Restarts` is one process that may restart and does nothing else wrong.
- Starting runs `recover`, every time.

Where: `Lanes/Core/{Actor,System,Join}.lean`, `Lanes/Core/{World,Step,Run}.lean`, `Lanes/Proof/`,
`Lanes/Proof/{Lift,Ghost,Monotone,Equiv,Deed}.lean`, `Lanes/Core/{Scheduler,FairScheduler}.lean`,
`Lanes/Check/Fuzz.lean`.

### Claims

- **The step function that runs is the one the checker explores and the proofs are about.** Proved
  for the scheduler and the kernel; the rest by construction.
  - Evidence: One semantics, `SysState.step` (`Lanes/Core/World.lean`); `Check.system` runs actors
    through it (`Lanes/Check/System.lean`); the runtime's scheduler is proved against it
    (`Sched.Run.reachable`), and so is the kernel `Http.Loopback` runs (`Kernel.exec_reachable`)
  - Premises: The shell's threads perform the scheduler's transitions (`TRUSTED.md`, "The runtime shell")
- **A per-actor invariant holds in every reachable state of every system, under every fault model,
  restarts included.** Proved.
  - Evidence: `System.invariant_of_actor`, `System.invariant_of_inductive`, `Lanes/Proof/Lift.lean`;
    gate `Tests/Axioms/Proof.lean`
- **A system reaches the same states with process restarts as without, so an invariant proved
  without restarts holds with them.** Proved.
  - Evidence: `System.reachable_withoutRestarts`, `System.Invariant.of_withoutRestarts`,
    `System.Invariant.restarts`, `Lanes/Core/Step.lean`; gate `Tests/Axioms/Core.lean`
- **History variables (ghosts) erase: an invariant proved with them holds without them.** Proved.
  - Evidence: `System.Invariant.of_ghost`, `Lanes/Proof/Ghost.lean`; gate `Tests/Axioms/Proof.lean`
- **Invariants about states and messages take five cases, not eight, and hold under loss,
  duplication, reordering and crashes.** Proved.
  - Evidence: `System.Inductive.of_monotone`, `System.Monotone.and_net`,
    `Lanes/Proof/Monotone.lean`; gate `Tests/Axioms/Proof.lean`

Also:

- The layers of a proof rule for invariants are added with `Monotone.and_net`, `and_state` and
  `Monotone.of_iff`; per-event lemmas give each event's enabling condition and next state.
- A kind of message that only the outside sends is handled no more often than it is put in,
  where the links from outside do not duplicate (`System.handled_le_put`): proved.
- A system behind hidden inputs and outputs (`System.filterMapIO`, or `System.mapIO`, which
  hides none) does what it does in the open, event for event (`SysState.run_filterMapIO`,
  `System.Invariant.filterMapIO`): proved.
- What relates two moments does not survive a restart in general: a refinement of a spec whose
  value lives in actors, acting once on a memo, a count of what was answered against what is
  owed, liveness. Each theorem says which it is: one that holds under restarts is stated for every
  environment or under `EnvModel.Restarts` (`Bank.money_conserved_restarts`, the gate's
  `answered_le_handled`, `System.handled_le_put`, `Worker.committed_only`,
  `Shop.charged_at_most_once`), and one that does not takes `env.mayRestart = false` or
  `EnvModel.Faultless` (`Server.implements`, `Once.server_implements`, `KV.implements_once`,
  every leads-to).
- The deterministic scheduler gives seeded runs, replayable event lists and drivers for the
  outside world; `FairScheduler` takes the event the system has owed longest, counting a timer
  that is armed again as owed from then, and its run is a fair run of the proof layer.
- A per-actor invariant is proved with the tactic `actor_invariant`.
- The order of messages on different links, which no actor can see, is factored out by
  `SysState.Equiv`.

## The kernel and the runtime

A system runs in one process, its actors free on worker threads as in Go, Tokio or Erlang. Every
start is a boot, with every actor in its initial state. What the runtime
(`Lanes/Runtime/IO/Shell.lean`) decides is pure functions (`Lanes/Runtime/Sched.lean`); the threads
only move data. The kernel (`Lanes/Runtime/Kernel.lean`) is the same decisions on one thread, which
`Http.Loopback` and the tests run.

- An actor runs on one worker at a time and handles its messages in the order they reached it. A
  worker steps it on up to `Runtime.Config.budget` items of its mailbox in a turn. The step function
  runs outside any lock.
- At most `inboxCapacity` inputs wait for their actor (`Sched.Ledger`), and `tryInput` refuses
  beyond (rule 3.8).
- The messages between actors are bounded together. While `Runtime.Config.mailHighWater` of them
  wait, no input is taken. A step that leaves more than `mailCapacity` waiting is handed to
  `onOverflow`, which by default reports it and ends the process with status 75: the semantics'
  restart.
- A watchdog hands a step that has run longer than `Runtime.Config.stepLimitMs` (30 s) to `onStuck`,
  which by default reports it and ends the process with status 75. That restart drops the poisoned
  message with the rest of memory.
- Each step is told the moment: the wall clock read at the start plus the monotonic time since, and
  a seed from its worker's generator. With `record` on, the trace has a tick with that moment before
  each step, so it replays through `SysState.run`.
- A peek (`Runtime.tryPeek`) reads each actor it names between two of its steps. It sees every
  message that actor took before and none after. The states of different actors are not read at one
  moment.
- Before a step the kernel takes the actor's state out of its cell (`Kernel.takeState`), so the step
  updates the state in place.

Where: `Lanes/Runtime/`, `Lanes/Runtime/IO/Shell.lean`,
`Lanes/Runtime/{Sched,SchedSound,Peek}.lean`,
`Lanes/Runtime/{Kernel,KernelSound,KernelTimers}.lean`, `Lanes/Proof/Lossy.lean`.

### Claims

- **Every run of the free-running scheduler is a run of the semantics, interleaving per-actor steps,
  and its outputs are that run's.** Proved; the threads trusted.
  - Evidence: `Sched.Run.reachable`, `Sched.Step.sound`, `Sched.Step.inv`,
    `Lanes/Runtime/SchedSound.lean`; gate `Tests/Axioms/Runtime.lean`
  - Premises: The runtime's threads perform the model's transitions (`TRUSTED.md`, "The runtime shell"); links
    reliable
- **An actor runs on at most one worker; no mail waits for a worker that will never come.** Proved
  of the model.
  - Evidence: `Sched.Model.Placed`, kept by `Sched.Step.inv`
  - Premises: as above
- **Recorded runs replay through the semantics, on one worker and on several, with actors that stop
  and timers.** Tested.
  - Evidence: `Tests/Runtime.lean`
- **The kernel stays in a state the semantics reaches, and its events are a run reaching it, for any
  sequence of operations, inputs and clock readings.** Proved.
  - Evidence: `Kernel.exec_reachable`, `Kernel.exec_outputs`, `Lanes/Runtime/KernelSound.lean`; gate
    `Tests/Axioms/Runtime.lean`
- **A message costs the same at 1,000 and 100,000 actors.** Tested.
  - Evidence: The scale benchmark in `lake exe lanesCheck` (`Tests/Scale.lean`)
  - Premises: A four-core machine
- **A step's write-back is the fold the soundness proofs are about, and costs time linear in the
  step's effects.** Proved; the time tested.
  - Evidence: `Sched.Slot.put_eq`, `Kernel.performAll_eq`; the time at 10^3, 10^4 and 10^5 outputs
    and sends in `lake exe lanesCheck` (`Tests/Scale.lean`)
- **An input is taken only while the inbox has room and the mail between actors is below its
  high-water mark, and one refused leaves no trace.** Proved of the ledger; tested.
  - Evidence: `Sched.Ledger.offer_taken`, `offer_refused`, `offer_of_mail`, `done_wakes`,
    `Lanes/Runtime/SchedSound.lean`; `Tests/Runtime.lean` under a fan-out
  - Premises: The shell asks the ledger as written (`TRUSTED.md`, "The runtime shell")

Also:

- An actor let go of at rest (up, no timers, no mail, in a state a start gives it) leaves the
  table, as the kernel releases it (`Kernel.exec_visible`); a hundred thousand identities touched
  leave none behind (`Tests/Release.lean`).
- On mixed step costs, free-running gave several times lower p50 and more answers a second than
  one worker (`bench/Mixed.lean`).
- Pushes by other threads to a slot a worker holds commute with its `take` and `put`
  (`Sched.Slot.take_push`, `Sched.Slot.put_push`), which is why the step function can run outside
  the lock: proved.
- The kernel's agenda holds exactly the pending timers (`Kernel.exec_wellFormed`), and neither due
  timers nor queued messages starve the other (`Kernel.WellFormed.step_of_queued`, `step_of_due`):
  proved.

### Limits

- Actor state, timers included, is lost with the process: a restart is a boot.
- A state crosses threads between two turns of its actor, and Lean never updates in place an
  object another thread may see: the first step of a turn copies the state it updates, and the
  write-back walks it. The steps of one turn update it in place. A write to a state of a million
  numbers costs about two copies when each message is a turn of its own (`Tests/Scale.lean`).
- A peek of several actors is not a consistent cut (above).
- The mail between actors is bounded as a whole: an actor far behind holds up every input, not
  only those to it. Past `mailCapacity` the process restarts, losing every actor's state; an
  application whose proofs assume no restarts has no guarantee there.
- Arming a timer looks through the actor's pending timers, so a step that arms `n` different
  timers takes time quadratic in `n`: messages have only `DecidableEq`.
- Every turn updates one shared ledger (inputs waiting, items in mailboxes) and every push may
  look up a shared table of slots; on many cores these are points of contention.
- That a queued actor is eventually stepped and a due timer pushed rests on the workers and the
  agenda's thread running (`TRUSTED.md`, "Progress"). No bound is proved.
- A step that never ends restarts the process (the watchdog, above), losing every actor's state;
  a client that sends the poisoned request again kills it again. A step that overflows the stack
  or runs out of memory aborts the process, unreported by the runtime. A panic returns `default`
  and the step goes on.
- The boot's recoveries are told the moment `{}`: no tick comes before `SysState.init`.

## Composition: joins

`System.join a b wiring` (`Lanes/Core/Join.lean`) is two systems as one: an output of one that the
wiring routes to the other becomes a message to the actor its `accept` names. A join is an ordinary
`System`, so every tool applies to it. What is proved of `a` for every environment holds of `a`
inside any join. `b` boots second, so what is proved of its states holds up to `SysState.Equiv`.
`System.filterMapIO` renames inputs and outputs and hides some.

Where: `Lanes/Core/Join.lean`, `Lanes/Proof/{JoinSound,MapIOSound}.lean`,
`Lanes/Semantics/FairJoin.lean`.

### Claims

- **What is proved of either side of a join holds of it in the join: of its states, its runs and its
  fair runs, so leads-to carries over.** Proved.
  - Evidence: Left: `System.Reachable.left`, `SysState.run_left`, `System.Run.Fair.left`,
    `System.LeadsTo.join_left`; right: `System.Reachable.right`, `System.Run.Fair.right`,
    `System.LeadsTo.join_right`; `Lanes/Proof/JoinSound.lean`, `Lanes/Semantics/FairJoin.lean`;
    gates `Tests/Axioms/Proof.lean`, `Tests/Axioms/Semantics.lean`
  - Premises: The side alone gets its inputs on `Link.network` (`EnvModel.left`, `EnvModel.right`).
    States of the right side only up to `SysState.Equiv`, since it boots second. Fair runs are seen
    without the messages from outside in flight, and leads-to only of the side's actors' states
- **What one side of a join sends the other through the wiring is handled by the other side.**
  Proved.
  - Evidence: `System.Run.Fair.routed_right`, `System.Run.Fair.routed_left`, from
    `System.Run.Fair.handled_right`, `handled_left` and `System.Run.Fair.handled`;
    `Lanes/Semantics/FairJoin.lean`, `Lanes/Semantics/Liveness.lean`; gate
    `Tests/Axioms/Semantics.lean`
  - Premises: A fair run; the link from the sender to the receiving actor loses nothing; the
    environment does not crash the receiving actor, and it never stops, in a step or a start. Each
    is needed: a loss, a crash or a stop can take the message out of flight. Only outputs emitted as
    the sender handles a message, not as it starts

Also:

- An invariant of `a` under every environment is an invariant of `a` inside any join
  (`System.Invariant.join_left`).
- A system behind `System.filterMapIO` does what it does in the open (`SysState.run_filterMapIO`).

### Limits

- `System.join` leaves the inputs it wires open to the outside until `mapIO` or `filterMapIO` hides
  them, and keeps the outputs it wires in its signature though none is put out; `Http.fronted` hides
  both. A fair run of a join is a fair run of each side (`System.Run.Fair.left`,
  `System.Run.Fair.right`).
- A system runs in one process. Clustering across processes is not on main (it is kept on the branch
  `claude/archive-journal-runtime`).

## The gate and the HTTP server

The HTTP server's logic is a system of its own, the gate. `Gate.step` (`Lanes/Web/Http/Gate.lean`)
decodes each request into an input through the application's `Bridge`, remembers which requests are
waiting, arms a deadline for each, and answers with the system's response or with `504` when the
deadline fires.

- `Http.gateSystem` is the gate as one actor, and `Http.fronted sys` is the gate joined in front of
  `sys`. `Http.served sys` is `fronted sys` with requests its only inputs and responses its only
  outputs: the specification of what `Http.serve` does.
- `Http.serve` does not run the gate as an actor, which would make it a serial point for every
  request. It makes the gate's decisions before the runtime, under the lock of its table of waiting
  requests (`Gate.admit`, `Gate.receive`), and the runtime runs `Http.admitted sys`.
  `Http.Front.World` models the server so.
- A `503` from a full inbox leaves the gate's state as it was. The server answers `501` for a method
  it does not know (#171).
- With `ServerConfig.ioThreads` above zero (four by default), the connections run on that many
  threads of the server's own, each on one for its whole life. Lean has one libuv loop a process,
  which every read and write goes through.
- `Http.serveFronted` serves `admittedFronted sys`, whose other inputs and outputs pass the gate by.
- `Http.Loopback` runs a front end with no socket, for tests: the connection, the gate as the server
  runs it, and `admitted sys` on a kernel of its own.
- Reads (`Lanes/Web/Http/View.lean`): a request that changes nothing can be answered from the
  actors' states, through a `view` the application gives `serve` (`View.every` reads every started
  actor of a predicate). Such a read never enters the system. It waits behind a gate of its own
  (`readSig`, `ServerConfig.reads`) for a peek (`Runtime.tryPeek`), or is answered `504` at its
  deadline.
- The states of several actors are not read at one moment. That a view answers what the request
  would if it entered is the application's claim. `Http.Front.World` does not model reads: that the
  server does what the gate of reads decides is trusted.
- Streams (`ServerConfig.streams`): a body follows its head in pieces of at most `piece_max` bytes,
  and a response's parts are pulled by the connection and written as `Response.wireChunked`. Each
  piece and each pull is a request of its own through the gate, one at a time, so the gate's
  theorems are unchanged and back-pressure reaches the client's TCP window.
- Protocol switches (`serve`'s `upgrade`, `Lanes/Web/Http/Upgrade.lean`): the head is handed on
  alone and nothing after it is read. The connection hands itself over to the protocol's pure
  machine, run by the same loop.
- WebSockets are such a protocol (`Lanes/Web/Http/WebSocketSession.lean`, a root of its own, so a
  program that does not import it does not build or link it). Each message received is a request
  through the gate, answered `Response.taken` before the next is handed on. An open socket counts
  against `connections_max`. `examples/chat` is a room built on it.
- Operators (`ServerConfig.ops`): each part is off by default. `Lanes/Web/IO/Ops.lean` answers an
  operator's request before it is prepared or has an id, so it never reaches the runtime.
- `Server.stopOnSignal` is a stop that drops nothing in flight, as `Http.Shutdown.step` decides (the
  platform's signals, below).
- TLS: the server terminates TLS itself when `ServerConfig.tls` names a certificate chain and a key;
  behind a load balancer it is left to the balancer (`docs/DEPLOY.md`). Each connection is a session
  of OpenSSL's (`Tls.Session.accept`) over `Lanes/Web/IO/Transport.lean`, which keeps the socket's
  contract, so `Conn`, the gate, the limits and the stop are the same.
- There is one certificate. `Server.reloadTls`, or SIGHUP under `stopOnSignal`, reads the files
  again for the connections accepted after it. A server without `tls` runs nothing of it.

Where: `Lanes/Web/`, `Lanes/Web/Http/`,
`Lanes/Web/Http/{Gate,Front,FrontSound,Admit,AdmitSound,View,Waiting,Conn,ConnSound,Stream,Sse,SseSound,Loopback}.lean`,
`Lanes/Web/Http/{Ops,OpsSound}.lean`, `Lanes/Web/IO/{Server,Transport}.lean`,
`Lanes/Web/IO/Ops.lean`, `Lanes/Lib/Metrics.lean`, `Lanes/Semantics/Front.lean`.

### Claims

- **No request is answered more often than it arrived.** Proved.
  - Evidence: `Http.served_answered_le_arrived`, `Lanes/Web/Http/FrontSound.lean`, and of the server
    `Http.Front.World.answered_le_arrived`, `Lanes/Web/Http/AdmitSound.lean`; gate
    `Tests/Axioms/Web.lean`
  - Premises: The link from outside to the gate does not duplicate (the server's, in
    `Http.Front.servedEnv`, does not); "no id answered twice" also needs distinct ids
    (`Http.served_answered_nodup`), which the server takes from `Http.Waiting` (trusted)
- **A waiting request keeps its deadline armed.** Proved.
  - Evidence: `Http.served_deadlines_armed`; gate `Tests/Axioms/Web.lean`
- **Every request the gate admits is answered, by the system or with `504`.** Proved.
  - Evidence: `Http.served_pending_answered`, `Lanes/Semantics/Front.lean`; gate
    `Tests/Axioms/Semantics.lean`
  - Premises: A fair run (that the runtime's runs are fair is assumed, TRUSTED "Progress"), and the
    gate does not crash
- **Every request that arrives is answered; with distinct ids, exactly once.** Proved.
  - Evidence: `Http.served_arrival_answered`, `Http.fronted_arrival_answered`,
    `Lanes/Semantics/Front.lean`, from `System.Run.Fair.delivered`; with
    `Http.served_answered_nodup` for "exactly"; gate `Tests/Axioms/Semantics.lean`;
    `Tests/Gate.lean` checks it on two requests and that each premise is needed
  - Premises: A fair run (assumed of the runtime, TRUSTED "Progress"); the gate does not crash; the
    link from outside to the gate loses nothing. "Exactly once" also needs distinct ids and a link
    from outside that does not duplicate
- **Each server connection writes responses in the order requests were read, each once, within its
  bounds.** Proved; the IO trusted.
  - Evidence: `Http.Conn.run_writes` and the others of `Lanes/Web/Http/ConnSound.lean`; gate
    `Tests/Axioms/Web.lean`
  - Premises: The IO of `Lanes/Web/IO/Server.lean` performs what `Conn.step` says
- **A streamed response is read back by the client as its head with the parts the system gave, in
  order, as its body.** Proved of each step; checked of a run.
  - Evidence: `Http.Conn.read_streamed`, `Http.Conn.pulled_part`, `Http.Conn.flushStream_ended`,
    `Lanes/Web/Http/ConnSound.lean`; gate `Tests/Axioms/Web.lean`
  - Premises: Parts of at most sixteen hex digits of size and a body under 10^18 bytes; each of a
    step, the whole run model-checked (`Tests/HttpStream.lean`); the IO trusted to give each answer
    to the pull it was asked under
- **The pieces of a streamed request body make up the body the strict reader reads, in order, one
  with the system at a time.** Proved of each step; checked of a run.
  - Evidence: `Http.Conn.pump_piece` (each piece is what `Inflow.gather` reads at the connection's
    position), `Http.Conn.gather_length` (of a body framed by its length, the bytes from that
    position, the last piece exactly at its end); `Tests/HttpStream.lean`
  - Premises: Of a whole run, model-checked on a body framed by its length and one in chunks, not
    proved; the IO trusted to tag each piece with its head's id
- **The client's reader of Server-Sent Events reads back the events a stream writes, in order, each
  once.** Proved.
  - Evidence: `Http.Sse.parse_written`, `Http.Sse.Event.ofResponse_valid`,
    `Lanes/Web/Http/SseSound.lean`; gate `Tests/Axioms/Web.lean`
  - Premises: Against a model of the WHATWG reader that splits lines at LF, gives each event its own
    block's `id` and `retry`, and takes a `retry` of at most eighteen digits
- **Everything a WebSocket writes after the `101` is frames a client reads back: unmasked, none
  longer than `frame_max`, every control frame whole and at most 125 bytes, a close's reason cut to
  fit.** Proved of each step.
  - Evidence: `WebSocket.Session.step_writes`, `WebSocket.Conn.receive_sends`,
    `WebSocket.size_closePayload`, with `WebSocket.decode_encode`,
    `Lanes/Web/Http/WebSocketSessionSound.lean`; gate `Tests/Axioms/Web.lean`; live against Python's
    websockets client (`Tests/WebSocket.lean`)
  - Premises: The loop writes what the session asks, in order (trusted)
- **A WebSocket holds at most one place among the gate's pending requests: it hands the system at
  most one request in a step, and none while one is with it but on that one's answer.** Proved of
  each step.
  - Evidence: `WebSocket.Session.step_submits`, `WebSocket.Session.step_withSystem`;
    `Http.Gate.receive_absent` for the outputs that go to a socket instead of the gate
  - Premises: The loop submits what the session asks and tells it each answer under its index
    (trusted)
- **A streamed connection holds at most one piece and one part of a stream, and pulls only once what
  it wrote was sent.** Proved of each step.
  - Evidence: `Http.Conn.flushStream_going`, `Http.Conn.pulled_large`,
    `Lanes/Web/Http/ConnSound.lean`; `Tests/HttpStream.lean`
  - Premises: The loop tells `sent` when its last write ends (trusted)
- **With `ServerConfig.tls`, the server is reached over TLS 1.3 and 1.2 only, with forward-secret
  AEAD suites and ALPN `http/1.1`, and serves requests, several on a connection, WebSockets, its
  limits and its stop as in the clear; a connection that does not finish its handshake is closed at
  its deadline.** Trusted, tested.
  - Evidence: `Tests/TlsServer.lean` against the HTTPS client, a client over `Tls.Session` and
    `openssl s_client`, and a child process reloaded by SIGHUP and stopped by SIGTERM; the mutants
    named `tls server`
  - Premises: OpenSSL's TLS; that `Lanes/Web/IO/Transport.lean` and `native/tls.c` do what
    `TRUSTED.md` says
- **HTTP: requests a second at 1, 16 and 64 connections against Go `net/http`.** Tested (measured).
  - Evidence: `bench/run.sh` through the Bench workflow on a c7a.16xlarge, commit 70d61f52d0aa,
    2026-11-27 (`bench/README.md`)
  - Premises: One set of runs; the report is the workflow's artifact, not in the repository

Also:

- Proved of `fronted sys` by projection from the gate alone, for every `sys`:
  - at most once per arrival where the link from outside to the gate does not duplicate
    (`Http.fronted_answered_le_arrived`, from `Http.Gate.answered_le_handled`);
  - deadlines stay armed (`Http.fronted_deadlines_armed`);
  - in every fair run in which the gate does not crash, a request the gate has admitted is answered
    (`Http.fronted_pending_leaves`, `Http.fronted_pending_answered`, from `Http.Gate.pending_leaves`
    and `Http.Gate.pending_answered` of the gate alone, through the hidden inputs and outputs and
    the join).
  - It is model-checked with the properties checked of `served`, and the premises of the leads-to
    rule on the gate alone with the link a join gives it from outside.
- Proved of `served sys` for every system, bridge and configuration, as the theorems of
  `fronted sys` carried through its hidden inputs and outputs:
  - an arrival is answered at most once in any environment whose link from outside to the gate does
    not duplicate, with crashes, loss, reordering and duplication elsewhere allowed
    (`Http.served_answered_le_arrived`), and so of the server
    (`Http.Front.World.answered_le_arrived`);
  - a waiting request keeps its deadline armed (`Http.served_deadlines_armed`);
  - in every fair run in which the gate does not crash, a request the gate has admitted is answered,
    by the system or with `504` (`Http.served_pending_leaves`, `Http.served_pending_answered`).
- Every run of `Http.Front.World` is a run of `served sys`, with the same requests arriving and the
  same answers handed over in the same order (`Http.Front.World.refines`,
  `Lanes/Web/Http/AdmitSound.lean`). So every theorem of `served sys` holds of the server.
- Proved of the front alone: it answers no request more often than it arrived
  (`Http.Front.run_answered_le`), its waiting list stays within `maxPending`
  (`Http.Front.run_bounded`), and every waiting request is answered if every deadline that stays
  armed is passed to it (`Http.Front.pending_answered`).
- `Http.Waiting` is pure: each id is handed out once, and each is answered at most once and to its
  own waiter (`Http.Waiting.exec_handed_nodup`, `Http.Waiting.exec_answered`).
- The server prepares each request as its bridge says (`Bridge.prepare`, pure) on the request's own
  task before it enters the runtime. So a password or a cookie a bridge takes out never enters the
  system, and slow work is not done in a step.
- A connection that switches protocols hands itself over once every earlier response is written
  (`Http.Conn.flushSwitch_switch`, `Http.Conn.respond_upgrading`).
- For its operators, each off by default (`ServerConfig.ops`):
  - a metrics page in the Prometheus text format: requests by method and status class, latency,
    connections open and refused, requests in flight, the inbox;
  - liveness, and readiness that answers `200` exactly when the runtime has booted and the server is
    not stopping or draining (`Http.Ops.answer_ready`, `Server.drain`);
  - request ids taken from a client only when bounded and plain
    (`Http.Ops.RequestId.accept?_eq_some`);
  - a JSON access log whose lines are the JSON text of their records (`Http.Ops.Access.parse_line`)
    and hold no query, header or body.
  - None of it reaches a system, which is trusted and tested (`Tests/Ops.lean`): the same inputs
    enter the system with all of it on as off.
- Which request is the operators' is proved: none with nothing configured
  (`Http.Ops.route?_default`); the metrics page is answered only to a peer on a loopback address
  unless the configuration lets others in, however its path is written (`Http.Ops.route?_metrics`);
  liveness and readiness answer every peer (`Http.Ops.route?_peer`).
- A histogram's buckets count the observations at or below their bounds
  (`Metrics.Histogram.observeAll_eq`), and a reader reads label values back as written
  (`Metrics.readLabelValue_escapeLabel`).
- The server reads and writes HTTP/1.1 itself on `Std.Net`, with no `Std.Http`. Each connection is
  `Http.Conn.step`, pure, model-checked against a client that sends in any pieces, pipelines and
  leaves, with `100 Continue`, keep-alive, pipelining, deadlines for a slow head or body and a bound
  on connections. It is proved:
  - to write responses in the order requests were read, each once (`Http.Conn.run_writes`);
  - to hand on only requests the strict reader reads (`Http.Conn.step_submit_read`);
  - to keep its buffer within `message_max` and its requests in flight within `inflight_max`
    (`Http.Conn.run_buffer`, `run_slots`);
  - to take nothing once closed or no longer reading (`Http.Conn.step_closed`, `step_notReading`,
    `step_reading`);
  - to stop reading at a deadline (`Http.Conn.step_tick`);
  - to read a connection that reads no more requests for its end while a streamed response is at the
    front, so that a client that sent `Connection: close` and leaves ends a stream of events
    (`Http.Conn.wantsInput_watching`, `step_ended_events`);
  - to end at once a stream that opens after the server stops or the client leaves
    (`Http.Conn.step_stop_ending`, `step_ending`, `step_responded_ending_events`,
    `step_responded_ending_bytes`);
  - to write what the client's reader reads back (`Http.Conn.read_encode`).
- The strict reader of requests (`Http.Request.read`) is proved:
  - final once it answers (`Http.Request.read_append`);
  - to wait only within its limits and answer within them (`Http.Request.read_more`, `read_done`);
  - to read back what `Request.wire` writes wherever it starts and whatever follows, at its last
    byte and not before (`read_wire`, `read_wire_extract`);
  - to refuse a length beside a coding, two lengths, a blank before a colon, obs-fold, a bare CR or
    LF and a malformed chunk size for every head of those shapes (`read_lengthAndCoding`,
    `read_twoLengths`, `read_blankInName`, `read_fold`, `read_bareCR`, `read_bareLF`,
    `read_badChunkSize`).
  - Its other refusals, and its verdicts against Go's, Node's and h11's parsers on a corpus, are
    tested (`oracles/go/requests/requests.py`: stricter or alike on every case).
- The HTTP server passes against the gate's assumption.
- WebSockets (RFC 6455, `Lanes/Web/Http/WebSocket.lean`, its own root): the opening handshake read
  from a request and answered, frames written and read back (`WebSocket.decode_encode`), and a
  server's side of a connection, pure: fragments put together within a message's limit, a ping
  answered, a close echoed, text checked as UTF-8 and the close codes of §7.4; compared with
  Python's websockets on generated byte streams (`oracles/websockets`). The server runs it behind
  the gate (`Lanes/Web/Http/WebSocketSession.lean`, above). Not done: a WebSocket client, extensions
  (permessage-deflate), and `Http.Loopback` running a protocol switched to, which ends its exchange
  at the switch.

## Pages, sessions and sign-in

Around the gate, pure: requests and responses as data, typed routes whose links `dispatch` hands to
their route's handler, forms, HTML values with a template macro (`Lanes/Web/Html/Syntax.lean`,
trusted), htmx attributes taken from routes, cookies, and `Lanes/Web/Auth/`: signed tokens and form
tokens, Argon2id password hashes stored as PHC strings, failed attempts and sessions.

- Failed attempts and sessions are an actor's state, lost at a restart. What must survive one is in
  rows (`Lanes/Web/Auth/Rows.lean`).
- Failed log-ins are a row per user that each transaction updates with `Auth.Attempts.fail` and
  `succeed`, so a restart unlocks no account. Open sessions are a row each, which a log-out deletes,
  so a session closed before its signed token expires stays closed.
- A session is judged at a time no earlier than its last use. So a clock that steps back, another
  instance's that lags, or a request with no time neither ends one nor lets in one that is over.
- Sign-in with another service is OAuth 2.0's authorization code flow with PKCE and OpenID Connect
  on it. It is decided in `Lanes/Web/Auth/OAuth.lean` and done where a request arrives, before the
  system (`serve`'s `arrive`, `Lanes/Web/IO/SignIn.lean`), so no code or token enters the system.
- A sign-in begun is a ticket the browser keeps in a cookie under the server's tag, so beginnings
  take no room on the server.
- The identity's name, the provider's `name` or GitHub's `login`, is a `DisplayName`: at most 64
  characters, none of them a control or reordering mark, by its type
  (`OAuth.DisplayName.length_le`).
- Vendors' presets are services, in `Lanes/Services/Oidc/`: Google's and GitHub's.

Where: `Lanes/Web/Http/`, `Lanes/Web/Http/{Basic,Route,RouteSound,Cookie,CookieSound}.lean`,
`Lanes/Web/Html/`, `Lanes/Web/Auth/`, `Lanes/Web/Auth/{Jose,IdToken,OAuth}.lean`,
`Lanes/Web/IO/SignIn.lean`.

### Claims

- **A link printed from a route is matched by that route's handler.** Proved.
  - Evidence: `Http.dispatch_link`, `Lanes/Web/Http/RouteSound.lean`; gate `Tests/Axioms/Web.lean`
  - Premises: Links printed from routes; a link written by hand is not covered
- **Rendered HTML is read by a browser as the tree it was rendered from, so text stays text.**
  Proved.
  - Evidence: `Html.lex_render`, `Lanes/Web/Html/BasicSound.lean`; gate `Tests/Axioms/Web.lean`
  - Premises: Against a model of the tokenizer's data and double-quoted-attribute states (the limits
    of "Pages, sessions and sign-in")
- **The template macro produces the element the template shows.** Trusted, tested.
  - Evidence: `Tests/Html.lean`
- **HTML from a user, sanitized, holds only the elements and attributes of the policy, and URL
  attributes only URLs `safeUrl` passes of the policy's schemes.** Proved.
  - Evidence: `Html.sanitize_safe`, `Html.lex_sanitize`, `Lanes/Web/Html/SanitizeSound.lean`; gate
    `Tests/Axioms/Web.lean`; attacks written by hand (`Tests/Oracle/Html.lean`)
  - Premises: The browser model of `Html.lex_render`; what an element or attribute the policy allows
    does is the policy's choice
- **A sign-in's callback is accepted only with its browser's ticket, for its state and its provider
  and not expired, and no state twice, among at most `maxUsed` states kept.** Proved; the edge
  trusted, tested.
  - Evidence: `OAuth.check_ok`, `OAuth.Used.accepted_later`, `OAuth.Used.accepted_once`,
    `OAuth.Used.length_claim`, `Lanes/Web/Auth/OAuth.lean`; gate `Tests/Axioms/Web.lean`;
    model-checked against an attacker's browser across a restart and tested end to end
    (`Tests/OAuth.lean`)
  - Premises: The edge keeps the states used and performs what it decides (TRUSTED, "The sign-in's
    IO"); the key and the random source
- **An ID token is accepted only when its header names RS256 or ES256, a key of the provider's set
  of that algorithm and `kid` checks its signature, and every claim passes.** Proved of the
  decision; the signature trusted, tested.
  - Evidence: `OAuth.IdToken.verify_accepted`, `OAuth.IdToken.check_ok_iff`, `Jose.verify_ok`; gate
    `Tests/Axioms/Web.lean`; refusals of `none`, HS256 keyed by the public key, an unknown `kid`, a
    changed payload and each claim tested end to end (`Tests/OAuth.lean`); `Jose.verify` against
    jwcrypto 1.6.2 on generated tokens, valid and tampered (`oracles/jwcrypto`)
  - Premises: The signature check (`native/verify.c`); the provider holds only its keys in its set
    (TRUSTED, "Identity providers"); the wall clock
- **Failed log-ins kept as rows stay within their limit, an account with that many locked, under
  every transaction of `Failures`; a closed session's id lets nobody in again; a use of a session
  within `touch_s` of the use last written writes nothing, so that requests of one session at once
  do not conflict.** Proved.
  - Evidence: `Rows.Failures.bounded`, `Rows.Sessions.closed_refused`,
    `Rows.Sessions.accepts_reads`, `Lanes/Web/Auth/RowsSound.lean`; gate `Tests/Axioms/Web.lean`;
    `Tests/Auth.lean`
  - Premises: The limit is below `2 ^ 63`; with `Db.invariant`, PostgreSQL behaves like the store's
    model
- **No code, token or client secret of a sign-in reaches the system, and a client cannot send the
  identity headers.** Proved of the headers; trusted, tested.
  - Evidence: `OAuth.identity?_strip`, `OAuth.identity?_withIdentity`; `Tests/OAuth.lean` end to end
  - Premises: That the edge lets a callback in only through `withIdentity` (TRUSTED, "The sign-in's
    IO")

Also:

- Cookies a browser stores with exactly the attributes they name (`Http.readSetCookie_header`,
  `Http.setCookie_read`) and read back (`Http.parseCookies_cookieHeader`), the origin check of a
  form (`Http.Request.sameOrigin_iff`), a per-route body limit.
- Character references decoded as the WHATWG standard decodes them, every name of its table
  (`Html.unescape`), compared with Go's `html.UnescapeString`; and a sanitizer of HTML from users
  with an allowlist of elements, attributes and URL schemes (`Html.sanitize`, `Policy.basic`), its
  own root: `import Lanes.Web.Html.Sanitize`.
- Htmx attributes as typed values taken from routes (`Hx.request_match?`), triggers with no script
  filter (`Hx.render_plain`).
- Scoped template macro with components, fragments and attribute splices.
- Typed routes whose links reach their route's handler (`Route.match?_link`, `Route.link_target`,
  `Http.dispatch_link`).
- `Html` that a model of the browser's tokenizer reads as the tree it was rendered from, text as
  text and attribute values as given (`Html.lex_render`), with URL attributes whose scheme, however
  spaced or cased, is `http`, `https`, `mailto` or `tel` (`Html.safeUrl_scheme`).
- A provider of OAuth 2.0 alone is asked its user API; the identity reaches the system in headers a
  client's are dropped from (`OAuth.identity?_strip`), with the provider's name for the user bounded
  and stripped of control characters by its type (`OAuth.DisplayName`).
- The claims of an ID token checked are its issuer, audience, authorized party, expiry, `nbf`
  within a skew and nonce; JWK Sets are cached and fetched again at most once a minute
  (`OAuth.Keys.no_fetch_within`): proved.
- Password hashes by Argon2id, stored as PHC strings (`Auth.Phc`), are compared with OpenSSL's
  `CRYPTO_memcmp`; a session ends
  after an idle or absolute lifetime, checked on use and swept on write, with no timer, and the
  oldest is closed when a user has too many (`Auth.Sessions.ids_starts`).
- Forms (`Http.parseForm_encodeForm`), and URL attributes limited to `Html.allowedSchemes`
  (`Html.safeUrl_scheme`).
- Signed tokens and form tokens name the key they are checked with, so keys rotate
  (`Auth.verify_rotate`). They accept exactly what was signed for their purpose and session, a token
  before its expiry (`Auth.verify_eq_some`, `Auth.verify_expired`, `Auth.checkForm_iff`), and
  another's only through an HMAC collision (`Auth.verify_sign_other`, `Auth.checkForm_other`).
- PHC strings carry their cost and salt and read back as written (`Auth.Phc.parse?_encode`). A
  password is checked under what its hash carries and asked to be hashed again at a new cost
  (`Auth.Password.verify_phc`).
- Failed attempts lock at their limit (`Auth.Attempts.locked_unlock_repeat`). Sessions end after a
  lifetime, judged at the time a request arrived, so that one over is never let in again
  (`Auth.Sessions.accepts_iff`, `Auth.Sessions.Ended.run`).

### Limits

- A purpose of `Auth.sign` must have no zero byte, and `form` is the purpose of form tokens.
- Templates cannot contain inline `<script>` or `<style>` text, and `render` gives those elements no
  children; URL attributes accept only relative, `http`, `https`, `mailto` and `tel` URLs. An
  attribute that holds code or markup (`onclick`, `srcdoc`, `style`) takes its value as given,
  escaped: what it means is the application's.
- `Html.sanitize` nests elements as the input does, and does not repair a table or a paragraph as a
  browser's tree builder does: a browser may move what it keeps, but reads no element or attribute
  it did not keep. It keeps no `style` attribute and no CSS.
- Templates take text children as string literals (`<p>"text"</p>`), not bare text.
- A session kept as a row (`Rows.Sessions`) may end up to `touch_s` before `idle_s` after its last
  use, never after: a use within `touch_s` of the one last written is not written.
- The browser model of `Html.lex_render` is the tokenizer's data and double-quoted-attribute states:
  a browser also lowercases names, keeps the first of two attributes of one name, and reads the
  content of `title`, `textarea`, `noscript` and the other raw text elements as text.

## Adapters and models of external services

Whatever a system does not contain reaches it through outputs and inputs, never through an effect
that does IO. An adapter is a model of the outside, an `Outside` (`Lanes/Outside/Basic.lean`) that
the checker explores the system against, and a handler that performs. A conformance test records a
real run and checks it with `Outside.allows`. Where an adapter has something to decide, it is a pure
function with its theorems (rule 3.9).

- **Clock** (`Lanes/Outside/IO/Clock.lean`): the time as an input, never earlier than one given
  before, nor than the floor it was started with. Its model is the monotonic clock
  (`Clock.outside`). The wall clock, which NTP may set back, is a model of its own (`Clock.wall`)
  for a system that reads it.
- **HTTP client** (`Lanes/Web/IO/Client.lean`): HTTP/1.1, or HTTPS through the TLS binding, one
  request per connection. A `HEAD` is read without a body (`Response.readHead`). The request writer
  frames the message itself (`Request.fields_framing`).
- **Models of external services** are built from three combinators on a model of the service
  (`Rpc.Server`): `Rpc.outside` (each call answered at most once, or `unknown`, or never),
  `Idempotent.server` (a request under a key has the effect of the first under that key) and
  `Events.bounded` (events late, out of order and up to `maxDeliveries` times).
- An `unknown` leaves open whether the request took effect, so a request counts as an effect the
  service may have had from the moment it is sent.
- `ObjectStore.server` is an object store. A write granted to someone else, a browser's through a
  presigned link or a form, is never answered and may land or not.
- `Multipart.server` is a store's multipart uploads (`Multipart.read_listed`,
  `Multipart.completed_sent`, claimed under S3 below).
- `Effects` is the class of services that hold things with a lifecycle, made under a key and
  reported by webhooks. Its instances are payments, with the statuses Stripe documents for a
  PaymentIntent (`Lanes/Services/Stripe/Payments.lean`), and email
  (`Lanes/Outside/Effects/Email.lean`).
- A system's part of a proof is a fact about what its steps emit, lifted to every run by
  `System.Emits.outputs`, as `examples/payments` does (`Shop.charged_at_most_once`).
- That a real service does only what its model allows is trusted. The S3 client's runs against a
  fake are checked against the object store's model, and no adapter talks to a real service.
- **More outside systems**, each with a fixture in `Tests/` whose seeded bug the checker finds: a
  queue as SQS gives one (`Lanes/Outside/Queue.lean`; a run of moto's SQS through `Aws.Sqs` is one
  the model allows), a cache in front of a store with leases and, optionally, stale reads
  (`Lanes/Outside/Cache.lean`), a service that throttles with `429` and `Retry-After`
  (`Lanes/Outside/Throttle.lean`), and a shared cache in front of the server, what RFC 9111 lets a
  CDN keep (`Lanes/Web/Http/SharedCache.lean`).

Where: `Lanes/Outside/`, `Lanes/Outside/Basic.lean`,
`Lanes/Outside/{Rpc,Idempotent,Events,ObjectStore,Queue,Cache,Clock,Throttle}.lean`,
`Lanes/Outside/Effects/`, `Lanes/Outside/{Clock,IO/Clock}.lean`, `Lanes/Web/IO/Client.lean`,
`Lanes/Lib/Net/IO/Tls.lean`, `Lanes/Web/Http/{Grammar,Wire,WireSound}.lean`,
`Lanes/Web/Http/SharedCache.lean`, `Lanes/Services/S3/MultipartModel.lean`,
`Lanes/Services/Stripe/Payments.lean`, `Lanes/Proof/Outputs.lean`.

### Claims

- **The HTTP client reads a response written as a server writes it, stays within its limit and
  ends.** Proved.
  - Evidence: `Response.read_wire`, `Response.read_more`, `Lanes/Web/Http/WireSound.lean`; gate
    `Tests/Axioms/Web.lean`
  - Premises: Responses of the forms `Response.wire` writes; other forms are tested only
- **A request always sent under one idempotency key has its effect at most once, in every run a
  model of a service behind keys allows; each call is answered at most once; each event delivered at
  most `maxDeliveries` times.** Proved.
  - Evidence: `Idempotent.at_most_once`, `Idempotent.keys_nodup`, `Effects.at_most_once`,
    `Rpc.answered_le_called`, `Events.deliveries_le`, `Lanes/Outside/`; gate
    `Tests/Axioms/Outside.lean`
  - Premises: Of the model: an effect counts from the moment its request is sent, whether or not it
    happened
- **A real payment or email service does only what its model allows.** Trusted; email tested against
  moto's SES, nightly; payments not tested against a service.
  - Evidence: For email, a run through `Ses.handler` against moto's SES, `oracles/moto/ses.jsonl`;
    for payments, runs written by hand, `Tests/Outside.lean`
  - Premises: Keys that do not expire; webhooks within `maxDeliveries`; that moto answers as SES
    does
- **A get from the object store's model is answered only with an object a put sent under that key,
  in every run the model allows.** Proved.
  - Evidence: `ObjectStore.read_sent`, `Lanes/Outside/ObjectStore.lean`; gate
    `Tests/Axioms/Outside.lean`
- **A head of the object store's model says a key holds an object only when a put, the system's or
  one it granted someone else, sent one under it, in every run the model allows.** Proved.
  - Evidence: `ObjectStore.held_sent`, `Lanes/Outside/ObjectStore.lean`; gate
    `Tests/Axioms/Outside.lean`
- **A queue's model gives each message at most `maxReceives` times a copy, at most `maxReceives`
  times from a FIFO queue, and never again once deleted with its latest receipt unless it is sent
  again.** Proved.
  - Evidence: `Queue.received_le`, `Queue.fifo_received_le`, `Queue.deleted_not_received`,
    `Lanes/Outside/Queue.lean`; gate `Tests/Axioms/Outside.lean`
  - Premises: Of the model
- **A consumer that applies every message it receives applies one twice; one with a table of the ids
  it applied applies each once, through redeliveries, a crash and a FIFO queue.** Checked.
  - Evidence: `Tests/Queue.lean`
  - Premises: Two messages, two receives a copy, one crash
- **A cache's model answers a get only with a value a write sent under its key, and never stores a
  fill sent when its token was not the key's lease.** Proved.
  - Evidence: `Cache.read_sent`, `Cache.fill_unleased`, `Lanes/Outside/Cache.lean`; gate
    `Tests/Axioms/Outside.lean`
  - Premises: Of the model
- **A read-through cache whose fill lands after the write's invalidation leaves the old value for
  later readers; with a lease every read begun after the update gives the new value, however the
  cache evicts; a cache that may answer stale values breaks that.** Checked.
  - Evidence: `Tests/Cache.lean`, run by `lanesCheck`
  - Premises: Two readers, one writer, one key, no lost answers
- **The wall clock's model is never set back by more than twice its skew; the monotonic clock's
  never goes back.** Proved.
  - Evidence: `Clock.wall_back_le`, `Clock.wall_latest_le`, `Clock.outside_ge`,
    `Lanes/Outside/Clock.lean`; gate `Tests/Axioms/Outside.lean`
  - Premises: Of the model
- **An expiry worked out from two wall-clock readings comes back after the clock is set back, and
  one worked out from the latest time seen does not.** Checked.
  - Evidence: `Tests/WallClock.lean`
  - Premises: One token, two checks, skew 1
- **A throttled answer leaves the service as it was, the service never asks for a wait of more than
  `maxRetryAfter`, and within a limit of `burst` a call is not throttled.** Proved.
  - Evidence: `Throttle.throttled_inner`, `Throttle.wait_le`, `Throttle.within_not_throttled`,
    `Lanes/Outside/Throttle.lean`; gate `Tests/Axioms/Outside.lean`
  - Premises: Of the model
- **A caller that retries a `429` at once calls while told to wait and may give up; one that waits
  as told calls only when it may and gets through.** Checked.
  - Evidence: `Tests/Throttle.lean`
  - Premises: Two requests, three attempts each, one call a tick
- **A shared cache's model serves nothing `private` or `no-store`, and only to a request whose
  varying headers are the stored one's; with no `leaks` among some exchanges, it gives each of their
  requests what the origin gave it.** Proved.
  - Evidence: `SharedCache.serve_storable`, `SharedCache.serve_reuses`,
    `SharedCache.serve_of_leaks`, `Lanes/Web/Http/SharedCache.lean`; gate `Tests/Axioms/Web.lean`
  - Premises: RFC 9111's rules for a shared cache (TRUSTED)
- **A page that shows a session's records, sent without `Cache-Control`, is served to another
  client; sent `no-store` it is not.** Checked.
  - Evidence: `Tests/SharedCache.lean`
  - Premises: The seeded case
- **Every output of every run is one some actor's step or start emits.** Proved.
  - Evidence: `System.Emits.outputs`, `Lanes/Proof/Outputs.lean`; gate `Tests/Axioms/Proof.lean`

Also:

- The clock adapter and the HTTP client each have a model, a handler and a conformance test; the
  clock gives wall time that never goes back, nor before the
  floor it was started with.
- The HTTP client's reader reads back a response framed by its length, in chunks, by the end of
  the connection, or after interim responses, as soon as its last byte is there and not before
  (`Response.read_wire`, `read_wire_extract`, `read_more`, `read_some`, `read_append`): proved;
  what it makes of other forms, and what it refuses, is tested. Its certificate and name checks
  are trusted and tested against `openssl s_server`, not proved.
- The cache, the queue, the throttling service, the shared cache (`SharedCache.leaks`) and the
  wall clock are each model-checked with a seeded bug and its fix.

### Limits

- The shapes are kept whole in the core, as library pieces, whether or not a service of
  `Lanes/Services/` uses them. Those with no run recorded from a real system are not yet checked
  against a real service: the cache (`Lanes/Outside/Cache.lean`), the throttling service
  (`Lanes/Outside/Throttle.lean`), webhooks (`Lanes/Outside/Events.lean`), idempotency keys
  (`Lanes/Outside/Idempotent.lean`), the shared cache (`Lanes/Web/Http/SharedCache.lean`) and the
  wall clock (`Lanes/Outside/Clock.lean`, a platform model). Each says so in its header, and
  `oracles/README.md` says why.

## The core and the services

The core is everything `import Lanes` gives: the semantics, the runtime, HTTP, the standard library,
the platform models and the shapes of outside services (`Lanes/Outside/`). A service is a vendor's,
in `Lanes/Services/<Name>/`: its client and, when it is checked, its model, built from a shape, and
its oracle. Its README says whether it is checked or a client only (`Lanes/Services/README.md`).

- The core never imports a service: lint `layering` fails otherwise (`LanesCli/Layers.lean`). An
  application imports the services it calls (`import Lanes.Services.Postgres`), and Lake builds only
  those.
- HTTP, Signature Version 4, OAuth and OpenID Connect are protocols, not services, and stay in the
  core.
- A service gets a model and an oracle of its own only when an application's proof depends on how it
  behaves. Postgres, S3, SES and payments are checked. The sign-in presets, AWS's role credentials,
  CloudFront and SQS are clients only, with tests. SQS's calls are paired with the queue shape when
  an application needs it.
- The platform models in the core are the clocks (`Clock.outside`, `Clock.wall`,
  `Lanes/Outside/Clock.lean`), the file system with crash semantics (`Lanes/Outside/FileSystem/`),
  the environment a process starts with, and the stop a signal starts.
- Randomness needs no model of its own: a step is told a seed, and every theorem about a step holds
  for every seed.
- The network and DNS, and standard input and output, have no model.

## The platform: the file system

The platform models are what the machine a program runs on may do; the clock is one, in the adapters
above. The file system is a value (`Fs`): every inode, a file being what is on the disk for sure and
the changes since its last `fsync`, a directory the same for its entries.

- `Fs.step` is what a call does. `Fs.failures` is what an `io` error may leave, since it may hide
  whether the call took effect. `Fs.crash` is what a loss of power may leave, every outcome listed
  by `Fs.crashes`, so a test can check every one.
- The model is pure, in the lowest package, so that the standard library and an application's proofs
  use it without actors. As an outside (`FileSystem.server`, through `Rpc.outside`) it adds `io`
  faults and a power loss as an event.
- `FileSystem.IO.perform` makes each call with Lean's `IO.FS` and the calls bound in
  `native/lanes.c`, deciding nothing.
- Two patterns are proved, the ones a journal, SQLite or Raft is built on. `Replace.plan` replaces a
  file whole, and `File.replace` runs it. `Log` is a file only appended to and synced from time to
  time.

Where: `Lanes/Outside/FileSystem/`, `Lanes/Outside/FileSystem/{Basic,Replace,Log}.lean`,
`Lanes/Outside/FileSystem.lean`, `Lanes/Outside/IO/FileSystem.lean`, `Lanes/Lib/File.lean`.

### Claims

- **After a crash at any point of `Replace.plan`, or an `io` error that stops it, the file holds
  what it held before or the new bytes; once the plan has run it holds the new bytes through any
  crash, and the plan may run again.** Proved.
  - Evidence: `Replace.crash`, `Replace.failed`, `Replace.done`,
    `Lanes/Outside/FileSystem/Replace.lean`; gate `Tests/Axioms/Outside.lean`
  - Premises: Of the model: a directory with nothing a crash could lose on the way to it,
    `Replace.Ready`
- **After a crash at any point, an append-only log reads as a prefix of everything appended and
  holds everything appended before the last `fsync`; after an `io` error the same holds of a program
  that stops appending.** Proved.
  - Evidence: `Log.crash`, `Log.failed`, `Log.read`, `Lanes/Outside/FileSystem/Log.lean`; gate
    `Tests/Axioms/Outside.lean`
  - Premises: Of the model: the log's entry in a settled directory, `Log.Ready`
- **Every crash the model allows is one `Fs.crashes` lists.** Proved.
  - Evidence: `Fs.crash_mem_crashes`, `Lanes/Outside/FileSystem/Basic.lean`; gate
    `Tests/Axioms/Outside.lean`
- **Without faults the file system outside is a function of the calls.** Proved.
  - Evidence: `FileSystem.server_same`, `Lanes/Outside/FileSystem.lean`; gate
    `Tests/Axioms/Outside.lean`
- **Both patterns hold at every crash point and after every error of small runs, and a rewrite in
  place fails the same check.** Checked.
  - Evidence: `Tests/FileSystem.lean`
  - Premises: The runs there
- **The binding answers as the model, errors included, on the local file system.** Tested.
  - Evidence: `Tests/FileSystem.lean`, each `lake test` in a temporary directory
  - Premises: The script there
- **A loss of power leaves what the model says: the file system honours `fsync` of a file and of a
  directory, a rename is atomic, a file's changes since its last `fsync` survive as their first few
  in order, the next torn, a directory's as their first few, each whole.** Trusted.
  - Evidence: `TRUSTED.md`, the file system's binding
  - Premises: ext4's behaviour; POSIX does not promise it

### Limits

- The model's crash rules are ext4's, with its default `data=ordered`. XFS may leave zeros where
  an append did not reach the disk, and pages written in place may reach it in any order: a
  program must not rely on the order of writes it has not synced, and a log's reader should
  check each entry (a length and a checksum) as well as rely on `Log.crash`.
- There are no links, symbolic or hard, no permissions, no file times, no space limit and no
  concurrent writers. Calls take effect in the order they are sent.
- After an `fsync` fails the model lets the file be as a crash may leave it, on the disk and to
  reads; Linux may instead keep serving the lost pages from memory for a while. A program that
  sees a failed `fsync` should stop and recover from what is on the disk.
- A loss of power cannot be tested: the crash rules are trusted, and only their consequences are
  checked against the model.

## The platform: the environment and signals

The environment a process starts with is a value (`Environment.Vars`: any list of variables, an
empty value as unset). An application's configuration is read from it once by a reader
(`Environment.Reader`, `Lanes/Outside/Environment.lean`): data that names each variable it asks for,
with its parser, default and text.

- A reader written with `do` goes on past a variable it cannot read, so `Environment.read` and
  `Environment.load` list every problem at once.
- `Secret` (`Lanes/Data/Secret.lean`) is the one type of secret in Lanes.
- SIGTERM and SIGINT start a stop that loses nothing taken. SIGKILL and a loss of power are the
  semantics' restart.
- While a server drains, readiness answers `503` and the listener stays open, so that a request a
  load balancer sends before it reads readiness is served. It stops when nothing is in flight or
  `drain_ms` has passed, and `Server.stop` answers `503` to whatever waits.
- A process without a server stops with `Runtime.stopOnSignal`. `Runtime.stop` returns once every
  input taken has reached its actor.
- Both wait through `awaitStopSignal` (`Lanes/Runtime/IO/Signal.lean`), over `Std.Async`'s signal
  waiters, with no C of Lanes. A second signal ends the process at once.
- A step is told a `seed`, and every theorem about a step quantifies over its context, so the seed's
  model is any `UInt64`. Pure code that needs more draws from `mkStdGen ctx.seed.toNat`.
- A key, token or nonce is never made from the seed (64 bits, recorded in a trace, from a generator
  that is not cryptographic). It comes from `IO.getRandomBytes` (`Crypto.randomBytes`) in an adapter
  or at start.

Where: `Lanes/Outside/Environment.lean`, `Lanes/Outside/IO/Environment.lean`,
`Lanes/Data/Secret.lean`, `Lanes/Web/Http/Shutdown.lean`, `Lanes/Runtime/IO/Signal.lean`,
`Lanes/Web/IO/Server.lean`.

### Claims

- **A reader lists every problem it finds: those of each part, in order, whatever an earlier part
  found.** Proved.
  - Evidence: `Environment.Reader.run_bind`, `Lanes/Outside/Environment.lean`; gate
    `Tests/Axioms/Outside.lean`; `Tests/Environment.lean`
  - Premises: A part read only because of an earlier value may be asked, or not, because of that
    value's stand-in
- **A reader reads only the variables it asks for.** Proved.
  - Evidence: `Environment.Reader.run_congr`; gate `Tests/Axioms/Outside.lean`
- **A secret's value, and what its parser said of it, never reach a problem; a `Secret` prints as
  `<secret>`.** Proved.
  - Evidence: `Environment.secret_problems`, `Environment.field_secret_problems`,
    `Secret.toString_eq`; gate `Tests/Axioms/Outside.lean`
  - Premises: What the application does with `reveal`
- **`Environment.load` reads the process's environment as the model reads `Vars`.** Trusted, tested.
  - Evidence: `Lanes/Outside/IO/Environment.lean` runs `Reader.runM`, the model's interpreter;
    `Tests/Environment.lean`
  - Premises: `IO.getEnv` gives the value the process started with
- **A draining server stops only when nothing is in flight or its deadline has passed, at the first
  look past the deadline, and once.** Proved; the IO trusted.
  - Evidence: `Http.Shutdown.step_stop`, `step_deadline`, `step_signal`, `step_stopping`,
    `Lanes/Web/Http/Shutdown.lean`; `Tests/Signal.lean`
  - Premises: `Server.stopOnSignal` performs what `step` says and looks every ten milliseconds
- **At SIGTERM a server answers the request in flight, or `503` at the deadline, and exits 0; a
  runtime alone stops with every input it took taken.** Tested.
  - Evidence: `Tests/Ops.lean` (a child process), `Tests/Signal.lean` (the test process sends itself
    SIGTERM)
  - Premises: `Std.Async`'s signal waiters

### Limits

- Lean cannot list the environment, so a reader names its variables; one that a reader builds
  from another's value (`{NAME}_CLIENT_ID`) is asked as it is built, and `describe` lists it only
  under the values it was given.
- The model of the environment allows every list of variables: it says nothing a real one could
  break, so there is nothing to record against it.
- Signals other than SIGTERM and SIGINT keep their default actions, but for SIGHUP in a server
  with TLS, which reads its certificate and key again (`Server.reloadTls`); the rest of the
  configuration is read once.

## S3 and Signature Version 4

S3 (`Lanes/Services/S3/IO/Client.lean`): put, get with a range, head, delete and ListObjectsV2 on a
bucket, named virtual-hosted or by path at any endpoint (AWS, MinIO, LocalStack), and links a
browser follows to get or put an object. Each operation is a pure call signed with Signature Version
4 (`Lanes/Web/Http/SigV4.lean`), and what an answer means is pure (`S3.interpret`).

- Bodies are whole, in memory.
- The reader of the XML S3 writes refuses a document type and every entity it does not know
  (`Lanes/Services/S3/Xml.lean`), tested against Go's `encoding/xml`.
- The credentials are read at each call from a `SigV4.Source`: fixed, or kept fresh by something
  else, with their expiry. A link or a form signed with them at the moment (`S3.presignNow`,
  `S3.Post.formNow`) lasts as asked or until they expire, whichever is sooner (`S3.expiryWithin_le`,
  claimed under AWS below).
- A browser uploads with a form under a policy (`Lanes/Services/S3/Post.lean`), which bounds the
  size a presigned put cannot. A form may also name where S3 sends the browser after the upload, or
  the status it answers, both signed in its policy.
- Large objects go in parts (`Lanes/Services/S3/Multipart.lean`): a plan, links for a browser's
  parts with their length signed (`S3.presignPart`), and a server's upload as a pure flow that
  `S3.upload` performs. The flow asks the object's `HEAD` after a Complete whose answer was lost.
- `oracles/README.md` names the oracles.

Where: `Lanes/Web/Http/{SigV4,SigV4Sound}.lean`, `Lanes/Web/IO/SigV4.lean`, `Lanes/Services/S3/`,
`Lanes/Services/S3/{Basic,Xml,Post,PostSound,Multipart}.lean`, `Lanes/Services/S3/IO/Client.lean`,
`Lanes/Outside/ObjectStore.lean`, `Lanes/Services/S3/MultipartModel.lean`.

### Claims

- **A real object store does only what its model allows: a read sees the last write answered, unless
  a write that timed out, was refused or overlapped it came after.** Trusted; tested against moto's
  S3, nightly, not against AWS.
  - Evidence: S3's documented read-after-write consistency; the S3 client against a fake S3,
    `Tests/S3.lean`; a run through `S3.handler` against moto's S3, with puts in flight together and
    one timed out, checked with `Outside.allows`, `oracles/moto/s3.jsonl`
  - Premises: A store that is only eventually consistent breaks it; that moto answers as S3 does
- **A request signed by `SigV4.sign` sends the target that was signed: the canonical path and query,
  the query sorted by escaped name and value, the signed headers in lowercase, strictly in order.**
  Proved.
  - Evidence: `SigV4.target_sign`, `SigV4.sortQuery_sorted`, `SigV4.sortQuery_perm`,
    `SigV4.canonicalHeaders_sorted`, `SigV4.canonicalHeaders_lower`, `SigV4.mem_canonicalHeaders`,
    `SigV4.encode_chunks`, `SigV4.decodePath_canonicalPath`, `Lanes/Web/Http/SigV4Sound.lean`; gate
    `Tests/Axioms/Web.lean`
- **The signature is the one AWS computes.** Tested against botocore.
  - Evidence: AWS's Signature Version 4 test suite and S3's documented examples, `Tests/SigV4.lean`;
    botocore 1.44.12 on generated requests, every difference decided (`oracles/botocore`,
    `Tests/Oracle/SigV4.lean`)
  - Premises: That the vectors written from memory are AWS's; botocore signs as AWS checks
- **The S3 client's calls are accepted by a store that checks signatures as S3 does, and its answers
  read.** Tested.
  - Evidence: The test kit's fake S3, which checks each signature from the request as the server's
    reader read it (`Lanes/Services/S3/Testing.lean`), `Tests/S3.lean`; moto's S3 answers each call
    and the client reads each answer (`oracles/moto`)
  - Premises: That the fake checks as S3 does; moto does not check signatures; not run against AWS
- **The policy of an upload form reads back, as S3 reads it, as exactly the conditions and the
  expiry given, in well-formed base64 of JSON within the reader's limits.** Proved.
  - Evidence: `S3.Post.form_policy`, `S3.Post.decode?_encode`, `S3.Post.expiration_parse`,
    `Lanes/Services/S3/PostSound.lean`; gate `Tests/Axioms/Web.lean`
  - Premises: That S3 reads the policy as `Post.decode?` does: tested on AWS's documented example
    and botocore's
- **A file S3 admits under a form's policy is within the policy's size range and posted before its
  expiry, at most seven days after signing.** Proved.
  - Evidence: `S3.Post.admitted_bounded`, `S3.Post.check_holds`; gate `Tests/Axioms/Web.lean`
  - Premises: That S3 checks a form as `Post.check` does (conditions met, every field named,
    unexpired): tested against AWS's example and a fake S3, not against S3; moto, which reads the
    forms (`oracles/moto/s3-post.jsonl`), checks no policy
- **A policy is signed as AWS signs it.** Tested.
  - Evidence: AWS's documented example (`8afdbf40…`) and botocore 1.44's `generate_presigned_post`,
    `Tests/S3Upload.lean`
  - Premises: That the example remembered is AWS's: its signature, computed, matches
- **A multipart plan has at most 10,000 parts, each but the last of the part size and at least 5
  MiB, together the body in order.** Proved.
  - Evidence: `S3.Multipart.Plan.count_le`, `Plan.range_full`, `Plan.range_next`, `Plan.range_last`,
    `Lanes/Services/S3/Multipart.lean`; gate `Tests/Axioms/Web.lean`
- **In the multipart model an object a read sees consists exactly of the parts a Complete of its key
  listed, in order, each sent as that part with the tag listed, whatever was lost, retried, out of
  order or completed twice.** Proved.
  - Evidence: `Multipart.read_listed`, `Multipart.completed_sent`,
    `Lanes/Services/S3/MultipartModel.lean`; gate `Tests/Axioms/Outside.lean`
- **A real store's multipart uploads do only what the model allows.** Trusted; tested against moto,
  not S3.
  - Evidence: S3's documentation; the client's run against a fake S3 checked with the model,
    `Tests/S3Upload.lean`; and against moto's S3, `oracles/moto/s3-multipart.jsonl`, replayed by
    `lake test`
  - Premises: ETags name a part's content; a Complete sent again with its listing is answered as the
    first
- **The server's multipart flow lists exactly the plan's parts in order, is done only when the store
  may hold that object and failed only when no Complete was answered.** Checked.
  - Evidence: `Tests/Multipart.lean`: the flow against the model, 20,610 states, and a browser's
    parts at once, 4,434 states
  - Premises: The small instance: three parts, two attempts

Also:

- A browser's upload to S3 by `POST` under a signed policy, whose base64 JSON is proved to read back
  as exactly the conditions given and the expiry given, and under which what S3 admits is proved
  within the size range and before the expiry (`S3.Post.form_policy`, `S3.Post.expiration_parse`,
  `S3.Post.admitted_bounded`), tested against AWS's documented example and botocore's
  `generate_presigned_post`, and its forms posted to moto's S3.
- Multipart uploads to S3, with presigned parts whose length may be signed, a plan proved to cut a
  body into at most 10,000 parts of at least 5 MiB but the last (`S3.Multipart.Plan.count_le`,
  `range_full`, `range_last`), and a server's upload as a pure flow model-checked against a model of
  multipart uploads proved to read only objects that are the parts a Complete listed, in order
  (`Multipart.read_listed`, `Multipart.completed_sent`), and a run of the flow and of calls by hand
  against moto's S3 checked against that model.

## AWS

AWS (`Lanes/Services/Aws/`): credentials found in the order of AWS's SDKs (`Imds.chain`: keys in the
environment, then a container's endpoint, then an instance's metadata service, IMDSv2, unless it is
turned off), and email through SES.

- When to fetch credentials and what may be handed out is a pure machine, `Aws.Refresh.step`. A task
  in `Lanes/Services/Aws/IO/Credentials.lean` only performs.
- SES's answers are read as the email model's (`Ses.Answer.modelled`). SES takes no key, so each
  send is a request without one. An email that must be sent once goes through an outbox: a job with
  one attempt is sent at most once (`Lanes/Services/Aws/README.md`).
- SQS's calls (`Aws.Sqs`: create a queue, send, receive, delete) are data, with no handler.
- CloudFront's signed URLs and cookies (`Aws.CloudFront`) are pure. A cookie's domain lets a
  distribution on another host of the site get them.

Where: `Lanes/Services/Aws/`,
`Lanes/Services/Aws/{Refresh,Imds,Ses,SesSound,Sqs,CloudFront,CloudFrontSound}.lean`,
`Lanes/Services/Aws/IO/{Credentials,Ses}.lean`, its tests in `Tests/Aws/`.

### Claims

- **The AWS service never hands out credentials within `skew_ms` of their expiry, nor any that no
  answer gave.** Proved.
  - Evidence: `Aws.Refresh.current_fresh`, `Aws.Refresh.current_answered`,
    `Lanes/Services/Aws/Refresh.lean`; gate `Tests/Axioms/Services.lean`; model-checked,
    `Tests/Aws/Refresh.lean`
  - Premises: The wall clock is right to within `skew_ms`; the edge reads the state it keeps
    (TRUSTED, "The AWS credentials' IO")
- **Credentials held are fetched again at the margin before they expire, and an answer within the
  deadline replaces them while they are still handed out.** Proved; the edge trusted, tested against
  a fake metadata service.
  - Evidence: `Aws.Refresh.refresh_in_time`, `Aws.Refresh.accept_due`; gate
    `Tests/Axioms/Services.lean`; model-checked against a service that answers in time
  - Premises: `Config.Valid`; the edge ticks when the machine asks; the service answers within the
    deadline with credentials of more than the margin
- **The wait between failed fetches of credentials stays within `maxBackoff_ms`, and a failed fetch
  is tried again within it.** Proved.
  - Evidence: `Aws.Refresh.backoff_le`, `Aws.Refresh.retry_within`; gate
    `Tests/Axioms/Services.lean`
  - Premises: `Config.Valid` for the retry
- **Credentials come from the environment's keys first, then a container's endpoint, and the
  metadata service is asked only when neither is there and it is not turned off.** Proved.
  - Evidence: `Aws.Imds.chain_keys`, `Aws.Imds.chain_container`, `Aws.Imds.chain_instance`; gate
    `Tests/Axioms/Services.lean`; `Tests/Aws/Imds.lean`
  - Premises: The edge reads the variables `Imds.chain` names (TRUSTED, "The AWS credentials' IO")
- **A link or a form signed with credentials that expire ends no later than they do, and no later
  than asked.** Proved; the IO trusted.
  - Evidence: `S3.expiryWithin_le`, `Lanes/Services/S3/Basic.lean`; gate
    `Tests/Axioms/Services.lean`; `Tests/Aws/Imds.lean` against a fake metadata service and the fake
    S3
  - Premises: The source gives the true expiry (`Refresh.currentHeld_creds`); the wall clock is
    right
- **A message sent through SES carries exactly the recipients given.** Proved; tested against a
  fake.
  - Evidence: `Aws.Ses.toAddresses_json`, `Aws.Ses.json_parse`, `Lanes/Services/Aws/SesSound.lean`;
    a fake SES that reads them from the JSON
  - Premises: That SES reads the document as `Json.parse` does
- **SES does only what the email model allows.** Trusted; tested against moto's SES, nightly.
  - Evidence: A run through `Ses.handler` against a fake SES checked with `Outside.allows`,
    `Tests/Aws/Ses.lean`; and against moto's SES, a sender refused then verified, a send timed out,
    `oracles/moto/ses.jsonl`
  - Premises: That moto answers as SES does; not run against SES
- **An email sent from an outbox whose jobs have one attempt is sent at most once; with two, it may
  be sent twice.** Checked.
  - Evidence: `Tests/Worker.lean`: the worker beside the store's model and SES's (`Aws.Ses.outside`
    through `Db.Worker.callPort`), with a crash, a restart, lost answers and lost commits that take
    effect late; at most once rests on `Jobs.Config.claimed` and `Queue.claim_attempts`
  - Premises: `attempts_max := 1` and no period; `Ses.perform` makes one call for each attempt
    (TRUSTED); an attempt whose answer is lost leaves its job failed, sent or not
- **A CloudFront canned policy is byte for byte the document AWS gives for the URL and the time.**
  Proved.
  - Evidence: `Aws.CloudFront.cannedPolicy_eq`, `Lanes/Services/Aws/CloudFrontSound.lean`; gate
    `Tests/Axioms/Services.lean`
  - Premises: That AWS's document is botocore 1.44.12's and AWS's SDKs'; not run against CloudFront
- **CloudFront's base64 reads back, and every parameter and cookie of a signed link needs no
  escaping, so every cookie is set, for a path and a domain that need no escaping.** Proved.
  - Evidence: `Aws.CloudFront.decode_encode`, `Aws.CloudFront.fields_safe`,
    `Aws.CloudFront.cookies_valid`; gate `Tests/Axioms/Services.lean`
- **A CloudFront signed URL is the one botocore writes, signature included.** Tested.
  - Evidence: `Tests/Aws/CloudFront.lean` against botocore 1.44.12's `CloudFrontSigner` with
    `cryptography`'s signatures on generated links, canned and custom, RSA and P-256, SHA-1 and
    SHA-256; every difference a resource ours refuses
  - Premises: That botocore and AWS's SDKs write what CloudFront takes; not run against CloudFront

Also:

- A role's credentials from an instance's metadata service (IMDSv2) or a container's endpoint,
  refreshed by a pure policy proved never to hand out credentials within `skew_ms` of their expiry
  or that no answer gave, to fetch again at the margin so that an answer within the deadline
  replaces them while they are still handed out, and to bound its backoff
  (`Aws.Refresh.current_fresh`, `current_answered`, `refresh_in_time`, `backoff_le`,
  `retry_within`), model-checked against a model of the metadata service with timeouts and tested
  against a fake one.
- SES's `SendEmail`, its document proved to carry exactly its recipients
  (`Aws.Ses.toAddresses_json`), tested against a fake SES that checks signatures and against moto's
  SES, its runs checked against the email model, and its address check, shared with SMTP
  (`Lanes/Lib/Mail/Basic.lean`), against Go's `net/mail`.

## Mail and SMTP

Mail for any relay (Postmark, Mailgun, SES's SMTP endpoint, a company's), in its own root,
`Lanes.Lib.Mail`, out of `import Lanes`.

- An address is checked once (`Mail.Address.of?`, which SES uses too).
- A message (`Mail.Message`) is written as RFC 5322 and MIME say. Its body is text, HTML or both
  (`multipart/alternative`).
- The SMTP client (`Lanes/Lib/Mail/Smtp.lean`) is a pure state machine for one session that sends
  one message. Its IO (`Lanes/Lib/Mail/IO/Smtp.lean`) runs the machine over a socket and
  `Tls.Session`, with one deadline.
- A reply is read within `Smtp.Limits`, and a server that says more than the reply to the command it
  was sent is left.
- The answer says `sent`, `failed` with why (a `4xx` transient, a `5xx` permanent, the connection,
  TLS) or `uncertain`.
- From an outbox (`Lanes/Lib/Mail/Outbox.lean`), `Smtp.perform` is an attempt of the worker and
  `Smtp.classify` attempts again only what was not sent. SMTP has no idempotency key, so a job with
  one attempt is sent at most once, as through SES. With more attempts a message is sent twice only
  after an attempt whose answer was lost altogether.

Where: `Lanes/Lib/Mail.lean`, `Lanes/Lib/Mail/`,
`Lanes/Lib/Mail/{Basic,Message,MessageSound,Smtp,SmtpSound,Outbox}.lean`, its tests in
`Tests/Smtp.lean` and `Tests/Oracle/Message.lean`.

### Claims

- **A message as written is lines ended by CR LF, with no CR or LF in a line and none over 998
  octets, whatever its text.** Proved.
  - Evidence: `Mail.Message.wellformed`, `Mail.Message.lines_fit`,
    `Lanes/Lib/Mail/MessageSound.lean`; gate `Tests/Axioms/Lib.lean`
- **No text given (a subject, a name) can add a header field or end the header: the fields are
  exactly those the message's shape names, no header line is empty, and Bcc is in none.** Proved.
  - Evidence: `Mail.Message.header_fields`, `Mail.Message.header_ne_nil`, `Mail.Message.header_bcc`;
    gate `Tests/Axioms/Lib.lean`
  - Premises: A reader that starts a field at a line that starts with neither a space nor a tab (RFC
    5322 §2.2.3)
- **A mail reader reads a message as it was written: its mailboxes, subject and bodies, with no
  defect.** Tested.
  - Evidence: `Tests/Oracle/Message.lean` against Python's `email`, on generated messages
  - Premises: Python's reader stands for others; two known differences, `oracles/README.md`
- **The SMTP client sends a credential only on a connection whose TLS was up, whatever the
  configuration; with TLS configured, nothing but `EHLO`, `STARTTLS` and `QUIT` before it.** Proved;
  the IO trusted.
  - Evidence: `Smtp.Conn.step_secret`, `Smtp.Conn.step_private` with `Smtp.Conn.start_inv` and
    `Smtp.Conn.step_inv`, `Lanes/Lib/Mail/SmtpSound.lean`; gate `Tests/Axioms/Lib.lean`
  - Premises: The IO tells `secured` only after a handshake that verified the server's certificate
    for its host, and sends through TLS once it is up (TRUSTED, "The SMTP client's IO")
- **The client says a message may have been sent only once it sent the message's end; after that, it
  says not sent only when the server refused it; `sent` only to a `250` after the end.** Proved.
  - Evidence: `Smtp.Conn.step_uncertain`, `Smtp.Conn.step_failed_content`, `Smtp.Conn.step_sent`,
    `Smtp.Conn.step_content`; gate `Tests/Axioms/Lib.lean`
  - Premises: As above
- **A server reads what `DATA` sends as the message's lines, up to the line `.`.** Proved.
  - Evidence: `Smtp.dataLines_stuff`; gate `Tests/Axioms/Lib.lean`
  - Premises: A server that reads as RFC 5321 §4.5.2 says
- **The client holds the sessions of RFC 5321, 3207 and 4954 and those recorded from aiosmtpd, and
  sends through aiosmtpd with `STARTTLS`, `AUTH PLAIN`, `AUTH LOGIN` and implicit TLS.** Tested.
  - Evidence: `Tests/Smtp.lean`; `oracles/aiosmtpd/*.txt`; live when the oracle's environment is
    there
  - Premises: aiosmtpd 1.4.6 answers as relays do; not run against a provider's relay

### Limits

- One message a session, one command at a time: no pipelining (RFC 2920), no `SIZE` checked
  before sending, no `SMTPUTF8`; a message is ASCII, its text encoded. No `HELO` after an
  `EHLO` refused.
- A message is sent to all its recipients or to none: a refused `RCPT` ends the session.
- No direct delivery to recipients' domains (MX lookup): mail goes through a relay.
- A name's blanks are written as given, which Python's reader collapses to one space.

## PostgreSQL and the store model

PostgreSQL (`Lanes/Services/Postgres/`) is the frontend/backend protocol 3.0 in Lean, not libpq:
start-up with trust, cleartext (only when allowed), MD5 or SCRAM-SHA-256; the extended query
protocol with parameters, text both ways; errors; transactions; plain TCP or TLS. A connection is a
pure `Postgres.Conn.step`, as the HTTP server's is. The IO only performs, the TLS handshake through
`Tls.Session` included, and resolves the host's name at each connect.

- A connection that ends answers every request in flight `unknown` (`Conn.step_lost`). `committed`
  is answered only for a `COMMIT` the server committed from a transaction in progress.
- The certificate hash SCRAM binds is the one `Certificate.endPoint` chooses by the certificate's
  signature algorithm.
- `Postgres.Client.fromEnv` reads a connection string or URI, then the service file, then libpq's
  variables, then a deploy's, through `Settings.read`, pure and tested.
- With several hosts it tries each in order and keeps the first of the kind `target_session_attrs`
  asks for (`TargetSessionAttrs.accepts`).
- A password file others may read is refused (`PassFile.ownerOnly_bits`).
- A pool (`Postgres.Pool`) performs a pure policy of the core, for a client of any service
  (`Lanes/Lib/Pool.lean`).
- The transactional store (`Lanes/Outside/Store/Basic.lean`) is what a store may answer at read
  committed or serializable. It is an `Outside` that keeps every database the answers are consistent
  with, so that a `COMMIT` whose answer is lost has both outcomes, and its effect may appear later.
- A table of PostgreSQL runs the store model (`Postgres.Store.handler`). That the server behaves
  like the model at the level chosen is the premise of a theorem proved against it.
- The typed store (below) is the API applications use.

Where: `Lanes/Services/Postgres/`,
`Lanes/Services/Postgres/{Bytes,Message,MessageSound,Scram,Conn,ConnSound,ConnInfo,Settings,Table}.lean`,
`Lanes/Services/Postgres/IO/{Client,Pool}.lean`, `Lanes/Lib/Pool.lean`,
`Lanes/Lib/Crypto/{Certificate,Sha512}.lean`, `Lanes/Outside/Store/`,
`Lanes/Outside/Store/{Basic,Sound}.lean`.

### Claims

- **PostgreSQL's messages read back as written: every backend message in a frame wherever it starts
  and whatever follows, and every frontend message.** Proved.
  - Evidence: `Backend.read_encode`, `Frontend.decode_encode`,
    `Lanes/Services/Postgres/MessageSound.lean`; gate `Tests/Axioms/Lib.lean`
  - Premises: Messages within their bounds (`Backend.Ok`, `Frontend.Ok`)
- **The decoders read what PostgreSQL 16 and libpq 16 send, and the encoders write the same bytes
  again.** Tested.
  - Evidence: `Tests/Postgres.lean`, recorded sessions in `Tests/Postgres/`
  - Premises: The sessions recorded: trust, cleartext, MD5, SCRAM, a wrong password, simple and
    extended queries, errors, transactions
- **A PostgreSQL connection answers requests in the order sent, sends one only when open and as
  submitted, and never reports a failed transaction committed.** Proved; the IO trusted.
  - Evidence: `Conn.run_fifo`, `Conn.step_query`, `Conn.valid_decode`, `Conn.step_committed`,
    `Conn.outcome_committed`, `Lanes/Services/Postgres/ConnSound.lean`; gate
    `Tests/Axioms/Lib.lean`; model-checked in `Tests/PostgresConn.lean`
  - Premises: The IO tells `Conn.step` what happened and performs what it answers
    (`Lanes/Services/Postgres/IO/Client.lean`, trusted); the server reports the transaction's state
    in `ReadyForQuery` truly
- **With a password, the client trusts the server only once it proved by SCRAM that it knows the
  password: an `AuthenticationOk` before that, MD5 and cleartext close the connection unless
  `requireScram` is turned off.** Proved for the state machine.
  - Evidence: `Conn.onMessage_requireScram`, `Conn.onMessage_saslFinal`,
    `Conn.onMessage_sasl_authOk`; gate `Tests/Axioms/Lib.lean`; SCRAM's computation tested against
    RFC 7677 and libpq; model-checked in `Tests/PostgresConn.lean` against a server that skips SCRAM
  - Premises: That the computation is SCRAM-SHA-256 is tested, not proved; without channel binding
    (the next rows), SCRAM shows the server knows the password, not that it is the server meant
- **With TLS, the PostgreSQL client sends nothing but `SSLRequest` before the handshake is done,
  closes on `N`, starts the handshake only on an `S` alone and sends the start-up after it only with
  the ALPN protocol allowed.** Proved for the state machine; the IO trusted.
  - Evidence: `Conn.tls_first`, `Conn.run_beforeTls`, `Conn.step_refusedTls`, `Conn.step_startTls`,
    `Conn.step_secured`, `Lanes/Services/Postgres/ConnSound.lean`; gate `Tests/Axioms/Lib.lean`;
    model-checked in `Tests/PostgresConn.lean` against a server that refuses TLS
  - Premises: The IO says `secured` only once the handshake is done and from then on sends and
    receives through the session (`Lanes/Services/Postgres/IO/Client.lean`, trusted); OpenSSL's TLS
    (`native/tls.c`, trusted)
- **SCRAM over TLS binds the hash of the certificate the handshake gave (`SCRAM-SHA-256-PLUS`,
  `tls-server-end-point`), always with `channelBinding := .require`: the client's last message
  carries `c=` the GS2 header and that hash in base 64.** Proved for the state machine; the hash
  tested.
  - Evidence: `Conn.run_bound`, `Conn.onMessage_binds`, `Conn.choose_endPoint`,
    `Conn.choose_require`, `Scram.respond_binds`, `Scram.Binding.data_endPoint`; gate
    `Tests/Axioms/Lib.lean`; model-checked in `Tests/PostgresConn.lean` against a relay with another
    certificate and one that hides the offer
  - Premises: That the hash is RFC 5929's for the certificate is tested (`Tests/PostgresTls.lean`:
    `openssl dgst`, and PostgreSQL 16 accepting it for a certificate signed with SHA-384), not
    proved; the DER is OpenSSL's (`native/tls.c`, trusted)
- **A PostgreSQL server reached through a relay that holds another valid certificate refuses a
  client that binds, as it refuses libpq.** Tested against PostgreSQL 16, nightly.
  - Evidence: `Tests/PostgresTls.lean`, against PostgreSQL 16 with TLS and `Tests/Postgres/relay.py`
    (`LANES_POSTGRES_TLS` set), beside `psql` with `channel_binding=require`
  - Premises: A local server
- **The PostgreSQL pool never has more than `max` connections open or being opened, nor more than
  `waiting_max` clients waiting, and never hands out again a connection handed back broken.** Proved
  for the policy; the IO trusted.
  - Evidence: `Pool.run_size`, `Pool.run_waiting`, `Pool.never_again`, `Lanes/Lib/Pool.lean`; gate
    `Tests/Axioms/Lib.lean`; model-checked in `Tests/PostgresPool.lean`; live in
    `Tests/PostgresTls.lean`
  - Premises: The IO never reports a connection opened under a number used before, and tells the
    policy what happened (`Lanes/Services/Postgres/IO/Pool.lean`, trusted); a connection is reusable
    as `Conn.reusable` says
- **Unless asked otherwise, the PostgreSQL client uses no TLS to this machine and full verification
  to any other host, and goes without TLS only to a loopback address, or with several hosts only
  when all are.** Proved.
  - Evidence: `SslMode.defaultFor_disable`, `SslMode.defaultFor_loopback`,
    `SslMode.defaultFor_remote`, `SslMode.defaultForAll_disable`,
    `Lanes/Services/Postgres/Settings.lean`; gate `Tests/Axioms/Lib.lean`;
    `Tests/PostgresSettings.lean`
  - Premises: That `localhost` is `127.0.0.1` (RFC 6761) and that the IO connects where `Address.of`
    says (`TRUSTED.md`)
- **The PostgreSQL client reads connection strings, URIs and service files as libpq 18 does.**
  Tested against libpq.
  - Evidence: `oracles/libpq` on generated strings and files (`Tests/Oracle/Libpq.lean`), every
    difference a known one: bytes that are not UTF-8; which source wins, tested by hand from libpq's
    documentation (`Tests/PostgresSettings.lean`)
  - Premises: The libpq 18 psycopg-binary 3.3.9 ships, as recorded
- **The client works against a real PostgreSQL.** Tested against PostgreSQL 16, nightly.
  - Evidence: `Tests/PostgresLive.lean`, against PostgreSQL 16 (`LANES_POSTGRES` set);
    `oracles/postgres/run.sh`, nightly in the Services workflow
  - Premises: A local server
- **The store model allows write skew and lost updates at read committed and refuses them at
  serializable; a lost `COMMIT` may or may not have taken effect, and later.** Proved.
  - Evidence: `Store.write_skew`, `Store.lost_update`, `Store.lost_commit_either`,
    `Store.lost_commit_later`, `Lanes/Outside/Store/Sound.lean`; gate `Tests/Axioms/Outside.lean`
  - Premises: The runs stated
- **PostgreSQL behaves like the store model at the isolation level chosen.** Trusted, tested against
  PostgreSQL 16.
  - Evidence: Runs against PostgreSQL 16 at both levels, recorded and checked with
    `Store.State.run`, nightly, and the record again in `lake test`: write skew, a lost `COMMIT` and
    50 runs of transactions interleaved at random (`oracles/postgres/store.jsonl`,
    `Tests/Oracle/Service/Postgres.lean`)
  - Premises: Every theorem proved against the store model rests on it; no two transactions open at
    once write one key, so no request waits on a lock

Also:

- A transactional store model at read committed and serializable with lost `COMMIT` answers
  (`Store.outside`), run on a PostgreSQL table by `Postgres.Store.handler`.

### Limits

- That a PostgreSQL server behaves like the store model at an isolation level is a premise, tested
  on a few recorded runs, not proved. The model keeps at most `history_max` transactions in its
  serial order while one is open, and a run beyond its bounds is outside it. At read committed,
  `append` is checked for a free key at its answer only.

## The typed store

Durable state in PostgreSQL through typed tables and pure transactions.

- A table (`Lanes/Db/Basic.lean`) has typed columns of 64-bit integers, bytes, text compared byte by
  byte and booleans, each nullable or not, a primary key on its first columns, and secondary
  indexes, unique or not.
- The query subset (`Lanes/Db/Query.lean`) is a row by key, an ordered scan with a limit on the key
  or an index, and an insert, update, upsert or delete of one row by key. Each means a pure function
  of the database (`Op.apply`).
- A write that would take a key or a unique value already taken does nothing and answers `false`.
- A request handler is `Q → Txn A` (`Lanes/Db/Txn.lean`): a free monad over the operations, with no
  IO and room for one transaction only. `Txn.run` is what it means.
- `TableOf α` puts a Lean type on a table, and `lanes_data`'s `table` line derives one from a
  structure.
- The driver runs a transaction at `SERIALIZABLE`, one statement per operation. It tries again after
  a serialization failure, a deadlock, a unique violation or a connection lost before `COMMIT`, up
  to `attempts_max` attempts, as `Retry.next` says, and waits `Retry.backoff_ms` before each new
  attempt.
- The model (`Lanes/Db/Model.lean`) is an `Outside`. A call takes effect at one moment between its
  request and its reply, as one run of its handler. A failed call never did. A call answered unknown
  may have taken effect, or may later, or never.

Where: `Lanes/Db/`, `Lanes/Db/{Basic,Columns,Query,Txn,Retry,Model,Sound}.lean`,
`Lanes/Services/Postgres/Sql.lean`, `Lanes/Services/Postgres/IO/Db.lean`.

### Claims

- **An invariant of the database that every transaction of a handler keeps holds in every database
  the model allows after every run, with lost `COMMIT`s, failures and calls taking effect late.**
  Proved.
  - Evidence: `Db.invariant`, `Lanes/Db/Sound.lean`; gate `Tests/Axioms/Db.lean`
  - Premises: The start satisfies it; PostgreSQL behaves like the model
- **A call that committed after retries answers what one run of its transaction answers on the state
  it committed against, and leaves that run's state.** Proved.
  - Evidence: `Retry.loop_committed`; gate `Tests/Axioms/Db.lean`
  - Premises: Failed attempts were rolled back; the driver follows `Retry.next` (trusted)
- **Before each new attempt the driver waits at least half of `backoff_ms` doubled once for each
  attempt before, and at most `backoffMax_ms`; a call that conflicts with a transaction that is
  committing commits after it.** Proved, tested.
  - Evidence: `Retry.half_le_backoff`, `Retry.backoff_le`; gate `Tests/Axioms/Db.lean`;
    `Tests/PostgresStore.lean`, against a prepared transaction
  - Premises: The driver sleeps what `Retry.backoff_ms` says (trusted); the other transaction
    commits within the waits
- **A transaction answered operation by operation with their meanings is its meaning.** Proved.
  - Evidence: `Txn.interp_apply`; gate `Tests/Axioms/Db.lean`
  - Premises: The driver feeds each answer to the next step (trusted)
- **A derived table reads a value back from its row, and a row that reads back is the row of what it
  read.** Proved.
  - Evidence: `TableOf.ofRow_toRow` of the table `Columns.table` builds, `Columns.toRow_of_ofRow`;
    gate `Tests/Axioms/Db.lean`
- **A value reads back from the text the driver sends it as.** Proved.
  - Evidence: `Postgres.Sql.decode_param`, `Postgres.Sql.decodeRow_param`; gate
    `Tests/Axioms/Lib.lean`
  - Premises: Values of their columns' types
- **PostgreSQL answers every operation of the subset as its meaning says, and behaves like the model
  at `SERIALIZABLE`.** Trusted, tested against PostgreSQL 16.
  - Evidence: `Tests/Oracle/Service/Db.lean` against PostgreSQL 16: generated transactions one at a
    time, every answer compared with `Txn.run`, and three at once, checked with `Db.State.run`;
    nightly, recorded in `oracles/postgres/db.jsonl` and checked again by `lake test`
  - Premises: Every theorem proved against the model rests on it
- **The meaning, the SQL, the replies, the retry decision and the model's litmus runs.** Tested.
  - Evidence: `Tests/Db.lean`, in `lake test`
- **A transaction each of whose operations writes a table only under keys of a set leaves every row
  of that table whose key is outside it as it was: what one user's requests cannot touch of
  another's.** Proved.
  - Evidence: `Txn.All.others`, `Lanes/Db/Sound.lean`; gate `Tests/Axioms/Db.lean`; used by
    `Rookery.others_kept`
- **At its start an application runs the migrations not yet run, each once even with instances
  started at once, and refuses to start when the tables it declares differ from the database's.**
  Tested against PostgreSQL 16, when `LANES_POSTGRES` is set.
  - Evidence: `Postgres.Typed.prepare`, `Postgres.Typed.migrateOnce` (`lanes_migrations`, an
    advisory lock), `Postgres.Sql.tablesDiff`; `examples/counter/Check.lean` and
    `examples/rookery/Rookery/Live.lean` on PostgreSQL
  - Premises: The IO is trusted (`TRUSTED.md`)
- **SQL migrations leave exactly the tables, columns, types, nullability and primary keys the schema
  declares.** Tested against PostgreSQL 16, nightly.
  - Evidence: `Tests/Oracle/Service/Db.lean`: `Tests/Fixtures/migrations/` against PostgreSQL 16 in
    a schema of their own, compared by `Postgres.Sql.catalogDiff`, and a column left out of the
    schema found; `examples/todo-db` `todoLive`
  - Premises: Indexes are not compared

### Limits

- A call takes effect at one moment between its request and its reply, an order that follows
  real time. PostgreSQL's `SERIALIZABLE` promises a serial order only; that it also follows real
  time for transactions that do not overlap is tested on the recorded runs, not documented.
- No SQL arithmetic, `LIKE`, floats, JSON, joins or engine-assigned ids: that logic is in Lean.
  Key and index columns are never `NULL`.
- A lost `COMMIT` is not in the recorded runs of the typed store; the key-value store's runs
  record one at the protocol.

## Jobs, the outbox and acting once

Work that must outlive the process is a row.

- A jobs table (`Lanes/Db/Jobs.lean`) holds jobs, each with its work, the time it is due, a key its
  requester chose (unique: a second `enqueue` under it is a no-op), its attempts and its lease.
- The outbox is a jobs table whose jobs are effects, written in the transaction that causes them,
  due at once. A schedule is a job that runs again `every_ms` after each success.
- The worker (`Lanes/Db/Worker.lean`) is an actor whose step is pure. It hands each job it claims to
  the job's adapter as an attempt under the job's id as the idempotency key (`Worker.runPort`). A
  `finish` counts only for the current lease.
- A `claim`, an attempt or a `finish` lost, or a restart, leaves the job leased: it is due again
  when the lease runs out. So a job is attempted until it is done, refused for good or out of
  attempts, and the key makes a repeat take no effect.
- Acting once is an idempotency key stored in the transaction (`Lanes/Db/Once.lean`).
  `Keys.once key body` runs `body` and stores the key with its answer. The key is the table's
  primary key, so two runs at once conflict, and the one retried finds the key.

Where: `Lanes/Db/{Jobs,JobsSound,Worker,WorkerSound,Once,OnceSound}.lean`,
`Lanes/Services/Postgres/IO/Worker.lean`, `Lanes/Web/IO/Jobs.lean`; `examples/reminders`.

### Claims

- **No effect is sent for a transaction that did not commit: every attempt the worker hands over is
  of a job, with its work, in every database the store's model may hold, once any call outstanding
  or lost takes effect too.** Proved.
  - Evidence: `Worker.committed_only`, `Lanes/Db/WorkerSound.lean`; gate `Tests/Axioms/Db.lean`;
    `Tests/Worker.lean` checks it beside the models, with a crash, a restart and lost answers
  - Premises: The application's transactions keep the table (`Queue.Keeps`: they add jobs and leave
    those there alone), as `enqueue` does (`Queue.enqueue_keeps`); every environment model, crashes
    and process restarts included (`Outside.Beside.restart`); PostgreSQL behaves like the model
- **With a receiver that honours idempotency keys, each job takes effect at most once, however often
  it is attempted.** Proved.
  - Evidence: `Worker.once_each`, from `Idempotent.keys_nodup`; gate `Tests/Axioms/Db.lean`
  - Premises: The receiver behaves as `Idempotent.server`; the adapter sends one key for every
    attempt of a job, the job's id unless the work's call carries a key of its own (`Jobs.http`,
    trusted)
- **A claim answers jobs of the table, at most its limit and `batch_max`; each for one more attempt
  of a job whose attempts were not spent.** Proved.
  - Evidence: `Queue.claimed_has`, `Queue.claim_length`, `Queue.claim_attempts`,
    `Lanes/Db/JobsSound.lean`; gate `Tests/Axioms/Db.lean`
- **Every job due is taken: a claim whose scan finds no more jobs due than its limit leases every
  one whose attempts are not spent, and answers it for an attempt; the worker hands every job of a
  committed claim to its adapter in the step that reads it.** Proved, per transaction and per step.
  - Evidence: `Queue.claim_takes`, `Worker.stored_runs`; gate `Tests/Axioms/Db.lean`
  - Premises: That this happens in every fair run is not one theorem: the store's model may fail
    every call
- **At most one job per key, and only the current attempt's answer counts.** Proved.
  - Evidence: `Queue.one_per_key`, `Queue.finish_stale`, from `Op.unique_apply`; gate
    `Tests/Axioms/Db.lean`
  - Premises: The application's operations on a table of the jobs table's name are on that table
- **Acting once: a run under a key that committed makes every later run under it, of any body, a
  no-op that answers the same.** Proved.
  - Evidence: `Keys.once_again`, `Lanes/Db/OnceSound.lean`; gate `Tests/Axioms/Db.lean`
- **Behind a service that honours keys, every effect the service may have had is under the key of a
  job, and of its work, in every database the store may hold.** Proved.
  - Evidence: `Worker.slots_held`; gate `Tests/Axioms/Db.lean`
  - Premises: As for `Worker.committed_only`
- **An application's transaction that only adds jobs (`Queue.Adds`) keeps the table, is on it, and
  keeps any property of each job it adds that no claim or finish changes.** Proved.
  - Evidence: `Queue.keeps_of_adds`, `Queue.onTable_of_adds`, `Queue.fixed_of_adds`,
    `Queue.handler_fixed`, `Queue.enqueue_adds`; gate `Tests/Axioms/Db.lean`
- **A job done had an attempt the service took.** Checked.
  - Evidence: `Tests/Worker.lean`: beside the store's model and an idempotent service, with crashes
    and lost answers
- **With one attempt per job (`attempts_max := 1`, no period), each job is attempted at most once,
  so a service that takes no key has each effect at most once.** Checked.
  - Evidence: `Tests/Worker.lean`: beside the store's model and SES's, with a crash, a restart and
    lost answers; from `Jobs.Config.claimed` and `Queue.claim_attempts`
  - Premises: An attempt not answered leaves its job failed, the effect had or not
- **The worker on PostgreSQL: three effects, one written twice under one key, one refused once; each
  attempt under its job's id, every job done.** Tested against PostgreSQL 16, nightly.
  - Evidence: `Tests/Worker.lean`, when `LANES_POSTGRES` names a server

### Limits

- A lease (`lease_ms`) must outlast an attempt (`attempt_ms`) on the worker's clock, or a job
  may be attempted twice at once; the key makes the second take no effect (`TRUSTED.md`).
- An attempt counts at its claim: a worker that dies between a claim and the attempt spends one.
- Ids are one more than the largest: a table whose newest rows are deleted gives their ids again,
  and with them their idempotency keys. Jobs that are over are kept.
- That a job is attempted until it is done or given up, in every fair run, is not proved as one
  theorem; its ingredients are (`Queue.claim_takes`, `Queue.claim_attempts`, `Worker.stored_runs`).

## Behaviours: servers and acting once

`Server.system spec` runs a service's spec as one actor. `Once.actor` acts once on a request its
client names by identity and sequence number, and answers a repeat with what it did, one entry per
client. Its memo lives as long as the process, so it is for a request whose effect is on the actor's
own state. A request whose effect is in the database or outside, or that another instance may take
again, is acted on under an idempotency key stored in the transaction (`Keys.once`).

Where: `Lanes/Behaviours/Server.lean`, `Lanes/Behaviours/Once/`,
`Lanes/Semantics/{Service,Once}.lean`.

### Claims

- **`Server.system spec` implements its spec.** Proved.
  - Evidence: `Server.implements`, `Lanes/Semantics/Service.lean`; gate
    `Tests/Axioms/Semantics.lean`
  - Premises: An environment that loses, duplicates, crashes and restarts nothing
    (`EnvModel.Faultless`)
- **A server behind `Once.actor` implements `once` of its service in every environment, links
  duplicating included.** Proved.
  - Evidence: `Once.server_implements`; gate `Tests/Axioms/Semantics.lean`
  - Premises: The memo is kept: no restart between a request and its repeat

### Limits

- `Once.actor`'s memo is lost at a restart, as every actor's state is.

## The checker

`Check.system` (`Lanes/Check/System.lean`) explores every interleaving of a small instance under an
environment model: every order of deliveries and timeouts, every input a driver may send, every
loss, duplicate and crash allowed. It runs the actors' own `step` through `SysState.step`, so what
is checked is the code that runs.

- The engine (`Lanes/Check/Search.lean`) is breadth-first over exact states, so traces are shortest.
- `Service.monitored` and `Check.refines` (`Lanes/Check/Monitor.lean`) check a system against a
  `Service` spec with no refinement mapping.
- `Check.fuzz` runs seeded random runs for instances too large to explore, against `always` and
  `sometimes` properties, and reports the seed and the trace of a failure. The deterministic
  scheduler replays any run.
- A bounded pass is not a complete one. A PASS finds bugs; a claim rests on a theorem.
- `Check.fingerprint` (`Lanes/Check/Fingerprint.lean`) keeps a hash of each state instead of the
  state, and `Check.systemReduced` (`Lanes/Check/Reduce.lean`) searches the worlds through a
  representative of each.

Where: `Lanes/Check/`, `Lanes/Check/{System,Search,Monitor,Fingerprint,Reduce}.lean`,
`Lanes/Core/{Scheduler,FairScheduler}.lean`, `Lanes/Semantics/Monitor.lean`,
`Lanes/Semantics/MonitorSound.lean`.

### Claims

- **A complete PASS of the checker means each `always` property holds in every reachable state of
  the instance.** Proved.
  - Evidence: `Check.search_sound`, `Check.system_sound_of_respects`; gate
    `Tests/Axioms/Check.lean`; a bounded pass says `PASS (bounded)` and exits 2
    (`Check.Report.verdict`, `Check.Report.ok_iff`)
  - Premises: `==` on actor states is equality and on the driver an equivalence, with a matching
    hash; the model respects `==` (`Model.Respects`, which `Check.model_respects` gives for
    `Check.system`): the driver respects its `==` (`Driver.Respects`), and the properties and the
    constraint give one verdict on worlds the checker merges (`World.Equiv`: the order of messages
    on a link that does not order them, and of pending outputs), so a property that reads such an
    order makes a PASS unsound; only the instance checked, within its bounds
- **A reported violation is a real run.** Proved.
  - Evidence: `Check.system_violated`; gate `Tests/Axioms/Check.lean`
- **A violation, deadlock or witness the fingerprinted checker reports is real, though its pass is
  not exhaustive.** Proved; the pass not exhaustive.
  - Evidence: `Check.fingerprint_violated`, `Check.fingerprint_deadlock`,
    `Check.fingerprint_witness`, `Check.systemFingerprinted_violated`,
    `Lanes/Check/FingerprintSound.lean`; gate `Tests/Axioms/Check.lean`; the report says
    "fingerprinted" (`Check.fingerprint_fingerprinted`)
  - Premises: None for what it reports; a pass covers only the states whose hash no other state seen
    had
- **Computing successors in tasks changes nothing: the fingerprinted search in tasks stores the same
  states in the same order and gives the same report.** Proved.
  - Evidence: `Fingerprint.Search.runParallel_eq`, `Check.fingerprint_tasks`; gate
    `Tests/Axioms/Check.lean`; compared as text by `lake exe lanesCheck` (`Tests/Election.lean`)
- **A complete PASS of a reduced check is a PASS of the check, for invariants, refinement checks and
  deadlocks.** Proved.
  - Evidence: `Check.search_reduce_sound`, `Check.search_reduce_deadlock_free`,
    `Check.search_reduce_unreached`, `Check.systemReduced_sound`, `Lanes/Check/ReduceSound.lean`;
    gate `Tests/Axioms/Check.lean`; applied to `Tests/Reduce.lean` in `Tests/ReduceProofs.lean`
  - Premises: The reduction is a `Model.Reduction` (or a `World.Reduction`, for instance a driver's
    state in a canonical form, `Check.World.Reduction.ofDriver`), and keeps equivalent worlds
    equivalent; the premises of `Check.system_sound_of_respects`
- **States the checker merges have one hash, which tells apart orders of the messages on an ordered
  link.** Proved.
  - Evidence: `Check.Node.trafficHash_eq`, `Lanes/Check/SystemSound.lean`; gate
    `Tests/Axioms/Check.lean`
- **A complete PASS of a refinement check means every run's inputs and outputs are a trace of the
  spec.** Proved.
  - Evidence: `Check.refines_sound`, `Check.refines_traces`, `Lanes/Semantics/MonitorSound.lean`;
    gate `Tests/Axioms/Semantics.lean`
  - Premises: `==` on the spec's state is equality; the instance only

Also:

- A fingerprinted mode, off by default (`Check.fingerprint`, `Check.systemFingerprinted`), keeps a
  64-bit hash of each state seen instead of the state: about a third of the memory and two thirds of
  the time, a pass not exhaustive and said so (`Report.fingerprinted`), and every trace it reports
  replayed from its choices and checked again (`Check.fingerprint_violated`,
  `Check.systemFingerprinted_violated`); with `Options.tasks` its levels' successors are computed in
  tasks, the same function (`Fingerprint.Search.runParallel_eq`).
- Proved of the checker:
  - it lists exactly the enabled events of a state (`SysState.mem_successors_iff`), and merging
    states is safe;
  - a complete PASS means every `always` property holds in every world of the instance
    (`Check.system_sound_of_respects`; `==` must be equality on actor states, and on the driver's
    state an equivalence that the driver respects, `Driver.Respects`; the hash only decides how many
    states are stored; `Check.system_sound` is the case where it is equality);
  - the spec monitor accepts exactly what the spec allows, deadlines included
    (`Check.Monitor.ok_iff`);
  - a monitor never holds a candidate twice (in its type), so monitors compare and hash as sets and
    a monitored driver respects `==` (`Service.monitored_respects`);
  - a complete PASS of a refinement check means the monitor has a candidate in every world
    (`Check.refines_sound`) and the inputs, outputs and deadlines passing of every run of the
    instance are a trace of the spec (`Check.refines_traces`; the spec's state must have `==` as
    equality);
  - a reported violation is a real run of the semantics (`Check.system_violated`).
- Reductions (`Model.reduce`, `Check.systemReduced`): a complete pass of a model reduced by a
  `Model.Reduction` is a pass of the model, for invariants, refinement checks and deadlocks
  (`Check.search_reduce_sound`, `Check.systemReduced_sound`, `Check.search_reduce_deadlock_free`),
  with a driver's state kept in a canonical form as the instance proved in general
  (`Check.World.Reduction.ofDriver`).
- Refinement to a `Service` without a mapping, with the spec's deadlines passing as the system's
  timers named for them fire, or as the messages named for them are delivered
  (`Service.monitored svc driver deadlines delivered`, which sees deliveries through
  `Driver.deliver`), and to `once` of one (`Service.onceMonitored`, not yet proved sound).
- Restarts are explored as crashes are: where the environment model allows them
  (`EnvModel.mayRestart`) and at most `Scenario.maxRestarts` times in a run, and a complete pass
  covers them (`Check.system_sound_of_respects`); `Tests/Restart.lean` finds a counter falling
  below a count the outside saw, after a restart.
- `Options.tasks` computes successors in tasks; the search is the same function with or without them
  (`Check.Search.explore_eq`), so the report does not depend on timing, but on four shared cores the
  tasks are slower and they are off by default.

## The proof layer

`Lanes/Semantics/` is the proof layer; nothing executable imports it (rule 1.6).

- `System.sem` presents `SysState.step` as a labelled transition system, and `System.Refines` is
  weak simulation to a spec (`Lanes/Semantics/System.lean`, `Lanes/Semantics/Refinement.lean`,
  `Lanes/Semantics/Simulation.lean`).
- `Service.spec` turns a sequential `Service` into what a concurrent implementation must refine,
  with deadlines as visible steps. `System.Implements` is refinement to it: linearizability, stated
  as refinement (`Lanes/Semantics/Service.lean`). That this is the textbook definition is argued,
  not proved.
- `Server.implements` proves the `Server` behaviour (`Lanes/Behaviours/Server.lean`) implements its
  spec in an environment without faults.
- A request named by its client takes effect once (`Lanes/Semantics/Once.lean`). `Service.once` is
  the spec, `Lanes/Behaviours/Once/Basic.lean` the memo that meets it, and
  `System.Refines.of_handles` the relation rule that a duplicated message cannot break.
- `System.Refines.filterMapIO` carries a refinement through hiding outputs the spec allows at any
  time (`Spec.showing`).
- Liveness (`Lanes/Semantics/Liveness.lean`): infinite runs (`System.Run`), weak fairness per
  obligation (`System.Run.Fair`), `System.LeadsTo` and its rule
  (`System.LeadsTo.ensures_of_invariant`). Every finite run extends to a fair one
  (`System.exists_fair_run_of_run`), and fair runs project through views and joins
  (`System.View.Projects`, `Lanes/Semantics/FairJoin.lean`).

Where: `Lanes/Semantics/`.

**Your application may use Mathlib; Lanes does not.** Lanes requires no package: its proofs use Lean
core and their own sums, bags and transition systems. An application may require Mathlib or CSLib
for its own proofs, from its proof files only (rule 1.6, lint `layering`), so that its program links
none of it.

- `examples/expenses` does: its invariants are proved over `Finset` sums in `ℚ`, and
  `examples/expenses/Expenses/Proofs/Bridge.lean` moves Lanes' statements into Mathlib's terms
  (`Lanes.Enum.sum_eq_sum`, `Lanes.Bag.equivMultiset`).
- CI builds and checks it (the `expenses` job of `.github/workflows/ci.yml`), so a change of Lanes
  that clashes with Mathlib fails a pull request.

### Claims

- **A request named by its client takes effect at most once, under every fault but a process
  restart.** Proved.
  - Evidence: `KV.implements_once` (`examples/kv-cache`); gate in its example
  - Premises: The memo (`Once.actor`) is in the system; the process does not restart, since a
    restart forgets the memo
- **`System.Implements` is linearizability.** A definition; not proved equal to Herlihy and Wing's.
  - Evidence: Its definition: weak simulation to `Service.spec` (`Lanes/Semantics/Service.lean`)
- **A leads-to proved where the process never restarts holds where it may, from any position after
  which it does not restart.** Proved.
  - Evidence: `System.LeadsTo.unlessRestart`, `Lanes/Semantics/Restart.lean`; gate
    `Tests/Axioms/Semantics.lean`
  - Premises: A fair run with no restart from the position of `P` on
- **A system that implements a service has, for every run, a sequential history of the service that
  produces each output, takes each input after it arrives, and orders an output handed over before
  an input arrives before that input's effect.** Proved.
  - Evidence: `System.Implements.history`, `System.Implements.produced`,
    `Lanes/Semantics/History.lean`; gate `Tests/Axioms/Semantics.lean`
  - Premises: `System.Implements`

Also:

- A fair run of `a.join b w`, seen from either side without the messages from outside in
  flight, is a fair run of that side alone (`System.Run.Fair.left`, `System.Run.Fair.right`;
  Composition, above).
- Fair runs and leads-to carry over to a system behind hidden inputs and outputs, when the output
  map is injective where it shows (`System.underView_projects`, `System.LeadsTo.filterMapIO`).
- Fair runs project: a view under which each step of one system is a finite run of another and the
  obligations match carries fair runs to fair runs and leads-to with them
  (`System.View.Projects.fair_run`, `leadsTo`).
- Liveness: infinite runs with stuttering (`System.Run`), weak fairness for each `Obligation` of the
  system on its own (deliveries, timers, starting an actor that has mail, outputs; never the
  environment's events), where a timer is obliged to fire only if it stays pending and no step arms
  it again, as in the runtime (`Obligation.Restarted`; a watchdog that is pinged forever never barks
  in a fair run, `examples/watchdog/Watchdog/Proofs.lean`), `System.LeadsTo` with its proof rule
  (`LeadsTo.ensures_of_invariant`), transitivity and monotonicity.
- The standard simulation of a service behind actors (`Account`: inputs pending and outputs owed on
  messages, in states and in a witness, the value as a relation), with which an application proves
  only what each step of an actor does to it (`Account.Handles`, `Account.implements`), and with
  deadlines what a step that passes one does (`Account.HandlesFire`, `Account.implements_timed`),
  each case knowing where its message came from (`System.Sent`, `System.Armed`: every message in
  flight is an input or one some step sends, every timer one some step arms, `System.traced`, for
  every system), the messages on one link in order (`linkMsgs`) with what sending, delivering the
  oldest, losing and a crash do to them, and refinement case by event with only the losses the
  environment has (`System.Refines.of_timed_events`, `of_events`).
- What one side emits and the wiring routes to the other, which neither view shows, is handled by
  the other side, on a link that loses nothing, by an actor the environment does not crash and that
  never stops (`System.Run.Fair.routed_right`, `routed_left`, `handled_right`, `handled_left`).
- `Service.spec`, over inputs and outputs (`Service In Out S T`, written before the actors), with
  deadlines `T` that pass as visible steps, and `System.Implements sys env svc deadlines delivered`,
  refinement with the system's timers that `deadlines` names firing them and the deliveries that
  `delivered` names passing them where a message is served (how long a deadline lasts is not
  modelled).
- `Spec`, `Refines` (weak simulation with a label map), `of_map`, `trans`, trace inclusion.

### Limits

- Liveness theorems are about fair runs of the semantics. That the runtime's runs are fair is not
  proved, and "eventually" carries no bound.
- No liveness holds across a process restart: a restart loses what was owed. A leads-to holds only
  from a position after which the process does not restart (`System.LeadsTo.unlessRestart`), and
  nothing obliges a run to stop restarting.

## Data and the standard library

What every layer uses is in `Lanes/Data/`: `Enum`, `lanes_data`, and the queue. The standard library
is in `Lanes/Lib/`: encodings, addresses and URLs, time, media types, metrics, rate limits, the
PostgreSQL protocol and cryptography, with the C it binds (Bound C). All of it is total and
`Std`-only.

- A type has three mappings out of the process, each derived by `lanes_data` from its declaration
  with its laws: JSON for HTTP (`deriving ToJson, FromJson`, through
  `Lanes/Lib/Encoding/Json/Derive.lean`), rows for the typed store (a `table` line, through
  `Lanes/Db/Columns.lean`), and CBOR, the standard binary encoding, for messages, files and caches
  (`deriving ToCbor, FromCbor`, through `Lanes/Lib/Encoding/Cbor/Derive.lean`).
- JSON and CBOR are built by the same code from the same pieces (`Lanes/Lib/Encoding/Fields.lean`),
  so a type's CBOR has the shape of its JSON.
- CBOR is not in `import Lanes`: a program imports `Lanes.Lib.Encoding.Cbor` to build and link it.
- A parser or encoder is proved against its RFC and compared with a reference implementation on
  generated inputs, and every difference is decided (rule 5.9). `oracles/README.md` names the oracle
  of each module, and `lake exe lanesOracle` asks them.

Where: `Lanes/Data/`, `Lanes/Lib/`, `Lanes/Lib/Net/Percent.lean`, `Lanes/Lib/{Log,LogSound}.lean`,
`Lanes/Lib/Compress/{Checksum,Inflate,Deflate,Gzip}.lean`, `Lanes/Web/Http/Compress.lean`,
`Lanes/Web/Http/{Multipart,MultipartSound}.lean`, `Lanes/Web/Http/Basic.lean`, `native/`,
`oracles/`.

### Claims

- **A type `lanes_data` derives JSON for reads back what it writes, and is never `null`.** Proved
  (by construction).
  - Evidence: `LawfulJson` and `NonNullJson`, from the laws of `Json.Fields` and `Json.Alts`, which
    each piece carries (`Json.Fields.readObject_object`, `Json.Codec.ofAlts`); gate
    `Tests/Axioms/Lib.lean`
- **The shapes of derived JSON: a structure an object of its fields, `null` fields left out; a
  constructor its name, or an object of its name holding its arguments; what Lean's own derived
  encoders write reads.** Tested.
  - Evidence: `Tests/Derive.lean`, in `lake test`
- **The CBOR decoder reads back what the encoder writes, for every value within its limits, in any
  mode.** Proved.
  - Evidence: `Cbor.decode_encode`, `Lanes/Lib/Encoding/Cbor/Sound.lean`; gate
    `Tests/Axioms/Lib.lean`
- **The deterministic encoding is canonical: values equal but for the order of their maps' entries
  have the same bytes; the deterministic decoder takes each such encoding, and a strict decoder
  takes one encoding of each value.** Proved.
  - Evidence: `Cbor.encodeDeterministic_eq_of_equiv`, `Cbor.decode_encodeDeterministic`,
    `Cbor.eq_of_decode_strict`; gate `Tests/Axioms/Lib.lean`
- **The CBOR decoder refuses an input over its size, and what it reads is within its depth and
  length.** Proved.
  - Evidence: `Cbor.decode_tooLarge`, `Cbor.size_of_decode`, `Cbor.fits_of_decode`; gate
    `Tests/Axioms/Lib.lean`
- **A type `lanes_data` derives CBOR for reads back what it writes, and is never `null`.** Proved
  (by construction).
  - Evidence: `LawfulCbor` and `NonNullCbor`, from the laws of `Lanes.Fields` and `Lanes.Alts`
    (`Cbor.Fields.readObject_object`, `Cbor.Codec.ofAlts`); gate `Tests/Axioms/Lib.lean`
- **CBOR reads and writes as RFC 8949 and cbor2 do: Appendix A written and read, Appendix F refused,
  a type's CBOR in its JSON's shape.** Tested.
  - Evidence: `Tests/Cbor.lean`, in `lake test`; `oracles/cbor2`, replayed in `lake test`
  - Premises: That cbor2 reads RFC 8949 rightly

Also:

- Base64 (RFC 4648, each byte string with exactly one spelling: `Base64.decode_eq_some_iff`),
  compared with Go's standard library on generated cases (`lake exe lanesOracle`).
- CBOR (RFC 8949: the preferred and the deterministic encodings, a decoder with limits and three
  modes of strictness, `ToCbor`/`FromCbor` with bignums), compared with Python's cbor2 on generated
  cases.
- CSV (RFC 4180 with a delimiter, a quote and LF or CRLF of one's choice; a reader fed in pieces,
  with limits), read back as written for every table of fields within the limits
  (`Csv.parse_write`), compared with Go's standard library on generated cases. Its own root:
  `import Lanes.Lib.Encoding.Csv`.
- Civil dates with day numbers and POSIX seconds (`Civil.ofDays_toDays`, `Civil.toDays_ofDays`).
- IP addresses and CIDR prefixes (RFC 4291 text forms, RFC 5952 output, `Ip.parse_print`,
  `Ip.Prefix.parse_print`, `Ip.Prefix.contains_iff`), compared with Go's standard library on
  generated cases.
- JSON (parser, printers, `ToJson`/`FromJson`; the parser accepts exactly RFC 8259's grammar within
  its limits, `Json.parse_iff`, and reads back what the printers write, `Json.parse_compress`;
  JSONTestSuite passes).
- Media types (RFC 9110 §8.3.1, `MediaType.parse_format`, case-insensitive by
  `MediaType.parse_format_eq`), compared with Go's standard library on generated cases.
- Metrics in the Prometheus text format, whose histograms' buckets count the observations at or
  below their bounds (`Metrics.Histogram.observeAll_eq`) and whose label values and help text a
  reader reads back as written (`Metrics.readLabelValue_escapeLabel`,
  `Metrics.readHelp_escapeHelp`), tested against text checked by hand and against Prometheus's
  `expfmt`, which parses what it writes.
- Paths of names separated by `/`: Go's `path.Clean`, idempotent (`Path.clean_clean`), and
  `path.Join`; `Path.under`, the file a request names below a root, refusing a `..` that would climb
  out of it, whose result is the root followed by names that are none of `.`, `..` or empty
  (`Path.under_names`); glob patterns as Go's `path.Match`, which after a star commits to the first
  place the next chunk matches, with `**` as a whole name matching across `/`
  (`Lanes/Lib/Glob.lean`). Compared with Go's standard library on generated cases. Their own roots:
  `import Lanes.Lib.Path`, `import Lanes.Lib.Glob`.
- RFC 3339 and HTTP dates (`TimeFormat.parseRfc3339_print`, `TimeFormat.parseHttpDate_print`),
  compared with Go's standard library on generated cases.
- SHA-256, HMAC-SHA-256, the comparison of byte strings, and Argon2id from OpenSSL's libcrypto
  (`Native`, bound from `native/lanes.c`), random bytes from its `RAND_bytes` (`Lanes.randomBytes`),
  with SHA-256, HMAC-SHA-256 and the comparison also in pure Lean as references, both tested against
  the NIST and RFC 4231 vectors and compared on thousands of random inputs (`Bytes.same_iff`,
  `Bytes.unhex?_hex` proved).
- The token bucket of x/time/rate with exact arithmetic (`RateLimit.allowed_le`: at most
  `burst + rate · w` in a window of `w`; `RateLimit.allow_after_reserve`), compared with Go's on
  generated cases. A table of buckets per key (`Lanes/Lib/RateLimit/Table.lean`) holds at most
  `maxKeys` (`RateLimit.Table.size_allow_le`) and limits each key as one bucket does
  (`RateLimit.Table.allowed_le`); a bucket full again is dropped, and a new key that finds no room
  is refused.
- URI references (RFC 3986: `Url.parse_print`, resolution as §5.2 with §5.4's examples evaluated and
  no dot segment left, `Url.dotFree_resolve`, idempotent normalization, `Url.normalize_normalize`),
  compared with Go's standard library on generated cases.
- Structured logs (`Lanes/Lib/Log.lean`): a record of a time, a level, a message, attributes and a
  request id, rendered as one line of JSON in the field order of Go's `slog`, with no control
  character whatever it holds (`Log.render_oneLine`) and read back by the JSON parser as the record
  (`Log.parse_render`); a `Log.Logger` writes records at or above its level to standard error or a
  function (`Lanes/Runtime/IO/Log.lean`); writing a line is trusted. The runtime's own faults and
  the server's access log are written through it. The logger and what it renders with are in the
  lowest package.
- `multipart/form-data` (RFC 7578, RFC 2046 §5.1): `Multipart.parse` within limits on the body's
  size, the parts and each part's header lines, refusing what is over them
  (`Multipart.parse_tooLarge`, `Multipart.length_le_of_parse`, `Multipart.headers_le_of_parse`), and
  `Multipart.write`, read back by `parse` for parts that are `valid` and `clear` of the delimiter
  (`Multipart.parse_write`); a field's name and a file's name read back (`Multipart.name?_field`,
  `Multipart.filename?_file`). Compared with Go's `mime/multipart` on generated and edited bodies,
  where Go is laxer (`oracles/README.md`). `Request.form` reads a multipart body's text fields and
  `Request.file?` its files; `Loopback.postParts` posts one in a test.
- DEFLATE, gzip and zlib's format (RFC 1951, 1952, 1950) in pure Lean (`Lanes/Lib/Compress/`):
  `Inflate` decodes every block type, bounded by its `max`, which no output passes
  (`Inflate.size_le`, `Gzip.size_le`, `Zlib.size_le`), and is compared with Go's `compress/flate`,
  `gzip` and `zlib` on streams our encoder writes, on dynamic blocks with codes made at random, and
  on those edited; `Deflate` writes the fixed code with matches, or stored blocks. CRC-32 is
  compared with its bitwise definition. The server compresses responses with gzip for clients that
  take it when `ServerConfig.compression` is set, and the client asks for gzip and decodes gzip and
  `deflate` within `maxResponseBytes` (`Lanes/Web/Http/Compress.lean`, tested over a socket in
  `Tests/Compress.lean`).
- `lanes_data` (a structure or an inductive type declared once, deriving JSON, a table, `Enum` and a
  field-by-field `LawfulBEq` from the declaration's text, without linking `Lean`).

### Limits

- A recursive type has no derived JSON or CBOR: a codec is a value, and `lanes_data` cannot define
  one that refers to itself.
- A CBOR value holds no float width (the data model has none): the encoder writes the shortest that
  holds the value. The decoder does not refuse a map with a key twice, nor check what a tag holds,
  and reads one item, not a sequence.
- A table's columns are 64-bit: `Int` and `Nat` have no column, since a value that does not fit
  would not read back.
- `Path.under` reads text, not the file system: a symbolic link below the root can lead outside it.
- IPv6 zones (`fe80::1%eth0`) are refused, also in URLs, and a leap second (`23:59:60`) is not a
  time.
- `Deflate` has no code of its own per block, so it compresses text less than zlib does; that
  `Inflate` reads back what `Deflate` writes is tested and compared with Go, not proved.
- A multipart body is read whole, as the server reads every body: a large upload is bounded by
  `ServerConfig.maxBodyBytes`, or streams in pieces (`ServerConfig.streams`) and is then not parsed
  as a form. Header lines of a part are read as RFC 5322 has them now: no folding, names that are
  tokens, values in UTF-8.
- The server compresses on the connection's thread and only whole responses, not streamed ones; it
  does not compress by default, since a compressed page that holds a secret and text an attacker
  chose leaks the secret through its size (BREACH).

## Bound C

What Lean cannot express or check is bound, as other languages bind it.

- `native/lanes.c` (declared in `Lanes/Lib/Crypto/Native.lean` and
  `Lanes/Outside/IO/FileSystem.lean`) binds the file calls `IO.FS` lacks: `fsync`, a write at an
  offset or at the end of a file that is there, and a truncation. From OpenSSL's libcrypto it binds
  SHA-256, HMAC-SHA-256, constant-time comparison, Argon2id and random bytes.
- Random bytes are `RAND_bytes`, as `Lanes.randomBytes`: `IO.getRandomBytes` makes no promise that
  its bytes are fit for keys.
- A bound function with a Lean reference (`Sha256.reference`, `Hmac.reference`,
  `Bytes.sameReference`) has that reference as its body, so its theorems are about the reference.
  What is trusted is that the C computes the same.
- TLS is a client and a server from OpenSSL, the copy Lean's toolchain ships and links into every
  executable (`native/tls.c`, declared in `Lanes/Lib/Net/IO/Tls.lean`). It does no IO: the client
  hands it the bytes that arrive and sends those it gives back, so what is sent and what the bytes
  mean stay the pure writer and reader.
- A server's sessions share an identity, a certificate chain and its key read once from PEM files,
  and their settings are fixed in the C (the HTTP server, above, and `Lanes/Web/IO/Transport.lean`).
  `Tests/TlsServer.lean` checks them against `openssl s_client`.
- Signatures are checked by the same libcrypto (`native/verify.c`, declared in
  `Lanes/Lib/Crypto/Verify.lean`). The key's DER and an ECDSA signature's are written in Lean, which
  also decides which keys are valid and what size a signature has
  (`Lanes/Lib/Crypto/PublicKey.lean`).
- Signatures are made by the same libcrypto with a private key read from PEM once and kept by
  OpenSSL (`native/sign.c`, `Lanes/Lib/Crypto/Sign.lean`): RSASSA-PKCS1-v1_5, and ECDSA with RFC
  6979's nonce, so signing is a function and pure.

### Claims

- **A signature made with a private key is the one OpenSSL's command and Python's `cryptography`
  make, ECDSA's as RFC 6979 makes it.** Trusted, tested.
  - Evidence: `Tests/Sign.lean`: RFC 6979 A.2.5's signatures with SHA-256, `openssl dgst -sign` with
    SHA-1 and SHA-256 under RFC 9500's RSA key, `openssl dgst -verify` for ECDSA; `cryptography`
    50.0.2 through the CloudFront oracle (`oracles/botocore/cloudfront.jsonl`)
  - Premises: OpenSSL's PEM, RSA and ECDSA code; that `native/sign.c` declares OpenSSL's functions
    as the linked OpenSSL 4.1.0 does, checked only against the system's headers, 3.0 on Ubuntu 24.04
    (`scripts/tls-declarations.py`)
- **A key is signed with only if its public half, read back from OpenSSL's DER, is a valid RSA or
  P-256 key.** Proved of the reading; trusted, tested.
  - Evidence: `PublicKey.ofSpki?_spki`, `Lanes/Lib/Crypto/PublicKey.lean`; gate
    `Tests/Axioms/Lib.lean`; `SigningKey` holds the proof; keys of other kinds and sizes refused in
    `Tests/Sign.lean`
  - Premises: That `i2d_PUBKEY` gives the public half of the key that signs
- **Bound C computes what its Lean reference computes.** Trusted, tested.
  - Evidence: `Tests/Crypto.lean` against the references and published vectors
  - Premises: That HMAC-SHA-256 is a pseudorandom function makes tokens unforgeable
- **An HTTPS call reaches only a server whose certificate chains to the trust store and is for the
  name or address called, and a response framed by the end of the connection is taken only after the
  server's `close_notify`.** Trusted, tested.
  - Evidence: `Tests/Tls.lean` against `openssl s_server`, and the mutants of `scripts/mutants.py`
    named `tls` and `https client`
  - Premises: OpenSSL's TLS and certificate code; the trust store, which `SSL_CERT_FILE` names when
    set; that `native/tls.c` declares OpenSSL's functions as the linked OpenSSL 4.1.0 does, checked
    only against the system's headers, 3.0 on Ubuntu 24.04 (`scripts/tls-declarations.py`)
- **A signature checks under an RSA or P-256 key as the published vectors say, and RSA's check
  agrees with its Lean reference.** Trusted, tested.
  - Evidence: `Tests/Signature.lean`: RFC 7515 A.2 and A.3, RFC 7520 §4.1, keys made by `openssl`,
    `Rsa.verifyReference` on every signature changed in a byte; the mutants named `signature`
  - Premises: OpenSSL's signature code; that `native/verify.c` declares OpenSSL's functions as the
    linked OpenSSL 4.1.0 does, checked only against the system's headers, 3.0 on Ubuntu 24.04
    (`scripts/tls-declarations.py`)
- **`Bytes.same a b` holds exactly when `a = b`.** Proved of the reference; the C trusted.
  - Evidence: `Bytes.same_iff`, `Lanes/Lib/Crypto/Native.lean`; gate `Tests/Axioms/Lib.lean`
  - Premises: Of the Lean reference; that the C computes the same is tested

## The test kit

`Lanes.Testing` (`Lanes/Testing.lean`) is the test kit an application's tests run against: a fake S3
that checks signatures, a fake identity provider, a scripted browser, a server of a handler and
readers of a response. `import Lanes.Testing` is for an application's tests and not in
`import Lanes`, so no binary that serves links it. `Tests/S3.lean`, `Tests/S3Upload.lean`,
`Tests/OAuth.lean` and `Tests/Shelf/` run against it.

Where: `Lanes/Testing/`.

### Claims

- A fake S3 on a local port that checks every signature as S3 would, presigned links' included,
  takes a browser's form only under its signed policy and refuses one over its size as S3 does
  (`EntityTooLarge`), takes multipart uploads with S3's part sizes, order and ETags, and keeps the
  objects.
- A scripted browser (`Lanes/Testing/Browser.lean`) that keeps cookies by name, domain and path
  until they expire, a `Secure` one only over a secure channel, sends forms from its origin, and
  follows redirects within its site when asked; tested against a local server
  (`Tests/Testing.lean`).

### Limits

- The fake S3 checks signatures with the functions the client signs with, so it agrees with the
  client by construction; that they are S3's is tested against AWS's vectors (`Tests/SigV4.lean`).
- Without the `openssl` command the fake provider issues no ID token.

## Tooling

The `lanes` command (`LanesCli/`):

- `lanes new` creates an application: it writes `templates/app/`, its table declared with
  `lanes_data`.
- `lanes lint` (`LanesCli/Lint.lean`) checks the text of a project: the rules `AGENTS.md` lists,
  among them that every repository path a doc cites exists.
- `--fix` (`LanesCli/Generated.lean`) writes what is derived from other files: the line counts of
  `TRUSTED.md`.
- `lanes check` runs the model checks.
- Lint's rule `layering` keeps each module of `Lanes/` from importing a package above its own.
  `LanesCli/Layers.lean` gives the packages, what each requires, and each file's package by the
  longest prefix of its path.

CI (`.github/`) runs the build with warnings as errors, lint, the tests, the model checks, the
differential tests against the oracles, the examples and a generated app on every pull request, and
the build and tests on macOS. A pull request that changes only documentation is built and linted
only. Model checks run at small bounds on a pull request. The axiom gate (`Tests/Axioms.lean`) stops
compiling when a `sorry` or a new axiom reaches a headline theorem.

Where: `LanesCli/`, `Lanes/Core/ByCases.lean`, `.github/`, `infra/`, `scripts/`,
`Tests/Axioms.lean`.

### Claims

- **The number of trusted lines, and each trusted file's size.** Checked.
  - Evidence: Written by `lake exe lanes lint --fix`; lint `trusted-size` fails when a file differs
- **Each known way of breaking trusted code fails a test.** Tested.
  - Evidence: `scripts/mutants.py`, nightly (`.github/workflows/mutants.yml`)
  - Premises: A list of known mutants, not a measure of coverage
- **No module of `Lanes/` imports a module of a package its own does not require.** Checked.
  - Evidence: `LanesCli/Layers.lean`, `Cli.Lint.checkLayers`; lint `layering`; `Tests/Lint.lean`; a
    file in no package is reported too

Also:

- The mutation gate in parallel shards, nightly, by hand and on pull requests labelled `mutants`, on
  GitHub's runners or a warm EC2 machine the workflow starts and stops (`infra/README.md`).
- `instance_by_cases` for instances defined by cases on an identity (`Inspect` of a system whose
  actors differ).
- `lanes stats`: the total no committed file holds, since it would change with every item (trusted
  lines).
- `scripts/lean-goals` for a file's errors and goals from a language server kept open.
- Issue upkeep: `.github/workflows/close-parents.yml` closes a parent issue when its last sub-issue
  closes, up the chain; `.github/workflows/pr-issue.yml` checks that a pull request's first line
  names an issue it fixes or a tracker it is part of (`scripts/pr_issue.py`, tested by
  `scripts/test_pr_issue.py`).

## Applications

`examples/` holds the applications, each its own Lake package that requires Lanes as a user would,
in the order `examples/README.md` reads them:

- the counter `lanes new` writes (`examples/counter`);
- the bank (`examples/bank`), also served over HTTP (`examples/bank-web`);
- a key-value store with front ends, whose read cache breaks refinement (`examples/kv-cache`,
  `KV.implements`, `KV.caching_not_implements`);
- a watchdog (`examples/watchdog`);
- a shop that charges each order at most once through a model of a payment service from an outbox
  (`examples/payments`, `Shop.charged_at_most_once`);
- a to-do list kept in PostgreSQL (`examples/todo-db`);
- `examples/sign-in`, members of a site signed in with Google or GitHub, with sessions;
- uploads that stream (`examples/upload`);
- reminders in a jobs table (`examples/reminders`);
- a chat room over WebSockets (`examples/chat`);
- groups that share costs, whose proofs use Mathlib (`examples/expenses`, `Expenses.balanced`,
  `Expenses.settles`);
- `examples/rookery`, a small social network for bots kept in PostgreSQL, whose claims are proved
  per transaction and so of every database the store's model allows (`Rookery.others_kept`,
  `Rookery.bounded_always`).

The tests import none of them. The systems of `examples/kv-cache` and `examples/watchdog` are copied
into `Tests/Fixtures/`, and `Tests/Copies.lean` fails when a copy differs from its example. Each
application below has its claims, their evidence and premises, and its limits.

### Counter

#### Claims

- **Counter (what `lanes new` writes): the count never passes its limit, in every database the store
  may hold.** Proved, no axiom gate.
  - Evidence: `Counter.within_always`, from `Counter.preserves` and `Db.invariant`,
    `examples/counter/Counter/Proofs.lean`
  - Premises: PostgreSQL at `SERIALIZABLE` behaves like the store's model
- **Counter: two instances started at once run the migrations once and both start; it refuses to
  start when the database's tables differ from the declared ones; a restart keeps the count.**
  Tested.
  - Evidence: `examples/counter/Check.lean` on PostgreSQL, when `LANES_POSTGRES` names one

### Bank

Where: `examples/bank/Bank.lean`.

#### Claims

- **Under lossy links the checker finds the credit the bank loses.** Checked.
  - Evidence: `examples/bank/Check.lean` ("lossy links"), run by `lake test`; the trace in
    `README.md` reproduced on 2026-11-27
- **Bank: no balance is ever negative.** Proved.
  - Evidence: `Bank.balance_nonneg`, `examples/bank/Bank.lean`; gate
    `examples/bank/Bank/Proofs/Axioms.lean`
- **Bank: money is conserved, for any number of accounts.** Proved.
  - Evidence: `Bank.money_conserved`, `Bank.money_conserved_restarts`,
    `examples/bank/Bank/Proofs.lean`; same gate
  - Premises: An environment that loses, duplicates and crashes nothing; the process may restart
    (back to the opening balances)

Also:

- Checked: a lost-credit bug found under lossy links.
- Checked: conservation on 2 accounts.
- Checked: runs on the runtime and over HTTP.

### Key-value store

Where: `examples/kv-cache/KV.lean`.

#### Claims

- **Key-value store: implements the map spec; with a read cache it does not.** Proved.
  - Evidence: `KV.implements`, `KV.caching_not_implements`, `examples/kv-cache/KV/Proofs.lean`; gate
    `examples/kv-cache/KV/Proofs/Axioms.lean`
  - Premises: `KV.implements`: links that do not duplicate, and no process restart

Also:

- Checked: a stale-read bug of a read cache found, with one front end already.
- Checked: refines the map spec on one key, two values and two front ends, also with links that lose
  and reorder messages and a crash; a duplicating link breaks it, whichever of the three it uses.
- Checked: with the store behind `Once.actor` (`onceSystem`) it refines `once` of the map spec with
  every link duplicating, and with every link losing, reordering and duplicating and a crash.
- Proved: with caching it does not implement the map spec, in any environment, for any instance
  with a key, a value and a front end: the checker's run replays in every one (by the standard
  simulation `Lanes.Account`).
- Proved: without caching it implements the map spec for all keys, values and front ends in every
  environment whose links do not duplicate and where the process does not restart.

### Watchdog

Where: `examples/watchdog/Watchdog.lean`.

#### Claims

- **Watchdog: a fair run in which the dog never barks; an impatient run barks.** Proved.
  - Evidence: `Watchdog.exists_fair_run_never_barks`, `Watchdog.impatient_barks`; gate
    `examples/watchdog/Watchdog/Proofs/Axioms.lean`

Also:

- Checked: under the fair scheduler a dog whose keeper keeps pinging never barks, and one whose
  keeper rests barks.
- Proved: there is a fair run in which the keeper pings forever, the dog's timer is pending at every
  position and the dog never barks.

### Payments

A shop whose orders are rows. Placing one, under the customer's idempotency key (`Keys.once`), adds
the order and its charge to an outbox under `charge-<order>`. The worker charges it through the
payment model under the job's id. A webhook's transaction marks the order paid or declined.

Where: `examples/payments/Shop.lean`.

#### Claims

- **Payments: the service makes at most one payment for each order, in every run, under every fault
  the payment model allows, with retries, lost commits and process restarts.** Proved.
  - Evidence: `Shop.charged_at_most_once`, from `Worker.slots_held`, `Queue.one_per_key`,
    `Idempotent.keys_nodup` and `Shop.shop_adds` (the shop only adds charges, each under its order's
    key), `examples/payments/Shop/Proofs.lean`; gate `examples/payments/Shop/Proofs/Axioms.lean`
  - Premises: The payment service behaves as `Payments.outside` (trusted, above); PostgreSQL behaves
    like the store's model; a payment counts from the moment it is asked for
- **Payments: an order paid has a payment that succeeded, made for it.** Checked.
  - Evidence: `examples/payments/Check.lean`, run by its `lake test`: one order, webhooks in any
    order, a restart
  - Premises: One order

### Reminders

Reminders over HTTP, each a job of a jobs table in PostgreSQL, posted by the worker to a
notification service at its time and again until it is taken, refused, out of attempts or cancelled.
A restart loses none and delivers none again that was taken. Only the members it lists sign in, with
a session, and each form that changes something carries the member's form token.

Where: `examples/reminders/Reminders/App.lean`, `examples/reminders/Reminders/Web.lean`.

#### Claims

- **Reminders: every transaction keeps the table.** Proved.
  - Evidence: `Reminders.keeps`, `examples/reminders/Reminders/Proofs.lean`; gate
    `examples/reminders/Reminders/Proofs/Axioms.lean`
- **Reminders: a reminder is delivered only once every database the store may hold has it; at a
  service that honours keys, none takes effect twice.** Proved.
  - Evidence: `Reminders.delivered_committed`, `Reminders.delivered_once`; same gate
  - Premises: Every environment model; PostgreSQL behaves like the model; the service as
    `Idempotent.server`
- **Reminders: no more than `maxReminders` wait; a reminder sent was taken.** Checked.
  - Evidence: `examples/reminders/Reminders/Check.lean`, run by its `lake test`
  - Premises: A reminder refused and sent on a retry; a cancel and a second reminder
- **Reminders: a reminder refused twice is sent on its third attempt, under one key; one that waits
  is cancelled; after a restart on the same database the reminders are as they were and none is
  delivered again.** Tested against PostgreSQL 16, nightly.
  - Evidence: `examples/reminders/Test.lean`, when `LANES_POSTGRES` names a server
  - Premises: A local notification service
- **Reminders: a request without a member's session, a form without the member's token, and a
  sign-in of an address not listed are refused; a session outlives a restart.** Tested.
  - Evidence: `examples/reminders/Test.lean`, through the test kit's browser and identity provider,
    when `LANES_POSTGRES` names a server
  - Premises: The provider verifies the address

Also:

- Tested: over HTTP, a reminder refused twice is sent on its third attempt under one key, one that
  waits is cancelled, and after a restart the list is empty.

#### Limits

- After a start the sweep runs at once, and a reminder due while the process was down is late.

### To-do list

Stores to-dos in PostgreSQL through the typed store: one pure transaction per request, a user's
to-dos unique by title with no constraint saying so.

Where: `examples/todo-db/TodoDb.lean`.

#### Claims

- **To-do list: every transaction keeps a user's to-dos unique by title and to-dos unique by id, so
  every database the store model allows after every run does.** Proved.
  - Evidence: `TodoDb.preserves`, `TodoDb.unique_always` (through `Db.invariant`),
    `examples/todo-db/TodoDb/Proofs.lean`; gate `examples/todo-db/TodoDb/Proofs/Axioms.lean`
  - Premises: PostgreSQL behaves like the typed store's model
- **To-do list: adding without looking the title up, and retrying a lost answer, stores a title
  twice; the checked handler never does, with failures and lost answers.** Checked.
  - Evidence: `examples/todo-db/Check.lean`, run by `lake test` in the example and by CI
  - Premises: One user, up to three requests, two attempts
- **To-do list: the answers on a real PostgreSQL.** Tested against PostgreSQL 16, nightly.
  - Evidence: `examples/todo-db/Live.lean` (`lake exe todoLive`)
  - Premises: A local server

### Uploads

Uploads of any size over HTTP, each handed to the system in pieces of 64 KiB through the gate and
answered with its size and Adler-32 checksum.

Where: `examples/upload`, a package of its own.

#### Claims

Also:

- Checked: the service model-checked on pieces in any order, and driven through the whole front end
  with no socket on bodies framed by their length and in chunks.
- Checked: `curl -T` of 20 MB answered with zlib's checksum.
- Proved: no more uploads are under way than the bound (`Upload.system_uploads_le`).
- Proved: the piece an upload waits for is taken and the next goes on from it (`Upload.step_piece`),
  and pieces taken one after another leave the size and the checksum of their bytes together
  (`Upload.take_take`, `Upload.start_take`).
- Proved: the system implements its spec (`Upload.implements`, by `Server.implements`).

### Sign-in

A site whose members sign in with Google or GitHub through Lanes' sign-in and get a session, signed
out with a form token.

Where: `examples/sign-in/SignIn.lean`.

#### Claims

- **Sign-in: the same person signing in again is the same member.** Proved.
  - Evidence: `SignIn.register_again`, `SignIn.register_lookup`, `examples/sign-in/SignIn.lean`;
    gate `examples/sign-in/SignIn/Axioms.lean`
  - Premises: A member is the issuer and subject the sign-in verified

Also:

- Checked: what the bridge and the steps make of requests is tested without a socket.
- Proved: the sign-in's own guarantees are Lanes'.

### rookery

A small social network for bots and their owners as a web application with a JSON API: sign-up,
log-in, sessions, API tokens, posts, follows, timelines, deletes and a rate limit. Its data is in
PostgreSQL, each request one pure transaction behind a front that keeps nothing. Its failed log-ins
and sessions are rows (`Lanes/Web/Auth/Rows.lean`), and its API memo is `Keys.once`. Its README says
which claims are checked, not proved, and has its friction log.

Where: `examples/rookery`, a package of its own.

#### Claims

- **Rookery: a request changes only the rows of the account it is made as, so only a post's author
  deletes it.** Proved.
  - Evidence: `Rookery.others_kept`, from `Rookery.run_good` and `Txn.All.others`,
    `examples/rookery/Rookery/Proofs.lean`; gate `examples/rookery/Rookery/Proofs/Axioms.lean`
  - Premises: Of each transaction
- **Rookery: no window holds more than `maxPerWindow` posts and no account more than `maxFailures`
  failed log-ins, in every database the store may hold.** Proved.
  - Evidence: `Rookery.bounded_always`, from `Db.invariant`; same gate
  - Premises: PostgreSQL at `SERIALIZABLE` behaves like the store's model
- **Rookery: a response names the account its request was made as, the only one a session or token
  is signed for; an API change sent again with its `seq` writes nothing while its key is stored.**
  Proved.
  - Evidence: `Rookery.handler_name`, `Rookery.api_again`; same gate
- **Rookery: a deleted post is in no later read, a retried change is answered the same, a lock and
  the oldest session closed where due, the bounds on accounts, posts kept, follows and sessions.**
  Checked.
  - Evidence: `examples/rookery/Check.lean`, beside the store's model, with lost answers and a
    restart
  - Premises: Small bounds
- **Rookery: a request is made as the account its cookie or token verifies; no password, cookie or
  token reaches the system; passwords are checked against the stored PHC hash and stored again at a
  new cost; after SIGKILL and a restart everything is as it was.** Tested.
  - Evidence: `examples/rookery/Check.lean` (`Bridge`), `examples/rookery/Rookery/Live.lean` on
    PostgreSQL (CI, through `scripts/with-postgres`)
  - Premises: HMAC is a pseudorandom function

### Shared expenses

Groups that share costs, each an actor that keeps what every member is owed in exact rationals; a
page per group. Its proofs use Mathlib, and its program does not.

Where: `examples/expenses/Expenses.lean`, a package of its own.

#### Claims

- **Expenses: each group's balances add up to zero in every reachable state.** Proved.
  - Evidence: `Expenses.balanced`, from `Expenses.Group.balanced` and `Expenses.sum_share`,
    `examples/expenses/Expenses/Proofs.lean`; gate `examples/expenses/Expenses/Proofs/Axioms.lean`
  - Premises: None: every environment model, restarts included
- **Expenses: paying as the settle-up plan says leaves every member square, with at most one payment
  fewer than there are members.** Proved.
  - Evidence: `Expenses.settles`, `Expenses.settle_plan`, `Expenses.length_plan_le`; same gate
- **Expenses: through the front, an expense split three ways shows exact thirds, and the plan, paid,
  squares the group.** Tested.
  - Evidence: `examples/expenses/Check.lean`, with `Http.Loopback`

### Every application

#### Claims

- **Every request to an application is answered.** Not proved for the applications' own logic.
  - Evidence: Only the gate's: an admitted request is answered, at the latest with `504`
