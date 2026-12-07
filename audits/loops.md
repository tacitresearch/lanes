# Decisions in IO in the per-core loop and the PostgreSQL engine

Report for issue #887, at commit `d5193e7`. Nothing was changed, built or measured.

## Headline findings

- **Most of the per-core loop's decisions are inline.** `Lanes/Web/IO/Cores/Loop.lean` makes
  181 decisions: 32 pure, 134 inline, 15 mixed. The pure ones are the protocol
  (`Conn.step`, `Upgrade.step`), the gate, `Waiting`, `Streaming.ask` and `Channel.settle`. What a
  connection's line does between two of those calls (read rounds, write results, generations,
  deadlines, the stop) is decided in the shell.
- **The engine decides more in pure code, and still mostly inline.** `Lanes/Services/Postgres/IO/Engine.lean`
  makes 167 decisions: 41 pure, 118 inline, 8 mixed.
  `Lanes/Services/Postgres/EngineState.lean` holds 41 pure definitions and no theorem; none is
  tied to `Conn.run` or `Pool.run` by proof.
- **Three places write a proved machine's state by hand.** `bgLoopMain` clears `Pool.State.idle`
  and `waiting` itself at pool close (Engine.lean:808) and erases an idle connection itself when
  shedding (Engine.lean:874), where `Pool.Event.close` and `Pool.step` exist.
  `Core.halt` empties the gate's set by hand (Loop.lean:815).
- **The benchmark's database workloads do not run `bgLoopMain` on their hot path.** `lanes-db-read` and
  `lanes-db-write` drive `Wire` through `DbMCore` in `Lanes/Services/Postgres/IO/Core.lean`, on the
  HTTP core's thread. A prototype of the engine's loop is measured by them only if it changes
  `Wire.ready`, `Wire.run` and `Wire.submit`, or `DbMCore`. `Core.lean` was outside this audit's
  file list and is not inventoried.
- **One `turn` per loop cannot keep "read, then decide, then read" in one call.** `pump`
  (Loop.lean:469) and `Wire.ready` (Engine.lean:366) take up to 16 socket reads per wake and decide
  after each. A pure `turn` is entered once per read result, and each entry allocates a pair and
  an action list. That is the cost to measure first, with `lanes` and `lanes-db-read`.

## Method

- A decision is an `if`, `match`, `unless`, `when`, bounded `for` with `break`, `try … catch` arm,
  `<|>`, `getD` or comparison whose outcome changes what IO is performed or what state is written.
- **pure**: a pure function makes the decision and the shell calls it and performs each case.
- **inline**: the shell decides. A branch on what a system call gave (`Loop.broken`, `none`) is
  inline: it is a classification no pure function names.
- **mixed**: a pure function decides part and the shell adds a condition or picks its arguments
  by a condition of its own.
- A computed deadline or wait time is listed as inline ("computes"), since a `turn` would own it.
- Not listed: the shortcut `if bytes.isEmpty then b else bytes ++ b` (Loop.lean:288, 429), plain
  loops over a list with no exit, and bit decoding of a loop event (Loop.lean:897, Engine.lean:945).
- Line numbers are of the checkout. A row with several lines names every place the same decision
  is made.

## Inventory: the per-core loop

### `Lanes/Web/IO/Cores/Loop.lean`

| file:line | decision | who decides |
| --- | --- | --- |
| Loop.lean:161 | `push`: bytes already wait (`sent < out.size`): append and do not write | inline |
| Loop.lean:162 | `push`: half the buffer is sent: cut the sent prefix before appending | inline |
| Loop.lean:166 | `push`: the write gave `Loop.broken`: answer `none` | inline |
| Loop.lean:167 | `push`: the socket took all, or the rest waits | inline |
| Loop.lean:170 | `flush`: nothing waits: do not write | inline |
| Loop.lean:172 | `flush`: the write gave `Loop.broken` | inline |
| Loop.lean:174 | `flush`: all sent: empty the buffer | inline |
| Loop.lean:175 | `flush`: half sent: cut the prefix | inline |
| Loop.lean:180 | `take`: a socket past the array is `.free` | inline |
| Loop.lean:184 | `put`: grow the array to the socket's number | inline |
| Loop.lean:191 | `peerOf`: 4 bytes is IPv4, 16 is IPv6, else none (called at 648) | pure: `Lanes.Http.Cores.peerOf` (private, `Lanes/Web/IO/Cores/Loop.lean`; no theorem) |
| Loop.lean:203 | `publish`: write the in-flight count only if the core's index is in `shared.inflight` | inline |
| Loop.lean:213 | `perform`: one arm per `Gate.Act` (`respond`, `forward`, `arm`, `disarm`) | pure: `Lanes.Http.Gate.Pending.admit`, `receive`, `expire` (`Lanes/Web/Http/Gate.lean`) |
| Loop.lean:215 | `perform`: call the waiter if one still waits | pure: `Lanes.Http.Waiting.answer` (`Lanes/Web/Http/Waiting.lean`) |
| Loop.lean:216 | `perform`: `behind.forward` said no: remember `refused` | inline |
| Loop.lean:218 | `perform`: computes the deadline `now + requestTimeout_ms` and writes it to two refs | inline |
| Loop.lean:230 | `enterPrepared`: the next id, with the waiter on it | pure: `Lanes.Http.Waiting.wait` (`Lanes/Web/Http/Waiting.lean`) |
| Loop.lean:233 | `enterPrepared`: admit, refuse `503`, or answer what decoding gave | pure: `Lanes.Http.Gate.Pending.admit` (`Lanes/Web/Http/Gate.lean`) |
| Loop.lean:235 | `enterPrepared`: a refused forward queues `(id, busy)` as the gate's answer | inline |
| Loop.lean:256 | `protoAlone`: no protocol under this id: do nothing | inline |
| Loop.lean:257 | `protoAlone`: what the protocol does about the event | pure: `Lanes.Http.Upgrade.step` (field of `Upgrade`, `Lanes/Web/Http/Upgrade.lean`) |
| Loop.lean:258 | `protoAlone`: the protocol is broken if it was, or if the event is `.broken` | inline |
| Loop.lean:259 | `protoAlone`: drop the protocol when its socket is gone and it is closed, else keep it | mixed: `Upgrade.closed`; the shell adds `p.gone` |
| Loop.lean:263 | `protoAlone`: one arm per `Upgrade.Action`; `write` and `close` do nothing without a socket | pure: `Lanes.Http.Upgrade.step` |
| Loop.lean:270 | `protoBroken`: tell the protocol only if the line has one | inline |
| Loop.lean:272 | `protoBroken`: `readable := hungUp && !ended`, `closing := true`, buffer dropped | inline |
| Loop.lean:279 | `protoOnce`: the line has no protocol id: return | inline |
| Loop.lean:280 | `protoOnce`: no protocol under the id: return | inline |
| Loop.lean:282 | `protoOnce`: what the protocol does about the event | pure: `Lanes.Http.Upgrade.step` |
| Loop.lean:285 | `protoOnce`: the line closes if it was closing, or if the protocol is closed | mixed: `Upgrade.closed`; the shell adds `line.closing` |
| Loop.lean:287 | `protoOnce`: one arm per `Upgrade.Action` | pure: `Lanes.Http.Upgrade.step` |
| Loop.lean:292 | `protoOnce`: nothing to write: return | inline |
| Loop.lean:293 | `protoOnce`: the session cannot encrypt: the socket counts as broken | inline |
| Loop.lean:296 | `protoOnce`: the write broke: `protoBroken` | inline |
| Loop.lean:298, 439, 464 | when a write began to wait: `0` if all sent, `now` if none waited, else kept | inline |
| Loop.lean:304 | `protoIs`: a line with no protocol, or an unknown id, is `false` | inline |
| Loop.lean:313 | `protoStep`: at most two more rounds of `sent` | inline |
| Loop.lean:314 | `protoStep`: tell `sent` while switched, all sent, not closing and the protocol has unsent | mixed: `Upgrade.unsent`; the shell adds three conditions |
| Loop.lean:327 | `closeStream`: erase the stream only if it is tracked | inline |
| Loop.lean:329 | `closeStream`: publish and tell `onStreamClose` only if it was erased | inline |
| Loop.lean:331 | `closeStream`: `onStreamClose` is set | inline |
| Loop.lean:336 | `syncStream`: the line streams and is not closing | mixed: `Lanes.Http.Conn.isStreaming` (`Lanes/Web/Http/Conn.lean`); the shell adds `!line.closing` |
| Loop.lean:337 | `syncStream`: the head id is the remembered one, else the head of `conn.written` | inline |
| Loop.lean:338 | `syncStream`: no head id: leave the line | inline |
| Loop.lean:341 | `syncStream`: register the stream only when the id changed | inline |
| Loop.lean:347 | `syncStream`: a line that stopped streaming closes its stream | inline |
| Loop.lean:353 | `broke`: close the line's stream if it has one | inline |
| Loop.lean:354 | `broke`: a switched line goes to `protoBroken` | inline |
| Loop.lean:356 | `broke`: what the connection does about `.broken` | pure: `Lanes.Http.Conn.step` (`Lanes/Web/Http/Conn.lean`) |
| Loop.lean:358 | `broke`: one arm per `Streaming.Ask`; only `abort` is performed | pure: `Lanes.Http.Streaming.ask` (`Lanes/Web/Http/Streaming.lean`) |
| Loop.lean:359, 428 | `onAbort` is set | inline |
| Loop.lean:361 | `broke`: `readable := hungUp && !ended`, `closing := true` | inline |
| Loop.lean:379 | `step`: what the connection does about the event | pure: `Lanes.Http.Conn.step` |
| Loop.lean:380 | `step`: count a refusal when `conn.refused` went from none to some | inline |
| Loop.lean:389 | `step`: the action switches protocols: remember the rest and skip it | pure: `Lanes.Http.Streaming.switches` (`Lanes/Web/Http/Streaming.lean`) |
| Loop.lean:392 | `step`: one arm per `Streaming.Ask` | pure: `Lanes.Http.Streaming.ask` |
| Loop.lean:404 | `step`: the answer opens a protocol when the head wanted one and the status is `101` | mixed: `Upgrade.wants`; the shell adds `response.status == 101` |
| Loop.lean:415 | `step`: remember the head's id as the line's protocol if it may switch | pure: `Lanes.Http.Upgrade.wants` (field of `Upgrade`) |
| Loop.lean:418 | `step`: no `onPull`: answer `unpulled` | inline |
| Loop.lean:419 | `step`: `onPull` gave none: answer `unpulled` (`getD`) | inline |
| Loop.lean:424 | `step`: no `onPiece`: answer `untaken` | inline |
| Loop.lean:431 | `step`: nothing to write: keep the line as it is | inline |
| Loop.lean:434 | `step`: the session cannot encrypt: `broke` | inline |
| Loop.lean:437 | `step`: the write broke: `broke` | inline |
| Loop.lean:445 | `step`: adopt the protocol unless the line is closing | inline |
| Loop.lean:451 | `react`: tell `sent` while it is due, at most `sentRounds` times | pure: `Lanes.Http.Streaming.sentDue`, `sentRounds` (`Lanes/Web/Http/Streaming.lean`) |
| Loop.lean:458 | `emit`: the session has nothing to send | inline |
| Loop.lean:461 | `emit`: the write broke: `broke` | inline |
| Loop.lean:473 | `pump`: ask the protocol's state when the line is switched and has an id, else the connection | inline |
| Loop.lean:476 | `pump`: `wants` and `room` come from the protocol or from the connection | mixed: `Upgrade.wantsInput`, `Upgrade.room`, `Lanes.Http.Conn.wantsInput`, `Lanes.Http.Conn.room`; the shell picks which |
| Loop.lean:480 | `pump`: read while readable and (lingering, or not closing, all sent or switched, and wanted) | mixed: `wants` is pure; the shell adds five conditions. `Channel.Reading.step` writes it again by hand (its guard on `r.readable` and `want = 0`) |
| Loop.lean:482 | `pump`: after 16 rounds put the handle in `again` and stop | inline |
| Loop.lean:486 | `pump`: ask for 65,536 bytes when lingering, else `min room 65536` | inline |
| Loop.lean:488 | `pump`: read the socket in the clear when lingering, else through the session | inline |
| Loop.lean:489 | `pump`: write the session's pending bytes unless lingering | inline |
| Loop.lean:490 | `pump`: one arm per `Loop.Read` (`bytes`, `again`, `ended`, `broken`) | inline |
| Loop.lean:492 | `pump`: this read drained the socket: `readable := false` | mixed: `Lanes.Channel.drained` (`Lanes/Lib/Net/Channel.lean`); the shell passes `tls.isSome && !lingers` |
| Loop.lean:494 | `pump`: tell `received` unless lingering or no bytes | inline |
| Loop.lean:495, 501, 505 | `pump`: tell the protocol when switched, else the connection | inline |
| Loop.lean:500, 504 | `pump`: at the end or a break, tell it unless lingering | inline |
| Loop.lean:511 | `detach`: no protocol under the id | inline |
| Loop.lean:512 | `detach`: a closed protocol is erased, an open one is marked `gone` | pure: `Lanes.Http.Upgrade.closed` (field of `Upgrade`) |
| Loop.lean:517 | `detach`: tell `.broken` unless it was told | inline |
| Loop.lean:523 | `leave`: close the stream if the line had one | inline |
| Loop.lean:524 | `leave`: detach the protocol if the line had one | inline |
| Loop.lean:528 | `leave`: give the connection back to the shared count only with an own listener | mixed: `Lanes.Http.Conn.Count.leave` (`Lanes/Web/Http/Conn.lean`); the shell adds `listener.isSome` |
| Loop.lean:538 | `settle`: write the session's end when `Channel.settle` says `farewell` | pure: `Lanes.Channel.settle` (`Lanes/Lib/Net/Channel.lean`), through `settling` (533) |
| Loop.lean:541 | `settle`: keep, leave or linger, on a second call of `Channel.settle` | pure: `Lanes.Channel.settle` |
| Loop.lean:545 | `settle`: close the stream before lingering | inline |
| Loop.lean:548 | `settle`: computes `lingerUntil_ms := now + linger_ms` | inline |
| Loop.lean:550 | `settle`: after the linger's first read, leave if the peer ended, else keep | inline |
| Loop.lean:554 | `httpReady`: flush when writable and bytes wait | inline |
| Loop.lean:557 | `httpReady`: the flush broke: `broke` | inline |
| Loop.lean:559 | `httpReady`: `waiting_ms := 0` once all is sent | inline |
| Loop.lean:561 | `httpReady`: switched line or HTTP line | inline |
| Loop.lean:562 | `httpReady`: tell the protocol `sent` when all is sent and it has unsent | mixed: `Upgrade.unsent`; the shell adds `out.size ≤ sent` |
| Loop.lean:564 | `httpReady`: tell the connection `sent` when due | pure: `Lanes.Http.Streaming.sentDue` |
| Loop.lean:566 | `httpReady`: flag 1 sets `readable` | inline |
| Loop.lean:567 | `httpReady`: flag 4 sets `hungUp` | inline |
| Loop.lean:572 | `protoEvent`: no protocol under the id | inline |
| Loop.lean:573 | `protoEvent`: a `gone` protocol is told alone | inline |
| Loop.lean:574 | `protoEvent`: one arm per `Slot` | inline |
| Loop.lean:576 | `protoEvent`: another generation, another protocol or lingering: tell it alone | inline |
| Loop.lean:586 | `answer`: an answer to a protocol's request goes to `protoEvent` | inline |
| Loop.lean:587 | `answer`: one arm per `Slot` | inline |
| Loop.lean:589 | `answer`: another generation: drop the answer | inline |
| Loop.lean:591, 597, 599 | `answer`: a dropped `101` answer detaches its protocol | inline |
| Loop.lean:593 | `answer`: which `Conn.Event` the answer is | pure: `Lanes.Http.Streaming.Kind.event` (`Lanes/Web/Http/Streaming.lean`) |
| Loop.lean:615 | `offloadMetrics`: no offload when `offload_max == 0` | inline |
| Loop.lean:618 | `offloadMetrics`: one response per `Offload.Told` | inline |
| Loop.lean:628 | `submit`: no `arrive`: enter at once | inline |
| Loop.lean:631 | `submit`: this request has no work in IO: enter at once | pure: `ServerConfig.arrives` (a predicate of the configuration, `Lanes/Web/ServerConfig.lean`) |
| Loop.lean:633 | `submit`: one arm per `Offload.Act` | pure: `Lanes.Http.Offload.classify` (`Lanes/Web/Http/Offload.lean`) |
| Loop.lean:643 | `admitSocket`: a stopped core, or a loop that will not take the socket, closes it | inline |
| Loop.lean:653 | `admitSocket`: in the clear or over TLS | inline |
| Loop.lean:656 | `admitSocket`: no session could be made: close the socket | inline |
| Loop.lean:664 | `fed`: the feed ended: `feedEnded := true` | inline |
| Loop.lean:665 | `fed`: stop on `failed` or `ended` | inline |
| Loop.lean:671 | `acceptDirect`: at most `accepts_max` accepts a wake | inline |
| Loop.lean:672 | `acceptDirect`: stop when the core is stopped | inline |
| Loop.lean:674 | `acceptDirect`: nothing waits: stop | inline |
| Loop.lean:675 | `acceptDirect`: the accept failed: count it and stop. `Acceptor.next` decides the same for the acceptor thread and is not called here | inline |
| Loop.lean:678 | `acceptDirect`: take the connection or refuse and close it | pure: `Lanes.Http.Conn.Count.admit` (`Lanes/Web/Http/Conn.lean`) |
| Loop.lean:694 | `lost`: tell `.broken` only to a known protocol | inline |
| Loop.lean:698 | `received`: what the gate does about an answer | pure: `Lanes.Http.Gate.Pending.receive` |
| Loop.lean:706 | `expire`: what the gate does about a deadline | pure: `Lanes.Http.Gate.Pending.expire` |
| Loop.lean:708 | `expire`: the shell puts `.disarm id` before the gate's acts | mixed: `Gate.Pending.expire`; the shell adds an act |
| Loop.lean:712 | `drainStreamWakes`: the core has no wake queue | inline |
| Loop.lean:715 | `drainStreamWakes`: the stream is tracked | inline |
| Loop.lean:716 | `drainStreamWakes`: one arm per `Slot` | inline |
| Loop.lean:718 | `drainStreamWakes`: same generation, not closing, not lingering and streaming: wake and tell `.tick` | mixed: `Lanes.Http.Conn.isStreaming`, `Lanes.Http.Conn.wakeStream`; the shell adds three conditions |
| Loop.lean:730 | `land`: tell the waiter of a landed call if it still waits | pure: `Lanes.Http.Offload.finish` (`Lanes/Web/Http/Offload.lean`) |
| Loop.lean:736 | `expireCalls`: which calls are past their deadline | pure: `Lanes.TimerQueue.popDue` (`Lanes/Lib/TimerQueue.lean`) |
| Loop.lean:738 | `expireCalls`: cancel and tell `expired` if the call still waits | pure: `Lanes.Http.Offload.finish` |
| Loop.lean:749 | `drain`: stop when no work is queued | inline |
| Loop.lean:751 | `drain`: one arm per `Work` | inline |
| Loop.lean:759 | `ready`: the socket is the feed | inline |
| Loop.lean:760 | `ready`: the socket is the core's listener | inline |
| Loop.lean:761 | `ready`: the socket is the wake pipe | inline |
| Loop.lean:764 | `ready`: empty the wake pipe until `failed` or `ended` | inline |
| Loop.lean:766 | `ready`: a socket closed in this batch is skipped | inline |
| Loop.lean:767 | `ready`: one arm per `Slot` | inline |
| Loop.lean:776 | `replayAgain`: one arm per `Slot` | inline |
| Loop.lean:778 | `replayAgain`: replay only the same generation | inline |
| Loop.lean:790 | `halt`: close the own listener and mark the feed ended | inline |
| Loop.lean:794 | `halt`: one arm per `Slot` | inline |
| Loop.lean:796 | `halt`: only the same generation is told | inline |
| Loop.lean:797 | `halt`: a switched line is told `.stop` once; an HTTP line's protocol and connection both | inline |
| Loop.lean:805 | `halt`: a `gone` protocol is told `.stop` alone | inline |
| Loop.lean:808 | `halt`: every waiting call is dropped | pure: `Lanes.Http.Offload.drop` (`Lanes/Web/Http/Offload.lean`) |
| Loop.lean:814 | `halt`: every waiter is taken and answered `busy` | pure: `Lanes.Http.Waiting.drain` (`Lanes/Web/Http/Waiting.lean`) |
| Loop.lean:815 | `halt`: the gate's set, the deadlines and `deadlineAt` are emptied by hand | inline |
| Loop.lean:827 | `tick`: the server stops and the core has not halted: `halt` | inline |
| Loop.lean:830 | `tick`: one arm per `Slot` | inline |
| Loop.lean:832 | `tick`: another generation: skip | inline |
| Loop.lean:834 | `tick`: the linger is over: leave | inline |
| Loop.lean:835 | `tick`: a write waited `write_ms`: `broke` | inline |
| Loop.lean:837 | `tick`: switched line or HTTP line | inline |
| Loop.lean:838 | `tick`: the protocol's wake time has passed | mixed: `Upgrade.wakeAt`; the shell compares with `now` |
| Loop.lean:839 | `tick`: a lingering switched line's protocol is told alone | inline |
| Loop.lean:845 | `tick`: the connection's deadline or wake time has passed, and it does not linger | mixed: `Lanes.Http.Conn.earlier`, `deadline`, `wakeAt` (`Lanes/Web/Http/Conn.lean`); the shell compares and adds the linger |
| Loop.lean:853 | `tick`: a `gone` protocol whose wake time passed is told `.tick` | mixed: `Upgrade.wakeAt`; the shell adds `p.gone` and compares |
| Loop.lean:854 | `tick`: which gate deadlines are due | pure: `Lanes.TimerQueue.popDue` |
| Loop.lean:856 | `tick`: a popped deadline still stands if `deadlineAt` has the same time | inline |
| Loop.lean:860 | `tick`: accept again on the own listener | inline |
| Loop.lean:861 | `tick`: tick what stands behind unless stopped | inline |
| Loop.lean:867 | `clock`: no wall clock: advance the last reading by the monotonic time | inline |
| Loop.lean:874 | `clock`: a new second: recompute the date header (`Conn.httpDate`) | inline |
| Loop.lean:885 | `run`: `behind.wakeAt`, or the next tick (`getD`) | inline |
| Loop.lean:886 | `run`: the next gate deadline, or the next tick (`getD`) | inline |
| Loop.lean:888 | `run`: computes the wait: `0` when work remains, else the nearest of the three | inline |
| Loop.lean:902 | `run`: a tick is due | inline |
| Loop.lean:906 | `run`: computes `tickAt := now + tick_ms` | inline |
| Loop.lean:907 | `run`: leave the loop when stopped, the feed ended and no connection is held | inline |
| Loop.lean:920 | `start`: no loop: throw | inline |
| Loop.lean:922, 923, 925 | `start`: the loop will not take the feed, the wake pipe or the listener: throw | inline |
| Loop.lean:937 | `start`: `place.watch` marks the slot `.store` only if the loop took the socket | inline |
| Loop.lean:961 | `start`: with an own listener the feed counts as ended from the start | inline |
| Loop.lean:966 | `start`: on any failure close the loop and rethrow | inline |
| Loop.lean:977 | `thread`: the core started or did not | inline |
| Loop.lean:983 | `thread`: a core that did not start closes its listener | inline |

Counts: 32 pure, 134 inline, 15 mixed.

### `Lanes/Web/IO/Cores/Acceptor.lean`

| file:line | decision | who decides |
| --- | --- | --- |
| Acceptor.lean:47 | `accept`: `Loop.failed` is `.none`, `Loop.unaccepted` is `.failed`, else `.socket` | inline |
| Acceptor.lean:53 | `enter`: refuse, or hand to the core that holds the fewest | pure: `Lanes.Http.Acceptor.decide` (`Lanes/Web/Http/Accept.lean`) |
| Acceptor.lean:59 | `enter`: count the connection before giving it | pure: `Lanes.Http.Acceptor.offered` |
| Acceptor.lean:61 | `enter`: the pipe did not take it: count it back and refuse | pure: `Lanes.Http.Acceptor.settle` |
| Acceptor.lean:69 | `wake`: at most `accepts_max` accepts a wake | inline |
| Acceptor.lean:70 | `wake`: place, sleep or report | pure: `Lanes.Http.Acceptor.next` |
| Acceptor.lean:76 | `wake`: log a failed accept at most every 10 s | pure: `Lanes.Http.Acceptor.logs` |
| Acceptor.lean:89 | `run`: wait `0` when more may wait, else `tick_ms` | inline |
| Acceptor.lean:90 | `run`: leave when the server stops | inline |
| Acceptor.lean:101 | `openReusePortListeners`: no cores, or no `SO_REUSEPORT`: none | inline |
| Acceptor.lean:103 | `openReusePortListeners`: the first listener failed: none | inline |
| Acceptor.lean:108 | `openReusePortListeners`: a later one failed: close the opened ones, none | inline |

Counts: 5 pure, 7 inline, 0 mixed.

### `Lanes/Web/IO/Cores/Offload.lean`

| file:line | decision | who decides |
| --- | --- | --- |
| Offload.lean:48 | `JobQueue.new`: computes `max 1 cap` and `max 1 maxWorkers` | inline |
| Offload.lean:54 | `trySend`: a closed or full queue refuses | inline |
| Offload.lean:56 | `trySend`: spawn a thread when the queue outgrows the idle threads and fewer than `maxWorkers` run | inline |
| Offload.lean:59 | `trySend`: wake one idle thread when none is spawned | inline |
| Offload.lean:60 | `trySend`: perform the spawn or the wake only if accepted | inline |
| Offload.lean:68 | `recv`: an empty open queue waits | inline |
| Offload.lean:72 | `recv`: wake when a job is there or the queue closed | inline |
| Offload.lean:75 | `recv`: take from `front`, else reverse `back`, else none | inline |
| Offload.lean:96 | `worker`: no job: the thread ends | inline |
| Offload.lean:97 | `worker`: run the work unless the server stops, the deadline passed or it was cancelled | mixed: `Lanes.Http.Offload.runs` (`Lanes/Web/Http/Offload.lean`); the shell computes `waits` from the clock and the flag |
| Offload.lean:102 | `releaseWake`: the last holder closes the wake pipe | inline |
| Offload.lean:119 | `offloadCancellableWith`: take a place under the bound or tell `refused` | pure: `Lanes.Http.Offload.take` |
| Offload.lean:125 | `offloadCancellableWith`: computes `due_ms := now + timeout_ms` | inline |
| Offload.lean:128 | `offloadCancellableWith`: what the waiter is told of the outcome | pure: `Lanes.Http.Offload.Outcome.told` |
| Offload.lean:129 | `offloadCancellableWith`: the call's number, with its waiter in the pool | pure: `Lanes.Http.Offload.start` |
| Offload.lean:137 | job: the work's result as an outcome | pure: `Lanes.Http.Offload.outcome` |
| Offload.lean:147 | `offloadCancellableWith`: the queue refused: skip, forget the call, tell `refused` | inline |
| Offload.lean:155 | cancel hook: forget the call | pure: `Lanes.Http.Offload.finish` |

Counts: 5 pure, 12 inline, 1 mixed.

### `Lanes/Web/IO/Cores/Types.lean`

| file:line | decision | who decides |
| --- | --- | --- |
| Types.lean:36 | `Feed.held`: the connections a core holds | pure: `Lanes.Http.Acceptor.held` (`Lanes/Web/Http/Accept.lean`) |
| Types.lean:70 | `Shared.probe`: stopping when `phase != 0` | inline |
| Types.lean:77 | `count`: `config.cores`, or the CPUs when it is `0` | inline |
| Types.lean:82 | `Shared.wakeStream`: the core that owns the stream | pure: `Lanes.Http.Cores.coreOf` (`Lanes/Web/CoresTypes.lean`) |
| Types.lean:83 | `Shared.wakeStream`: wake only a core that has a queue and a wake function | inline |

Counts: 2 pure, 3 inline, 0 mixed.

### `Lanes/Web/IO/Cores/LogRing.lean`

| file:line | decision | who decides |
| --- | --- | --- |
| LogRing.lean:41 | `flushLoop`: an empty open ring waits | inline |
| LogRing.lean:44 | `flushLoop`: wake when a line is there or the ring closed | inline |
| LogRing.lean:47 | `flushLoop`: done when closed and empty (the `break` is at 52) | inline |
| LogRing.lean:56 | `start`: computes `max 1 cap` | inline |
| LogRing.lean:59 | `start`: no thread for the sink `.off` | inline |
| LogRing.lean:69 | `tryPush`: a closed or full ring drops the line and counts it | inline |
| LogRing.lean:72 | `tryPush`: wake the flusher only when the ring was empty | inline |
| LogRing.lean:80 | `sink`: `.off` stays `.off` | inline |
| LogRing.lean:92 | `stop`: join the thread if there is one | inline |

Counts: 0 pure, 9 inline, 0 mixed.

### `Lanes/Web/IO/Cores.lean`

| file:line | decision | who decides |
| --- | --- | --- |
| Cores.lean:40 | `reloadOnHangup`: the signal's wait failed: stop | inline |
| Cores.lean:42 | `reloadOnHangup`: a reload that fails is said on stderr | inline |
| Cores.lean:49 | `onHangup`: no SIGHUP on Windows | inline |
| Cores.lean:51 | `onHangup`: no reload given | inline |
| Cores.lean:65 | `serveDispatch`: the host is not an IP address: throw | pure: `Lanes.Ip.parse` (`Lanes/Lib/Net/Ip.lean`) |
| Cores.lean:73 | `closePipes`: skip a pipe that was not made | inline |
| Cores.lean:76 | `serveDispatch`: a pipe was not made: close the others and throw | inline |
| Cores.lean:87 | wake function: hold the pipe only while a holder remains | inline |
| Cores.lean:91 | `wakeStreamFn`: the core that owns the stream | pure: `Lanes.Http.Cores.coreOf` |
| Cores.lean:92 | `wakeStreamFn`: wake only a core that has a queue and a wake function | inline |
| Cores.lean:111 | `serveDispatch`: `setup` or `Ops.new` threw: release and rethrow | inline |
| Cores.lean:115 | `serveDispatch`: own listeners only with `reusePort` | inline |
| Cores.lean:116 | `serveDispatch`: own listeners only on IPv4 | inline |
| Cores.lean:125 | `serveDispatch`: computes the offload threads: `max 4 cores` when `offloadThreads == 0` | inline |
| Cores.lean:139 | `release`: let go of the wake pipes once | inline |
| Cores.lean:150 | `serveDispatch`: keep the first core's failure (`<|>`) | inline |
| Cores.lean:153 | `abortThreads`: close the feeds or not | inline |
| Cores.lean:170 | `reloadTls`: reload only with TLS configured | inline |
| Cores.lean:175 | drain: return if the server was stopped before a signal | inline |
| Cores.lean:179 | drain: the next phase and what to do | pure: `Lanes.Http.Shutdown.step` (`Lanes/Web/Http/Shutdown.lean`) |
| Cores.lean:182 | drain: one arm per `Shutdown.Action` | pure: `Lanes.Http.Shutdown.step` |
| Cores.lean:185 | drain: leave the loop at `.stopping` | mixed: `Shutdown.step` gives the phase; the shell decides the exit |
| Cores.lean:188 | `serveDispatch`: own listeners or an acceptor thread | inline |
| Cores.lean:192, 195 | `serveDispatch`: a core failed: stop the others and throw | inline |
| Cores.lean:197 | `serveDispatch`: listen on IPv4 or IPv6 | inline |
| Cores.lean:200 | `serveDispatch`: no listener, no loop or the loop will not take the listener: abort | inline |
| Cores.lean:201 | `serveDispatch`: which error to throw | inline |
| Cores.lean:204, 205 | `serveDispatch`: close what was opened | inline |

Counts: 4 pure, 23 inline, 1 mixed.

## Inventory: the PostgreSQL engine

The directory has no `Wire*` file. The namespace `Wire` is in `Engine.lean` (lines 171 to 426),
and its pure half in `Lanes/Services/Postgres/EngineState.lean`, which is not under `IO/`.

### `Lanes/Services/Postgres/IO/Engine.lean`

| file:line | decision | who decides |
| --- | --- | --- |
| Engine.lean:40 | `Env.io.file`: a file that cannot be read is none | inline |
| Engine.lean:44 | `Env.io.mode`: no metadata: none | inline |
| Engine.lean:48 | `Env.io.mode`: on Windows the mode is made from the file's type | inline |
| Engine.lean:49 | `Env.io.mode`: `stat(2)` gave a mode | inline |
| Engine.lean:50 | `Env.io.mode`: else world-readable | inline |
| Engine.lean:53 | `Client.fromEnv`: settings, or throw | pure: `Lanes.Postgres.Settings.read` (`Lanes/Services/Postgres/Settings.lean`) |
| Engine.lean:58 | `Client.named`: named or not, or throw | pure: `Lanes.Postgres.Settings.named` |
| Engine.lean:72 | `Budget.new`: computes `max 1 cap` | inline |
| Engine.lean:76 | `Budget.tryAcquire`: a slot, or a shed request and a queued wake | pure: `Lanes.Postgres.BudgetState.tryAcquire` (`Lanes/Services/Postgres/EngineState.lean`) |
| Engine.lean:79 | `Budget.release`: whom to wake | pure: `Lanes.Postgres.BudgetState.release` |
| Engine.lean:83 | `Budget.takeShed`: claim a shed request | pure: `Lanes.Postgres.BudgetState.takeShed` |
| Engine.lean:109 | `spawnLookups`: computes `max 100 every_ms` | inline |
| Engine.lean:112 | `spawnLookups`: sleep in 20 ms steps until the interval or `done` | inline |
| Engine.lean:115 | `spawnLookups`: `done`: end the thread | inline |
| Engine.lean:117 | `spawnLookups`: keep the last address when a lookup finds none | pure: `Lanes.Dial.resolved` (`Lanes/Lib/Net/Dial.lean`) |
| Engine.lean:121 | `acquireResolver`: share a resolver that exists | pure: `Lanes.Postgres.ResolverMap.lookupAndInc` (`Lanes/Services/Postgres/EngineState.lean`) |
| Engine.lean:125 | `acquireResolver`: another thread made one first: stop and join ours | pure: `Lanes.Postgres.ResolverMap.insertOrInc` |
| Engine.lean:133 | `releaseResolver`: the last user stops and joins the thread | pure: `Lanes.Postgres.ResolverMap.decAndCheckLast` |
| Engine.lean:148 | `HostBook.acquire`: one entry a host | inline |
| Engine.lean:149 | `HostBook.acquire`: a literal address needs no resolver | pure: `Lanes.Postgres.literalAddress?` (`Lanes/Services/Postgres/EngineState.lean`) |
| Engine.lean:161 | `HostBook.resolve`: a host with no entry is tried as a literal | mixed: `literalAddress?`; the shell falls back to it |
| Engine.lean:179 | `startCancel`: the connect failed: none | inline |
| Engine.lean:180 | `startCancel`: the loop will not take the socket: close, none | inline |
| Engine.lean:188 | `Cancel.step`: hang-up: close | inline |
| Engine.lean:191 | `Cancel.step`: writable: flush | inline |
| Engine.lean:192 | `Cancel.step`: the flush broke: close | inline |
| Engine.lean:194 | `Cancel.step`: all sent: close | inline |
| Engine.lean:204 | `shutSocket`: close once | mixed: `Lanes.Postgres.Wire.markClosed` writes the state; the shell guards on `line.closed` |
| Engine.lean:209 | `writeRaw`: a closed line, or no bytes: nothing | inline |
| Engine.lean:212 | `writeRaw`: not connected yet: buffer and do not write | inline |
| Engine.lean:213 | `writeRaw`: the write broke: none | inline |
| Engine.lean:218 | `write`: encrypt in phase `.up`, raw otherwise (`Dial.route` is not asked) | inline |
| Engine.lean:220 | `write`: the session cannot encrypt: none | inline |
| Engine.lean:226 | `startTlsSession`: no trusted certificates: error | inline |
| Engine.lean:227 | `startTlsSession`: the server's name, or the target's host (`getD`) | inline |
| Engine.lean:228 | `startTlsSession`: check the chain only, unless `verify-full` | inline |
| Engine.lean:231 | `startTlsSession`: the session could not start: error | inline |
| Engine.lean:237 | `shake`: the handshake's bytes cannot be written: `phase := .failed`, tell `insecure` | inline |
| Engine.lean:239 | `shake`: the phase after a handshake step | pure: `Lanes.Dial.shaken`, `Lanes.Dial.Shake.of` (`Lanes/Lib/Net/Dial.lean`) |
| Engine.lean:240 | `shake`: one arm per `Dial.Phase` | pure: `Lanes.Dial.shaken` |
| Engine.lean:242 | `shake`: the certificate or ALPN cannot be read: `phase := .failed`, tell `insecure` | inline |
| Engine.lean:247 | `shake`: what a failed handshake tells the connection | pure: `Lanes.Postgres.Wire.classifyShake` (`Lanes/Services/Postgres/EngineState.lean`) |
| Engine.lean:256 | `dialPlan`: no target left: none | inline |
| Engine.lean:260 | `dialPlan`: the host has no address: next target | inline |
| Engine.lean:262 | `dialPlan`: the connect failed: next target | inline |
| Engine.lean:263 | `dialPlan`: the loop will not take the socket: close, next target | inline |
| Engine.lean:266 | `dialPlan`: no random bytes: close, next target | inline |
| Engine.lean:284 | `run`: one arm per `Conn.Action` | pure: `Lanes.Postgres.Conn.step` (`Lanes/Services/Postgres/Conn.lean`), through `Lanes.Postgres.Wire.stepConn` |
| Engine.lean:286 | `run`: a write that broke tells the connection `.broken` | inline |
| Engine.lean:293 | `run`: opened at once, or probe the server's state first | pure: `Lanes.Postgres.Wire.stepOpened` (`Lanes/Services/Postgres/EngineState.lean`) |
| Engine.lean:298 | `run`: a reply opens the line, is delivered, or sends the line to the next target | pure: `Lanes.Postgres.Wire.stepReply` |
| Engine.lean:309 | `run`: a stop message that cannot be written is skipped | inline |
| Engine.lean:311, 342 | `run`: the redial found a target, or the line failed | inline |
| Engine.lean:315, 346 | `run`: after a redial the actions still queued are dropped (`todo := nextActs`) | inline |
| Engine.lean:322 | `run`: the phase after asking for TLS | pure: `Lanes.Dial.begin` (`Lanes/Lib/Net/Dial.lean`) |
| Engine.lean:323 | `run`: a session was made: shake; none: tell `insecure` | inline |
| Engine.lean:329 | `run`: tell the connection what the handshake said, if anything | inline |
| Engine.lean:336 | `run`: closed, failed, or redial the next target | pure: `Lanes.Postgres.Wire.stepClose` (`Lanes/Services/Postgres/EngineState.lean`) |
| Engine.lean:374 | `ready`: flush when writable and not closed; the line counts as connected | inline |
| Engine.lean:377 | `ready`: the flush broke: tell `.broken` | inline |
| Engine.lean:382 | `ready`: read only when the readable flag is set | inline |
| Engine.lean:385 | `ready`: stop reading a closed line | inline |
| Engine.lean:386 | `ready`: after `readRoundsMax` rounds stop and say `hitCap` | inline |
| Engine.lean:388 | `ready`: handshake, connection, session or drop, and whether a session exists | mixed: `Lanes.Dial.route` (`Lanes/Lib/Net/Dial.lean`); the shell adds `line.session` |
| Engine.lean:390 | `ready`: handshake read: one arm per `Loop.Read` | inline |
| Engine.lean:392 | `ready`: the session refuses the bytes: `phase := .failed`, tell `insecure` | inline |
| Engine.lean:396 | `ready`: tell the connection what the handshake said, if anything | inline |
| Engine.lean:406 | `ready`: read through the session only on route `.session` | mixed: `Lanes.Dial.route`; the shell picks the session |
| Engine.lean:407 | `ready`: ask for `min room 65536` bytes | mixed: `Lanes.Postgres.Conn.room` (`Lanes/Services/Postgres/Conn.lean`); the shell caps it |
| Engine.lean:409 | `ready`: the session's pending bytes cannot be written: tell `.broken`, stop | inline |
| Engine.lean:414 | `ready`: data read: one arm per `Loop.Read` | inline |
| Engine.lean:416 | `ready`: tell `received` unless no bytes | inline |
| Engine.lean:419 | `ready`: this read drained the socket: stop | pure: `Lanes.Channel.drained` (`Lanes/Lib/Net/Channel.lean`) |
| Engine.lean:518 | `awaitPromise`: a dropped promise gives the fallback | inline |
| Engine.lean:535 | `fireCancel`: the connection has a backend key | pure: `Lanes.Postgres.Conn.cancelBytes` (`Lanes/Services/Postgres/Conn.lean`) |
| Engine.lean:536 | `fireCancel`: the cancel socket started | inline |
| Engine.lean:553 | session handle: only a standalone session closes itself | inline |
| Engine.lean:554 | session handle: close once | inline |
| Engine.lean:560 | `releaseBudget`: release only a held slot | inline |
| Engine.lean:567, 579, 770, 957 | a request in flight on a dropped session is answered `unknown` | inline |
| Engine.lean:570 | `handlePoolSignalsWith`: replies to deliver, died, opened | pure: `Lanes.Postgres.BgStateOf.applyPoolSignals` (`Lanes/Services/Postgres/EngineState.lean`) |
| Engine.lean:580 | `handlePoolSignalsWith`: a dead line that was open is checked in unusable, else the open `failed` | inline |
| Engine.lean:586, 615 | no pool under the id: return | inline |
| Engine.lean:587 | `dialPoolConn`: a closed pool's open has `failed` | inline |
| Engine.lean:589 | `dialPoolConn`: a slot of the budget, or defer the open | pure: `Lanes.Postgres.BudgetState.tryAcquire` |
| Engine.lean:590 | `dialPoolConn`: no target can start: release the slot, `failed` | inline |
| Engine.lean:599 | `dialPoolConn`: write the new connection into the pool's entry, or into the stale copy | inline |
| Engine.lean:610 | `dialPoolConn`: `deferredOpens + 1`, written by hand | inline |
| Engine.lean:617 | `poolStep`: what the pool does about the event | pure: `Lanes.Pool.step` (`Lanes/Lib/Pool.lean`) |
| Engine.lean:620 | `poolStep`: one arm per `Pool.Action` | pure: `Lanes.Pool.step` |
| Engine.lean:623 | `poolStep`: the client still waits, and the connection has a session | mixed: `Lanes.Postgres.BgStateOf.takePoolWaiter`; each arm picks a `checkin` event in the shell (625, 630, 633, 636) |
| Engine.lean:638 | `poolStep`: the refused client still waits | pure: `Lanes.Postgres.BgStateOf.takeRefusedWaiter` |
| Engine.lean:641, 810, 878 | the pool has the connection and a session: stop and drop it | pure: `Lanes.Postgres.BgStateOf.takePoolConn` |
| Engine.lean:646 | `handleStandaloneSignals`: opened, replies, notifications, ended | pure: `Lanes.Postgres.BgStateOf.applyStandaloneSignals` |
| Engine.lean:655 | `handleStandaloneSignals`: which promises of an ended session are resolved, and the hosts released | mixed: `applyStandaloneSignals` gives the session; the shell reads its fields (659, 662, 663) |
| Engine.lean:665, 710 | no listener under the id: shut the socket, return | inline |
| Engine.lean:670 | `handleListenSignals`: one arm per `Wire.Signal`; the listener's fold of signals is in IO | inline |
| Engine.lean:678 | `handleListenSignals`: payloads and loss among the signals of the `LISTEN` | pure: `Lanes.Postgres.classifyListenSubmitSigs` (`Lanes/Services/Postgres/EngineState.lean`) |
| Engine.lean:682 | `handleListenSignals`: subscribed, updated, failed or ignored | pure: `Lanes.Postgres.BgListenPhaseOf.onReply` |
| Engine.lean:691 | `handleListenSignals`: the phase after a notification | pure: `Lanes.Postgres.BgListenPhaseOf.onNotified` |
| Engine.lean:694 | `handleListenSignals`: lost: shut and go idle until `now + retry_ms`; else keep the line | inline |
| Engine.lean:700, 706 | `handleListenSignals`: write the phase only if the listener is still there | inline |
| Engine.lean:712 | `startListenerDial`: no target can start: idle until `now + retry_ms` | inline |
| Engine.lean:724 | `processCmd`: one arm per `BgCmd` | inline |
| Engine.lean:726 | `.connect`: no target can start: answer the error, release the hosts | inline |
| Engine.lean:738 | `.exec`: no session: refuse `notReady` | inline |
| Engine.lean:741 | `.exec`: a closed or unopened line: refuse `notReady` | inline |
| Engine.lean:747, 783 | write back only if the entry is still there | inline |
| Engine.lean:750, 757, 883, 890 | a pooled session's signals go to the pool's handler, else the standalone one | inline |
| Engine.lean:754, 764 | `.tell`, `.cancel`: only a known session | inline |
| Engine.lean:762 | `.nextNotify`: a buffered notification, none for a closed line, or wait | pure: `Lanes.Postgres.BgStateOf.popNotification` |
| Engine.lean:766 | `.closeSession`: take the session if it is there | inline |
| Engine.lean:771 | `.closeSession`: a waiting notification reader is answered none | inline |
| Engine.lean:772 | `.closeSession`: release the hosts of a standalone session | inline |
| Engine.lean:778 | `.poolCheckout`: no pool: `unavailable` | inline |
| Engine.lean:779 | `.poolCheckout`: a closed pool: `unavailable` | inline |
| Engine.lean:781 | `.poolCheckout`: computes `due := now + deadline_ms` | inline |
| Engine.lean:789 | `.poolCheckin`: no pool: return | inline |
| Engine.lean:790 | `.poolCheckin`: reusable unless the pool is closed, the connection is not reusable, or a shed is asked | mixed: `Lanes.Postgres.Conn.reusable`, `BudgetState.takeShed`; the shell orders them and adds `pool.closed` |
| Engine.lean:798 | `.poolWake`: how many deferred opens to start | pure: `Lanes.Postgres.BgStateOf.takeDeferredOpens` |
| Engine.lean:801 | `.poolClose`: mark closed, clear waiters and deferred opens, by hand | inline |
| Engine.lean:808 | `.poolClose`: `Pool.State.idle` and `waiting` are emptied by hand; `Pool.Event.close` is not told | inline |
| Engine.lean:812 | `.poolClose`: the connections left (`getD []`) | inline |
| Engine.lean:815 | `.poolClose`: a connection still opening is dropped | inline |
| Engine.lean:827 | `.removeListener`: take the listener if it is there | inline |
| Engine.lean:828, 860, 960 | one arm per listener phase: a phase with a line, or idle | inline |
| Engine.lean:838 | `handleSocket`: one arm per `BgOwner`, or an unknown socket | inline |
| Engine.lean:841 | `handleSocket`: the cancel is still there | inline |
| Engine.lean:842 | `handleSocket`: the cancel goes on or is done | inline |
| Engine.lean:846, 853, 859 | `handleSocket`: the owner is still there | inline |
| Engine.lean:848, 855, 863 | `handleSocket`: read again later when the cap was hit and the line is open | inline |
| Engine.lean:852 | `handleSocket`: the pool's connection has a session | inline |
| Engine.lean:869 | `tickAll`: which cancel sockets timed out | pure: `Lanes.Postgres.BgStateOf.dueCancels` |
| Engine.lean:871 | `tickAll`: which waiting checkouts are past their deadline | pure: `Lanes.Postgres.BgStateOf.duePoolWaiters` |
| Engine.lean:873 | `tickAll`: shed an idle connection when a shed is asked | pure: `Lanes.Postgres.BudgetState.takeShed` |
| Engine.lean:874 | `tickAll`: erase the connection from `Pool.State.idle` by hand | inline |
| Engine.lean:880 | `tickAll`: which sessions are past their deadline, and what to do | pure: `Lanes.Postgres.BgStateOf.dueSessionTimeouts` |
| Engine.lean:884 | `tickAll`: a dial past its deadline is signalled `#[.failed none]` by the shell; `Conn.step`'s actions are dropped | inline |
| Engine.lean:887 | `tickAll`: the session is still there | inline |
| Engine.lean:888 | `tickAll`: cancel the request in flight | pure: `Lanes.Postgres.BgStateOf.dueSessionTimeouts` |
| Engine.lean:896 | `tickAll`: one arm per `ListenerTickAction` | pure: `Lanes.Postgres.BgListenPhaseOf.tick` |
| Engine.lean:917, 921 | loop: commands or sockets to read again reset the idle clock | inline |
| Engine.lean:919, 925 | loop: leave when stopping | inline |
| Engine.lean:926 | loop: the thread may park | pure: `Lanes.Postgres.BgStateOf.canPark` |
| Engine.lean:928 | loop: start the idle clock, or park after `bgParkIdle_ms` | inline |
| Engine.lean:934 | loop: park only if the inbox is still empty | inline |
| Engine.lean:939 | loop: how long to wait | pure: `Lanes.Postgres.BgStateOf.nextTimeoutMs` |
| Engine.lean:941 | loop: at most 50 ms while idle | inline |
| Engine.lean:947 | loop: the wake pipe, or a socket | inline |
| Engine.lean:949 | loop: empty the wake pipe | inline |
| Engine.lean:958 | teardown: a connect still waiting is answered an error | inline |
| Engine.lean:972, 984 | `bgSend`, `releaseBgLoop`: start the thread if none runs | inline |
| Engine.lean:980 | `releaseBgLoop`: the last user shuts the loop down | pure: `Lanes.Postgres.BgManagerOf.release` (`Lanes/Services/Postgres/EngineState.lean`) |
| Engine.lean:997 | `acquireBgLoop`: share the runtime (`refs + 1` by hand) or make one | inline |
| Engine.lean:1003, 1005, 1010 | `acquireBgLoop`: no loop, no pipe, or the loop will not take the pipe: throw | inline |
| Engine.lean:1020 | `loadTrusted`: no certificates with `sslmode=disable` | inline |
| Engine.lean:1025 | `connect`: the certificates cannot be loaded: error | inline |
| Engine.lean:1033 | `connect`: a failed connect releases the loop | inline |
| Engine.lean:1069, 1089 | `ensureBg`, `checkout`: a closed pool: none, `unavailable` | inline |
| Engine.lean:1070 | `ensureBg`: already registered | inline |
| Engine.lean:1075 | `ensureBg`: closed, or registered meanwhile: ours is a duplicate | inline |
| Engine.lean:1082 | `ensureBg`: release a duplicate, register a fresh one | inline |
| Engine.lean:1090, 1093 | `checkout`: no loop: `unavailable` | inline |
| Engine.lean:1099 | `checkin`: only a registered pool | inline |
| Engine.lean:1104 | `withSession`: a refusal, or the work and then the checkin | inline |
| Engine.lean:1114 | `Pool.close`: only a registered pool | inline |
| Engine.lean:1138 | `BgListenerHandle.stop`: stop once | inline |

Counts: 41 pure, 118 inline, 8 mixed.

Not decisions, and so not rows: `Wire.tell` (354) calls `Wire.stepConn` and `Wire.submit` (360)
calls `Wire.submitStep`, each with no branch of its own.

### `Lanes/Services/Postgres/EngineState.lean`

The file runs no IO: it is `@[expose] public section` of pure definitions. It makes no decision
in IO. Counts: 0 pure, 0 inline, 0 mixed.

What it holds, and where the engine calls it:

| pure function (namespace `Lanes.Postgres`) | line | called at |
| --- | --- | --- |
| `clampWaitMs`, `readRoundsMax`, `bgParkIdle_ms` | 26, 31, 37 | `nextTimeoutMs`; Engine.lean:386; Engine.lean:931 |
| `literalAddress?` | 46 | Engine.lean:149, 163 |
| `BudgetState.tryAcquire`, `release`, `takeShed` | 67, 79, 87 | Engine.lean:76, 79, 83 |
| `ResolverMap.lookupAndInc`, `insertOrInc`, `decAndCheckLast` | 101, 107, 116 | Engine.lean:121, 126, 133 |
| `Wire.Cancel.timedOut` | 141 | `dueCancels` |
| `Wire.markClosed`, `Wire.startLine` | 181, 184 | Engine.lean:206, 269 |
| `Wire.stepConn`, `Wire.submitStep` | 194, 200 | Engine.lean:289, 330, 354, 360 |
| `Wire.stepOpened`, `Wire.stepReply`, `Wire.stepClose` | 207, 221, 244 | Engine.lean:293, 298, 336 |
| `Wire.classifyShake`, `Wire.allowedTimeoutMs` | 250, 258 | Engine.lean:247; `dueSessionTimeouts`, `nextTimeoutMs`, `BgListenPhaseOf.tick` |
| `BgListenPhaseOf.withLine`, `onReply`, `onNotified`, `tick` | 306, 363, 380, 395 | Engine.lean:704, 682, 691, 896 |
| `BgManagerOf.release` | 344 | Engine.lean:980 |
| `classifyListenSubmitSigs` | 413 | Engine.lean:678 |
| `BgStateOf.applyPoolSignals`, `applyStandaloneSignals` | 443, 490 | Engine.lean:570, 646 |
| `BgStateOf.takePoolWaiter`, `takeRefusedWaiter`, `takePoolConn` | 549, 566, 582 | Engine.lean:623, 638, 641 |
| `BgStateOf.popNotification`, `takeDeferredOpens` | 600, 620 | Engine.lean:762, 798 |
| `BgStateOf.dueCancels`, `duePoolWaiters`, `dueSessionTimeouts` | 635, 648, 653 | Engine.lean:869, 871, 880 |
| `BgStateOf.nextTimeoutMs`, `canPark` | 670, 700 | Engine.lean:939, 926 |

- No theorem names any of them. `LanesTests/Postgres.lean` tests them, and `TRUSTED.md` lists the
  file with "Formal invariants over arbitrary interleavings" under "Not tested".

### Totals

| file | pure | inline | mixed |
| --- | ---: | ---: | ---: |
| `Lanes/Web/IO/Cores/Loop.lean` | 32 | 134 | 15 |
| `Lanes/Web/IO/Cores/Acceptor.lean` | 5 | 7 | 0 |
| `Lanes/Web/IO/Cores/Offload.lean` | 5 | 12 | 1 |
| `Lanes/Web/IO/Cores/Types.lean` | 2 | 3 | 0 |
| `Lanes/Web/IO/Cores/LogRing.lean` | 0 | 9 | 0 |
| `Lanes/Web/IO/Cores.lean` | 4 | 23 | 1 |
| `Lanes/Services/Postgres/IO/Engine.lean` | 41 | 118 | 8 |
| `Lanes/Services/Postgres/EngineState.lean` | 0 | 0 | 0 |

A row is one decision, made at one or more lines. The counts are of rows.

## What the inline decisions are

Grouped, so a `turn` can be sized against them.

- **What a system call gave.** A write that broke, a read's four cases, a connect that failed, a
  session that cannot encrypt. About a third of the inline rows of both loops. Each is a seam with
  no named classifier. In a `turn` each is an event constructor.
- **Routing an event to its owner.** `Slot`, `BgOwner`, `Work`, `BgCmd`, the generation check
  (`line.use == gen`, six places in `Loop.lean`: 576, 589, 718, 778, 796, 832), "is it still there" lookups. In a `turn` this
  is the top `match`.
- **Line bookkeeping between pure steps.** `readable`, `hungUp`, `ended`, `closing`,
  `waiting_ms`, `lingerUntil_ms`, `streamId`, `switched`; the read-round cap; the write timeout.
  `Channel.Reading` and `Channel.Ending` model these and nothing ties them to the code.
- **Time.** Deadlines computed (`now + …`), the wait before `Loop.wait`, whether a tick is due,
  whether a popped deadline still stands.
- **Start and stop.** `start`, `thread`, `serveDispatch`, `acquireBgLoop`, `halt`, the teardown
  of `bgLoopMain`. These run once and are not the hot path.
- **Queues under a mutex.** `JobQueue.trySend` and `recv`, `LogRing.tryPush`, the inbox of
  `BgGate`. They are shared between threads, so they cannot be fields of one core's `State`.

## Sketch: the per-core loop as one `turn`

Signatures only. The names are proposals.

```lean
namespace Lanes.Http.Cores

/-- Who waits for a request's answer, as data. Today it is a closure (`Response → BaseIO Unit`). -/
inductive Waiter where
  | conn (who : Who)
  | front (who : Who)
  | outside (ticket : Nat)

/-- Today's `Line` less its closure `front`, its `Tls.Session` and its bytes. -/
structure Turn.Line where
  conn : Conn
  use : Nat
  tls : Bool
  farewell : Bool
  /-- Bytes the shell holds that the socket has not taken. -/
  unsent : Nat
  waiting_ms : Nat
  readable : Bool
  hungUp : Bool
  ended : Bool
  closing : Bool
  lingerUntil_ms : Option Nat
  heads : Streaming.Heads
  switched : Bool
  proto : Option ReqId
  streamId : Option ReqId
  peer : Option Ip.Addr

inductive Turn.Slot where
  | free
  | http (line : Turn.Line)
  | store

structure State (up : Upgrade) where
  slots : Array Turn.Slot
  active : Std.HashMap UInt32 Nat
  streams : Std.HashMap ReqId ConnHandle
  protos : Std.HashMap ReqId (Proto up.State)
  waiting : Waiting Waiter
  pending : Gate.Pending
  deadlines : TimerQueue ReqId
  deadlineAt : Std.HashMap ReqId Nat
  calls : Offload.Pool Nat
  callDeadlines : TimerQueue Nat
  again : Array ConnHandle
  held : Nat
  uses : Nat
  feedEnded : Bool
  stopped : Bool
  now_ms : Nat
  wall_ms : Nat
  date : Nat × Option String
  tickAt_ms : Nat

inductive Event (α : Type) where
  | clock (mono_ms : Nat) (wall_ms : Option Nat)
  | ready (socket : UInt32) (flags : UInt64)
  | fed (socket : Option UInt32)
  | accepted (got : Acceptor.Accepted) (admitted : Bool)
  | watched (socket : UInt32) (added : Bool) (peer : ByteArray) (session : Option Bool)
  | read (handle : ConnHandle) (got : Loop.Read)
  | wrote (handle : ConnHandle) (unsent : Option Nat)
  | arrive (request : Request) (waiter : Waiter)
  | answer (who : Who) (response : Response)
  | gate (answer : ReqId × Response)
  | refused (id : ReqId)
  | push (id : ReqId) (payload : Upgrade.Push)
  | lost (id : ReqId)
  | landed (call : Nat)
  | streamWake (id : ReqId)
  | pulled (who : Who) (response : Option Response)
  | behind (busy : Bool) (wakeAt_ms : Option Nat)
  | stop

inductive Action (α : Type) where
  | watch (socket : UInt32)
  | read (handle : ConnHandle) (want : Nat) (clear : Bool)
  | write (handle : ConnHandle) (bytes : ByteArray)
  | flush (handle : ConnHandle)
  | farewell (handle : ConnHandle)
  | shutdown (socket : UInt32)
  | close (socket : UInt32) (own : Bool)
  | front (who : Who) (request : Request)
  | observe (who : Who) (request : Request)
  | forward (id : ReqId) (x : α)
  | cancel (id : ReqId)
  | respond (waiter : Waiter) (response : Response)
  | deliver (id : ReqId) (index : Nat) (message : Upgrade.Incoming)
  | pull (who : Who) (head : Request) (headId : ReqId) (index : Nat) (after : Option String)
  | piece (who : Who) (head : Request) (headId : ReqId) (index : Nat) (data : ByteArray) (last : Bool)
  | abort (headId : ReqId)
  | streamClosed (headId : ReqId)
  | cancelCall (call : Nat)
  | count (what : Counted)
  | publish (inflight : Nat)
  | behindTick
  | behindStop
  | wait (ms : Nat)
  | leave

def turn {α : Type} [DecidableEq α] (up : Upgrade) (config : ServerConfig) (conn : Conn.Config)
    (gate : GateConfig) (decode : ReqId → Request → Except Response α) :
    State up → Event α → State up × List (Action α)

/-- The projections the existing theorems are stated over. -/
def State.gateList {up : Upgrade} : State up → List ReqId
def State.acceptorCore {up : Upgrade} : State up → Acceptor.Core
def State.offloadWorld {up : Upgrade} : State up → Offload.World
def Turn.Line.reading : Turn.Line → Channel.Reading
def Turn.Line.ending : Turn.Line → Channel.Ending

end Lanes.Http.Cores
```

What stays in the shell:

- The bytes not yet taken by a socket (`out`, `sent`), the `Tls.Session`, and the event buffer of
  `Loop.wait`. `push` and `flush` keep their buffer rules and report `wrote` with the count left.
  The state then holds `unsent : Nat`, which is what `Channel.Ending` already models.
- The callbacks: `Line.front`, the waiters, `onPull`, `onPiece`, `onAbort`, `onStreamClose`,
  `behind`. The state holds a `Waiter` or an id; the shell keeps the table from id to closure.
  This is needed for a `State` that can be compared and model-checked.
- The shared counters and queues: `Shared.reuseConns`, `Shared.offloaded`, `JobQueue`,
  `streamWakes`, `landed`. The shell reads them and tells the result (`accepted … admitted`,
  `landed`, `streamWake`).

Three choices the sketch leaves open:

- **One read per turn, or a read loop in the shell.** `pump` decides after each read whether to
  read again. Either each read is an event (up to 16 turns a wake), or the action is
  `read handle want rounds` and the shell loops, feeding each result to a second, smaller pure
  function. The first is simpler to prove. The second allocates less.
- **`List Action` or a builder.** A list is what `Conn.step` and `Gate.Pending` return now.
- **`Conn.step`'s actions.** `turn` would call `Conn.step` and translate its actions through
  `Streaming.ask`, as `step` does at Loop.lean:392. `Conn.run_*` then hold of `Turn.Line.conn` by
  a short lemma: every change to it in `turn` is `Conn.step` or `Conn.wakeStream`.

### Existing machines, and what they become

| machine | path | state | inputs | outputs | theorems | in the new `turn` |
| --- | --- | --- | --- | --- | --- | --- |
| `Gate.Pending` | `Lanes/Web/Http/Gate.lean` | `Std.TreeSet ReqId` | `admit config id decoded`, `receive (id, response)`, `expire id` | the set and `List E` through `Gate.Effects` (`Gate.Act`: `respond`, `forward`, `arm`, `disarm`) | `Gate.admit_bounded`, `receive_bounded`, `expire_bounded`, `admit_arrive`, `receive_absent`, `admit_refused` on the list (`Lanes/Web/Http/Gate.lean`); `Gate.Pending.admit_holds`, `receive_holds`, `expire_holds`, `Holds.size_le` (`Lanes/Web/Http/GateSound.lean`) | the field `pending`; `Gate.Act` maps to `Action`. The `disarm` the shell adds at Loop.lean:708 moves into `Gate.Pending.expire` or into `turn` |
| `Waiting` | `Lanes/Web/Http/Waiting.lean` | `next : Nat`, `waiters : Std.HashMap Nat R` | `wait waiter`, `answer id`, `drain` | the id, the waiter, or all waiters | `Waiting.exec_handed`, `exec_handed_nodup`, `exec_waiting`, `exec_answered`, `exec_drain`, over the fold `Waiting.exec` | the field `waiting`, with `R := Waiter`. `turn`'s uses are a run of `Waiting.exec` |
| `Acceptor` (pure) | `Lanes/Web/Http/Accept.lean` | `Acceptor.World`: a list of `Acceptor.Core` (`dealt`, `left`, `seen`, `offered`, `piped`, `serving`, `stopped`) and `stopped` | `Acceptor.Event`: `offer`, `answer`, `read`, `take`, `close`, `stop`, `halt` | the next world. The functions the thread calls: `decide`, `offered`, `settle`, `next`, `logs`, `held` | `fewest_spec`, `place_fewest`, `place_room`, `place_some`, `decide_refuse`, `decide_hand`, `place_balanced`, `step_sound`, `start_sound`, `run_sound` (`Lanes/Web/Http/AcceptSound.lean`) | a projection. One core's `take`, `close` and `halt` are `turn`'s `fed`, `close` and `stop`: `State.acceptorCore` gives `left` and `serving`. The acceptor thread's own turn is a second, small machine |
| `Offload` (pure) | `Lanes/Web/Http/Offload.lean` | `Offload.Pool α` (`next`, `flying`); `Offload.World` (`pool`, `running`, `queued`, `started`, `landed`, `stopped` and six counters) | `Offload.Event`: `arrive`, `begin`, `done`, `land`, `expire`, `stop` | the next world. The functions that run: `take`, `runs`, `start`, `finish`, `drop`, `outcome`, `Outcome.told`, `classify` | `take_isSome`, `finish_start`, `finish_lookup`, `classify_enter`, `runs_iff`, `World.sound_start`, `sound_step`, `sound_run`, `step_stopsEntry`, `begin_waits` (`Lanes/Web/Http/OffloadSound.lean`) | `Offload.Pool` is the field `calls`. `Offload.World` is a projection of the core's `State` together with the shared `JobQueue`, which stays outside: `queued` and `started` are the queue's, not the core's |
| `Conn.step` (HTTP) | `Lanes/Web/Http/Conn.lean` | `Conn` | `Conn.Event` (ten constructors), `now_ms`, `Conn.Config` | `Conn × List Conn.Action` | `Conn.run_writes`, `run_submits`, `run_buffer`, `run_slots`, `run_handed`, `run_remembers` and the `step_*` lemmas (`Lanes/Web/Http/ConnSound.lean`) | a part: `Turn.Line.conn`, stepped only by `turn` |
| `Streaming` | `Lanes/Web/Http/Streaming.lean` | `Streaming.Heads` | `ask heads action`, `switches wants action`, `sentDue`, `Kind.event` | `Streaming.Ask`, a `Conn.Event` | `Heads.lookup_enter`, `ask_pull`, `ask_piece`, `ask_abort`, `ask_begin`, `ask_submit`, `event_*`, `sentDue_taken`, `sentDue_of`, `switches_switch`, `switches_some` (`Lanes/Web/Http/StreamingSound.lean`) | called by `turn` as it is |
| `Channel` | `Lanes/Lib/Net/Channel.lean` | `Channel.Reading` (`tls`, `socket`, `held`, `plain`, `readable`, `given`, `sent`); `Channel.Ending` (`tls`, `closing`, `unsent`, `broken`, `ended`, `farewell`, `lingering`, `closed` and counters) | `ReadEvent`: `arrive`, `read`; `EndEvent`: `write`, `alert`, `close`, `take`, `broken`, `peerEnds`, `settle`, `expire` | the next world. The functions that run: `next`, `classify` (in `Lanes/Lib/Net/IO/Channel.lean`), `drained`, `settle` (in both loops) | `drained_tls`, `drained_iff`, `next_give`, `next_failed`, `next_socket`, `classify_ended`, `classify_retry_iff`, `settle_farewell`, `settle_clear`, `settle_ready`, `Reading.sound_step`, `Reading.sound_run`, `Ending.sound_step`, `Ending.sound_run` (`Lanes/Lib/Net/ChannelSound.lean`) | projections of `Turn.Line` and of the PostgreSQL line: `Reading` from `readable`, `tls` and counts; `Ending` from `closing`, `unsent`, `ended`, `farewell`, `lingerUntil_ms` |
| `TimerQueue` | `Lanes/Lib/TimerQueue.lean` | a binary heap in an array | `push`, `pop?`, `popDue now` | due entries | `WellFormed.push`, `WellFormed.pop?`, `pop?_min`, `popDue_spec`, `perm_push`, `perm_pop?` | the fields `deadlines` and `callDeadlines` |
| `Conn.Count` | `Lanes/Web/Http/Conn.lean` | `count : Nat` | `admit connections_max`, `leave` | taken or not | `Count.admit_le`, `Count.admit_iff` (`Lanes/Web/Http/ConnSound.lean`) | stays outside: the cores share it |

## Sketch: the PostgreSQL engine as `turn`s

Three shells run `Wire`: `bgLoopMain` (Engine.lean:522), `DbMCore`
(`Lanes/Services/Postgres/IO/Core.lean`) and the listener inside `bgLoopMain`. So there are two
levels: one line's turn, which all three share, and each owner's turn.

```lean
namespace Lanes.Postgres.Wire

/-- What the socket and the TLS session gave. -/
inductive Got where
  | writable
  | flushed (unsent : Option Nat)
  | wrote (unsent : Option Nat)
  | read (got : Loop.Read) (hungUp : Bool)
  | fed (accepted : Except String Unit)
  | shook (step : Dial.Shake) (error : Option String)
  | peer (read : Except String (Option ByteArray × ByteArray))
  | session (made : Except String Unit)
  | dialed (started : Option (UInt32 × ByteArray × String))
  | submit (request : Request) (now_ms : Nat)
  | tell (event : Conn.Event)
  | deadline (now_ms : Nat)

/-- What the shell is to do. -/
inductive Perform where
  | write (bytes : ByteArray) (sealed : Bool)
  | flush
  | read (want : Nat) (route : Dial.Route)
  | feed (raw : ByteArray)
  | handshake
  | readPeer
  | startTls (host : String)
  | dial (want : TargetSessionAttrs) (target : Target)
  | close
  | again
  | signal (s : Signal)
  | submitted (number : Nat)

/-- A line with no session in it: the shell keeps the `Tls.Session` and the unsent bytes. -/
abbrev Line := LineOf Unit

def turn (client : Client.Config) : Line → Got → Line × List Perform

/-- `Line.conn` after any run of turns is `Conn.run` of the events the turns told. -/
def told : Line → Got → List Conn.Event
def Line.dialing : Line → Dial.Dialing

end Lanes.Postgres.Wire

namespace Lanes.Postgres.Bg

inductive Event where
  | connect (ticket : Nat) (cfg : Client.Config)
  | exec (sid : Nat) (request : Request) (ticket : Nat)
  | tell (sid : Nat) (event : Conn.Event) (ticket : Nat)
  | nextNotify (sid : Nat) (ticket : Nat)
  | cancel (sid : Nat)
  | closeSession (sid : Nat) (ticket : Nat)
  | registerPool (pid : Nat) (cfg : Client.Config) (policy : Lanes.Pool.Config)
  | poolCheckout (pid : Nat) (deadline_ms : Nat) (ticket : Nat)
  | poolCheckin (pid connId : Nat) (shed : Bool)
  | poolWake (pid : Nat)
  | poolClose (pid : Nat) (ticket : Nat)
  | addListener (lid : Nat) (spec : ListenTiming)
  | removeListener (lid : Nat) (ticket : Nat)
  | socket (socket : UInt32) (got : Wire.Got)
  | budget (pid : Nat) (acquired : Bool)
  | tick (now_ms : Nat)
  | shutdown

inductive Action where
  | wire (socket : UInt32) (perform : Wire.Perform)
  | acquireBudget (pid : Nat)
  | releaseBudget (pid : Nat)
  | resolve (ticket : Nat) (answer : Answer)
  | heard (lid : Nat) (payload : String)
  | listening (lid : Nat)
  | failure (lid : Nat) (why : Option String)
  | releaseHosts (owner : BgOwner)
  | wait (ms : UInt32)
  | park

/-- `BgStateOf` with its promise and reference parameters set to ticket numbers, and each pool's
`Lanes.Pool.State` held in it, not behind an `IO.Ref`. -/
structure State where
  nextId : Nat
  sockets : Std.HashMap UInt32 BgOwner
  sessions : Std.HashMap Nat Session
  pools : Std.HashMap Nat Pool
  listeners : Std.HashMap Nat Listener
  cancels : Std.HashMap Nat Wire.Cancel
  moreReadable : Array (UInt32 × UInt64)
  stopping : Bool

def turn : State → Event → State × List Action

/-- Each pool's history is a run of `Lanes.Pool.step`. -/
def State.pool : State → Nat → Option Lanes.Pool.State

end Lanes.Postgres.Bg
```

### Existing machines, and what they become

| machine | path | state | inputs | outputs | theorems | in the new `turn` |
| --- | --- | --- | --- | --- | --- | --- |
| `Conn.step` (PostgreSQL) | `Lanes/Services/Postgres/Conn.lean` | `Conn` (`phase`, `status`, `queue`, `buffer`, `pos`, prepared statements) | `Conn.Event`: `received`, `ended`, `broken`, `submit`, `secured`, `insecure`, `stop` | `Conn × List Conn.Action`: `send`, `query`, `startTls`, `opened`, `reply`, `notified`, `close` | `Conn.run_fifo`, `run_prepared`, `run_grows`, `run_named`, `run_queue`, `run_kept`, `run_beforeTls`, `run_bound`, `step_committed`, `step_query`, `step_room`, `step_buffer`, `step_startTls`, `step_secured`, `step_lost`, `encode_wire` (`Lanes/Services/Postgres/ConnSound.lean`) | a part: `Line.conn`. `Wire.turn` tells it the events of `Wire.told`, so `Conn.run_*` hold of a line by `Model.Refines.of_map` with the projection `Line → Conn` |
| `Wire.stepConn` | `Lanes/Services/Postgres/EngineState.lean` | `LineOf S` | `Conn.Event` | `LineOf S × List Conn.Action` | none | the one place `Wire.turn` changes `Line.conn`. It already takes `conn` out of the line before `Conn.step` (lines 195 to 198) |
| `Wire.stepOpened`, `stepReply`, `stepClose`, `classifyShake`, `submitStep`, `startLine` | `Lanes/Services/Postgres/EngineState.lean` | `LineOf S` | an action of `Conn.step`, or a request | the line and `ReplyDecision`, `CloseDecision`, `Signal`, more actions | none | arms of `Wire.turn`. `Wire.run`'s loop over actions (Engine.lean:279) becomes a pure fold that stops at the first `Perform` whose result it needs |
| `Dial` | `Lanes/Lib/Net/Dial.lean` | `Dial.Phase`; `Dial.Dialing` (`phase`, `asked`, `secured`, `insecure`, `clearAfter`, `shook`); `Dial.Lookups` | `DialEvent`: `ask made`, `read`, `shake s`; `Lookup` | the next world. The functions that run: `begin`, `shaken`, `Shake.of`, `route`, `resolved` | `resolved_found`, `resolved_none`, `Lookups.latest_run`, `route_shaking`, `shaken_up`, `Dialing.sound_step`, `Dialing.sound_run` (`Lanes/Lib/Net/DialSound.lean`) | a projection: `Line.dialing` from `phase` and ghost counts of `secured` and `insecure`. The three `phase := .failed` written in IO (Engine.lean:238, 244, 400) become arms of `Wire.turn` on `Got.wrote none`, `Got.peer (.error _)` and `Got.fed (.error _)` |
| `Channel` | `Lanes/Lib/Net/Channel.lean` | as above | as above | as above | as above | `Channel.drained` is called by `Wire.turn` on `Got.read`. `Reading` is a projection of the line |
| `Pool.step` | `Lanes/Lib/Pool.lean` | `Pool.State` (`idle`, `busy`, `opening`, `waiting`, `closed`) | `Pool.Event`: `checkout`, `opened`, `failed`, `checkin`, `expire`, `close` | `Pool.State × List Pool.Action`: `connect`, `give`, `refuse`, `close` | `Pool.step_size`, `run_size`, `step_waiting`, `run_waiting`, `step_out`, `run_out`, `never_again`, `step_closed`, `close_closed`, `closed_quiet` | a part of `Bg.State` and of `DbMCore`'s state. The two hand writes (Engine.lean:808, 874) become `Pool.Event.close` and a new event for shedding an idle connection, or `Pool.run_*` say nothing of a pool after either |
| `BgStateOf` and its helpers | `Lanes/Services/Postgres/EngineState.lean` | `BgStateOf` (five maps, `moreReadable`, `stopping`), generic over eleven types | signals of a line, ids | step records (`PoolSignalStep`, `StandaloneSignalStep`), lists of due ids | none | the body of `Bg.turn`. The eleven type parameters go once promises are tickets |
| `BgListenPhaseOf` | `Lanes/Services/Postgres/EngineState.lean` | `idle`, `connecting`, `subscribing`, `active` (with `Listen.Probe`) | `onReply`, `onNotified`, `tick` | `ListenReplyOutcome`, `ListenerTickAction` | none here. `Listen.Probe.follow_quiet` is about `Probe.wake`, which `tick` calls | a part of `Bg.State`. The listener's fold of signals (Engine.lean:669 to 693) moves into `Bg.turn` |
| `BudgetState` | `Lanes/Services/Postgres/EngineState.lean` | `openCount`, `wantShed`, `waiters` | `tryAcquire`, `release`, `takeShed` | a `Bool` or the waiters to wake | none | stays outside: the cores and `BgLoop` share it under a mutex. `turn` asks through `Action.acquireBudget` and is told `Event.budget` |

## Performance risks

None of this was measured. Each risk names the workload that would show it.

### State updated in place today

Per-core loop. Every reference but `shared`'s is made on the core's thread
(`Lanes/Web/IO/Cores/Loop.lean`, lines 101 to 156).

| reference | type | declared | updated at | how |
| --- | --- | --- | --- | --- |
| `slots` | `IO.Ref (Array Slot)` | Loop.lean:120 | `take` 179, `put` 183 | `modifyGet` with `swapAt!`: the `Line` leaves the array, so it is not shared while stepped |
| `active` | `IO.Ref (Std.HashMap UInt32 Nat)` | Loop.lean:122 | 521, 647 | `modify` insert and erase |
| `streams` | `IO.Ref (Std.HashMap ReqId ConnHandle)` | Loop.lean:124 | 327, 342 | `modifyGet`, `modify` |
| `closedBatch` | `IO.Ref (Std.HashSet UInt32)` | Loop.lean:126 | 522, 891 | `modify`, `set` |
| `protos` | `IO.Ref (Std.HashMap ReqId (Proto up.State))` | Loop.lean:128 | 256, 260, 280, 283, 405, 513, 516 | `modifyGet fun m => (m[id]?, m.erase id)` takes the protocol out before `up.step`, so its buffers are not shared |
| `waiting` | `IO.Ref (Waiting (Response → BaseIO Unit))` | Loop.lean:129 | 215, 230, 814 | `modifyGet` with `Waiting.wait`, `answer`, `drain` |
| `pending` | `IO.Ref Gate.Pending` | Loop.lean:130 | 231, 697, 705, 815 | `modifyGet` with `Gate.Pending.*` |
| `deadlines` | `IO.Ref (TimerQueue ReqId)` | Loop.lean:132 | 220, 816, 854 | `modify` push, `modifyGet` `popDue` |
| `deadlineAt` | `IO.Ref (Std.HashMap ReqId Nat)` | Loop.lean:133 | 219, 222, 817, 856 | `modify`, `modifyGet` |
| `held`, `uses`, `dealt`, `left` | `IO.Ref Nat` | Loop.lean:115, 116, 134, 137 | 526, 527, 642, 646, 680 | `modify`, `modifyGet` |
| `work` | `IO.Ref (Array Work)` | Loop.lean:138 | 200, 748, 944 to 947 | `modify` push; `modifyGet fun w => (w, #[])` takes the batch |
| `again` | `IO.Ref (Array ConnHandle)` | Loop.lean:140 | 483, 883 | the same |
| `now_ms`, `wall_ms`, `date` | `IO.Ref Nat`, `IO.Ref (Nat × Option String)` | Loop.lean:141 to 143 | 866, 873, 875 | `set` |
| `stopped`, `feedEnded` | `IO.Ref Bool` | Loop.lean:136, 144 | 664, 789, 792 | `set` |
| `calls` | `IO.Ref (Offload.Pool OffloadWaiter)` | Loop.lean:148 | Loop.lean 731, 739, 809; Offload.lean 130, 150, 156 | `get` then `set`: the pool is shared while `Offload.finish` filters it, so its list is rebuilt |
| `callDeadlines` | `IO.Ref (TimerQueue Nat)` | Loop.lean:150 | Loop.lean 736, 810; Offload.lean 131 | `modify`, `modifyGet` |
| `landed` | `IO.Ref (Array Nat)` | Loop.lean:152 | Loop.lean 728; Offload.lean 138 (an offload thread) | `modifyGet`, `modify`; shared between threads |
| `holders` | `IO.Ref Nat` | Loop.lean:156 | Offload.lean 102, 132; Cores.lean 87 | `modifyGet`; shared between threads |
| `Shared.phase`, `offloaded`, `reuseConns`, `inflight[i]`, `streamWakes[i]` | `IO.Ref Nat`, `IO.Ref Conn.Count`, `IO.Ref (Array ReqId)` | Types.lean:41 to 57 | Loop.lean 207, 529, 678, 713; Offload.lean 118, 141, 145; Types.lean 84 | shared between threads |
| `Acceptor.logged_ms`, `Feed.dealt`, `Feed.left` | `IO.Ref (Option Nat)`, `IO.Ref Nat` | Acceptor.lean:34; Types.lean:28, 30 | Acceptor.lean 60, 63, 77 | `set` |

Inside a `Line`, without a reference:

- `Line.out : ByteArray` is taken out of the line before each write
  (`let out := line.out; let line := { line with out := .empty }`, Loop.lean:294, 459, 555), so
  `push` appends to it in place.
- `step` (Loop.lean:374) and `broke` (Loop.lean:355) destructure the `Line` by pattern, so `conn`
  is the only reference when `Conn.step` appends to `conn.buffer`.
- `run` keeps the event buffer in a local (`events`, Loop.lean:879, 889) and gives it back to
  `Loop.wait` each round.

PostgreSQL engine.

| reference | type | declared | updated at | how |
| --- | --- | --- | --- | --- |
| `BgRuntime.stRef` | `IO.Ref BgState` (five hash maps, one array) | Engine.lean:506 | 530, 533, 538, 570, 598, 610, 623, 638, 641, 646, 672, 699, 705, 715, 718, 731, 746, 762, 766, 775, 782, 798, 801, 810, 816, 823, 827, 836, 843, 844, 849, 856, 864, 869, 878, 895, 920 | `modify` and `modifyGet` with a record update of one field |
| `BgPoolOf.stateRef` (`Pool.state`) | `IO.Ref Lanes.Pool.State` | EngineState.lean:291; Engine.lean:1048 | 616, 808, 874 | `modifyGet` |
| `BgSessionOf.connRef` (`Session.conn`) | `IO.Ref Conn` | EngineState.lean:276; Engine.lean:445 | 566, 572, 578, 583, 597, 627, 648, 651, 658, 730, 742, 756, 769, 819 | `set` of a snapshot before a promise resolves |
| `SharedResolver.address`, `done` | `IO.Ref (Option ByteArray)`, `IO.Ref Bool` | Engine.lean:94, 95 | 117, 128, 134 | `modify`, `set`; shared with the lookup thread |
| `ResolverTable` | `IO.Ref (ResolverMap SharedResolver)` | Engine.lean:98 | 121, 125, 133 | `modifyGet` |
| `ListenSpec.failure` | `IO.Ref (Option String)` | Engine.lean:440 | 684, 696, 714, 903 | `set` |
| `Budget.mu` | `Std.Mutex (BudgetState (BaseIO Unit))` | Engine.lean:67 | 76, 79, 83, 86 | under the mutex; shared by every core and `BgLoop` |
| `BgRuntime.gate` | `Std.Mutex BgGate` | Engine.lean:507 | 915, 932, 965, 969, 981 | under the mutex |
| `bgManager` | `Std.Mutex BgManager` | Engine.lean:515 | 980, 994 | under the mutex |
| `Pool.closed`, `Pool.bg`, `BgListenerHandle.stopped`, `closedRef` | `IO.Ref Bool`, `Std.Mutex (Option PoolRuntime)` | Engine.lean:1051, 1052, 1127, 542 | 554, 1074, 1111, 1112, 1138 | `set`, `modifyGet` |

Inside a line, without a reference:

- `Wire.stepConn` (`Lanes/Services/Postgres/EngineState.lean`, lines 194 to 198) empties
  `line.conn` before `Conn.step`, so the connection's buffer is not shared through the line.
- `writeRaw` (Engine.lean:210) and `ready` (Engine.lean:375) take `line.out` out before the write.
- `bgLoopMain` reads a session with `(← stRef.get).sessions[sid]?` (Engine.lean:738, 754, 846,
  853) and steps `bs.line` while the map still holds it. The line, its `Conn` and the `Conn`'s
  buffer are shared during `Wire.ready`, so `Conn.receive`'s append copies the buffer. `DbMCore`
  does not: `takeLine` erases the line from the map first
  (`Lanes/Services/Postgres/IO/Core.lean`, line 350).

### What a pure `turn` could copy

1. **The slot array and the maps, if `turn` keeps the old state alive.** A `turn` that reads
   `st.slots[i]` and later writes `{ st with slots := st.slots.set i … }` holds two references to
   the array while it steps the line, and copies it: one copy of an array as long as the highest
   socket number, per event. The same holds for `active`, `streams`, `protos`,
   `waiting.waiters`, `deadlineAt` (hash maps) and the two heaps. `turn` must take each field out
   by pattern and swap the slot out, as `take` does. AGENTS.md, "Lean conventions", states both
   rules. Workload: `lanes` and `lanes-par` at `CONNS="64 256 1024"`; server CPU µs a request
   grows with connections if the array is copied.
2. **The pair `State × List Action`.** The shell must write
   `ref.modifyGet fun s => let (s, acts) := turn s e; (acts, s)`. A shell that binds the pair and
   uses `.1` and `.2` keeps the old state alive across the performing of the actions.
   Workload: the same.
3. **The connection's read buffer.** `Conn.receive` (`Lanes/Web/Http/Conn.lean`, line 754)
   appends to `conn.buffer`. It is in place only while the `Conn` has one reference. A `Turn.Line`
   read from the array and not swapped out makes every read copy the buffer.
   Workload: `lanes` for small requests; no workload in `bench/` sends large bodies or pipelines,
   so the copy of a large buffer is not covered.
4. **The protocol's state.** `protoOnce`'s comment (Loop.lean:274) says taking the `Proto` out
   of the map removed a quadratic copy of frame buffers. A `turn` must keep that. No workload in
   `bench/` opens a WebSocket: not covered.
5. **An action list per turn.** Today `Conn.step` returns a list and the shell performs it at
   once. A `turn` adds one more list of `Action` per event, a `Waiter` or `Who` per request in
   place of a closure, and, with one read per turn, a turn per read. A hello-world request in
   the clear is one readiness event, one short read (`Channel.drained` ends the loop) and one
   write: three turns where one call of `httpReady` runs now. Over TLS a further read finds the
   session empty. Workload: `lanes` at 1 and 64
   connections, server CPU µs a request (39.7 µs at 64 connections in the last run
   `bench/README.md` records, on a 2-vCPU machine); `bench/profile.sh callgrind lanes 16 5` for instructions a request.
6. **Closures become table lookups.** A waiter is called directly today (Loop.lean:215). With
   `Waiter` as data the shell looks the closure up by id, or matches on the `Waiter`.
   Workload: `lanes-handler`, which is the gate and the router with nothing sent to PostgreSQL.
7. **`Wire.run`'s signals.** `Wire.run` returns `Array Signal` and its owners fold it. A
   `Wire.turn` returning `List Perform` that carries the signals costs the same allocation, plus
   one turn per write result if `Got.wrote` is an event. A read transaction is two round trips:
   two writes and at least two reads. Workload: `lanes-db-read` and `lanes-db-write`, server
   CPU µs a request, at 1, 16 and 64 connections.
8. **`BgState` as one record.** `{ st with sessions := st.sessions.insert … }` inside `modify`
   is in place only if the compiler reuses `st`. Reading the session with `get` first, as the
   loop does now, defeats it for the session. A `Bg.turn` over the whole state has the same risk
   on every command. Workload: none in `bench/` runs `bgLoopMain` on its hot path. It runs for
   `prepareSchema` at start (`Pool.withSession`), and for a listener
   (`Lanes/Services/Postgres/IO/Listen.lean`, line 77). Whether `lanes-db-write-live`'s reader
   goes through it was not traced.
9. **`Offload.Pool` is a list.** `Offload.finish` filters `flying` (a list) for every landed
   call. This is today's cost, not a new one; a `turn` keeps it unless the pool becomes a map.
   Workload: `lanes-handler-arrive`.

### Where threads and tasks meet the loops

A `turn` runs on one thread. Each boundary below is where an input from another thread becomes an
event, or where an action leaves the thread.

| boundary | file:line | what crosses |
| --- | --- | --- |
| a core's thread starts | Cores.lean:146 (`BaseIO.asTask (prio := .dedicated)`) | `Cores.thread` |
| the server waits for each core to start | Cores.lean:142 (`IO.Promise.new`), 150 (`IO.wait started.result?`); Loop.lean:979, 984 (`resolve`) | `Option IO.Error` |
| the server joins the cores | Cores.lean:155 (`IO.wait`), 161 (`Std.Async.await`) | nothing |
| the acceptor's thread starts | Cores.lean:213 | `Acceptor.run` |
| the acceptor gives a socket | Acceptor.lean:61 (`Loop.give feed.pipe`); Loop.lean:663 (`Loop.receive core.feed`) | a socket number, through a pipe |
| an offload thread starts | Offload.lean:147 (`BaseIO.asTask (prio := .dedicated)`) | `worker` |
| a job is queued and taken | Offload.lean:52, 66 (`Std.Mutex.atomically`), 62 (`notifyOne`), 70 (`waitUntil`) | a `Job` |
| a job lands | Offload.lean:138 (`landed.modify`), 142 (`Loop.give waker 0`); Loop.lean:728, 763 | a call number, and a byte on the wake pipe |
| a stream is woken | Types.lean:84, 85; Cores.lean:93, 94; Loop.lean:713 | a `ReqId` |
| the stop | Cores.lean:152, 166 (`shared.phase.set 1`); Loop.lean:827; Acceptor.lean:90; Offload.lean:98 | a `Nat` read by every thread |
| the shutdown's drain loop | Cores.lean:186 (`Std.Async.sleep 10`), 187 | `shared.inFlight` |
| SIGHUP | Cores.lean:38 (`await`), 45, 53, 54 (`background`) | a reload of `shared.identity` |
| the log ring | LogRing.lean:62 (`asTask`), 67, 39 (`atomically`), 93 (`IO.wait`) | a log line |
| the per-core loop blocks | Loop.lean:889 (`Loop.wait`) | the only wait of a core's thread |
| the engine's thread starts | Engine.lean:975, 987 (`IO.asTask (prio := .dedicated)`) | `bgLoopMain` |
| a command reaches the engine | Engine.lean:969 (`atomically`), 977 (`Loop.give rt.pipeWrite 1`), 915 | a `BgCmd` |
| a caller waits for the engine | Engine.lean:546, 548, 550, 555, 1031, 1094, 1115, 1139 (`IO.Promise.new`); 518 (`Net.resolved`, the await) | a `Reply`, a `Session`, a notification, `Unit` |
| the engine answers | Engine.lean:567, 573, 579, 628, 631, 634, 639, 649, 652, 654, 660, 662, 663, 727, 739, 743, 760, 762, 770, 771, 773, 778, 779, 807, 821, 834, 957, 958 (`resolve`) | the same |
| the engine parks and is joined | Engine.lean:932 to 936, 990 (`IO.wait task`) | nothing |
| the engine's loop blocks | Engine.lean:942 (`Loop.wait`) | the only wait of the engine's thread |
| a lookup thread | Engine.lean:108 (`IO.asTask`), 113 (`IO.sleep 20`), 117; joined at 129, 135 (`IO.wait`) | an address in `SharedResolver.address` |
| the shared budget | Engine.lean:76, 79, 83, 86 (`Std.Mutex.atomically`) | a slot. `DbMCore.checkinAndMaybeShed` (`Lanes/Services/Postgres/IO/Core.lean`, line 372) takes this mutex at every checkin of a reusable connection |

Three consequences for a `turn`:

- The promises of the engine and the closures of the core cannot be fields of a comparable
  `State`. Tickets in the state and a table in the shell are one more lookup per answer.
- `shared.phase`, `landed`, `streamWakes` and the budget are read in the middle of today's
  functions. As events they are read once, before the turn. `Offload.runs` and `acceptDirect`
  then see a stop one event later than now. The specs allow it (`Offload.Event.begin` has `late`;
  `Acceptor.Event.stop` and `halt` come at any moment), but the live tests may time it.
- No `await` is inside either loop. Each loop's only wait is `Loop.wait`. A `turn` adds none.

### The workloads, and how they are run

From `bench/README.md`, `bench/run.sh` and `bench/servers.sh`:

| workload | binary | what it runs | measures which risk |
| --- | --- | --- | --- |
| `lanes` | `benchLanes <port>` (`bench/LanesHello.lean`) | `Http.App.respond`, one loop | 1, 2, 3, 5 |
| `lanes-par` | `benchLanes <port> cores=N` | the same on `CORES` loops | 1, 2, 5, and the shared counters |
| `lanes-handler` | `benchDb <port> cores=N` (`bench/LanesDb.lean`) | `Http.App.serve` with an empty `DbM` transaction | 5, 6 |
| `lanes-handler-arrive` | `benchDb … arrive=cheap offload=N` | every request through an offload thread | 9, and the `landed` boundary |
| `lanes-db-read`, `lanes-db-write`, `lanes-db-contend` | `benchDb` with PostgreSQL | one `QueryM` or `TxnM` a request, through `DbMCore` and `Wire` | 7 |
| `lanes-db-read-live`, `lanes-db-write-live` | `benchDb … live` | the same on a live route or table | 7, 8 in part |
| `go`, `go-db-read-begin`, `go-db-write-begin` | `bench/go/hello`, `bench/go/db` | the reference with the same round trips | the baseline that does not move |
| `hot-<impl>-<workload>` | `bench/go/db`, route `/hot/` | Go only: `HOT_IMPLS` lists no Lean server | none: the issue's "hot rows" has no Lanes target to measure |

- Run as `bench/run.sh lanes lanes-par lanes-handler lanes-db-read lanes-db-write`, once on `main`
  and once on the prototype's commit. Settings: `RUNS`, `SECONDS_EACH`, `CONNS`, `SERVER_CPUS`,
  `LOAD_CPUS`, `CORES`, `POOL`. The load generator is `bench/go/load`; `bench/go/summary` writes
  the table.
- The report gives requests a second, p50, p99, server CPU µs a request, context switches a
  request and peak RSS. It gives no allocation count. `bench/profile.sh callgrind <server>` gives
  instructions a request by function, and `bench/profile.sh perf <server>` the hottest
  functions; allocation shows there as time in the allocator.
- `bench/README.md` says numbers from a small or shared machine are no results. The comparison
  needs the warm machine (`.github/workflows/bench.yml`).

## What I verified, and what I inferred

Verified by reading:

- Every line of `Lanes/Web/IO/Cores/Loop.lean`, `Acceptor.lean`, `Offload.lean`, `Types.lean`,
  `LogRing.lean`, `Lanes/Web/IO/Cores.lean`, `Lanes/Services/Postgres/IO/Engine.lean` and
  `Lanes/Services/Postgres/EngineState.lean`, at commit `d5193e7`.
- That each pure function named in a table exists under that name, by its definition's line:
  `Gate.Pending.*`, `Waiting.*`, `Acceptor.*`, `Offload.*`, `Streaming.*`, `Channel.drained`,
  `Channel.settle`, `Dial.*`, `TimerQueue.popDue`, `Conn.step` (both), `Conn.Count.*`,
  `Pool.step`, `Shutdown.step`, and every function of `EngineState.lean`.
- The theorem names in the two machine tables, by `grep` of the `*Sound` files. Their statements
  were not read, except those quoted in PRs #878, #886 and #891.
- That `EngineState.lean` contains no theorem, and that only `Engine.lean` and
  `LanesTests/Postgres.lean` name its helpers.
- That `benchDb` reaches PostgreSQL through `Database.store` and `Typed.onCores`
  (`Lanes/Services/Postgres/IO/Database.lean`, line 106), which is `DbMCore`.
- `Lanes/Services/Postgres/IO/Core.lean`, lines 284 to 753, read once, to know who calls `Wire`.
  It is not inventoried. By eye it has the same shape as `bgLoopMain`: a fold of `Wire.Signal` in
  IO (`handleSignals`, line 418) and `Pool.State.idle` erased by hand when shedding (line 664).

Inferred, not measured or proved:

- Every statement in "Performance risks" about what is copied or updated in place. They follow
  from the reference-counting rules in AGENTS.md and from reading the code. No profile was taken
  and no build was run.
- That `bgLoopMain` copies a connection's buffer on each read because the session stays in the
  map. The compiler may or may not share there; it was not checked in the generated code.
- The count of turns per hello-world request, and of reads and writes per transaction.
- That the hand writes at Engine.lean:808 and 874 take `Pool.State` outside the runs
  `Pool.run_size` and `Pool.closed_quiet` speak of. The state they write may still be one
  `Pool.step` reaches; that was not checked.
- That the event types sketched are enough. No spec was written or model-checked, so a missing
  case would not have shown.

Could not determine:

- Whether a `turn` costs throughput. That needs the prototype and the warm machine.
- Whether the live reader of `lanes-db-write-live` runs on `bgLoopMain` or on a core.
- Which path `lanes-db-contend` has results for: `bench/README.md` lists it under "What has no
  result".
- Classification is by reading. A row marked pure was checked for a pure function and for named
  arms in the shell, not for a proof that the shell performs what the function returns.
