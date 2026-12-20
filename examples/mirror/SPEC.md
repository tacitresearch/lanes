# What is proved of `mirror`

The receipt of this application, written from its built modules by
`lake exe lanesReach --app <dir> --receipt --write`. Do not edit it: `lake exe lanesReach --app <dir>`
fails when it is not what that command writes.

Of what the application does, only what the statements of section 4 say is proved. Anything
else is at most model-checked or tested, and this file does not say which. Nor does it show the
models of outside services the theorems are about, or the IO the application gives its routes
and workers.

## 1. Writes: `App.Writes` and its commands
- No `App.Writes` is reached from `main`.
- Nothing writes to the store outside an `App.Writes`.

Commands (the top-level write transactions):
- No reached definition of the application is a write transaction.

## 2. Migrations that change rows (run at start, outside `App.Writes`)
- No reached definition changes or drops rows in a migration.

## 3. Routes
Cache policies describe the mounted routes. Credentials or the response can restrict storage further.
- `Mirror.Web.router` (`Mirror/Web.lean`)
  - GET `/f/:any` (`file`): anonymous, cache headers left to handler
  - Auth scheme in `Mirror.Web.subRouter`: none (no request is logged in)
  - Process memory: `Mirror.Web.MemOp`, its stores `breaker`, `cache`, each instance's own and lost when it restarts; a server takes it only as a `Mem.Kept`, with the proof of what its steps keep within; gated theorems that state a `Mem.Preserves` of a memory of these operations: `Mirror.memory_preserves`

## 4. Gated theorems (statements, without proofs)
- `Mirror.Web.router_routesDisjoint`: **No two routes answer one request or share a name**: what a server checks before it starts, proved, so a route copied under a name already there does not build.
  ```lean
  Lanes.Http.Router.routesDisjoint Mirror.Web.router = true
  ```
- `Mirror.Web.file_not_key`: **A name that is no key of the bucket is no file**: the handler answers `noFile` and leaves the instance as it was, its memory and the bucket untouched.
  ```lean
  ∀
    (lb :
      Lanes.Http.Loopback Unit Empty Lanes.Db.NoCmd Mirror.Web.MirrorCall Mirror.Web.MirrorReply
        Mirror.Web.MemOp)
    {name : String} {now_ms : Nat},
    Lanes.S3.Key.of? name = none →
      lb.runProgram (Lanes.Http.HandlerM.run (Mirror.Web.file name now_ms)) =
        (lb, Except.ok Mirror.Web.noFile)
  ```
- `Mirror.Web.file_cached`: **A file in the cache is served with no call**: run in `Loopback` on an instance whose cache holds `e` for `name` at `now_ms`, the handler answers with its bytes, marked as the cache's, and asks the bucket nothing.
  ```lean
  ∀
    (lb :
      Lanes.Http.Loopback Unit Empty Lanes.Db.NoCmd Mirror.Web.MirrorCall Mirror.Web.MirrorReply
        Mirror.Web.MemOp)
    {cfg : Mirror.MemConfig} {breaker : Lanes.Mem.Breaker.State}
    {cache : List (Lanes.Mem.Cache.Entry String ByteArray)} {name : String} {key : Lanes.S3.Key}
    {now_ms : Nat} {e : Lanes.Mem.Cache.Entry String ByteArray},
    Mirror.Web.Holds cfg lb breaker cache →
      Lanes.S3.Key.of? name = some key →
        List.find? (fun x ↦ x.key == name) (Lanes.Mem.Cache.live now_ms cache) = some e →
          have run := lb.runProgram (Lanes.Http.HandlerM.run (Mirror.Web.file name now_ms));
          run.snd = Except.ok (Mirror.Web.served e.value "hit") ∧
            run.fst.nextCall = lb.nextCall ∧ run.fst.outside = lb.outside
  ```
- `Mirror.Web.file_refused_while_open`: **While the breaker is open, a file not in the cache is refused with no call**: run in `Loopback` on an instance whose breaker is shut at `now_ms` and whose cache holds nothing for `name` then, the handler answers `shut`, and asks the bucket nothing.
  ```lean
  ∀
    (lb :
      Lanes.Http.Loopback Unit Empty Lanes.Db.NoCmd Mirror.Web.MirrorCall Mirror.Web.MirrorReply
        Mirror.Web.MemOp)
    {cfg : Mirror.MemConfig} {breaker : Lanes.Mem.Breaker.State}
    {cache : List (Lanes.Mem.Cache.Entry String ByteArray)} {name : String} {key : Lanes.S3.Key}
    {now_ms : Nat},
    Mirror.Web.Holds cfg lb breaker cache →
      Lanes.S3.Key.of? name = some key →
        List.find? (fun x ↦ x.key == name) (Lanes.Mem.Cache.live now_ms cache) = none →
          breaker.Blocked now_ms →
            have run := lb.runProgram (Lanes.Http.HandlerM.run (Mirror.Web.file name now_ms));
            run.snd = Except.ok Mirror.Web.shut ∧
              run.fst.nextCall = lb.nextCall ∧ run.fst.outside = lb.outside
  ```
- `Mirror.Web.file_calls_when_allowed`: **While the breaker is not open, a file not in the cache is read from the bucket**: run in `Loopback` on an instance whose breaker is not shut at `now_ms` and whose cache holds nothing for `name` then, the handler makes one call.
  ```lean
  ∀
    (lb :
      Lanes.Http.Loopback Unit Empty Lanes.Db.NoCmd Mirror.Web.MirrorCall Mirror.Web.MirrorReply
        Mirror.Web.MemOp)
    {cfg : Mirror.MemConfig} {breaker : Lanes.Mem.Breaker.State}
    {cache : List (Lanes.Mem.Cache.Entry String ByteArray)} {name : String} {key : Lanes.S3.Key}
    {now_ms : Nat},
    Mirror.Web.Holds cfg lb breaker cache →
      Lanes.S3.Key.of? name = some key →
        List.find? (fun x ↦ x.key == name) (Lanes.Mem.Cache.live now_ms cache) = none →
          ¬breaker.Blocked now_ms →
            (lb.runProgram (Lanes.Http.HandlerM.run (Mirror.Web.file name now_ms))).fst.nextCall =
              lb.nextCall + 1
  ```
- `Mirror.Web.file_answered`: **A file the bucket answers with closes the breaker and is kept in the cache when it is small enough**: run in `Loopback` on an instance whose breaker lets a call go at `now_ms` and whose cache holds nothing for `name` then, when the bucket answers with `body`, the handler serves it, the breaker the call left is closed with no failure counted, and the cache holds `body` under `name` unless it is larger than `cacheable_bytes`.
  ```lean
  ∀
    (lb :
      Lanes.Http.Loopback Unit Empty Lanes.Db.NoCmd Mirror.Web.MirrorCall Mirror.Web.MirrorReply
        Mirror.Web.MemOp)
    {cfg : Mirror.MemConfig} {breaker : Lanes.Mem.Breaker.State}
    {cache : List (Lanes.Mem.Cache.Entry String ByteArray)} {name : String} {key : Lanes.S3.Key}
    {now_ms : Nat} {body : ByteArray},
    Mirror.Web.Holds cfg lb breaker cache →
      Lanes.S3.Key.of? name = some key →
        List.find? (fun x ↦ x.key == name) (Lanes.Mem.Cache.live now_ms cache) = none →
          ¬breaker.Blocked now_ms →
            (lb.outside.step
                    (Lanes.Rpc.Calls.call
                      { id := lb.nextCall, deadline_ms := Mirror.Web.get_ms,
                        request := Mirror.Web.MirrorCall.get key })).fst =
                Lanes.Rpc.Reply.answer (Mirror.Web.MirrorReply.object body) →
              have run := lb.runProgram (Lanes.Http.HandlerM.run (Mirror.Web.file name now_ms));
              run.snd = Except.ok (Mirror.Web.served body "miss") ∧
                Mirror.Web.Holds cfg run.fst
                  (have __src :=
                    (Lanes.Mem.Breaker.step cfg.breaker breaker
                        (Lanes.Mem.Breaker.Op.allow now_ms)).snd;
                  { round := __src.round, phase := Lanes.Mem.Breaker.Phase.closed 0 })
                  (if body.size ≤ Mirror.Web.cacheable_bytes then
                    (Lanes.Mem.Cache.step cfg.cache (Lanes.Mem.Cache.live now_ms cache)
                        (Lanes.Mem.Cache.Op.put now_ms name body)).snd
                  else Lanes.Mem.Cache.live now_ms cache)
  ```
- `Mirror.Web.file_refused_by_bucket`: **The bucket's refusal is an answer**: run as in `file_answered`, when the bucket answers `refused`, the handler answers `refused`, and the breaker the call left is closed with no failure counted, the cache as the get left it.
  ```lean
  ∀
    (lb :
      Lanes.Http.Loopback Unit Empty Lanes.Db.NoCmd Mirror.Web.MirrorCall Mirror.Web.MirrorReply
        Mirror.Web.MemOp)
    {cfg : Mirror.MemConfig} {breaker : Lanes.Mem.Breaker.State}
    {cache : List (Lanes.Mem.Cache.Entry String ByteArray)} {name : String} {key : Lanes.S3.Key}
    {now_ms : Nat},
    Mirror.Web.Holds cfg lb breaker cache →
      Lanes.S3.Key.of? name = some key →
        List.find? (fun x ↦ x.key == name) (Lanes.Mem.Cache.live now_ms cache) = none →
          ¬breaker.Blocked now_ms →
            (lb.outside.step
                    (Lanes.Rpc.Calls.call
                      { id := lb.nextCall, deadline_ms := Mirror.Web.get_ms,
                        request := Mirror.Web.MirrorCall.get key })).fst =
                Lanes.Rpc.Reply.answer Mirror.Web.MirrorReply.refused →
              have run := lb.runProgram (Lanes.Http.HandlerM.run (Mirror.Web.file name now_ms));
              run.snd = Except.ok Mirror.Web.refused ∧
                Mirror.Web.Holds cfg run.fst
                  (have __src :=
                    (Lanes.Mem.Breaker.step cfg.breaker breaker
                        (Lanes.Mem.Breaker.Op.allow now_ms)).snd;
                  { round := __src.round, phase := Lanes.Mem.Breaker.Phase.closed 0 })
                  (Lanes.Mem.Cache.live now_ms cache)
  ```
- `Mirror.Web.file_unanswered_opens`: **The calls in a row the bucket does not answer open the breaker**: run in `Loopback` on an instance whose breaker has counted one failure fewer than its threshold (`failures`, at least one) and whose cache holds nothing for `name` at `now_ms`, when the bucket does not answer, the handler answers `unanswered`, and the breaker is open, in a round of its own, until `open_ms` after the call's deadline.
  ```lean
  ∀
    (lb :
      Lanes.Http.Loopback Unit Empty Lanes.Db.NoCmd Mirror.Web.MirrorCall Mirror.Web.MirrorReply
        Mirror.Web.MemOp)
    {cfg : Mirror.MemConfig} {breaker : Lanes.Mem.Breaker.State}
    {cache : List (Lanes.Mem.Cache.Entry String ByteArray)} {name : String} {key : Lanes.S3.Key}
    {now_ms : Nat},
    Mirror.Web.Holds cfg lb breaker cache →
      breaker.phase = Lanes.Mem.Breaker.Phase.closed (cfg.breaker.threshold - 1) →
        Lanes.S3.Key.of? name = some key →
          List.find? (fun x ↦ x.key == name) (Lanes.Mem.Cache.live now_ms cache) = none →
            (lb.outside.step
                    (Lanes.Rpc.Calls.call
                      { id := lb.nextCall, deadline_ms := Mirror.Web.get_ms,
                        request := Mirror.Web.MirrorCall.get key })).fst =
                Lanes.Rpc.Reply.unknown →
              have run := lb.runProgram (Lanes.Http.HandlerM.run (Mirror.Web.file name now_ms));
              run.snd = Except.ok Mirror.Web.unanswered ∧
                Mirror.Web.Holds cfg run.fst
                  { round := breaker.round + 1,
                    phase :=
                      Lanes.Mem.Breaker.Phase.opened
                        (now_ms + Mirror.Web.get_ms + cfg.breaker.open_ms) }
                  (Lanes.Mem.Cache.live now_ms cache)
  ```
- `Mirror.memory_preserves`: **Each step of the mirror's memory keeps it within its bounds**, under every config it reads at start.
  ```lean
  ∀ (cfg : Mirror.MemConfig), (Mirror.Web.memory cfg).Preserves (Mirror.Bounded cfg)
  ```
- `Mirror.memory_bounded`: **Every instance's memory stays within its bounds**: in every state of the model, on any number of instances, under any config, requests, faults (crash, restart, unanswered call) and times the clock moves to, the memory of each instance has its breaker's count below the threshold and at most `capacity` files in its cache.
  ```lean
  ∀ (files : List (String × ByteArray)) (requests : List Lanes.Http.Request) (instances : Nat)
    (faults : Lanes.Check.Service.Faults) (cfg : Mirror.MemConfig) (ticks : List Nat),
    (Lanes.Check.Service.model
            (Mirror.service files requests instances faults cfg ticks)).toSpec.Invariant
      fun s ↦
      ∀ (k : Nat),
        Mirror.Bounded cfg ((Mirror.service files requests instances faults cfg ticks).memOf s k)
  ```

## 5. The propositions those statements name
- `Mirror.Web.Holds`: The instance's memory is the mirror's under `cfg`, and holds `breaker` and `cache`.
  ```lean
  fun cfg lb breaker cache ↦
    lb.memory =
      { M := Mirror.Web.MemState, mem := Mirror.Web.memory cfg,
        now := { breaker := breaker, cache := cache } }
  ```
- `Mirror.Bounded`: What an instance's memory under `cfg` keeps within: the breaker's count of failures below its threshold, and the cache at most `capacity` files.
  ```lean
  fun cfg m ↦ Lanes.Mem.Breaker.Bounded cfg.breaker m.breaker ∧ m.cache.length ≤ cfg.cache.capacity
  ```

Sections 4 and 5 print with the notation of Lean and Lanes only.

## 6. Unproved library code `main` reaches (sections of Lanes' `TRUST.md`)
- The C
- TLS
- Authenticated encryption
- The server on loops
- Serving with a store
- Live routes served
- The store in memory
- The worker of a jobs table
- A hint to wake one waiter
- What the server tells its operators
- The HTTP client adapter's handler
- A deadline, resolver, and connection pool on network work
- Waiting for a stop signal
- Wall clock and randomness
- Writing log lines
- Reading the environment
- Signature Version 4's IO
- The S3 client's IO
- Shared application configuration and public GET snapshots
- The HTTP wire format
- The template macro
