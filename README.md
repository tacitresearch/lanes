# Lean on Lanes

Build real programs in Lean, and prove them correct.

Lanes is a standard library and runtime for Lean 4. You write your logic as pure, deterministic
steps, and the runtime performs every effect: files, networking, storage, time and concurrency.
So the logic of a program can be tested, simulated, model-checked and proved, in the language it
is written in and on the code that runs. What is outside it, such as PostgreSQL or a payment
service, is a model the proofs assume, checked against the service, a stand-in or recorded runs.

It is for software that agents write and people must be able to trust. An agent can write code
faster than anyone can review it, so a program is built from pieces small enough to check.

> Status: early beta. What is missing is under [Status](#status).

## The idea

A program is a set of steps. A step is a pure function from some state and an input to a new
state and a list of effects. It decides, and the runtime acts: a step never waits, locks or
performs IO. So a step can be run as a function in a test, explored by the model checker, and
proved, and the code that runs in production is the code that was checked.

State lives in one of two places, and each has its kind of step:

- **The store** holds rows that outlive the process. Its step is a transaction, run at
  `SERIALIZABLE`: transactions run at once and take effect in some serial order.
- **An actor** holds state in memory, for as long as the process lives. Its step takes one
  message. A connection is the same kind of owner: its state is the protocol's, and its step
  takes one I/O event.

What an invariant mentions belongs to one owner, so one step can keep it, and steps on
different owners run in parallel on all the cores.

### The loop every program runs

```mermaid
flowchart LR
  outside([the outside world:<br/>sockets, clocks, files,<br/>databases, services]) -- "bytes, events" --> adapter["adapter<br/>parses once"]
  adapter -- typed input --> step["step, pure:<br/>state + input →<br/>state + effects"]
  step -- effects --> runtime["runtime<br/>performs them"]
  runtime -- requests --> outside
  runtime -- "answers come back<br/>as inputs" --> step
```

- **An adapter** turns bytes into a typed input once, at the edge: a request, a message, a timer,
  a database's answer. Raw strings and secrets stay at the edge; the step sees facts.
- **A step** decides, and nothing else. It cannot wait, lock or perform IO, so it can be run as
  a function, explored by the checker and proved.
- **The runtime** performs the effects: it sends, stores, calls out and sets timers. What comes
  back is a new input to a step, so work that waits is two steps joined by a message.

### Where each piece of a program goes

| What it is | Where it lives | What checks it |
| --- | --- | --- |
| Must survive a restart, or several processes must agree on it | a table, changed in one transaction | `Preserves.of_wp`, the finder |
| Must happen outside exactly once | a row of an outbox, written by the transaction that decides it | `Worker.once_per_job` |
| Others must see it as it happens | a row of a feed, read by a hub in each process | the hub's model check |
| Many changes to one hot key | a lane, which runs them in turn and merges its queue (`Lanes/Db/HotRows.lean`) | its proofs and benchmark |
| Safe to lose, needed fast | an actor | `actor_invariant` |
| Slow work an adapter does | offloaded, off the core | its bound and deadline |

Every queue, map and retry has a bound, and the spec says what happens at it: refuse, close or
fail. Between two steps the world may have changed; the checker finds what goes wrong
there, and proofs show what cannot. `docs/ARCHITECTURE.md` has the model in full, and
`AGENTS.md` the design rules contributors follow.

### Writing code for Lanes

- **A step never performs IO.** It returns effects, and the runtime performs them.
- **Input is parsed once, at the edge.** A step sees typed values, never a raw string or an
  unchecked number.
- **Every queue, map and retry has a maximum**, and the code says what happens at it: refuse,
  close or fail.
- **Let it crash.** An actor in a state it does not expect stops, and starts again through its
  `recover` on its next message. There is no defensive fallback to hide the bug from the checker.
- **What must survive a restart goes in the store**, changed in one transaction. An actor keeps
  only what is safe to lose.

## Feedback, from cheapest to strongest

- **The type checker** refuses IO in a step and an outcome left out of a `match`.
- **Tests** run a step as a function, with no mocks.
- **The model checker** explores every interleaving of a small instance, with the losses and
  crashes its environment allows, and prints a violation as the run that reaches it.
- **Random runs** go further than a search can, each from a seed that repeats it.
- **Proofs** hold for every input and every size.

What none of these can tell is whether the specification says what was meant.

## A system in three parts

From `examples/bank` (`Bank.lean`, and the check from `Check.lean`):

```lean
-- 1. Logic is a pure step function: state and message in, state and effects out.
def account (opening : Nat) (self : A) : (sig A).Actor self Account where
  init := { balance := opening }
  step s
    | .transfer req dst amount =>
      if (amount : Int) ≤ s.balance then
        ({ balance := s.balance - amount },
          [.send dst (.credit amount), .emit ⟨req, .accepted⟩])
      else (s, [.emit ⟨req, .insufficient⟩])
    | .credit amount => ({ balance := s.balance + amount }, [])
    | .query req => (s, [.emit ⟨req, .balance s.balance⟩])
  recover s := (s, [])

-- 2. Prove what one actor guarantees; it lifts to every system, under every fault model.
theorem balance_nonneg (opening : Nat) (env : EnvModel (sig A)) (a : A) :
    (bank A opening).Invariant env fun c => 0 ≤ (c.state a).balance :=
  System.invariant_of_actor (bank A opening) a (Account.balance_nonneg opening a) env

-- 3. Check a property of the whole system on a small instance, here with lossy links.
#eval (Check.system (bank (Fin 2) 2) { env := lossy, driver := .anyOrder transfers }
  [.always "money is conserved" fun w => conserved w.state]).renderSystem
```

The checker finds the credit a lossy link drops:

```
FAIL: "money is conserved" is violated after 4 steps
  1. input transfer { req := 1, src := 0, dst := 1, amount := 1 }
  2. start 0
  3. deliver outside → 0: transfer 1 1 1
  4. drop 0 → 1: credit 1
```

## What is proved, checked, tested and trusted

Every claim, with its theorem, check or test and its limits, is one line of `docs/CLAIMS.md`.
In short:

- **Proved**, each theorem with an axiom gate in `Tests/Axioms/`:
  - every run of the task-based scheduler, and of the one-threaded kernel that tests and
    `Http.Loopback` run, is a run of the semantics;
  - a complete pass of the model checker means the property holds in every reachable state of
    the instance;
  - the memory store meets the store's contract (`Memory.keeps`); PostgreSQL and SQLite are
    trusted to behave as the store's model says;
  - the HTTP gate answers no request more often than it arrived;
  - a sign-in accepts no state more often than it was issued;
  - the parsers, routes, HTML rendering and tokens `docs/CLAIMS.md` lists.
- **Model-checked, not proved**: that the loop a core refines the semantics (`Cores.Refines`
  is stated), the hub of live updates, and the examples' systems on small instances.
- **Tested**: parsers and models of services against reference implementations and recorded
  runs (`oracles/README.md`); servers stopped with requests in flight; and, nightly, generated
  mutants of the code that claims rest on, each of which must break a theorem or a test.
- **Trusted**: the IO and the bound C, and PostgreSQL and SQLite as their models say.
  `TRUSTED.md` lists each file with why it is trusted and how it is checked.

## Examples

`examples/README.md` says what each example shows and in what order to read them. The
flagship is `examples/rookery`, a small social network for people and bots, kept in PostgreSQL:
each request is one pure transaction, and its claims are proved per transaction, so they hold in
every database the store's model allows. To run it, from the clone:

```bash
cd examples/rookery
lake build && lake test
../../scripts/with-postgres lake test                          # and over HTTP on PostgreSQL
PGHOST=... PGUSER=... lake exe rookery 8080 rookery.secrets    # serves http://127.0.0.1:8080
```

An application is a stateless process: actor state lives as long as the process, and what must
outlive it, or that several instances must agree on, lives in PostgreSQL
(`docs/ARCHITECTURE.md`, "The model"; `docs/DEPLOY.md`).

## Performance

`bench/README.md` has the benchmark beside Go's `net/http`: the method, the settings and every
figure with its date, commit and machine.

- On a c7a.16xlarge on 2026-11-29, at 256 connections, one Lanes process on loops served 151,778
  database reads a second on 13.6 cores, and 32,020 writes. Go served 127,810 reads on 25.1 cores,
  and 32,054 writes (commit `76ca9628`).
- That is the loop a core. Actors, streams, WebSockets and TLS run on the loops too. What still
  runs on tasks, which use few cores, is a view of actors, `Runtime.start` called directly, and
  SQLite (`docs/DEPLOY.md`).

## Quick start

Make an app, run it, and break it:

```bash
git clone https://github.com/tacitresearch/lanes
cd lanes
lake exe lanes new my-app --dir ../my-app
cd ../my-app
lake test                  # builds Lanes and the app, then the model check, the finder and the proofs
lake exe my-app --memory   # serves http://127.0.0.1:8080
```

The first build compiles Lanes from source, about 10 minutes on 4 cores; later builds take
seconds. You need [elan](https://github.com/leanprover/elan), which installs Lean and Lake, and a
C compiler (`build-essential`, or `xcode-select --install`). OpenSSL comes with Lean's
toolchain.

The app is a counter kept in a store, with a limit it never passes:

- `<Name>/Counter.lean`: its table, its one pure transaction per request, and the invariant
  that every count is within the limit.
- `<Name>/Proofs.lean`: the proof that every transaction keeps the invariant.
- `Check.lean`: a model check beside the store's model, and the search for a counterexample.
- `<Name>/Web.lean` and `Main.lean`: the page and the server.
- `migrations/`: its tables in SQL, and the start refuses tables other than these.

Now break it. In `<Name>/Counter.lean`, change `if c.value.toInt.toNat < config.limit then` to
`≤`, and run `lake exe check find`:

```
before:
  counts { name: "main", value: 2 }
step: increment, at 0 ms, ids []
after:
  * counts { name: "main", value: 3 }
broken: every count is within the limit
FAIL (check) every transaction keeps every count within the limit
```

The finder shows the state, the step and the broken invariant in seconds, before any proof is
attempted. Put the `<` back.

To keep the count past the process, give it PostgreSQL (`PGHOST=localhost PGUSER=postgres lake
exe my-app`) or a file (`DATABASE_URL=sqlite:counter.db`, in an app that links SQLite). Given no
store at all, the app refuses to start and names the choices.

Any Lake project can depend on Lanes:

```toml
[[require]]
name = "lanes"
git = "https://github.com/tacitresearch/lanes"
rev = "v0.0.2"
```

What to import:

- `import Lanes`: the API, the runtime and the proof toolkit.
- `import Lanes.Services.Postgres`: one service; `Lanes/Services/README.md` lists them.
- `import Lanes.Testing`: the test kit, for tests only, so that no binary that serves links it.
- `import Lanes.Proofs`: the framework's soundness theorems, for proof files.

## Status

Preview: 0.0.2, to try the shape. The API will change, and the redesign is not finished: the
task-based server is still there for what has not moved to the loops (above). What is missing
and can be fixed is in the issues labelled
`known-limit`; the limits the design accepts are in `docs/CLAIMS.md`, with each area.

`CONTRIBUTING.md` says how a change is made, `AGENTS.md` has the rules, `SECURITY.md` how to
report a vulnerability (a theorem that states less than the docs claim is one).
`docs/ARCHITECTURE.md` says how the pieces fit, and `docs/CLAIMS.md` what is claimed of each and
on what evidence.
The API reference, every module and declaration of `import Lanes` and
`import Lanes.Proofs` with its docstring, is built with doc-gen4 by `docs/api/`
(`docs/api/README.md`).

To build Lanes itself:

```bash
lake build
lake test            # the tests
lake exe lanesCheck  # the larger model checks
lake exe lanes lint
```

`AGENTS.md` ("Build and checks") says what each runs and how long it takes.

## License

Apache 2.0. See `LICENSE`.
