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

A Lanes program is a functional core in an imperative shell.

**1. The functional core decides.** Most of a program is plain functions: parsing, rules,
rendering, deciding what an input means. They are tested with `#eval` and proved directly. Where
a program has to remember something, a thin step wraps them: state and an input in, a new state
and a list of effects out. A step never waits, locks or performs IO, so it can be run as a
function in a test, explored by the model checker and proved, and the code that runs is the code
that was checked.

**2. The imperative shell does the IO.** An inbound adapter turns bytes into a typed input once, at
the edge. An outbound adapter performs an effect, with an id and a deadline, and its answer comes
back as an input. The only other IO is `main` at startup and the `arrive` hook before a request
reaches its step. Both are kept small, because nothing checks them as it checks a step.

```
        the outside world: sockets, clocks, files, databases, services
               │                                          ▲
               │ bytes, events                            │ requests
               ▼                                          │
     ┌───────────────────┐                     ┌──────────┴──────────┐
     │  inbound adapter  │                     │  outbound adapters  │
     │  parses once      │                     │  perform effects    │
     └─────────┬─────────┘                     └───┬─────────────▲───┘
               │ typed input                       │             │
               ▼                                   │ answers,    │ effects
     ┌─────────────────────────────────────┐       │ as inputs   │
     │  step, pure                         │◀──────┘             │
     │  state + input → state + effects    │─────────────────────┘
     └─────────────────────────────────────┘
```

**3. State is in memory or durable.**

- **In-memory state uses actors**: connections, who is in a room, timers, caches. Each actor
  holds its own state and handles one message at a time. It is lost on a restart.
- **Durable state uses transactions**: accounts, orders, workflows with a status, kept in a
  database such as PostgreSQL or SQLite. Each change runs as one transaction at `SERIALIZABLE`
  and is retried on a conflict. It survives restarts and is shared by every server.

A rule that spans pieces of state keeps them on the same side, so one step can keep it.

**4. How effects get out.** An actor's effects go to the shell immediately. A transaction's wait
for its commit, and leave in one of two ways.

- A **job**, such as a payment or an email, is a row written in the same commit: one worker
  performs it, at least once, and its id lets a repeat be recognised.
- A **live route**, such as a chat room's page, shows a query and stays current. A commit that
  touches what a page last read tells it, on every server, and the page fetches the route again
  through the same handler. Rows that must be read in one order go in a sequenced table, which
  numbers them once committed; a client catches up by reading after the last number it has. No
  rows are pushed across servers.

An actor that needs durable state asks for a transaction as an effect, and the answer comes back
as a message.

**5. What you write, and what the library does.**

- **You write** plain functions; actor steps and transactions; the jobs a transaction writes, and
  what performs each kind; which queries are live routes.
- **The library** runs the job worker and its retries, tells live routes' pages what changed,
  numbers sequenced tables, serves on one loop a core, and provides every adapter.

`docs/ARCHITECTURE.md` has the model in full.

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

From the archived actor example (`archive/actors-v0`, `Bank.lean` and `Check.lean`):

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
  - every run of the spec of the loops a core (`Cores.refines`), and of the one-threaded
    kernel that tests and `Http.Loopback` run, is a run of the semantics;
  - a complete pass of the model checker means the property holds in every reachable state of
    the instance;
  - the memory store meets the store's contract (`Memory.keeps`); PostgreSQL and SQLite are
    trusted to behave as the store's model says;
  - the HTTP gate answers no request more often than it arrived;
  - a sign-in accepts no state more often than it was issued;
  - the parsers, routes, HTML rendering and tokens `docs/CLAIMS.md` lists.
- **Model-checked, not proved**: live routes' watches and their clients, sequenced tables, and
  the examples' systems on small instances.
- **Tested**: parsers and models of services against reference implementations and recorded
  runs (`oracles/README.md`); servers stopped with requests in flight; and, nightly, generated
  mutants of the code that claims rest on, each of which must break a theorem or a test.
- **Trusted**: the IO and the bound C, about 9,000 lines as `lake exe lanes stats` prints it, and
  PostgreSQL and SQLite as their models say.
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

One Lanes process served 151,778 database reads a second on 13.6 cores where Go served 127,810 on
25.1, on the same machine. `bench/README.md` has the method, the settings and every figure.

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
- `<Name>/Web.lean` and `Main.lean`: the page and the server. The program starts on the store
  `main` chose (`Http.start`), which reports a store's refusal, and `Http.serve (.store started
  bridge)` serves it. An app whose state is actors serves `.actors system bridge` the same way.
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
rev = "v0.0.3"
```

What to import:

- `import Lanes`: the API, the runtime and the proof toolkit.
- `import Lanes.Services.Postgres`: one service; `Lanes/Services/README.md` lists them.
- `import Lanes.Testing`: the test kit, for tests only, so that no binary that serves links it.
- `import Lanes.Proofs`: the framework's soundness theorems, for proof files.

## Status

Preview: 0.0.3, to try the shape. The API will change. What is missing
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
