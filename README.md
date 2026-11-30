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
performs IO.

State lives in one of two places, and each has its kind of step:

- **An actor** holds state in memory. Its step takes one message. A connection is
  the same kind of owner: its state is the protocol's, and its step takes one I/O event.
- **The store** holds rows that outlive the process. Its step is a transaction.

Steps on one owner's state behave as if they ran one at a time. An actor takes its messages in
turn. The store runs transactions at once at `SERIALIZABLE` and runs one again when two
conflict. Steps on different state run in parallel. What an invariant mentions belongs to one
owner, so that one step can keep it.

Work that waits is two steps joined by a message. An effect on the outside that must not be
lost is a row of an outbox, written by the transaction that decides it.

Between two steps the world may have changed. The checker finds what goes wrong there, and
proofs show what cannot. `docs/ARCHITECTURE.md` has the model in full.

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

Every claim, with its theorem, check or test and its status, is one line of `docs/CLAIMS.md`,
area by area, with the limits of each. In short:

- **Proved** (Lean theorems, each with an axiom gate in `Tests/Axioms/`): every run of the
  runtime's scheduler, its actors free on worker threads, is a run of the semantics (the threads
  are trusted to perform its transitions), and so is every run of the one-threaded kernel that
  the tests and `Http.Loopback` run; a complete PASS of the model checker means the property
  holds in every reachable state of the instance; the HTTP gate
  answers no request more often than it arrived and, in a fair run in which it does not crash,
  answers every request it admits; a sign-in accepts no state more often than it was issued, and
  an ID token only when signed for an allowed algorithm with every claim passing; and the
  parsers, routes, HTML rendering and tokens of `docs/CLAIMS.md`. Each theorem states its
  premises.
- **Checked**: model checks of the examples on small instances, and of what the proofs do not
  yet cover, such as that a request reaches the gate.
- **Tested**: servers stopped with requests in flight, the bound C against its Lean references,
  and the parsers, encoders and models of services against reference implementations and runs
  recorded from them; `oracles/README.md` lists each, with its oracle or why it has none.
- **Trusted**: the code the proofs do not reach, chiefly the IO and the bound C, with the
  assumptions the runtime makes; `TRUSTED.md` lists each file with its size, why it is trusted
  and how it is checked. `lake exe lanes stats` prints the total. `lanes lint` fails if a
  trusted file changes without the list, and `scripts/mutants.py` holds known ways of breaking
  that code, each of which must fail a test.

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
- That is the loop a core, which serves where `Http.serveCalls` can use it. An application
  with TLS, streams or actors of its own is served on tasks, which use few cores, so it runs one
  process for every 2 cores (`docs/DEPLOY.md`).

## Quick start

You need [elan](https://github.com/leanprover/elan), which installs Lean and Lake, and a C
compiler; to keep what an app holds past its process, PostgreSQL. The cryptography and TLS come from the OpenSSL in Lean's
toolchain, so there is no library to install:

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh
sudo apt-get install build-essential   # Debian, Ubuntu
xcode-select --install                 # macOS
```

```bash
git clone https://github.com/tacitresearch/lanes
cd lanes
lake exe lanes new my-app --dir ../my-app   # builds the `lanes` command, under a minute
cd ../my-app
lake test            # builds Lanes and the app (minutes, once): the model check, the proofs, the app in memory
lake exe my-app --memory                           # serves http://127.0.0.1:8080; the count ends with the process
PGHOST=localhost PGUSER=postgres lake exe my-app   # serves it on PostgreSQL
```

Given neither `--memory` nor a database, the app refuses to start and says both.

The app gets Lanes from GitHub, not from the clone, which it does not need once the app is
made. Its `lakefile.toml` requires the release tag the clone is at, or else the clone's commit,
so a later `lake update` does not move it; `--rev` names another. Any Lake project can depend
on Lanes the same way:

```toml
[[require]]
name = "lanes"
git = "https://github.com/tacitresearch/lanes"
rev = "v0.0.1"
```

The generated app is a counter kept in PostgreSQL: a typed table and its migration, one pure
transaction per request behind an actor that keeps nothing, its invariant proved per
transaction, a model check beside the store's model with vacuity witnesses, and a
server-rendered page. It runs its migrations at the start and refuses to start on tables other
than the declared ones.

## Status

Preview: 0.0.1 is the first release, to try the shape. The API will change, and the server is
mid-redesign (TLS, streams and actors are served on tasks, above). What is missing and can be
fixed is in the issues labelled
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
