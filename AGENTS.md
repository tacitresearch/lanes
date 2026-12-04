# Working on Lanes

Lanes is a web framework, database layer, and verified runtime for building software in Lean 4:
pure `SERIALIZABLE` transactions over typed tables, typed routes and HTML, pure transition systems
for protocols and model checking, a proved per-core runtime, proofs, models of external services,
and the library applications need. This file is the rules, for agents and for people.

- `README.md` is the front door.
- `docs/ARCHITECTURE.md` says how the pieces fit: the model, and a map of the areas.
- `docs/CLAIMS.md` says, one line each, what is claimed with its evidence and the limits the
  design accepts.
- `TRUSTED.md` lists what is trusted.
- Work, and what is known to be missing, are GitHub issues. A fixable limit is labelled
  `known-limit`.

Rules carry numbers (rule 2.6) because code and reviews cite them. Never renumber; a new rule
takes the next free number in its group. Cite a rule in a PR description when it shaped a
choice. Each rule says why, so a case it does not cover can be judged.

## Build and checks

```bash
lake build --wfail         # the library, warnings as errors (as CI builds it)
lake test                  # pure tests and live runtime tests, about two minutes
lake exe lanesCheck        # larger model checks, random runs and the scale benchmark, about 20 s: run once, never in a loop
lake exe lanes lint        # the checks below, and that generated files are up to date
lake exe lanes lint --fix  # rewrite the generated files: TRUSTED.md's line counts, the README's total, the seams' baseline
lake exe lanes stats       # the total no file holds: trusted lines
```

- Run `lake build --wfail`, `lake test`, `lake exe lanesCheck` and `lake exe lanes lint` before
  calling a task done. CI runs them in that order, then `lint --fix` must change nothing, then a
  generated app is built and tested, the small examples are built and checked, the bench
  (`bench/`) is built, and `examples/rookery` runs as a job of its own. A pull request that
  changes only documentation is built and linted, and the other jobs are skipped (the `changes`
  job of `.github/workflows/ci.yml` says which files count).
- A test that needs PostgreSQL runs when `LANES_POSTGRES=host:port` names one.
  `scripts/with-postgres lake test` makes one for the run and removes it;
  `scripts/postgres-test-server` makes one that stays.
- A test that cannot run for want of a server or a command answers `Testing.skip name need`.
  The run prints `SKIPPED` for it and counts it apart from the passes. `LANES_REQUIRE` names,
  separated by commas, what a run must not skip for (`Testing.Need`: `postgres`,
  `postgres-tls`, `postgres-prepared`, `psql`, `openssl`, `go`, `python`, `network`, `redis`, or `all`):
  a skip for one of them is a failure, and so is a name that is none of them. An application
  names its own need with `.own` and in its `report`. CI's `test` jobs require `openssl`, and
  the `live` group `redis` too, the `rookery` job `postgres`, and the nightly `services.yml` the three of PostgreSQL, `psql` and
  `openssl`.
- **Small bounds on every pull request, large bounds on a schedule.** Each example's `lake
  test` takes under a minute, and a pull request's CI under ten minutes. A model-checking
  scenario has a small version in `lake test` and a large one run on a schedule. A small
  version still reaches every witness it names (rule 5.3) and fails if one is not reached. Both
  are exact: the fingerprinted mode is not a pull request's check. A check over its budget is
  made smaller, never moved to the schedule alone. *Why:* a check that takes ten minutes is run
  less, and bugs wait for it.
- `lake exe lanesCheck --large` (`Tests/Large.lean`, nightly in `.github/workflows/large.yml`)
  runs the large versions of checks and measures each default bound of `Tests/Bounds.lean`: a
  case at it, one past it, and time linear up to it. `scripts/bounds.py` fails on a bound no test
  names, on every pull request and nightly. A new large version goes in `Tests/Large.lean`.
- Test programs print through `Lanes.Testing.report` (`Lanes/Testing/Run.lean`). A program
  exits 1 when a result failed and 2 when a model check passed but hit a bound, which is not a
  pass. `--json` (`lake test -- --json`, `lanes check --json`, `lanes lint --json`) prints one
  JSON object. `Report.ok` is a complete pass; `Report.passed` is for a check bounded on
  purpose, which says so in its name.
- The toolchain is pinned in `lean-toolchain` and moved in a pull request of its own. Lanes
  requires no other package.

### Lake's artifact cache

The cache is on for Lanes, the examples and generated apps (`enableArtifactCache` and
`restoreAllArtifacts` in each lakefile). Every checkout on a machine shares one copy of each
build output, by hard links from `.lake/build`.

- Write nothing into a file of `.lake/build` in place: it is the cache's file too.
- `lake build --wfail` shows a module's warnings only when the module was built in this
  checkout. A module linked from the cache replays none.
- To build from source, delete `.lake/build` and run `LAKE_CACHE_DIR= lake build`.
- Lake hashes a module's source and imports, and misses files read with `include_str`. Each
  embedded file is an `input_dir` or `input_file` target that the module's library `needs`
  (`lakefile.lean`). A new `include_str` adds its file the same way.

### After editing `LanesCli/templates/`

1. Run `lake build lanes`.
2. Write `examples/counter` again: move it aside, run `lake exe lanes new counter --dir
   examples/counter --lanes-path ../..`, and put its `lake-manifest.json` back.
3. Build and test `examples/counter`.

`lake test` fails while the template and `examples/counter` differ.

### What `lanes lint` checks

Lint reads only text.

- `no-sorry`: no `sorry`, `admit` or `sorryAx`.
- `trusted-listed`: `partial`, `unsafe`, `axiom`, `panic!`, `unreachable!`, `implemented_by`,
  `extern`, `native_decide`, `bv_decide`, `+native`, `ofReduceBool`, `.c` and `.h` files appear
  only in files `TRUSTED.md` lists with a line count, or, for C vendored as released, as
  third-party with its version and SHA-256.
- `trusted-size`: each trusted file has the line count `TRUSTED.md` gives.
- `trusted-total`: the README's trusted-line total is the number `lanes stats` prints, to the
  nearest thousand.
- `layering`: rule 1.6.
- `links`: every repository path in backquotes exists, in `*.md`, `docs/**/*.md`, every
  `README.md` and the comments of every Lean file.
- `claims`: every name `docs/CLAIMS.md` gives after `proved:` is, in full, a name of an axiom gate
  (`Tests/Axioms/`, an example's `Proofs/Axioms.lean`), and every quoted title after `trusts:` or
  `trusted:` matches a heading or assumption in `TRUSTED.md`. A gate is a `#guard_msgs in #print
  axioms` before any `#exit`, on one line. It expects Lean's answer about that name, with only
  the three standard axioms. Its file is a root or under a glob of its lakefile. A `#print` or
  `#guard_msgs` of a gate file in any other form is a finding.
- `seams`: rule 5.12. A seam is a file in a directory `IO`, or, in executable code, a
  declaration named `classify`, `answer`, `interpret` or `again`. It has no arm and no `catch`
  that takes every case (`| _ =>`, `| x =>`, `catch e =>` that does not always end in `throw e`)
  beyond the number
  `LanesCli/seams-baseline.txt` gives its file (issue #468). Name a function that classes
  another component's outcome one of the four.
- `block-discarded`: no `.block` is made a `toBaseIO` or a `toIO'`, or sits in a `try` whose
  handler gives `()`. When neither its value nor its error is used, the compiler can drop the
  pure `Task.get` it waits with, and it returns at once (issue #583). The check also flags some
  that wait. `IO.wait (← x.asTask)` always waits.
- `oracles`: `oracles/README.md` names an oracle, or why there is none, for every protocol
  module and model, and every path it names exists.

The checks that need the elaborator (`no-io-in-step`, `bounded`, `field-leak`, `fn-length`) are
not implemented.

### Oracles

Rule 5.9. `oracles/README.md` lists every protocol module and model against its oracle, and
says how each is run and recorded.

- `lake exe lanesOracle --cases 100000 [package…]` asks the reference implementations. It needs
  `go` and `python3`. `--record` rewrites the recorded answers that `lake test` replays.
- `oracles/moto/run.sh`, `oracles/postgres/run.sh` and `oracles/redis/run.sh` start the
  service, run our clients against it, and check the runs against the models. `--record`
  rewrites the records.
- `oracles/postgres/run.sh --version 18.7` runs on a PostgreSQL that
  `oracles/postgres/build.sh` builds from pinned source into `.cache/postgres`. It takes about
  four minutes a version. `LANES_ORACLE_CASES=40` makes it a few seconds.

### Tests of a front end, and proof work

- Drive an application's front end with `Http.RouterLoopback` (for `Http.Router`) or
  `Http.Loopback` (pure, no socket), and a live process with `Http.Client.fetch`
  (`examples/README.md`, "Testing a front end"). Write no HTTP by hand.
- `scripts/lean-goals` asks a language server it keeps open for a file's errors and the goals
  at some lines (`LINE` from 1, `COL` from 0), without rebuilding the file:

  ```bash
  scripts/lean-goals --daemon Lanes/Web/Http/WireSound.lean 1710 1702:4   # start a server, ask it
  scripts/lean-goals Lanes/Web/Http/WireSound.lean 1710                   # later calls use it
  scripts/lean-goals --stop                                               # when done
  ```

  `--reopen` reloads a file whose imports changed. Run `lake build` before a commit all the
  same.

## Design

1.1 **Separate the essential from the accidental.** Specs, database tables, and component state
hold only what the problem needs; a cache or an index is a separate view with a theorem tying it
to its source. *Why:* most complexity is accidental state.

1.2 **Write the spec first**, even five lines, and model-check it before the implementation or a
proof. *Why:* an interface that cannot be specified is not ready, and the spec is what the code is
proved against.

1.3 **Deep modules, narrow interfaces.** Hide much behind a small surface: a few functions and an
opaque state in place of record fields; one handler or state machine with three cases over five
forwarding layers.

1.4 **Don't complect.** Keep values apart from identity, `Handler` / `step` from scheduling,
policy from mechanism. A function that decides and performs is two functions. *Why:* concerns that
are interleaved cannot be proved one at a time.

1.5 **End-to-end checks at the ends.** Duplicate suppression, ordering and recovery belong to the
endpoints (request ids, idempotency keys, the spec's operation); transport retries are an
optimisation, never the argument.

1.6 **Layers run one way.**

- Runtime modules import `Std` only.
- Proof modules (`Lanes.Semantics`, `…Proofs`) are imported only by proof files.
- The library uses no Mathlib or CSLib. An application may use them for its own proofs, from
  its proof files only.
- Each module of `Lanes/` is in one package and imports modules of Lanes only from its package
  and those below it: the semantics and the checker; the core transition model and the standard
  library beside them; the runtime; the web; the umbrella `Lanes`, which with all below it is the
  core; and the services (`Lanes/Services/`), which may import the core and which the core never
  imports. `LanesCli/Layers.lean` gives each file's package.
- A definition that a lower layer needs moves down, or the lower layer takes it as a parameter.

Lint `layering` checks all of it. *Why:* executable code that imports the proof layer links
proofs it never runs, and all of Mathlib (over 150 MB) in an application whose proofs use it. A
layer that imports one above it cannot be built without it. A library that needs Mathlib ties
every application to Mathlib's toolchain and size.

1.7 **One concept, one name**, in code, specs and docs; names state units and bounds
(`timeout_ms`, `maxBatch`).

1.8 **Decide what belongs from first principles.** Lanes is a library people use to build
software in Lean, so a piece is judged by what it gives them, whether or not our own examples
use it. For any piece, added, kept or removed, weigh its reach against its total cost.

- Reach: would people building software in Lean want it, and what could they build with it
  that they cannot today?
- Total cost: its own code, proofs, trusted lines and concepts a newcomer must learn, plus what
  it costs people who never use it (a design choice it forces on the core, imports, build time,
  rules everyone must follow).
- Coupling is part of the cost. A low cost to non-users is necessary for an optional piece and
  never sufficient.

A general piece whose reach is worth its total cost stays even if no example uses it. A piece
that pulls its design into everything else goes even if it works. In practice: keep universal
infrastructure protocols (PostgreSQL, SQLite, S3, Redis, HTTP, WebSockets, TLS, OAuth/OIDC) and
small high-value primitives; leave fast-changing SaaS vendor REST SDKs and large stdlib/table
clones in userland or separate packages. Say how you weighed these in the PR. *Why:* a library is
used for things its authors did not build, and a feature can be finished, proved and still not
worth its cost.

1.9 **Every line earns its place.** Before a change, state what it buys and what it costs:
lines, a new state, a knob. The zero-line option is always on the shortlist: delete the code
path, accept the behaviour, or move the rule to where a type or a schema already enforces it. A
guard earns its place only when some current writer can produce the state it catches; fail at
the boundary where a value enters, loudly. Argue a design on its forward merits, and rewrite old
code to fit the right design. *Why:* code nobody needed is still read, proved and kept true by
everyone after.

2.1 **Make illegal states unrepresentable.** A role is a sum type that carries its own data in
place of flags in a record; bounds are subtypes and `Fin`. *Why:* a state the type rules out is
an invariant never proved.

2.2 **Parse, don't validate.** Adapters and routers turn bytes into typed requests and messages
once, at the edge; pure logic (`Handler`, `Router`, `step`) never sees a raw string or an
unchecked number.

2.3 **Data, calculations, actions.** Requests, transactions, messages, and effects are data,
pure logic (`Handler`, `step`, and what they call) is pure and total, and only the runtime and
adapters act.

2.4 **Pure logic never runs IO.** A `Handler` returns a `Db.Txn` or `Db.Query`, and a protocol or
worker `step` returns effects as data. Work outside the system is written to an outbox row or
handed to an adapter whose handler performs it and whose answer comes back as an input. *Why:*
the semantics stays a plain transition system, and the checker and the proofs run the real code.

2.5 **Explicit options.** Configuration is one `structure Config` with every field named, passed
in at the start; no global settings and no environment lookups in logic.

2.6 **Bound everything.** Every queue, map, retry and batch has a maximum in its type or `Config`,
and the spec says what happens at the limit (refuse, shed, wait). *Why:* unbounded structures hide
liveness and memory bugs, and bounds keep the checker finite.

2.7 **Bind only what touches physics.** Write in Lean, and prove, what decides; bind what Lean
cannot express (timing, the operating system), keep a Lean reference beside each binding, and
count the C in `TRUSTED.md`.

2.8 *Retired.*

3.1 *Retired* (actor runtime archived in `archive/actors-v0`; pure handlers return typed errors or
fail closed at boundaries instead of writing defensive fallbacks).

3.2 **The runtime is the error kernel.** Only the per-core loops, adapters' IO, and bound C are
trusted; they stay small, and one connection's failure never corrupts another.

3.3 **Crash-only.** There is no clean-shutdown state to flush: every start, the first included,
boots cold from the database and recovers in-flight work from durable rows (migrations, outbox
jobs, idempotency keys). *Why:* the path that is proved is the one that runs on every restart.

3.4 **Requests to the outside have an id and a deadline**, and one that may be retried is
idempotent or its spec says what a repeat does.

3.5 *Retired* (actor behaviours archived in `archive/actors-v0`).

3.6 **One transaction, one atomic transition.** What must touch several rows or tables at once
goes through one `SERIALIZABLE` transaction (`Db.Txn`), never split across requests or shared
mutable state.

3.7 **Batch at the edges.** Adapters batch what they exchange with the outside (a connection's
writes, a pool's queries, an outbox worker's round), while pure handlers and steps still see one
request or event at a time.

3.8 **Back-pressure, with bounded gates and queues.** Each core's gate (`maxPending`), offload
queue (`offload_max`), and connection pool (`Pool.Config.max`) are bounded; when full, new work
is refused (`503`).

3.9 **An adapter decides nothing in IO.** It is a pure function or a system that decides, a model
of the outside it talks to (`Outside`), and a handler that only performs. *Why:* every defect
four reviews found was a decision made in IO code.

3.10 **Process memory is a cache.** Whatever must outlive the process, or that several instances
must agree on, lives in the database, and a request does what it does to it in one pure
transaction (`Handler`); an effect it causes is a row of an outbox written in that transaction.
An application refuses to start on tables other than the ones it declares
(`Postgres.Typed.prepare`). *Why:* a restart wipes process memory, and instances behind a load
balancer share nothing else; `docs/DEPLOY.md`.

## Code

4 **Inside `Handler`, `Router`, `step`, and the logic they call:**

- State a pre- or postcondition as a type (subtype, `Fin`), a theorem beside the function or an
  invariant of the spec; `assert!` only where input is untrusted, at an adapter.
- Total by default: structural recursion or `termination_by`. `partial`, `unsafe`,
  `implemented_by` and `extern` live only in the files `TRUSTED.md` names (lint
  `trusted-listed`).
- Branch on the request or message once, at the top: one `match`, one handler per constructor,
  each short enough to be one proof goal; helpers are branch-free calculations over collections.
- Keep a function under about 70 lines.
- Logic uses no `IO.Ref`, `ST` or `unsafe`, and `do` with `mut` only where it is clearer.
- Errors are `Except` or a sum type in the result. Fail closed at boundaries. `panic!`, `default`
  and a silent skip are never the answer.
- Names say units and bounds (rule 1.7); use namespaces for grouping.

Conventions:

- Library files use the module system: `module`, `public import`, then `@[expose] public section`. A definition whose body uses private helpers is `@[no_expose]`.
- Comments: see "Comments" below.
- Define a concrete system with `abbrev`, so instance resolution can see its `State`.
- Template syntax is scoped: a view file starts with `open scoped Lanes.Html`; a tag follows `<`
  with no space (`<div>`), and `a < b` with a space is a comparison. Keep views and `main` on
  `import Lanes`: another library's tokens, such as Mathlib's `<i`, can break `<input>`.
- In `do` blocks, `(← action)` inside `a || b` or `a && b` runs whether or not the other side
  decides. Bind it first when it must be conditional.
- Lean never updates an object in place once another thread may see it, and state held across an
  `await` is handed to the task system. Hot state (a kernel, a table) lives on one thread, in an
  `IO.Ref` used through `modifyGet`.
- Take pairs apart by pattern (`let (a, b) := f x`) when the first part is large state that is
  then updated: a projection (`.1`, `.2`) keeps the pair, and the state, alive.
- An instance over an abstract signature (`[σ.Inspect] : (joinSig σ τ).Inspect`) is not found for
  a concrete one, which is an `abbrev` that instance search unfolds. Write it as a named
  definition and give it in one line: `instance : (joinSig a b).Inspect := .join`.

### Comments

Code reads bare. Agents copy what they see, so every comment is a template for the next
hundred. A comment earns its line only when a competent reader, without it, would make a wrong
change, and no name, type, theorem or test can carry the fact. Three kinds pass, each one line:

- **A library or upstream behaviour the code cannot show.** `-- PostgreSQL takes no predicate
  lock on the row ON CONFLICT finds.`
- **An ordering or timing constraint a reorder would silently break.** `-- Pushed before the
  actor is let go of, so a link's messages arrive in order.`
- **A measurement rule a type cannot express.** `-- Rollbacks are read after the pool closes,
  when every backend has reported.`

Before writing one, reach for a name with its unit in it (`timeout_ms`), then a type, then a
test that pins the behaviour, then a design that removes the surprise. A comment that says
"careful, this breaks when" marks a bug: fix it or file it.

Two things stay: a file's `/-! -/` header, one line saying what the file is, and an invariant's
one-sentence docstring (rule 5.2). Everything else goes: a summary of a function, a field
described by its own name, a restatement of the code, a design argument (it belongs in the
commit message), history. Older files are denser than this: write to the rule.

### Where code goes

- A module is in the directory of its concern; `docs/ARCHITECTURE.md` names the directory of
  each area.
- A file that performs IO is in an `IO/` directory of its area and named in `TRUSTED.md`.
- What is a vendor's (a client, a model of its service, its fake, a preset) is a service, in
  `Lanes/Services/<Name>/`, whose README names its client, its model, its oracle and whether it
  is checked (`Lanes/Services/README.md`).
- A protocol (HTTP, Signature Version 4, OAuth) and the shape of a service (`Lanes/Outside/`)
  are core.

### What to import

- `import Lanes`: the API, executable code and the proof toolkit. It leaves out the services.
- `import Lanes.Services.Postgres`: one service. `import Lanes.Services`: all of them with
  their soundness theorems, but SQLite, which brings C of its own (`Lanes/Services/README.md`).
- `import Lanes.Proofs`: the framework's soundness theorems (the `…Sound` modules).
- `import Lanes.Semantics`: the proof layer, which imports both. Tests and the examples' proofs
  import what they cite.
- `import Lanes.Testing`: the test kit, for tests only, so that no binary that serves links it.
  A service's fake is beside it (`Lanes.Services.S3.Testing`).

### `lanes_data`

Declare a type with `lanes_data` when it derives what Lean cannot derive without linking `Lean`
into the binary: JSON, `Enum`, a field-by-field `LawfulBEq`, or, for a structure, a table
(a `table` line). It is the ordinary declaration with a prefix. A type that derives only Lean's
own classes (`DecidableEq`, `Repr`, `Hashable`) is a plain `structure` or `inductive`.

```lean
lanes_data structure Todo where
  id : Int64
  owner : Int64
  title : String
  /-- When it was done, if it was. -/
  doneAt : Option Int64 := none
  deriving DecidableEq, Repr, ToJson, FromJson
  table todos key id
    index byOwner on owner, title
    unique index byTitle "todo_titles" on title

lanes_data inductive Id (F : Type) where
  | front (f : F)
  | store
  deriving DecidableEq, Repr, Hashable, Enum
```

- `ToJson, FromJson`, always together, give the instances with `LawfulJson` (what is written
  reads back) and `NonNullJson`. A structure is an object of its fields, a field encoded as
  `null` left out. A constructor is its name, or an object of one field, its name, holding the
  object of its arguments. Every field's type needs the three classes, and `Option α` needs
  `NonNullJson α`.
- A `table` line declares a `TableOf` (`todos`) with its laws, and each index as
  `todos.byOwner`. The columns are the key's fields, then the others in order. Every field's
  type is a column (`Lanes/Db/Columns.lean`): `Int64`, `ByteArray`, `String`, `Bool`, or
  `Option` of one. PostgreSQL names are the Lean names in `snake_case`, an index's prefixed by
  its table's (`todos_by_owner`), unless a string gives one.
- `Enum` lists every value. `LawfulBEq` compares a structure field by field, for one that holds
  a function on an `Enum` type and so has no `DecidableEq`.
- Refused: a field whose type names an earlier field, `extends`, indices, and derived JSON for a
  recursive type. Write those with `structure` or `inductive`, and the instances with
  `Json.Codec` and `Db.Columns`.

## Proofs

5.1 **Check before you prove.** Every invariant and refinement is model-checked on small bounds
before a proof is attempted. *Why:* a counterexample costs seconds, a failed proof hours.

5.2 **One invariant, one name, one sentence.** Each invariant is a named `def` with a docstring
saying it in English; split conjunctions of more than three clauses so a failure names its clause.

5.3 **A vacuity check for every invariant**: an `always` property is paired with a `sometimes`
showing its guarded state is reachable. *Why:* an invariant over unreachable states passes.

5.4 **Keep abstractions boring.** A refinement map is a short total projection, or a relation;
history goes in ghosts with an erasure theorem (`System.Invariant.of_ghost`).

5.5 **Trusted code is listed in the open.** Every `axiom`, `extern`, `implemented_by`, `unsafe`
and IO file has an entry in `TRUSTED.md`: where, why it is trusted, how it is checked. Lint fails
on an unlisted one, and the axiom gate (`Tests/Axioms/`) stops compiling when a `sorry` or a new
axiom reaches a headline theorem.

5.6 **Specs say what happens at limits and on faults**: full queues, timeouts, crashes,
partitions, even if only "answers `unavailable`".

5.7 **Liveness is designed in.** A liveness property names its fairness assumption
(`System.Run.Fair`) and its measure before code is written.

5.8 **Everything is proved.** Every definition Lanes ships, and every application in
`examples/`, is proved against a spec, or binds or performs something named in `TRUSTED.md`. A
complete PASS of the checker finds bugs; a theorem is the evidence.

5.9 **A parser has an oracle, and a model a recorded run.** Every parser or encoder (in
`Lanes/Lib/`, and the protocol code of `Lanes/Web/` and `Lanes/Services/`) is compared with a
reference implementation on generated inputs, and every model of an outside service is checked
against a run recorded from a real or reference implementation; or `oracles/README.md` says why
not. *Why:* a proof says the code meets its spec. It does not say the spec reads the standard,
or the service, as others do.

Rules 5.10 to 5.13 are where bugs were found beside proofs that held. Check a change against
each before calling it proved.

5.10 **A theorem says what its claim says.** A claim that something never happens is paired
with one that the wanted thing does happen, or with a `not proved` line. A theorem about what a
function writes concludes about the state after, not only about the answer. A premise is
discharged by a type or at the place the value enters. Test each: delete the line that does the
work, and a gated theorem or a test must fail. *Why:* a theorem that still holds without the
code it describes proves nothing about that code.

5.11 **The modelled world is no kinder than the real one.** A check runs with failures and
crashes on, and one that turns them off says so in its name. A model of an outside service
allows everything the service can send, asked for or not. A generator aims at each bound: a
case at the limit and one past it. *Why:* a proof and a check are as wide as their environment,
and no wider.

5.12 **A seam names every case.** Where one component's outcome becomes another's input, the
`match` names each constructor, with no `_` and no `catch _`, and it is pure code with a
theorem or a test for each case. A value two components must agree on is passed once. *Why:* a
catch-all classes a case nobody thought about, and each side's proof stops at the seam.

5.13 **Quantities are measured.** Bytes, time, conflicts and retries are bounded in the unit
that hurts and measured at the bound, on a schedule. *Why:* no theorem here speaks of cost, so
only a measurement finds it.

Conventions:

- Before proving that a handler or migration keeps an invariant, search for a counterexample to
  it (rule 5.1). Declare the search in the application's `Check.lean`: a `Find.Problem.of` (a
  handler) or a migration search (`Lanes/Testing/FindMigration.lean`), turned into a `Find.Search`
  with `toSearch`. `lake test` runs it. The application's check executable runs it alone, with
  `find [name…] [--rows N] [--work N] [--json]` (`lake exe check find` in the template,
  `lake exe rookeryCheck find` in `examples/rookery`), and prints the state, the step and the
  clause broken (`Find.command`). `--rows` is for a handler's search.
  - A counterexample refutes the proof: the invariant is not inductive. Strengthen it, or fix
    the code.
  - A pass covers only the states, requests and contexts the search tried; the `limit:` lines of
    the test kit in `docs/CLAIMS.md` say which. The proof is still the evidence (rule 5.8).
  - A bound hit, or a run at bounds below the declared ones, is bounded, not a pass ("Build and
    checks" gives its exit code). A bound raised above the declared one may pass.
- Prove an invariant of a `Core.Actor` state machine (such as `Db.Worker`) with
  `actor_invariant [myMachine]`; it leaves the cases it cannot close as goals and lifts to every
  system under every fault model (`System.invariant_of_actor`).
- Prove that a handler keeps an invariant of the database (`Preserves`) with `Preserves.of_wp`.
  Split on the request, then `txn_wp [handler]` rewrites each transaction's postcondition to a
  goal about rows, which `grind` closes given the invariant's definitions. A `match` on what a
  read answered is split by hand, and `txn_wp` run again. The lemmas are in
  `Lanes/Db/Wp.lean`, and `Tests/Wp.lean` proves a counter with them.
- A lemma that does not mention the system a proof is about moves out of that proof's file.
  Look in these, and in core `List`, before proving a helper:
  - lists: `Lanes/Proof/List/`, at the end of the file of its topic (`Erase`, `Prefix`, `Fold`,
    else `Basic`);
  - strings and byte arrays: `Lanes/Proof/Utf8.lean`, `Lanes/Proof/ByteArray.lean`;
  - `update`, `SysState`, `run` and `Reachable`: `Lanes/Core/World.lean`;
  - a step or a run in closed form: `Lanes/Core/Run.lean`;
  - `NetEquiv` and `SysState.Equiv`: `Lanes/Proof/Equiv.lean`.
- A layer of a `Monotone` proof that reads states and messages in flight is added with
  `Monotone.and_net` (or `and_state`); more than two layers get a structure through
  `Monotone.of_iff`.
- A proof that passes about 30 lines of tactics gets named lemmas. Proof pain is a signal about
  the design.
- An axiom gate goes in `Tests/Axioms/<Area>.lean`, under the line naming its module.

## Settled

Each of these was weighed and decided. Reopen one only with new evidence.

- **Process memory is volatile.** A restart wipes in-memory state; durable state lives in
  PostgreSQL or SQLite (`docs/DEPLOY.md`). Lanes keeps no in-process journal, snapshot, or replay
  of inputs.
- **Stateless multi-instance deployment.** Lanes has no in-process clustering; instances behind a
  load balancer share only the database and propagate live changes through it (`docs/LIVE.md`).
- **Per-core event loops.** Each core owns its socket loop, gate, and pool connections on one
  thread (`Lanes/Web/IO/Cores.lean`), with blocking work offloaded to bounded offload threads
  (`Lanes/Web/Http/Offload.lean`). (The earlier multi-core actor runtime is archived on branch
  `archive/actors-v0`.)
- **Pure transactions and atomic steps.** Interaction trees, fibers with shared memory, software
  transactional memory, session types and ownership or mode types were weighed against it and
  are not built: pure `SERIALIZABLE` transactions and pure step functions give their guarantees
  with proofs Lean checks today.

## Parallel branches

Several agents work at once, each on a branch merged into the main branch. The layout gives
independent changes disjoint files; keep it that way.

- Each agent works in a git worktree of its own. Lake's artifact cache makes a new one cheap.
- A change is cut from `main` and merged into it through the merge queue, once the four checks
  pass. A release is a tag on `main` (`docs/RELEASING.md`).
- **Stacked PRs** (`gh stack`): use only for dependent layers of one change (for example, an
  implementation pull request beneath its proofs or example migration), capped at 2–3 layers.
  Keep independent changes on separate branches cut from `main`. Update a stack with
  `gh stack rebase` (stacks require a linear history; do not merge `main` into a stacked branch),
  give each pull request its own `Fixes #n` or `Part of #n` first line, and leave upper layers as
  drafts while the bottom layer is still changing so rebases do not repeat full CI runs on every
  layer.
- A pull request drops no `#print axioms` line the base has, unless its description names the
  theorem under a heading `Gates replaced` (`scripts/gates_kept.py`, on every pull request).
- Commit after every step that builds. Before reporting, merge the main branch and run the checks
  again.
- A new claim is one line of its area in `docs/CLAIMS.md`, with its status and evidence. A
  theorem it names after `proved:` gets an axiom gate in the same change. A limit that can be
  fixed is an issue labelled `known-limit`; one the design accepts is a `limit:` line there.
- Decide what is small or reversible yourself, and say what you chose in the pull request.
  Escalate to the owner only what changes direction, costs money, needs the owner's accounts, or
  cannot be undone, each with the choice you would make. A question already answered stays
  answered.
- A remote ref moves under a worktree when another session fetches: the worktrees share one
  repository. After a merge, never reset or rebase onto `origin/<branch>` by name; merge again.
  Before a push, check that `git diff origin/<branch>...HEAD --stat` names only the change's
  files.
- Type no count: the line counts in `TRUSTED.md` are written by `lake exe lanes lint --fix`. It
  also lowers the counts in `LanesCli/seams-baseline.txt`; a person adds the entry of a new file.
  Each generated line is about one file, and no committed file holds a total over the
  repository, so two branches that change different files merge without a conflict. The one
  exception is the README's trusted-line total, rounded to the nearest thousand, which `lint
  --fix` writes so that a reader sees the size of what is not proved; the rounding keeps most
  changes to trusted files from moving it. A conflict in a generated line, that total included,
  is resolved by taking either side and running `lint --fix`.

## Docs

Agents do what the docs say, so a stale doc is worse than none.

- Each fact lives in one place. Elsewhere, point to it.
- A doc describes the current state. History is in git. A reason lives with its rule in this
  file, and a claim with its evidence in `docs/CLAIMS.md`.
- Change a doc in the same commit as the code it describes.
- Name files and theorems, and leave out counts, dates and "currently" unless the number is the
  point.
- Cite files by their repository path in backquotes; `lanes lint` fails on one that does not
  exist. Name a module that is not written yet by its module name
  (`Lanes.Lib.Encoding.Base32`).
- A claim is one line: the sentence, its status word, and the theorem, check or test behind it.
  A premise that changes what the claim means is in the sentence.
- A table cell holds a name, a number or a few words. Sentences go in lists.
- Work and status live in GitHub issues.
- Plain words, one claim per sentence, one name per concept.
- A paragraph stacking more than three claims becomes bullets.
- Headings state the point.
- Quantities keep their numbers.
