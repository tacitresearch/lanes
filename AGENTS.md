# Working on Lanes

Lanes is a web framework, database layer, and verified runtime for building software in Lean 4:
pure `SERIALIZABLE` transactions over typed tables, typed routes and HTML, pure transition systems
for protocols and model checking, proved protocol and gate state machines on a per-core runtime,
proofs, models of external services, and the library applications need. This file sets the rules
for agents and people.

- `README.md` — front door and overview.
- `docs/ARCHITECTURE.md` — execution model and package map.
- `docs/CLAIMS.md` — every claim with its evidence, plus accepted design limits.
- `TRUSTED.md` — everything trusted and not proved.
- Work and fixable limits live in GitHub issues (fixable limits carry the `known-limit` label).

## Build & Checks

```bash
lake build --wfail         # library, warnings as errors (as CI builds it)
lake test                  # pure tests and live runtime tests (~2 min)
lake exe lanesCheck        # larger model checks, random runs, scale checks (~20 s; run once, not in a loop)
lake exe lanes lint        # static checks below, and that generated files are up to date
lake exe lanes lint --fix  # rewrite generated files: TRUSTED.md line counts and README total
lake exe lanesReach --app examples/<name>  # proved-runs and names, on a built example (~3 s)
lake exe lanesReach --names                # the names the documents write (~1 s)
lake exe lanes stats       # trusted-line total
```

- Run `lake build --wfail`, `lake test`, `lake exe lanesCheck`, `lake exe lanes lint`, and
  `lake exe lanesReach --names` before calling a task done. CI runs them in that order, checks
  that `lint --fix` changes nothing,
  builds and tests a generated app, checks the examples (each with
  `lake exe lanesReach --app examples/<name>`) and `bench/`, and runs `examples/rookery` in its
  own job. Documentation-only PRs are built and linted and skip the remaining jobs (see the
  `changes` job in `.github/workflows/ci.yml`).
- Tests that need PostgreSQL run when `LANES_POSTGRES=host:port` is set.
  `scripts/with-postgres lake test` starts a temporary server for the run;
  `scripts/postgres-test-server` keeps one running.
- A test missing a server or tool returns `Testing.skip name need`, prints `SKIPPED`, and is
  counted separately from passes. `LANES_REQUIRE` is a comma-separated list of `Testing.Need`
  names (`postgres`, `postgres-tls`, `postgres-prepared`, `psql`, `openssl`, `go`, `python`,
  `network`, `redis`, or `all`); skipping a required need (or naming an unknown one) fails the
  run. Applications declare custom needs with `.own`. CI's `test` jobs require `openssl` (plus
  `redis` in `live`), `rookery` requires `postgres`, and nightly `services.yml` requires
  PostgreSQL, `psql`, and `openssl`.
- `lanesTest` runs each group of tests under a limit: a group that has not ended after ten minutes,
  or after `LANES_TEST_LIMIT_S` seconds, is a failure that names the group, and the run goes on
  (`LanesTests/Live.lean`, `bounded`). A test that waits on something another thread does waits
  with a deadline of its own and fails by assertion.
- **Small bounds on every PR, large bounds on a schedule.** Each example's `lake test` stays under
  a minute, and PR CI under ten minutes. Model checks have a small exact version in `lake test`
  (still reaching every `sometimes` witness) and a large exact version in `LanesTests/Large.lean` run
  nightly via `lake exe lanesCheck --large` (`.github/workflows/large.yml`), which also measures
  each default bound in `LanesTests/Bounds.lean` (at the bound, past it, and linear up to it).
  `scripts/bounds.py` fails on any bound no test names. Never move an over-budget check solely to
  the schedule—shrink the small version instead.
- Test binaries print via `Lanes.Testing.report` (`Lanes/Testing/Run.lean`), exiting `1` on
  failure and `2` when a model check hits a bound (not a pass). Pass `--json` to print one JSON
  object (`lake test -- --json`, `lanes check --json`, `lanes lint --json`). `Report.ok` requires
  a complete search; `Report.passed` is only for explicitly bounded checks named as such.
- Pin the Lean toolchain in `lean-toolchain` and update it in a PR of its own. Lanes requires no
  external packages.

### Lake's artifact cache

Enabled for Lanes, examples, and generated apps (`enableArtifactCache` and `restoreAllArtifacts`).
Checkouts on the same machine share build outputs via hard links from `.lake/build`.

- Never edit files inside `.lake/build` in place—they are shared with the cache.
- `lake build --wfail` reports warnings only for modules compiled in this checkout, not cached
  ones. For a clean rebuild from source, remove `.lake/build` and run `LAKE_CACHE_DIR= lake build`.
- Lake hashes sources and imports, not `include_str` targets. Declare every embedded file as an
  `input_dir` or `input_file` in `lakefile.lean` and add it to the library's `needs`.

### After editing `LanesCli/templates/`

1. Run `lake build lanes`.
2. Regenerate `examples/counter`: move it aside, run
   `lake exe lanes new counter --dir examples/counter --lanes-path ../..`, and restore its
   `lake-manifest.json`.
3. Build and test `examples/counter`. (`lake test` fails whenever the template and
   `examples/counter` drift.)

### What `lanes lint` checks

`lanes lint` is text-based; `lanesReach` reads the built modules (`proved-runs` and `names`, below).

- `no-sorry`: no `sorry`, `admit`, or `sorryAx`.
- `trusted-listed`: `partial`, `unsafe`, `axiom`, `panic!`, `unreachable!`, `implemented_by`,
  `extern`, `native_decide`, `bv_decide`, `+native`, `ofReduceBool`, `.c`, and `.h` appear only
  in files listed in `TRUSTED.md` with a line count (or third-party version + SHA-256).
- `trusted-size`: every trusted file matches its line count in `TRUSTED.md`.
- `trusted-total`: `README.md`'s trusted-line total matches `lanes stats` to the nearest thousand.
- `layering`: enforces one-way package imports (`LanesCli/Layers.lean`).
- `pure-no-io`: under `Lanes/` outside `**/IO/**` and `Testing`, forbids `Std.Async` and `IO/`
  imports and `IO` (except `IO.Error`), `BaseIO`, `EIO`, `Async`, `Mutex`, and `Promise` outside
  the 9 shell-handle interface and OS crypto binding files (`LanesCli/Lint.lean`).
- `links`: every backticked repository path in `*.md`, `docs/**/*.md`, `README.md` files, and Lean
  comments exists.
- `claims`: every `proved:` name in `docs/CLAIMS.md` matches a `#guard_msgs in #print axioms` gate
  in `LanesTests/Axioms/` or an example's `Proofs/Axioms.lean` (single line before any `#exit`,
  expecting only the three standard axioms, in a module built by its lakefile), and every quoted
  `trusts:`/`trusted:` title matches a heading or assumption in `TRUSTED.md`.
- `seams`: files under `**/IO/**` may not add catch-all arms (`| _ =>`, `| x =>`, or `catch e =>`
  not ending in `throw e`) (`LanesCli/Seams.lean`).
- `block-discarded`: rejects `.block` discarded via `toBaseIO`, `toIO'`, or a `try` returning
  `()`, where Lean's compiler may drop the pure `Task.get` wait (issue #583). Use
  `IO.wait (← x.asTask)` to wait unconditionally.
- `oracles`: every protocol module and service model has an entry in `oracles/README.md` naming an
  oracle or explaining why none exists, with valid paths.
- `twins`: under `Lanes/` and `examples/`, no declaration beside one of its namespace named as its
  replacement: suffix `E`, `ME`, `Typed`, `Safe`, `With`, `2`, `New`, `Old`, `Legacy` (and `M`, `'`
  on a function), or prefix `Effect`, `Typed`, `Raw` (`LanesCli/Twins.lean`). Under `Lanes/`, no
  comment saying `legacy`, `deprecated`, or `kept for`.
- `concurrency-surface`: outside tests and the fixed runtime/service `**/IO/**` allowlist
  (`LanesCli/Lint.lean`), forbids `CloseableChannel`, `Std.Sync.Channel`, `Std.Channel`, and
  `.dedicated`.
- `no-silent-adapter`: under `Lanes/` outside `Testing`, forbids declaration or field defaults
  (`:=`) that silently return `pure .unknown`.

### What `lanesReach` checks

`lake exe lanesReach` loads the built modules and follows what definitions name through bodies
and types (`LanesReach/Graph.lean` has the spec). Theorems are not followed: a proof does not run.

- `proved-runs`, the gate: `lake exe lanesReach --app examples/<name>`, from the repository root
  after building the example. Every executable definition of the example's own in the statement
  of one of its gated theorems is reached from its `main`. The statement is read through `Prop`s,
  types, and models. Library definitions are not judged.
- `unproved-spec`: in `--app` when gated theorems exist, every executable `App.Spec` definition of
  the application reached from `main` is named in the statement of at least one gated theorem (and
  `writeBypasses` forbids direct references from the application's production code to guarded
  store, worker, pruner, and serving declarations outside `App.run` and `App.withStore`).
- **The library has a report, not a gate**: `lake exe lanesReach --library` (every example
  built) prints the executable library definitions that gated theorems name and nothing reaches
  from `Lanes.Http.serve` or from what the examples' production code calls; `--unused` adds the
  definitions nothing reaches. It is advisory, exits 0, and is run by hand after a cleanup wave.
  The library gate turns on once internals are `private` and the public definitions are the roots.
- `--library --public-roots [--only <path>]` takes the server and every declaration that is not
  `private` for roots, and lists each public definition that nothing calls; advisory, exits 0.
- `--why <name>` prints how a name is reached, `--subjects <theorem>` what a theorem is about,
  `--json` the gate's findings as JSON, and `--fixture` runs the checks' own tests (and those of
  `twins`).
- `names`: every dotted name a Markdown file writes in backquotes with a capital first
  (`Http.Site.serveBackend`) is a run of consecutive parts of a declaration's or a module's full name.
  `lake exe lanesReach --names` reads the files outside the examples against the built modules of
  `Lanes/`, `LanesTests/` and `LanesCli/`; an example's gate reads the example's own files against
  the example and the test kit. A name of an example in a document outside it is written from the
  example's namespace (`Shop.Web.router`) and is checked against the example's text only.
- **Not caught by `names`**: single words, names in Lean comments, names that begin in lower
  case, and a name that still exists and no longer does what the sentence says.
- **Not caught**: a function `main` reaches that calls dead code only on a path no request takes;
  a definition named only in a reached function's type; two functions that both run, with the
  theorem on the lesser; and an example's theorem about a library definition nothing serves.

### Oracles

`oracles/README.md` maps every protocol module and model to its reference oracle:

- `lake exe lanesOracle --cases 100000 [package…]` compares against Go/Python references;
  `--record` rewrites the answers replayed by `lake test`.
- `oracles/moto/run.sh`, `oracles/postgres/run.sh`, and `oracles/redis/run.sh` start the service,
  run Lanes's client against it, and check the trace against the model (`--record` updates the
  recorded traces).
- `oracles/postgres/run.sh --version 18.7` builds PostgreSQL from pinned source via
  `oracles/postgres/build.sh` into `.cache/postgres` (~4 min per version; set
  `LANES_ORACLE_CASES=40` for a quick run).

### Front-end tests and proof tooling

- Drive front ends purely with `Http.Loopback` (no socket) and live processes with
  `Http.Client.fetch` (`examples/README.md`, "Testing a front end"). Never craft raw HTTP by hand.
- `scripts/lean-goals` queries a persistent Lean LSP for diagnostics and proof goals at
  `LINE[:COL]` (1-indexed line, 0-indexed column) without rebuilding:

  ```bash
  scripts/lean-goals --daemon Lanes/Web/Http/WireSound.lean 1710 1702:4
  scripts/lean-goals Lanes/Web/Http/WireSound.lean 1710
  scripts/lean-goals --stop
  ```

  Pass `--reopen` after changing imports, and still run `lake build` before committing.

## Design & Architecture Principles

- **Separate essential from accidental state.** Specs, tables, and component state hold only what
  the problem requires; a cache or index is a separate view with a theorem tying it to its source.
- **Write the spec first.** Even five lines—model-check it before implementing or proving. An
  interface that cannot be specified is not ready.
- **Deep modules, narrow interfaces.** Prefer a few functions over an opaque state and a small
  state machine over thin forwarding layers.
- **Don't complect.** Keep values apart from identity, `DbM`/`step` apart from scheduling, and
  policy apart from mechanism. A function that decides and performs is two functions.
- **End-to-end checks at the ends.** Duplicate suppression, ordering, and recovery belong at the
  endpoints (request ids, idempotency keys, the spec's operation); transport retries are only an
  optimisation.
- **Layers run one way** (enforced by lint `layering`, `LanesCli/Layers.lean`):
  - Production layers (`Directory == Library == Layer`, zero model/checker/proof/testing imports):
    `lib` (`Lanes/Data/`, `Lanes/Lib/`) → `runtime` (`Lanes/Runtime/`) → `db` (`Lanes/Db/`) → `web`
    (`Lanes/Web/`) → `ext` (the extension modules of `Lanes/Db/` and `Lanes/Web/`) → `lanes`
    (`Lanes.lean`, lean production umbrella).
  - Verification & test layers (never imported by production): `model` (`Lanes/Model/`,
    `Lanes/Outside/`) → `check` (`Lanes/Check/`) → `proofs` (`Lanes/Proof/`, `Lanes.Proofs`,
    `*Sound`); `testing` (`Lanes/Testing/`).
  - Services (`Lanes/Services/`) may import core; core never imports a service. Production service
    umbrellas (`Lanes.Services.{Postgres,Redis,S3,Oidc,Sqlite}`) pull in zero verification or test
    modules (checked transitively by `lanes lint`).
  - The library uses no Mathlib or CSLib (an application may use them in its proof files only).
- **One concept, one name.** Use consistent names across code, specs, and docs, and encode units
  and bounds in names (`timeout_ms`, `batch_max`).
- **Weigh reach against total cost.** Judge any library feature by what it enables for Lean users
  against its code, proofs, trusted lines, conceptual load, and coupling to non-users. Keep
  universal infrastructure protocols (PostgreSQL, SQLite, S3, Redis, HTTP, WebSockets, TLS,
  OAuth/OIDC) and small high-value primitives; leave fast-changing SaaS vendor REST SDKs and large
  stdlib clones in userland or separate packages. State this trade-off in PRs.
- **Every line earns its place.** Weigh what a change buys against its lines, states, and knobs,
  always considering the zero-line option (delete the path, accept the behaviour, or enforce it in
  a type/schema). Add a guard only when a current writer can produce that state; fail loudly at
  the entry boundary. Rewrite old code to fit the right design rather than layering workarounds.
- **Make illegal states unrepresentable.** Use sum types carrying their own data instead of record
  flags, and subtypes/`Fin` for bounds. A state ruled out by types needs no invariant proof.
- **Parse, don't validate.** Adapters and routers turn bytes into typed requests once at the edge;
  pure logic (`DbM`, `Router`, `step`) never sees raw strings or unchecked numbers.
- **Data, calculations, actions.** Requests, transactions, messages, and effects are data; pure
  logic (`DbM`, `Router`, `step`, helpers) is pure and total; only the runtime and adapters
  perform IO.
- **Pure logic never runs IO.** Transactions are pure `TxnM`/`QueryM` (`DbM`) values, and a
  protocol or worker `step` returns effects as data. External work is written as an outbox row or
  handed to an adapter whose result returns as an input, keeping the semantics a plain transition
  system so checks and proofs run the real code.
- **Explicit options.** Pass one `structure Config` with named fields at startup—no global
  settings or environment lookups inside logic.
- **Bound everything.** Every queue, map, retry, and batch carries a maximum in its type or
  `Config`, and the spec defines limit behaviour (refuse, shed, wait).
- **Bind only what touches physics.** Decide and prove in Lean; bind only what Lean cannot express
  (timing, OS, crypto), keep a Lean reference beside each binding, and list all C in `TRUSTED.md`.
- **The runtime is the error kernel.** Only per-core loops, adapter IO, and bound C are trusted;
  keep them small so one connection's failure never corrupts another.
- **Crash-only.** No clean-shutdown state to flush: every boot starts cold from the database and
  recovers in-flight work from durable rows (migrations, outbox jobs, idempotency keys).
- **Outbound requests have an id and a deadline.** Any retryable request is idempotent or its spec
  defines repeat semantics.
- **One transaction, one atomic transition.** Multi-row or multi-table updates run in one
  `SERIALIZABLE` `DbM` transaction (`TxnM`), never split across requests or shared mutable memory.
- **Batch at the edges.** Adapters batch wire IO, pool queries, and worker rounds while pure
  handlers and steps process one request or event at a time.
- **Back-pressure with bounded gates and queues.** Each core's gate (`pending_max`), offload queue
  (`offload_max`), and connection pool (`Pool.Config.max`) are bounded and refuse excess work with
  `503`.
- **An adapter decides nothing in IO.** Split every adapter into a pure function or machine that
  decides, a model of the service (`Rpc.Server`, `Lanes/Model/Rpc.lean`), and an IO shell that
  only performs.
- **Memory is for state you can lose; what invariants mention lives in the database.** A restart
  wipes process memory, and each instance has memory of its own. Caches, connections, pools, live
  watches, rate limits, and per-socket state may live in memory because losing them or reading a
  stale copy breaks no invariant. Anything durable, shared across instances, or mentioned by an
  invariant lives in the database (`docs/DEPLOY.md`), updated in one pure `DbM` transaction, with
  external effects written to an outbox row in the same transaction. Applications refuse to start
  if database tables differ from their declared schema (`Postgres.Database.prepareSchema`).
- **Core vs. Extensions.** Core holds `DbM`, HTTP, `Http.Route`, HTML, `Router.decide` (request
  security policy: auth, CSRF, CORS, body limits), opt-in live reactive queries (`Live`, disabled
  unless `liveTables` is non-empty), the per-core runtime, and the checker. Extensions (`App.Spec`,
  Jobs, Lease, Prune, Idempotency Keys, `Auth.Rows`, OAuth/Sign-in; `LanesCli/Layers.lean`) and
  Services (PostgreSQL, SQLite, S3, Redis, OIDC) are plain data and clients that plug into Core with
  zero new framework machinery: tables in `lanes_data schema`, `TxnM` functions with composable `wp`
  lemmas, optional mounted `SubRouter`s, and optional `App.Worker` specs. Extensions and services may
  import Core; Core never imports an extension or service (enforced by `lanes lint`).
- **Structural checks (enforced in reviews and sweeps):**
  1. Every type parameter has at least two production instances.
  2. Every free monad has one interpreter, or a theorem tying its interpreters together.
  3. Every model event has a theorem that uses it.
  4. Every IO-held `Ref` or queue is either a losable cache or listed as a known limit.

## Code & Style

### Inside `DbM`, `Router`, `step`, and their helpers

- Express pre/postconditions via types (subtypes, `Fin`), a theorem beside the function, or a spec
  invariant; use `assert!` only at untrusted adapter boundaries.
- Total by default (structural recursion or `termination_by`). `partial`, `unsafe`,
  `implemented_by`, and `extern` belong only in files listed in `TRUSTED.md`.
- Branch on the request or message once at the top: one `match`, one short handler per constructor
  (one proof goal each), with branch-free collection helpers. Keep functions under ~70 lines.
- No `IO.Ref`, `ST`, or `unsafe` in logic; use `do` with `mut` only when clearer.
- Return `Except` or a sum type for errors and fail closed at boundaries. Never use `panic!`,
  `default`, or silent skips.
- Name units and bounds explicitly and group with namespaces.

### Lean conventions

- Library files use the module system: `module`, `public import`, then `@[expose] public section`.
  Mark definitions that reference private helpers `@[no_expose]`.
- Define concrete schemas and handlers with `lanes_data schema` / `abbrev` so typeclass resolution
  sees their underlying `TableMap` fields.
- Template syntax is scoped (`open scoped Lanes.Html`): `<tag>` has no space after `<`, while
  `a < b` is comparison. Keep views and `main` on `import Lanes` so external syntax (e.g., Mathlib
  tokens) cannot collide with HTML tags.
- In `do` blocks, `(← action)` inside `a || b` or `a && b` executes unconditionally; bind it first
  when short-circuiting matters.
- Lean does not update objects in place once shared across threads, and state across an `await`
  moves to the task system. Keep hot state on one thread in an `IO.Ref` accessed via `modifyGet`.
- Destructure pairs by pattern (`let (a, b) := f x`) when updating large state in the first
  component; projections (`.1`, `.2`) keep the pair and old state alive.

### Naming

- **Name things by what they are, never by what they replaced.** Avoid sibling qualifiers
  (`Typed`, `Untyped`, `New`, `Old`, `Legacy`, `Safe`, `Simple`, `2`); when a twin is deleted,
  drop the qualifier in the same PR.
- **Let namespaces carry context.** Write `Postgres.Database`, `Db.Raw`, and `Chat.Cmd`, never
  stuttering the namespace inside the identifier (`PostgresDatabase`, `ChatCmd`). Avoid sharing a
  short name across commonly co-opened namespaces for unrelated concepts.
- **Casing:** `UpperCamelCase` for types, structures, namespaces, and `Prop` predicates
  (`Preserves`, `Valid`); `lowerCamelCase` for values and functions; `snake_case` naming subject
  then property for theorems (`get_upsert`, `invariant_sql`); acronyms as words (`Http`, `Sql`,
  `Json`, `Sse`).
- **Fixed suffixes:** `?` returns `Option`; units go last (`_ms`, `_s`, `_bytes`); bounds end in
  `_max` / `_min` (`body_max`, `pending_max`, `backoff_max_ms`). Keep `M` on monad types (`DbM`,
  `QueryM`, `TxnM`) and monadic lifts of pure combinators (`mapM`, `foldlM`), never on native
  `DbM` actions or `Prop` invariants (`Queue.enqueue`, `Keys.once`, `Queue.Has`, not `enqueueM`).
- **Canonical glossary (one concept, one word):**
  - **command** (`Cmd`): a member of an application's closed `App.Spec` write alphabet
    (`RouteProgram.runCmd` / `withCmd`).
  - **transaction** (`TxnM`) / **query** (`QueryM`): pure `DbM` database computations.
  - **store** (`Db.Store`, `App.LinkedStore`, `App.StoreHandle`): the database interface;
    **database** (`Postgres.Database`, `Sqlite.Database`, `Memory.Database`): a concrete engine.
    Keep `Backend` internal to per-core driver wiring.
  - **route** (`Http.Route`, `Http.Path`, `Http.Query`) vs **endpoint** (`Http.Endpoint`, a route
    bound to an `Access` policy and handler).
  - **`Preserves` / `StepPreserves`**: single-schema invariant preservation; **`Migration.Keeps`**:
    two-schema invariant transport across a migration.

### Comments

Code reads bare. A comment earns its line only when a competent reader would otherwise make a
wrong change and no name, type, theorem, or test can carry the fact. Three one-line kinds pass:

- **Upstream/library behaviour the code cannot show:**
  `-- PostgreSQL takes no predicate lock on the row ON CONFLICT finds.`
- **Ordering or timing constraint a reorder would silently break:**
  `-- Recorded in the core's pending table before sending, so an immediate reply finds its waiter.`
- **Measurement rule a type cannot express:**
  `-- Rollbacks are read after the pool closes, when every backend has reported.`

Reach first for a unit-bearing name, a type, a pinning test, or a cleaner design. A "careful, this
breaks when" comment marks a bug: fix it or file it. Keep only a one-line file `/-! -/` header and
an invariant's one-sentence docstring; omit function summaries, obvious field docs, code
restatements, design arguments (put those in commit messages), and history.

### Anti-patterns (never)

1. **No sentinel strings or stringly-typed domain ids:** `String` is for human text and wire
   payloads at boundaries; never use `""` or `"0"` for `Option`, and give domain ids, session
   keys, and credential sources their own types.
2. **No positional pairing or unnamed 3+-tuples in public APIs:** Pair related values (like a
   `Worker` and its IO adapter) in one record (`App.BoundWorker`), and return named structures
   (`Auth.Verified`) instead of unnamed 3+-tuples (`A × B × C`) or positional `Fin xs.length`
   tables.
3. **No silent broken defaults for required adapters:** Never default a required IO adapter to
   `pure .unknown` or a no-op (`no-silent-adapter`); use dependent `Empty.elim` defaults when
   uninhabited so inhabited call types fail at compile time if omitted.
4. **No duplicate statement of derived facts:** Derive `schema`, `liveTables` (`live table`), and
   Day-1 table DDL (`Migration.ofSchema`) from the single `lanes_data schema` declaration, or tie
   duplicates together with a compile-time `rfl` / `#guard` / theorem.
5. **No unlisted actors, channels, or dedicated threads:** `CloseableChannel`, `Std.Channel`, and
   `.dedicated` threads are forbidden outside the runtime/service allowlist in `TRUSTED.md`
   (`concurrency-surface`).
6. **No numbers or booleans encoding multi-case states ("boolean blindness"):** Use sum types
   (`Cores.Phase`, `Auth.Source`) instead of `0`/`1` `Nat`s or bare `Bool` arguments.
7. **No headline app proofs bypassing `App.Spec`:** Every `App.Spec` reached from `main` must be
   named by at least one axiom-gated theorem (`unproved-spec`).

### Where code goes

- Place each module in the directory of its concern (`docs/ARCHITECTURE.md`).
- Put IO-performing files in an `IO/` subdirectory and list them in `TRUSTED.md`.
- Put vendor clients, models, fakes, and presets in `Lanes/Services/<Name>/` with a `README.md`
  naming client, model, oracle, and status (`Lanes/Services/README.md`).
- Keep protocols (HTTP, SigV4, OAuth) and service shapes (`Lanes/Outside/`) in core.

### What to import

- `import Lanes`: API, executable code, and proof toolkit (no services).
- `import Lanes.Services.<Name>`: one service; `import Lanes.Services`: all services and soundness
  theorems except SQLite (which links C; `Lanes/Services/README.md`).
- `import Lanes.Proofs`: framework soundness theorems (`…Sound` modules). Tests and example
  proofs import what they cite.
- `import Lanes.Testing`: test kit for tests only, never linked into serving binaries. Service
  fakes live beside their service (`Lanes.Services.S3.Testing`).

### `lanes_data`

Prefix a `structure` or `inductive` with `lanes_data` when deriving what Lean cannot derive
without linking `Lean`: JSON, `Enum`, field-by-field `LawfulBEq`, or a database `table`. Plain
`DecidableEq`/`Repr`/`Hashable` types stay regular declarations.

```lean
lanes_data structure Todo where
  id : Int64
  owner : Int64
  title : String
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

- `ToJson, FromJson` (always paired) generate `LawfulJson` and `NonNullJson`, and `PlainJson` (what
  `Jobs.Payload.json` asks) when every field's type has it. Structures encode as
  objects omitting `null` fields; constructors encode as their name or a single-field object.
  Field types need all three classes (`Option α` needs `NonNullJson α`).
- `table` declares a `TableOf` (`todos`) with its laws and each index (`todos.byOwner`). Columns
  are key fields followed by remaining fields (`Int64`, `ByteArray`, `String`, `Bool`, or `Option`
  thereof; `Lanes/Db/Columns.lean`). PostgreSQL names default to `snake_case` (indexes prefixed by
  table name) unless given explicitly.
- `Enum` enumerates all values; `LawfulBEq` compares structures field-by-field (useful when a
  field is a function over an `Enum`).
- Unsupported: dependent fields, `extends`, indexed families, and derived JSON on recursive types
  (write those with `Json.Codec` and `Db.Columns`).

## Proofs & Verification

- **Check before you prove.** Model-check every invariant and refinement on small bounds before
  attempting a proof—a counterexample costs seconds, a failed proof hours.
- **One invariant, one name, one sentence.** Make each invariant a named `def` with a one-sentence
  English docstring; split conjunctions of more than three clauses so failures pinpoint the broken
  clause.
- **Vacuity check every invariant.** Pair every `always` property with a `sometimes` witness
  showing the guarded state is reachable.
- **Keep abstractions boring.** Use a short total projection or relation for refinement maps
  (`Model.Refines.of_map`), and keep history in ghosts when needed.
- **List all trusted code openly.** Every `axiom`, `extern`, `implemented_by`, `unsafe`, and IO
  file has an entry in `TRUSTED.md` stating where, why, and how it is tested. Lint rejects
  unlisted trusted code, and axiom gates (`LanesTests/Axioms/`) fail if a `sorry` or non-standard axiom
  reaches a headline theorem.
- **Specify limits and faults.** State behaviour on full queues, timeouts, crashes, and
  partitions, even if only "answers `unavailable`".
- **Design liveness in.** State the fairness assumption (`Model.FairRun` / `Model.LeadsTo` or
  `Check.live` `Lasso` obligations) and measure before writing code.
- **Everything is proved.** Every definition Lanes ships and every example in `examples/` is
  proved against a spec, or listed in `TRUSTED.md`. Passing a model check finds bugs; a theorem is
  the evidence.
- **Oracles for parsers, recorded runs for models.** Compare every parser/encoder (`Lanes/Lib/`,
  protocol code in `Lanes/Web/` and `Lanes/Services/`) against a reference on generated inputs,
  and check every service model against recorded runs from a real/reference service (or justify
  the omission in `oracles/README.md`).

Check every proved change against the four places bugs hide beside passing proofs:

- **A theorem says what its claim says.** Pair negative claims with a positive existence theorem
  (or a `not proved` line); conclude about post-state, not just return values; discharge premises
  by type or at the boundary. Mutation test mentally (or with `scripts/mutants.py`): deleting the
  working line must break a gated theorem or test.
- **The modelled world is no kinder than reality.** Keep failures and crashes enabled in checks
  (any check disabling them says so in its name); service models admit everything the real service
  can send, solicited or not; generators hit both each bound and one past it.
- **A seam names every case.** Where one component's outcome feeds another, `match` every
  constructor with no `_` or `catch _`, in pure code with a theorem or test per case. Pass shared
  values once.
- **Quantities are measured.** Bound bytes, time, conflicts, and retries in the unit that hurts
  and measure at the bound on a schedule (`LanesTests/Large.lean`, `LanesTests/Bounds.lean`).

### Proof tactics and conventions

- **Counterexample search first:** Declare `Find.Db.Problem` (`Lanes/Testing/FindDb.lean`) or
  `Find.Migration.Problem` (`Lanes/Testing/FindMigration.lean`) as `Find.Search` via `toSearch` in
  the app's `Tests/Main.lean`. `lake test` runs them, or run them directly via
  `find [name…] [--rows N] [--work N] [--json]` (`lake exe check find`; `Find.command`). A
  counterexample shows the invariant is not inductive; a pass covers only the tried bounds
  (`docs/CLAIMS.md` lists limits) and is not a proof; hitting a bound or running below declared
  bounds exits `2`.
- **Transactions:** Prove `DbM` invariants with `DbM.wp_sound` / `db_wp` (`Lanes/Db/DbMSound.lean`,
  `LanesTests/DbM.lean`) and lift per-transaction preservation to all store histories via
  `DbM.Store.invariant_sql` (`Lanes/Db/DbMStoreSound.lean`).
- **Shared lemmas:** Move system-independent helpers out of proof files and check core `List` plus
  these locations before writing new lemmas:
  - lists: `Lanes/Proof/List/` (`Erase`, `Prefix`, `Fold`, `Basic`);
  - strings and byte arrays: `Lanes/Proof/Utf8.lean`, `Lanes/Proof/ByteArray.lean`;
  - transition specs, refinement, weak-fairness liveness: `Lanes/Model/Spec.lean`;
  - external service models (`Rpc.Server`): `Lanes/Model/Rpc.lean`.
- **Refactor long proofs:** Extract named lemmas once a proof passes ~30 tactic lines; proof pain
  signals a design issue.
- **Axiom gates:** Add new gates to `LanesTests/Axioms/<Area>.lean` under the module's heading.

## Settled Decisions

Reopen only with new evidence:

- **Process memory is volatile.** Restarts wipe in-memory state; durable state lives in PostgreSQL
  or SQLite (`docs/DEPLOY.md`).
- **Stateless multi-instance deployment.** Instances behind a load balancer share only the database
  and propagate live changes through it (`docs/LIVE.md`).
- **Per-core event loops.** Each core owns its socket loop, gate, and pool connections on one
  thread (`Lanes/Web/IO/Cores.lean`), offloading blocking work to bounded offload threads
  (`Lanes/Runtime/Offload.lean`).
- **Pure transactions and atomic transition steps.** Logic is written as total pure `SERIALIZABLE`
  `DbM` transactions and pure `step` transition systems, keeping verification direct in Lean's
  kernel.

## Parallel Branches & Docs

### Working across branches

- Use a dedicated git worktree per branch (Lake's artifact cache keeps new worktrees cheap) and
  keep independent changes in disjoint files.
- Cut branches from `main` and merge through the merge queue once all checks pass. Releases are
  tags on `main` (`docs/RELEASING.md`).
- **Stacked PRs** (`gh stack`): use only for 2–3 dependent layers of one change; keep independent
  changes on separate branches from `main`. Update with `gh stack rebase` (linear history; do not
  merge `main` into a stacked branch), start each PR description with `Fixes #n` or `Part of #n`,
  and keep upper layers in draft while the bottom layer moves.
- **A replacement lands with its predecessor's deletion.** Never merge a new type or function
  that supersedes an old one unless the old one is deleted and its theorems moved in the same PR
  (`twins` rejects a pair by name, and `proved-runs` an example's theorem left on the old one).
- Never drop a `#print axioms` gate from the base branch unless listed under a `Gates replaced`
  heading in the PR description (`scripts/gates_kept.py`).
- Commit after every step that builds; before reporting done, merge `main` and re-run the checks.
  Because worktrees share one repository, remote refs move when another session fetches: never
  reset or rebase onto `origin/<branch>` after a merge—merge again, and verify
  `git diff origin/<branch>...HEAD --stat` before pushing.
- Never type trusted line counts by hand: run `lake exe lanes lint --fix` to update `TRUSTED.md`
  and `README.md`'s rounded trusted total. Resolve conflicts in generated counts by taking either
  side and re-running `lint --fix`.
- Update `docs/CLAIMS.md` (with axiom gates for any `proved:` theorem) or `known-limit` issues in
  the same PR that changes behaviour.
- Make small, reversible decisions yourself and note them in the PR; escalate only direction
  changes, spend, owner accounts, or irreversible actions (with your recommended choice).

### Documentation discipline

- **Single source of truth:** Each fact lives in one place; link to it elsewhere.
- **Current state only:** Describe what exists now—history belongs in git, rationale in commit
  messages, claims in `docs/CLAIMS.md`, work in GitHub issues. Update docs in the same commit as
  the code they describe.
- **Exact references:** Cite files by backticked repository path (checked by `lanes lint`), or by
  module name if unwritten. Avoid dates, "currently", and non-essential counts; keep real
  quantities with their units.
- **Crisp prose:** Plain words, one claim per sentence, headings that state the point, short table
  cells (put sentences in bullet lists), and bullets instead of paragraphs stacking >3 claims.
