# First app tutorial

This walkthrough takes you from zero to a running, tested, and formally verified Lanes web
application — and then walks through adding a new command, route, test, and proof.

## 1. Install `lanes` and scaffold an app

You need [elan](https://github.com/leanprover/elan), `git`, and a C compiler (`build-essential` on
Linux or `xcode-select --install` on macOS).

Install the standalone `lanes` CLI from the latest GitHub Release (into `~/.local/bin` by default;
override with `LANES_INSTALL_DIR` or pin a release with `LANES_VERSION`):

```bash
curl -fsSL https://raw.githubusercontent.com/tacitresearch/lanes/main/scripts/install.sh | bash
```

Create a new application directly — no throwaway host project needed:

```bash
lanes new my-app
cd my-app
```

The standalone `lanes` binary pins `lakefile.toml` to its own release tag (`v0.3.0`) by default so
`lake` downloads prebuilt release artifacts automatically (override with `--rev <tag>` or pass
`--lanes-path <dir>` when developing against a local Lanes checkout).

## 2. Run the app and its checks

Start by running the generated test suite (unit tests, `Http.Loopback` browser tests, `Find.Db`
counterexample search, and `Check.Service` model checking):

```bash
lake test
```

Now launch the development server. `lanes dev` builds the binary, serves it against an in-memory
store (`--memory`), and automatically rebuilds and restarts whenever you save a file:

```bash
lake exe lanes dev
```

`--memory` chooses a temporary database. Process memory (`Lanes.Mem`) is independent of that choice.
If you set `DATABASE_URL`, run `lake exe lanes dev --configured-store` to use that database.
For SQLite, keep the file outside the watched tree, for example `sqlite:../my-app.db`.
Creating, editing or removing the project's `.env` restarts the server. Other hidden files are ignored.

Open the printed URL (by default `http://127.0.0.1:8080`) in your browser and click **Add one**.
Open a second tab to the same URL: the counter updates live via `/_lanes/live` Server-Sent Events.

In another terminal, inspect the route table that your router declares as pure data:

```bash
lake exe lanes routes
```

## 3. Tour the generated layout

Every Lanes application uses the same slot layout (`docs/APP_LAYOUT.md`, enforced by `lanes lint`):

```text
my-app/
├── MyApp/
│   ├── Config.lean       # Typed startup config + Environment.Reader
│   ├── Schema.lean       # lanes_data tables and database schema
│   ├── Migrations.lean   # Schema migrations run at startup
│   ├── Domain.lean       # Pure QueryM reads, TxnM writes, commands, App.Writes, invariants
│   ├── Web.lean          # Typed Http.Route values, HTML views, Http.SubRouter
│   ├── Model.lean        # Model-checker setup (linked into tests/proofs, not the binary)
│   └── Serve.lean        # Pure App.Config wiring
├── Main.lean             # Imperative shell: loads env, passes drivers to App.run
├── assets/style.css      # Embedded static stylesheet
├── Tests/                # Fast tests & model checks (imports no proofs)
├── Proofs/               # Lean 4 kernel theorems & lanes_gate axiom gate
├── SPEC.md               # Generated verification receipt checked by lanesReach
└── .env.example          # Generated environment template
```

Notice the boundary:

- `MyApp/Schema.lean`, `MyApp/Domain.lean`, and `MyApp/Web.lean` are pure Lean with zero IO.
- `Main.lean` is the thin imperative shell that reads environment variables and hands database
  drivers to `App.run`.
- `Tests/` does not import `Proofs/`. The runner explicitly builds the proof target and
  reports failures alongside the tests, which can still run while you repair a proof.

## 4. Evolve the app: add a `reset` command and route

Suppose you want a **Reset** button that sets the main count back to `0`.

### Step A: Add the transaction and command in `MyApp/Domain.lean`

Add a pure `TxnM` transaction and a new constructor to `Cmd`, then wire it into `cmdHandler`:

```lean
/-- Reset the main count back to `0`. -/
def reset : TxnM MyAppDb MyAppError Count := do
  let next : Count := { name := mainKey, value := 0 }
  MyAppDb.countsRef.upsert_ next
  return next

lanes_data inductive Cmd : Type → Type where
  | increment : Cmd Count
  | reset : Cmd Count
  deriving CmdKind, Repr

def cmdHandler (config : Config) : CmdHandler MyAppDb MyAppError Cmd where
  run
    | .increment => increment config.limit
    | .reset => reset
```

Because `writes` wraps `cmdHandler` in `App.Writes`, every database write in the app must go
through this closed command set.

### Step B: Add the route, handler, and form in `MyApp/Web.lean`

Declare a typed `Http.Route`, add a handler calling `Http.HandlerM.cmd`, register it as an
`Http.Endpoint.write` on your `Http.SubRouter`, and render a `<Form>` in your view:

```lean
namespace Routes
def home : Http.Route Unit := .get .root
def increment : Http.Route Unit := .post (.seg "increment")
def reset : Http.Route Unit := .post (.seg "reset")
end Routes
```

```lean
def reset (request : Http.Request) : Http.HandlerM MyAppDb MyAppError Cmd Http.Response := do
  return answer request (← Http.HandlerM.cmd Cmd.reset)
```

In `subRouter`:

```lean
  endpoints := [
    .read "home" Routes.home .anon fun r => home r.request,
    .write "increment" Routes.increment .anon fun r => increment r.request,
    .write "reset" Routes.reset .anon fun r => reset r.request,
    .static "assets" [stylesheet, Hx.script]
  ]
```

Add a second form after the increment form in `MyAppView`.

```lean
    <Form route={Routes.reset} csrf={.originOnly}>
      <button type="submit">"Reset"</button>
    </Form>
```

### Step C. Test Reset with the existing fault budgets

Keep `checked` and its original checks. Appending Reset to every existing request multiplies
the interleavings. In `Tests/Service.lean`, add two smaller scenarios after `modelCheck`.
The first substitutes Reset for the page read. The second interleaves an increment, a Reset
and a read. Both reuse the same crash, failed store and unknown store budgets.

```lean
def resetChecks : IO (List Testing.Result) := do
  let inc := Web.Routes.increment.request () () [("origin", testOrigin)]
  let resetReq := Web.Routes.reset.request () () [("origin", testOrigin)]
  let home := Web.Routes.home.request () ()
  let name := fun r => if r == resetReq then "reset" else if r == home then "home" else "increment"
  let label := Service.Label.describe (A := Unit) (OE := Empty) name
  let withReset := { checked with todo := checked.todo.map fun r => if r == home then resetReq else r }
  let substituted := Check.search (Service.model withReset) (properties config)
    { states_max := 500000 } Service.Label.kind
  let mixed := Service.model { checked with todo := [inc, resetReq, home] }
  let safe := (within config.limit).always (fun (s : State) => s.db)
  let seen := Check.Property.sometimes "both writes commit and the page is read" fun (s : State) =>
    s.results == [(inc, 303), (resetReq, 303), (home, 200)] && s.commits == 2 &&
      (s.db.counts.get mainKey).any (·.value == 0)
  let report := Check.search mixed [safe, seen] { states_max := 500000 } Service.Label.kind
  let dst := Check.dstWithRole mixed [safe] Service.Label.role { runs := 128, firstSeed := 42 }
  return [
    .check "reset in place of GET" substituted (substituted.render Service.State.summary label),
    .check "increment, reset and read" report (report.render Service.State.summary label),
    .dst "reset under faults" dst (dst.render Service.State.summary label) ]
```

In `searches`, replace the `problem` definition. `Repr` lets the search print the offending command. Both commands return a `Count`, so
`Cmd Count` is the request type. Keep the final `[problem.toSearch ...]` line.

```lean
  let problem : Find.Db.Problem MyAppDb (Cmd Count) Count MyAppError := {
    handler := fun _ c => (cmdHandler config).run c
    invariants := [within config.limit]
    dbs := candidateDbs
    requests := [.increment, .reset]
    kinds := ["increment", "reset"]
    kind := CmdKind.cmdKind
    showState := fun db => db.counts.entries.map fun (k, c) => s!"{k} = {c.value}"
  }
```

For several tables, `open scoped Find.Db.Product in` lets you draw one table at a time
from `Find.Db.rows` in a `List` do block. The last table varies fastest. Rookery's
`Tests/Service.lean` also shows how to package a result type with its command, run it
through the real handler and discard just the answer. Declare the expected kinds
independently so an omitted request still fails coverage.

The model observes status codes. Check the actual page and the stored row in `Tests/Main.lean`
with an ordered Loopback test. Add this before `main`.

```lean
open Http.Loopback (fetch peek) in
def resetTest : IO (List (String × Bool)) := do
  let lb := Http.Loopback.ofSchema (Web.router testOrigin) (cmdHandler config).run MyAppDb.empty
  return lb.session do
    let post := fun origin => Web.Routes.reset.formRequest () () [] [("origin", origin)]
    let _ ← fetch postIncrement
    let refused ← fetch (post "https://evil.example")
    let before ← fetch getHome
    let ok ← fetch (post testOrigin)
    let stored ← peek fun state => state.db.counts.get mainKey
    let after ← fetch getHome
    return [("cross-origin Reset leaves one", refused.status == 403 && shows before "Count: 1"),
      ("Reset stores and shows zero", ok.status == 303 && stored.any (·.value == 0)
        && after.status == 200 && shows after "Count: 0")]
```

Add `resetTest` to `.tests` and insert `.results resetChecks,` after `.checks [modelCheck],`.
Run `lake exe check find` to catch an invalid count such as `-1`, then `lake test`. The
preservation proof still needs its Reset case. An incomplete check does not verify the scenario.

## 5. Prove the invariant and commit witness

Every command in `App.Writes` needs two things in `Proofs/Domain.lean`:

1. **Preservation.** In `cmd_preserves`, replace the `all_goals try` line and its comment with this case.
   The increment proof remains unchanged.

```lean
  case reset =>
    unfold reset
    db_wp
    exact TableMap.every_upsert hinv ⟨Int64.le_refl _, config.limit.property⟩
```

2. **Positive commit witness:** an invariant alone only says what never happens (an always-aborting
   command preserves every invariant). Prove a `DbM.wpTotal` theorem showing `reset` actually
   commits and stores `0`:

```lean
/-- Reset commits zero under the main key and leaves all other rows unchanged. -/
theorem reset_sets_zero (m : Moment) (db : MyAppDb) :
    reset.wpTotal (fun r db' =>
      r = { name := mainKey, value := 0 } ∧
      db'.counts.get mainKey = some r ∧
      ∀ k, k ≠ mainKey → db'.counts.get k = db.counts.get k) m db := by
  unfold reset
  db_wp
  simp_all
```

Gate the new theorem in `Proofs/Axioms.lean` with `lanes_gate [...]` so no `sorry` or
custom axiom can ever reach it.

## 6. Verify everything and update `SPEC.md`

Run the full verification loop:

```bash
lake build --wfail
lake exe lanes lint
lake exe lanesReach --app .
```

`lanesReach --app .` checks that:

- Every top-level reached write transaction (one not called by another write transaction) has a
  gated commit witness (`DbM.wpTotal`, `DbM.wpTotalFresh`, or `DbM.commits`).
- Application modules do not directly reference guarded store/SQL write declarations outside
  `App.Writes`.
- Every row-changing migration has a `Migration.Keeps` theorem.
- `SPEC.md` matches the built routes, commands, migrations, and gated theorem statements.
- `.env.example` matches `my-app --env-example`.

These gates check that the theorems exist and are axiom-gated, not that their preconditions or
postconditions say enough — reviewing the generated `SPEC.md` statements and any write paths
outside the gate's coverage (see `TRUST.md`) remains a human review step.

When you intentionally add a route, command, or theorem, `lanesReach` flags `stale-receipt`.
Regenerate `SPEC.md` and review its diff in git:

```bash
lake exe lanesReach --app . --receipt --write
git diff SPEC.md
```

Re-run `lake exe lanesReach --app .` to confirm it exits 0.

## Where to go next

- `docs/COOKBOOK.md` — copyable patterns for tables, queries, auth, outbox workers, and proofs.
- `docs/APP_LAYOUT.md` — application slots, import layering rules, and how examples scale up.
- `docs/SCHEMA.md` & `docs/ROUTES.md` — schema declarations, migrations, path captures, and query
  parameters.
- `docs/FORMS.md` & `docs/LIVE.md` — `<Form>`, CSRF, HTMX, stateless `/_lanes/live` SSE, and
  WebSockets.
- `docs/DEPLOY.md` — running against PostgreSQL or SQLite, Docker builds, and production config.
- `examples/` — complete verified apps (`examples/counter`, `examples/chat`, `examples/payments`,
  `examples/rookery`, `examples/shelf`, `examples/site`, `examples/mirror`).
  [Mirror](../examples/mirror/README.md) models process memory and time. [Site](../examples/site/Site/Web.lean)
  inherits HTTP cache policy from its sub-router. [The live server tests](../LanesTests/CoresLive.lean)
  exercise public snapshots across multiple loops.
