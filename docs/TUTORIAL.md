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
lanes new my-app --rev v0.1.0
cd my-app
```

Pass `--rev v0.1.0` with the `v0.1.0` release binary so `lakefile.toml` pins the release tag and
`lake` downloads prebuilt release artifacts automatically (releases after `v0.1.0` compile in their
own release tag and default `--rev` automatically). Pass `--lanes-path <dir>` when developing
against a local Lanes checkout.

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
├── Proofs/               # Lean 4 kernel theorems & #print axioms gate
├── SPEC.md               # Generated verification receipt checked by lanesReach
└── .env.example          # Generated environment template
```

Notice the boundary:

- `MyApp/Schema.lean`, `MyApp/Domain.lean`, and `MyApp/Web.lean` are pure Lean with zero IO.
- `Main.lean` is the thin imperative shell that reads environment variables and hands database
  drivers to `App.run`.
- `Tests/` does not import `Proofs/`, so `lake test` stays fast even while you are mid-proof.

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
  deriving CmdKind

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

And in `CounterView`, add a `<Form>` targeting `Routes.reset` with `csrf={.originOnly}` (every
state-changing endpoint checks CSRF unless explicitly opted out).

### Step C: Register `reset` in `Tests/Service.lean` and run `lake test`

Before touching any proof, add `reset` to the model check and counterexample search in
`Tests/Service.lean`:

- In `checked`, append a `Web.Routes.reset.requests [()] [()] [[("origin", testOrigin)]]` entry so
  `Check.Service` interleaves `POST /reset` alongside `increment` and `home` under crashes and
  store faults.
- In `searches`, widen `Find.Db.Problem` to run both `.increment` and `.reset` through
  `(cmdHandler config).run` (for example, over `[true, false]` or a small request sum type with
  `kinds := ["increment", "reset"]`).

Then run `lake test`:

```bash
lake test
```

If you accidentally wrote `value := -1` in `reset`, `Find.Db` refutes the `Within` invariant in
milliseconds and prints a minimal counterexample trace — long before you spend time on a proof.

Add a route test in `Tests/Main.lean` using `Http.Loopback.session` and `Http.Route.formRequest` to
verify that posting to `POST /reset` resets the count to `0` and rejects cross-origin requests.

## 5. Prove the invariant and commit witness

Every command in `App.Writes` needs two things in `Proofs/Domain.lean`:

1. **Preservation:** update `cmd_preserves` so it covers the new `.reset` branch (using `db_wp` and
   `TableMap.every_upsert`). Because `within_always` and `within_served` lift `cmd_preserves`,
   both headline theorems update automatically.
2. **Positive commit witness:** an invariant alone only says what never happens (an always-aborting
   command preserves every invariant). Prove a `DbM.wpTotal` theorem showing `reset` actually
   commits and stores `0`:

```lean
theorem reset_sets_zero (m : Moment) (db : MyAppDb) :
    reset.wpTotal (fun r db' =>
      r = { name := mainKey, value := 0 } ∧
      db'.counts.get mainKey = some r ∧
      ∀ k, k ≠ mainKey → db'.counts.get k = db.counts.get k) m db := by
  unfold reset
  db_wp
  simp_all
```

Gate the new theorem in `Proofs/Axioms.lean` with `#guard_msgs in #print axioms` so no `sorry` or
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
  `examples/rookery`, `examples/shelf`, `examples/site`).
