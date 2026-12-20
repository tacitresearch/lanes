# Application layout

An application is three Lake libraries and `Main.lean`: the application itself (`MyApp/`, what
the binary links), `Proofs/` and `Tests/`. Each file of the application is in one slot, named by
its file (`MyApp/Domain.lean`) or its directory (`MyApp/Domain/Txns.lean`), and `lanes lint`
checks what each slot imports. A slot an application does not need is left out.

```text
my-app/
├── MyApp/
│   ├── Config.lean       # Setup and its Environment.Reader: what the binary reads at start
│   ├── Schema.lean       # lanes_data tables and schema, refined domain types
│   ├── Migrations.lean   # the Db.Migrations, run at start
│   ├── Domain.lean       # QueryM queries, TxnM transactions, Cmd, cmdHandler, App.Writes
│   ├── Web.lean          # routes, views, the router
│   ├── Model.lean        # the application as Check.Service.model runs it
│   └── Serve.lean        # the App.Config a Setup gives, pure
├── Main.lean             # Environment.load setup → Serve's App.Config → App.run with the drivers
├── assets/               # stylesheets and scripts, embedded with include_str
├── Proofs/
│   ├── Domain.lean       # the theorems of the domain and of the service model
│   ├── Web.lean          # the theorems of the router and the page
│   ├── Checked.lean      # the theorems are of the runs the tests check
│   └── Axioms.lean       # the axiom gate of the headline theorems
├── Tests/
│   ├── Main.lean         # `lake test`
│   └── Service.lean      # the model check and the counterexample search
├── SPEC.md               # the receipt `lanesReach` writes
└── .env.example          # the variables read, as `my-app --env-example` prints them
```

This is what `lake exe lanes new` writes (`examples/counter`).

What a slot calls is in the API docs, <https://tacitresearch.github.io/lanes/Lanes.html> (and
locally in `Lanes.lean` and `docs/COOKBOOK.md`): the `Lanes` page indexes the areas, and each
module it lists says what it gives, when to use it, and what it replaces. Before writing a helper
in a slot, search them.

## Slots

| Slot | Holds | May import |
| --- | --- | --- |
| `Config` | what the application is started with (`Setup`) and its `Environment.Reader` (`Shop/Config.lean`) | `Config` |
| `Schema` | `lanes_data` tables and schema; refined types they hold (`Chat.Line`) | `Config`, `Schema`, `Services` |
| `Migrations` | the `Db.Migration`s | `Schema` |
| `Services` | clients of outside services (`Shop/Services/Stripe.lean`) | `Config`, `Schema`, `Services` |
| `Domain` | queries, transactions, commands, `App.Writes`, and the invariants code checks (`Invariant`) | `Config`, `Schema`, `Services`, `Domain` |
| `Jobs` | workers and what they commit (`Shop/Jobs.lean`) | those `Domain` may, and `Jobs` |
| `Web` | routes, views, sub-routers, the router | all but `Serve` and `Model` |
| `Model` | routes as tasks, the service, its model-check properties | all but `Serve` |
| `Serve` | IO wiring: `App.Config`, worker adapters, outside clients | all but `Model` |

A file's slot is the part right under the application's directory: `MyApp/Web.lean` and
`MyApp/Web/Auth.lean` are of `Web`, and so is `MyApp/Web/Model/Form.lean`. A file in no slot
(`MyApp/Util.lean`) is part of each slot that imports it: what it imports, and what the files in no
slot it imports import, is checked as the importer's, so `Domain` reaches no `Web` through it.
`lanes new` refuses a name that is a slot's, a target's or module's of the lakefile it writes
(`check`, `assets`, `Proofs`, `Tests`, `Main`), a module's of Lanes (`LanesCli`), the toolchain's,
or one `lanes lint` reads as a proof's or a test's (`MyProofs`, `Check`).

`lanes lint` also checks that `Schema`, `Migrations`, `Domain`, `Web` and `Model` do no IO; that
only `Main.lean` and `Tests/` import a database driver, so `Serve` runs on any store; that the
application imports no `Proofs` or `Tests` module; and that only proofs and tests import `Model`,
so the binary links none of it.

`Proofs/` holds the theorems, a file per subject, and `Proofs/Axioms.lean`, which gates each
headline theorem with `lanes_gate [...]`. Predicates that several proof files state
and no code needs go in `Proofs/Invariants.lean`; ones the tests check too stay in `Domain`.

`Tests/` imports no proof. The test runner builds the proof target explicitly and records a
failed proof build alongside the other results, so tests can still run during proof repair. What
both need, the model and its properties, is in `Model`. A proof that a model check's runs are the
theorem's (an `example` that applies it to the test's setup) is in `Proofs/Checked.lean`, which
imports the tests.

## The examples

| Example | Application | Proofs | Tests |
| --- | --- | --- | --- |
| `counter` | `Counter/{Config,Schema,Migrations,Domain,Web,Model,Serve}.lean` | `Domain`, `Web`, `Checked`, `Axioms` | `Main`, `Service` |
| `chat` | `Chat/{Config,Schema,Migrations,Domain,Web,Serve,Model}.lean` | `Domain`, `Web`, `Service`, `Checked`, `Axioms` | `Main`, `Service` |
| `mirror` | `Mirror/{Config,Web,Model,Serve}.lean` | `Web`, `Axioms` | `Main` |
| `shelf` | `Shelf/{Config,Schema,Migrations,Domain,Web,Model,Serve}.lean` | `Invariants`, `Domain`, `Web`, `Service`, `Checked`, `Axioms` | `Main`, `Service` |
| `site` | `Site/{Config,Web,Serve}.lean`: no store, so no `Schema`, `Migrations` or `Domain` | `Web`, `Axioms` | `Main` |
| `payments` | `Shop/{Config,Schema,Migrations,Domain,Jobs,Web,Serve}.lean`, `Shop/Services/Stripe.lean`, `Shop/Model/{Stripe,Expiry,Service}.lean` | `Invariants`, `Stripe`, `Charged`, `Service`, `Leases`, `Writes`, `Expiry`, `Domain`, `Web`, `Checked`, `Axioms` | `Main`, `Setup`, `Service`, `Expiry`, `Fakes/Stripe` |
| `rookery` | `Rookery/{Config,Schema,Migrations,Domain,Web,Model,Serve}.lean`, `Rookery/Domain/{Types,Queries,Txns,Commands,Invariants}.lean`, `Rookery/Web/{Routes,Auth,Views,Router}.lean` | `Invariants`, `Steps`, `Domain`, `Commits`, `Fresh`, `Web`, `Service`, `Checked`, `Axioms` | `Main`, `Fixtures`, `Web`, `Service`, `Live` |

A file that grows is split inside its slot: `Rookery/Domain.lean` imports `Rookery/Domain/*.lean`.

## `SPEC.md`

`lake exe lanesReach --app . --receipt --write` writes `SPEC.md` from the built modules: each
command and row-changing migration with its theorems, each route with its method, path, who it
serves (anonymous, a login optional or required, a role checked) and, for a method that changes
data, whether its CSRF check is on, and the statement of each gated theorem. `lake exe lanesReach --app .`
fails when it differs from the build. Commit it with the change that moved it and review its diff.
Statements wrap at 100 columns with the application's name, in its own identifiers, counted as wide
as `Counter`, so a renamed application's receipt differs only in its name, and `lanes new` writes
the one its first build has. A name longer than `Counter` makes some lines longer than 100 columns.

## `.env.example`

`lake exe my-app --env-example > .env.example` writes the variables the application's reader asks
for, each with its doc text, whether it is required or secret, and its default
(`Environment.load`, `docs/DEPLOY.md`). `lake exe lanesReach --app .` fails with
`stale-env-example` when it is not what the built binary prints. `.env`, a filled-in copy, is
gitignored.

## Assets

Stylesheets and scripts are files under `assets/`, embedded with `include_str` into a
`Static.Asset`. Call `Static.Asset.fingerprinted` to insert a short SHA-256 content hash into the
URL (`style.<hash>.css`) with `Cache-Control: public, max-age=31536000, immutable`, and link to it
in views with `Static.Asset.url`. Lake does not track `include_str`, so the lakefile declares
`assets/` an `[[input_dir]]` the library `needs`, and an edit rebuilds it
(`examples/counter/lakefile.toml`):

```toml
[[input_dir]]
name = "assets"
path = "assets"
text = true

[[lean_lib]]
name = "Counter"
globs = ["Counter.+"]
needs = ["@/assets"]
```

Forms and htmx are in `docs/FORMS.md`.
