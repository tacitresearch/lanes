# Tutorial: a first application

This builds a small application from what `lanes new` writes, in about thirty minutes: a sign-up
sheet for a potluck with a fixed number of seats. It has one table (the guests), one form (sign
up), and one proof: whatever runs, there are never more guests than seats. The application it
ends with is `examples/tutorial`, which CI builds and tests, and `lanes lint` checks that every
code block below that names a file is that file's text.

Each step says what to type, the file or the part of it that changes, the command to run, and
what it prints. Three ideas carry it:

- **Functional core, imperative shell.** The schema, the transactions, the router and the views
  are pure functions. They decide, and return what to do as data; `Main.lean` and the library do
  the IO. That is what lets a model check run every interleaving and a proof speak of every run.
- **Parse once, at the edge.** A form's text becomes a typed value in one place. Past it, a name
  that is empty or too long cannot be written down, so no code checks for one.
- **The database holds the essential state.** The guest list is in one table, and a sign-up
  counts and stores in one transaction. The process keeps nothing it cannot lose.

You need what the README's "Quick start" needs: [elan](https://github.com/leanprover/elan), git
and a C compiler.

## 1. Make the application

From a checkout of Lanes:

```bash
git clone https://github.com/tacitresearch/lanes && cd lanes
lake exe lanes new potluck --dir ../potluck
cd ../potluck
lake test
```

`lanes new` writes the template, a live counter (`examples/counter` is the same files under
another name). The first `lake test` builds Lanes, so it takes a while; it ends with the count of
what passed and `0 failed` (the PostgreSQL tests are skipped unless one is running). The files
are in slots, and `lanes lint` checks what each slot imports (`docs/APP_LAYOUT.md`):

```text
Potluck/Config.lean      what the binary reads at start
Potluck/Schema.lean      the tables, and the refined types they hold
Potluck/Migrations.lean  the migrations, run at start
Potluck/Domain.lean      queries, transactions, commands, the invariant
Potluck/Web.lean         routes, views, handlers, the router
Potluck/Model.lean       the application as the model check runs it
Potluck/Serve.lean       the App.Config that Main runs
Proofs/                  the theorems, and their axiom gate
Tests/                   lake test: the router, the servers, the model check
```

The steps below replace the counter with the potluck, one slot at a time, from the bottom up, and
build each slot as it is done. Each slot imports only the ones below it, so it builds before the
slots above it are changed.

## 2. The setting

How many seats there are is read once, at start, from `POTLUCK_SEATS`. It is read straight into a
type whose values are the only valid settings (`Seats`), so `potluck` refuses to start on
`POTLUCK_SEATS=0` and no code after it asks whether the number makes sense. Replace
`Potluck/Config.lean`:

```lean examples/tutorial/Potluck/Config.lean
import Lanes

/-!
# Potluck configuration

What `potluck` reads once at start (`Setup`, by `setup`): the variables every Lanes binary reads
(`App.envReader`: where it listens, its public origin, its database, its live key) and its own
(`POTLUCK_SEATS`).
-/

namespace Potluck

open Lanes

/-- How many seats the table has: at least one, and at most 1000, so the page that lists every
guest stays short. -/
abbrev Seats := { n : Nat // 0 < n ∧ n ≤ 1000 }

/-- A number of seats is read as a whole number from 1 to 1000; any other text is refused at
start. -/
instance : Environment.Value Seats :=
  .refine (fun s => s.toNat?.bind fun n => if h : 0 < n ∧ n ≤ 1000 then some ⟨n, h⟩ else none)
    (toString ·.val) "a whole number from 1 to 1000"

/-- What the domain is configured with. -/
structure Config where
  /-- How many guests can sign up. Lowered below the guests already signed up, it refuses every
  new name until enough leave: the theorems start from an empty database under one setting. -/
  seats : Seats

/-- What `potluck` reads from its environment at start. -/
structure Setup where
  env : App.EnvConfig
  config : Config

open Environment in
/-- The reader of `Setup`: `potluck --env-example` prints the variables it reads. The guest list
is a live table, so it reads `DATABASE_URL` and `LANES_LIVE_KEY` (`App.Uses.live`). -/
def setup : Reader Setup := do
  let env ← App.envReader .live
  let seats ← get "POTLUCK_SEATS" (⟨12, by decide⟩ : Seats)
    (doc := "How many guests can sign up: one more is refused.")
  return { env, config := { seats } }

end Potluck
```

## 3. The table

A guest is a row of `guests`, under their name, with the dish they bring. Both are `Short`: a
`String` with the proof that it is one to 40 characters. `Potluck.Short.parse` is the only way
to make one from text, and it says why it could not (`ShortError`) rather than answering `none`,
so the form can tell the person. `live table` makes the table one that `/_lanes/live` watches: a page
that shows it refreshes when it changes. Replace `Potluck/Schema.lean`:

```lean examples/tutorial/Potluck/Schema.lean
import Lanes

/-! The guest list: `Guest` rows in `PotluckDb`, and the short texts they hold. -/

namespace Potluck

open Lanes Lanes.Db

/-- The most characters a name or a dish has. -/
def Short.max : Nat := 40

/-- A short text: one to `Short.max` characters. -/
def Short.Valid (s : String) : Prop :=
  s ≠ "" ∧ s.length ≤ Short.max
  deriving Decidable

/-- A short text, valid by its type: what the form's fields parse to and a guest's row holds. -/
abbrev Short := { s : String // Short.Valid s }

/-- Why a text is not a short one. -/
inductive ShortError where
  | empty
  | tooLong
  deriving DecidableEq, Repr

/-- The text, without the spaces around it, as a short text, or why it is not one. -/
def Short.parse (text : String) : Except ShortError Short :=
  let s := text.trimAscii.toString
  if hempty : s = "" then .error .empty
  else if hlen : s.length ≤ Short.max then .ok ⟨s, hempty, hlen⟩
  else .error .tooLong

/-- A guest, under their name, and the dish they bring: a row of the live table `guests`, which
`/_lanes/live` watches, so the page that lists it refreshes when it changes. -/
lanes_data structure Guest where
  name : Short
  dish : Short
  deriving DecidableEq, Repr, Hashable
  live table guests key name

/-- The application's database: its one table. -/
lanes_data schema PotluckDb where
  guests

end Potluck
```

The day-one migration creates that table, with its columns written out. It is pinned
(`Migration.ofOps`), not computed from the live schema (`Migration.ofSchema`): a migration that
followed the schema would change what a database migrated last year ran. A later change of the
table is a new `0002_…` migration (`docs/SCHEMA.md`). At start, the application refuses tables
that differ from `Potluck.PotluckDb.schema`, and a test checks the migrations make it. Replace
`Potluck/Migrations.lean`:

```lean examples/tutorial/Potluck/Migrations.lean
import Potluck.Schema

/-! The migrations that build `PotluckDb`, run at start. -/

namespace Potluck

open Lanes Lanes.Db

/-- Append-only database migrations; add new `0002_...` entries for schema changes rather than
editing earlier ones so existing databases keep their recorded migration checksums. -/
def migrations : List Migration :=
  [ Migration.ofOps "0001_initial"
      [ .createTable
          { name := "guests", key := 1
            columns := [{ name := "name", ty := .text }, { name := "dish", ty := .text }] } ] ]

end Potluck
```

```bash
lake build Potluck.Migrations
```

It prints `Build completed successfully`.

## 4. The command and the invariant

`signUp` is a transaction: it counts the guests, and stores the new one only while a seat is
free. It runs at `SERIALIZABLE`, so two sign-ups for the last seat cannot both see it free. When
every seat is taken it aborts with `Potluck.PotluckError.full`, a value of the application's own
error type, and the transaction commits nothing. Signing up again under a name, while a seat is
free, changes its dish.

`Cmd` lists what the application writes, and `cmdHandler` gives each command its transaction;
`writes` is everything that writes, which the proof will be about. `Seated` is the invariant,
written once: never more guests than seats. Replace `Potluck/Domain.lean`:

```lean examples/tutorial/Potluck/Domain.lean
import Potluck.Config
import Potluck.Schema

/-!
# Potluck domain

Pure `QueryM` / `TxnM` operations with typed domain aborts (`PotluckError`), the commands the
store runs (`Cmd`, `cmdHandler`, `writes`), and the `Seated` invariant, written once for the checks
(`seated`). No IO, no HTTP/HTML, and no theorems.
-/

namespace Potluck

open Lanes Lanes.Db Lanes.Db.DbM

/-- Why a command is refused. Each abort rolls its transaction back. -/
inductive PotluckError where
  /-- Every one of the `seats` is taken. -/
  | full (seats : Seats)
  deriving DecidableEq, Repr

/-- The guests, by name: at most `config.seats` of them, which is all of them. It cannot abort. -/
def guestList (config : Config) : QueryM PotluckDb Empty (List Guest) :=
  PotluckDb.guestsRef.scanWhere .true_ guests.col.name.asc config.seats.val

/-- Sign `guest` up while a seat is free, and answer the row stored; signing up again under a name
changes its dish. When every seat is taken, abort with `PotluckError.full`. -/
def signUp (config : Config) (guest : Guest) : TxnM PotluckDb PotluckError Guest := do
  if (← PotluckDb.guestsRef.countWhere .true_) < config.seats.val then
    PotluckDb.guestsRef.upsert_ guest
    return guest
  else
    DbM.abort (.full config.seats)

/-- What the application writes: the router's routes issue these, and the store runs them. -/
lanes_data inductive Cmd : Type → Type where
  | signUp (guest : Guest) : Cmd Guest
  deriving CmdKind

/-- Each command as the transaction the store runs. -/
def cmdHandler (config : Config) : CmdHandler PotluckDb PotluckError Cmd where
  run
    | .signUp guest => signUp config guest

/-- Everything the application writes with: its commands, and no worker or prune task. -/
def writes (config : Config) : App.Writes PotluckDb PotluckError Cmd where
  commands := cmdHandler config

/-- Never more guests than seats. -/
def Seated (config : Config) (db : PotluckDb) : Prop :=
  db.guests.size ≤ config.seats.val
  deriving Decidable

/-- `Seated` as the model check and the counterexample search check it. -/
def seated (config : Config) : Invariant PotluckDb :=
  { name := "never more guests than seats", holds := Seated config }

end Potluck
```

```bash
lake build Potluck.Domain
```

## 5. The page and the form

The router has two routes, each a typed value (`Routes.home`, `Routes.signUp`): a link, a form,
a redirect and a test all take the route, never a path written out. Two things happen at the
edge, in `signUp`:

- `Form.run guestForm request` parses the form into a `Guest`. It parses both fields, so a form
  with two bad fields is told of both, each error recorded beside its field.
- What it cannot parse, and the table being full, are answered `422`, with the form drawn again
  from what was sent (`Form.Data`) and each error beside its field (`Form.fieldError`). A guest
  signed up is answered `303` to `Routes.home`, so reloading the page does not post again.
- A store that fails, or does not answer in time, is the library's to answer (`503`, `504`):
  no handler mentions it.

`<Form route={Routes.signUp} csrf={.originOnly}>` is the form for that route. The sub-router
checks every request that writes against the application's origin, and `csrf` says how this form
passes that check; leaving it out does not compile. With no session there is no token to send:
the browser's `Origin` header is what is checked. The guest list is in a `<Live>` region, so a
second tab shows a sign-up without a reload. Replace `Potluck/Web.lean`:

```lean examples/tutorial/Potluck/Web.lean
import Lanes
import Potluck.Domain

/-!
# Potluck on the web

The routes (`Routes`), the views, the handlers and the router (`router`) of `potluck`: a page
whose guest list is a live region (`<Live>`) that refreshes when someone signs up, and a `<Form>`
to sign up. Serving them is `App.run`'s (`Main.lean`).
-/

namespace Potluck.Web

open Lanes
open scoped Lanes.Html

namespace Routes

/-- `GET /`: the page. -/
def home : Http.Route Unit := .get .root
/-- `POST /sign-up`: sign a guest up. -/
def signUp : Http.Route Unit := .post (.seg "sign-up")

end Routes

/-- The page's stylesheet, `assets/style.css`, served from the router. -/
def stylesheet : Http.Static.Asset :=
  Http.Static.Asset.ofText ["style.css"] (include_str "../assets/style.css")

/-- The guest list: the live region of the page. -/
def guestsId : Html.Id := .lit "guests"

/-- Why a field's text is refused, as the form shows it beside the field. -/
def ShortError.message : ShortError → String
  | .empty => "Write something here."
  | .tooLong => s!"At most {Short.max} characters."

/-- Why a sign-up is refused, as the form shows it beside the name. -/
def PotluckError.message : PotluckError → String
  | .full seats => s!"All {seats.val} seats are taken."

/-- The field `field` parsed to a short text; when it is not one, the error is kept beside it. -/
def shortField (field : String) : Form.Parser Short :=
  Form.parse field (fun s => (Short.parse s).mapError ShortError.message)
    (ShortError.message .empty)

/-- The form's fields as a guest. Both are parsed, so a submit with two bad fields hears of both. -/
def guestForm : Form.Parser Guest :=
  (fun name dish => { name, dish }) <$> shortField "name" <*> shortField "dish"

/-- The guests, each an item. -/
def GuestsView (guests : List Guest) : Html :=
  Html.fragment (guests.map fun g => <li>{s!"{g.name.val} brings {g.dish.val}"}</li>)

/-- The form to sign up, with the values and the errors of a refused submit when there is one. -/
def SignUpForm (data : Form.Data := .ofFields []) : Html :=
  <Form route={Routes.signUp} csrf={.originOnly}>
    <label>"Name " <input name="name" value={data.value "name"}/></label>
    {Form.fieldError data "name"}
    <label>"Dish " <input name="dish" value={data.value "dish"}/></label>
    {Form.fieldError data "dish"}
    <button type="submit">"Sign up"</button>
  </Form>

/-- The page around `guests`, the element that lists them, and `form`. -/
def Page (guests : Html) (form : Html) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <meta name="viewport" content="width=device-width, initial-scale=1"/>
      <title>"potluck"</title>
      <link rel="stylesheet" href={stylesheet.url}/>
    </head>
    <body>
      <h1>"potluck"</h1>
      <main>
        {guests}
        {form}
      </main>
    </body>
  </html>

/-- The page, its guest list read live: when someone signs up, `live.js` fetches this page again
and shows the list it reads. -/
def home (config : Config) (request : Http.Request) :
    Http.ReadHandlerM PotluckDb PotluckError Http.Response :=
  Http.HandlerM.liveTotal request (guestList config) fun guests live =>
    return .html (Page <Live of={live} id={guestsId} tag="ul">{GuestsView guests}</Live>
      SignUpForm).document

/-- The page answering a refused submit: the form `data`, each error beside its field, `422`. Its
list is not live: a live region watches its request's route, and this one is a post. -/
def refuse (config : Config) (data : Form.Data) :
    Http.HandlerM PotluckDb PotluckError Cmd Http.Response := do
  let guests ← Http.HandlerM.total (guestList config)
  return .html (Page <ul id={guestsId}>{GuestsView guests}</ul> (SignUpForm data)).document 422

/-- What a sign-up answers. Done: a `303` back to the live page, so reloading it does not post
again. Refused, every seat taken: the form again, why beside the name (`422`). -/
def answer (config : Config) (request : Http.Request) :
    Except PotluckError Guest → Http.HandlerM PotluckDb PotluckError Cmd Http.Response
  | .ok _ => return Http.Response.redirectFor request Routes.home ()
  | .error e => refuse config ((Form.Data.ofRequest request).addError "name" (PotluckError.message e))

/-- Sign up the guest the form gives (`guestForm`), or answer the form with its errors (`422`). -/
def signUp (config : Config) (request : Http.Request) :
    Http.HandlerM PotluckDb PotluckError Cmd Http.Response := do
  match Form.run guestForm request with
  | .error data => refuse config data
  | .ok guest => answer config request (← Http.HandlerM.cmd (Cmd.signUp guest))

/-- The router's type: what its handlers read and write, and how they abort. -/
abbrev Router :=
  Http.Router PotluckDb PotluckError Cmd

/-- The one group of routes, each checked against `origin` before it writes. Its name is its
identity in the router. -/
def subRouter (config : Config) (origin : String) : Http.SubRouter PotluckDb PotluckError Cmd where
  name := "potluck"
  auth := { origin := some origin }
  endpoints := [
    .read "home" Routes.home .anon fun r => home config r.request,
    .write "signUp" Routes.signUp .anon fun r => signUp config r.request,
    .static "assets" [stylesheet]
  ]

/-- The application's router for the public origin `origin`. -/
def router (config : Config) (origin : String) : Router :=
  Http.Router.of [(subRouter config origin).mount]

end Potluck.Web
```

The router now takes the configuration, for the seats. In `Potluck/Serve.lean`, give it:

```lean examples/tutorial/Potluck/Serve.lean
def app (s : Setup) : App.Config PotluckDb PotluckError Cmd :=
  { name := "potluck", migrations, writes := writes s.config, router := Web.router s.config
    env := some s.env }
```

and give the page a layout: in `assets/style.css`, replace everything from the rule for
`#potluck` to the end with

```css examples/tutorial/assets/style.css
main { max-width: 28rem; margin: 0 auto; padding: 3rem 1.5rem; }

#guests { margin: 0 0 1.5rem; padding-left: 1.25rem; }

form { display: grid; gap: 0.5rem; margin: 0; }

label { display: grid; gap: 0.25rem; }

.error { color: var(--danger); }
```

Now the application runs. Its proofs and tests are still the counter's, so build the binary
alone, and serve it in memory:

```bash
lake exe potluck --memory 8080
```

It prints `potluck listening on http://127.0.0.1:8080`. At <http://localhost:8080>, submit the
empty form: it comes back with `Write something here.` under each field, and the status is `422`.
Sign up a guest: the page reloads (`303`) and lists them. A second tab of the page shows the next
guest as they sign up. The twelfth guest takes the last seat; the thirteenth is told
`All 12 seats are taken.` beside the name. Stop it with Ctrl-C: the guests were in memory, and
are gone.

## 6. Check before you prove

A model check runs the application as it is served: requests through the real router, each a
task, in every interleaving, with a crash, a store call that fails, and one whose answer is lost
though it may still commit. It finds a broken invariant in seconds, where a proof of a false one
would only get stuck. `Model.lean` says how a request becomes a task, and what to search for:
`seated` in every state, and states that show the search reached a full table, a refusal and a
request from another origin. Replace `Potluck/Model.lean`:

```lean examples/tutorial/Potluck/Model.lean
import Lanes.Check
import Potluck.Web

/-! `potluck` as `Check.Service.model` runs it, and the properties its model check searches.
The proofs and the tests both import it; `Main` does not. -/

namespace Potluck

open Lanes Lanes.Db Lanes.Check

/-- The router's commands as the store runs them. -/
def routes (config : Config) :
    Service.Routes PotluckDb PotluckError Cmd Unit Unit where
  cmd c := (cmdHandler config).run c

/-- A request as a task: what `Web.router` decides for it, answered as `observe` reads the
response. -/
def route {R : Type} (config : Config) (origin : String) (observe : Http.Response → R)
    (request : Http.Request) : Workflow PotluckDb PotluckError Unit Unit R :=
  (routes config).decide (Web.router config origin) observe request

/-- `potluck` as `Check.Service.model` runs it: each of `requests` a task (`route`) from the empty
database, answered with the response's status, under `faults`. -/
def service (config : Config) (origin : String) (requests : List Http.Request)
    (faults : Service.Faults := {}) : Service.Closed Http.Request PotluckDb PotluckError Nat where
  task := route config origin (·.status)
  db := PotluckDb.empty
  todo := requests
  faults

/-- A state of `service`'s runs. -/
abbrev State := Service.State Http.Request PotluckDb Unit Nat Unit

/-- What the model check searches for: `seated` in every state, and states where every seat is
taken, a sign-up is refused for it, and a request from another origin is refused, so that the
search is seen to reach each. -/
def properties (config : Config) : List (Check.Property State) :=
  [ (seated config).always (·.db),
    .sometimes "every seat is taken" fun s => s.db.guests.size == config.seats.val,
    .sometimes "a sign-up is refused" fun s => s.results.any (·.2 == 422),
    .sometimes "a request from another origin is refused" fun s => s.results.any (·.2 == 403) ]

end Potluck
```

The tests' setup: two seats, three guests who sign up and one post from another origin, with the
faults. The counterexample search (`Find.Db`) runs the command from many small databases where
`Seated` holds, and reports one it breaks. Replace `Tests/Service.lean`:

```lean examples/tutorial/Tests/Service.lean
import Lanes.Check
import Lanes.Testing
import Potluck.Model

/-! The pure checks of `potluck`: the model check of `service` (requests through `Web.router`,
with a crash and store calls failed and not answered), and the typed counterexample search of
`cmdHandler` (`Find.Db`). `Proofs/Checked.lean` proves the theorem is of these runs. -/

namespace Potluck.ServiceTests

open Lanes Lanes.Db Lanes.Check Potluck

/-- Two seats, few enough that the checks fill them. -/
def config : Config := { seats := ⟨2, by decide⟩ }

/-- The origin the tests' server is configured with and their requests come from. -/
def testOrigin : String := "http://127.0.0.1"

/-- The short text `s`, which must be one. -/
def short (s : String) (h : Short.Valid s := by decide) : Short := ⟨s, h⟩

/-- A browser's post of the sign-up form, without htmx, from `origin`. -/
def signUpRequest (name dish : String) (origin := testOrigin) : Http.Request :=
  Web.Routes.signUp.formRequest () () [("name", name), ("dish", dish)] [("origin", origin)]

/-- What the model check runs: three guests signing up for two seats and one from another
origin, with a crash and a store call failed and one not answered. -/
def checked : Service.Closed Http.Request PotluckDb PotluckError Nat :=
  service config testOrigin
    [ signUpRequest "Ada" "bread", signUpRequest "Bo" "soup", signUpRequest "Cy" "cake",
      signUpRequest "Eve" "pie" "https://evil.example" ]
    { crashes := 1, storeFails := 1, storeUnknowns := 1 }

instance : DecidableEq State := Service.instDecidableEqState
instance : BEq State := instBEqOfDecidableEq

/-- The model check of `checked` against `properties`. -/
def modelCheck : Testing.Result :=
  let report := Check.search (Service.model checked) (properties config) { states_max := 250000 }
    Service.Label.kind
  .check "potluck in the service model: no request seats more guests than there are seats, with \
    a crash and calls to the store failed and not answered" report (report.render (fun _ => "") reprStr)

/-- Guest lists of up to three guests, the seats or one more. -/
def candidateDbs : List PotluckDb :=
  let rows := [short "a", short "b", short "c"].map fun name =>
    (name, ({ name, dish := short "soup" } : Guest))
  (Find.Db.tableMaps rows 3).map fun m => { guests := m }

/-- The counterexample search: from each candidate database `seated` holds of, no sign-up leaves
one it does not (`lake exe check find` runs it alone). -/
def searches : List Find.Search :=
  let problem : Find.Db.Problem PotluckDb Guest Guest PotluckError := {
    handler := fun _ guest => (cmdHandler config).run (.signUp guest)
    invariants := [seated config]
    dbs := candidateDbs
    requests := [{ name := short "a", dish := short "pie" }, { name := short "d", dish := short "tea" }]
    kinds := ["signUp"]
    kind := fun _ => "signUp"
    showState := fun db => db.guests.entries.map fun (k, g) => s!"{k.val}: {g.dish.val}"
  }
  [problem.toSearch "every command keeps the guests within the seats"]

end Potluck.ServiceTests
```

```bash
lake build Potluck.Model Tests.Service
```

## 7. The proof

`cmd_preserves` is the one theorem about the code: every command, from any database where
`Seated` holds, commits only databases where it holds. `db_wp` turns the transaction into what
must hold of the database it starts from, case by case. What is left is arithmetic: the count is
below the seats, and storing one row adds at most one (`TableMap.size_upsert_le`), which `omega`
closes.

The library lifts it. `seated_always` is about `App.Writes`: every database the store reaches
running the application's transactions as SQL, with retries, aborts, commits not answered and
crashes, from the empty one. `seated_served` is about the service model of step 6, which
`Proofs/Checked.lean` applies to the very runs the model check searches. A safety theorem alone
would hold of an application that refuses everything, so two more say what a sign-up does:
`signUp_stores` and `signUp_refused_full`. Replace `Proofs/Domain.lean`:

```lean examples/tutorial/Proofs/Domain.lean
import Lanes.Proofs
import Potluck.Model

/-! The theorems of `potluck`: no request through `Web.router` seats more guests than there are
seats, and a sign-up stores its guest while a seat is free. -/

namespace Potluck

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Check

/-- Every command keeps the guests within the seats. -/
theorem cmd_preserves (config : Config) : CmdPreserves (cmdHandler config).run (Seated config) := by
  intro _ cmd m db hinv
  cases cmd with
  | signUp guest =>
    unfold cmdHandler signUp
    db_wp
    intro hlt
    have hcount : db.guests.countWhere (WhereClause.true_ (t := PotluckDb.guestsCodec)).eval =
        db.guests.size := TableMap.countWhere_true _
    have := TableMap.size_upsert_le db.guests guest.name guest
    show (db.guests.upsert _ _).size ≤ config.seats.val
    omega

/-- The empty database, which the application starts from, seats no one. -/
theorem first_keeps (config : Config) : Seated config PotluckDb.empty := Nat.zero_le _

/-- **Never more guests than seats.** Every raw database the store reaches, running as SQL any
transaction the application writes (`writes`) with retries, aborts, commits not answered and
crashes, stores a `PotluckDb` with at most `config.seats` guests. -/
theorem seated_always (config : Config) : (writes config).Always (Seated config) :=
  App.Writes.always PotluckDb.stores_empty (first_keeps config)
    (.of_commands rfl rfl (cmd_preserves config))

/-- **No request through the router seats more guests than there are seats.** In every state
`Check.Service.model` reaches of any setup from the empty database whose every task is a request
through `Web.router` (`route`) and that runs no task on a timer (`taskAt = none`): under every
interleaving of their steps, with crashes and store calls failed or not answered that commit late
or never. -/
theorem seated_served {X R D OE : Type} [BEq X] (config : Config) (origin : String)
    (app : Service.Setup X PotluckDb PotluckError Unit Unit R D OE)
    (hdb : app.db = PotluckDb.empty)
    (htask : ∀ x, ∃ observe request, app.task x = route config origin observe request)
    (htaskAt : app.taskAt = none := by rfl) :
    (Service.model app).toSpec.Invariant fun s => Seated config s.db :=
  Service.invariant app (hdb ▸ first_keeps config) (fun x => by
    obtain ⟨observe, request, h⟩ := htask x
    rw [h]
    exact (routes config).task_preserves _ (cmd_preserves config) _)
    (htaskAt := htaskAt)

/-- **A sign-up while a seat is free stores its guest.** It commits, answers `guest`, and stores
it under its name. -/
theorem signUp_stores (config : Config) (guest : Guest) {m : Moment} {db : PotluckDb}
    (hfree : db.guests.size < config.seats.val) :
    (signUp config guest).wpTotal (fun r db' => r = guest ∧ db'.guests.get guest.name = some guest)
      m db := by
  have hcount : db.guests.countWhere (WhereClause.true_ (t := PotluckDb.guestsCodec)).eval =
      db.guests.size := TableMap.countWhere_true _
  unfold signUp
  db_wp
  simp_all

/-- **A sign-up when every seat is taken is refused**: it aborts with `full`, and so commits
nothing. -/
theorem signUp_refused_full (config : Config) (guest : Guest) {m : Moment} {db : PotluckDb}
    (hfull : config.seats.val ≤ db.guests.size) :
    (signUp config guest).wpResult (fun _ _ => False) (· = .full config.seats) m db := by
  have hcount : db.guests.countWhere (WhereClause.true_ (t := PotluckDb.guestsCodec)).eval =
      db.guests.size := TableMap.countWhere_true _
  unfold signUp
  db_wp
  simp [hcount, Nat.not_lt.mpr hfull]

end Potluck
```

The router's theorems are the template's, with the configuration passed through: they name no
route, so adding one changes no proof. `home_shows` says the page shows what the database holds.

<details>
<summary><code>Proofs/Web.lean</code>, <code>Proofs/Checked.lean</code> and <code>Proofs/Axioms.lean</code></summary>

```lean examples/tutorial/Proofs/Web.lean
import Lanes.Proofs
import Potluck.Web

/-! The theorems of `potluck`'s router and page: what any request to `Web.router` is answered,
whatever its route. -/

namespace Potluck.Web

open Lanes Lanes.Http
open scoped Lanes.Html

/-- **No two routes answer one request or share a name, and the sub-router's name is its own**:
what a server checks before it starts, proved, so a route or a sub-router copied under a name
already there does not build. -/
theorem router_routesDisjoint (config : Config) (origin : String) :
    (router config origin).routesDisjoint = true := rfl

/-- **Every state-changing request needs the same origin**: whatever its path, a request of a
mutating method that fails `sameOrigin origin` is answered without a query or a transaction. -/
theorem router_enforces_csrf (config : Config) (origin : String) (req : Request)
    (hmut : req.method.isMutating = true) (hbad : req.sameOrigin origin = false) :
    ((router config origin).decide req).isDone = true := by
  -- No route is named: each endpoint a mutating method reaches checks CSRF, a fact of the
  -- sub-router computed by `rfl` (`SubRouter.mutatingChecksCsrf`), so a route added changes no proof.
  refine Router.forall_mutating_routes _ req hmut (Router.forall_mem_of fun sub hsub ep hep hm => ?_)
  simp only [List.mem_singleton] at hsub
  subst hsub
  rw [Router.normalizeReq_strict (router config origin) req] at hm ⊢
  exact .inr (SubRouter.csrf_of_mem_mount _ rfl hep hmut hm
    (by simp [subRouter, AuthScheme.checkCsrf, AuthScheme.extract, defaultCheckCsrf, hbad]))

/-- **A method a path does not allow is answered `405 Method Not Allowed`**: whatever its path, a
request whose path some route serves, but by none of the request's method, is answered `405` at
once, without a query or a transaction. -/
theorem router_405_on_wrong_method (config : Config) (origin : String) (req : Request)
    (hserved : (router config origin).allowedMethods req.path ≠ [])
    (hnot : req.method ∉ (router config origin).allowedMethods req.path) :
    ∃ resp, (router config origin).decide req = .done (.response resp) ∧ resp.status = 405 := by
  refine ⟨_, Router.methodNotAllowed_405 _ req hnot (by simpa using hserved)
    (hnotRedir := TrailingSlashPolicy.redirectTarget?_strict req)
    (hnotSubPre := Router.subPreflight?_eq_none _ req rfl), ?_⟩
  simp [router, Cors.applyOpt]

/-- **The page shows who is signed up, in a region live on the page itself**: run in `Loopback`
on any database, the page's handler for any request ends in a response, not a store fault, and
its body is the page with the guests `guestList` reads from it, in the region `guestsId` that
watches the request's own route, and the form to sign up. -/
theorem home_shows (config : Config) (db : PotluckDb) (request : Request) :
    let lb := Loopback.ofSchema (Http.Router.of [] : Http.Router PotluckDb PotluckError Db.NoCmd)
      (fun c => nomatch c) db
    ∃ guests, (guestList config).runQuery lb.moment db = .ok guests ∧
      (lb.runProgram (HandlerM.run (home config request))).2.map (·.body) =
        .ok (Page <Live of={lb.mint request.target (.ofCount lb.commits) []} id={guestsId} tag="ul">
          {GuestsView guests}</Live> SignUpForm).document.toUTF8 := by
  intro lb
  cases hg : (guestList config).runQuery lb.moment db with
  | error e => exact nomatch e
  | ok guests =>
    refine ⟨guests, rfl, ?_⟩
    simp only [lb, home, HandlerM.run_liveTotal, Loopback.runProgram_watch,
      Loopback.answer, Loopback.ofSchema, Db.DbM.runQuery_mapError] at hg ⊢
    simp [hg, Except.mapError, Loopback.evalOffload, Response.html, Response.ofText, Except.map]

end Potluck.Web
```

```lean examples/tutorial/Proofs/Checked.lean
import Proofs.Domain
import Tests.Service

/-! The theorems are of the runs `lake test` checks. The tests do not import the proofs, so the
proofs import the tests' setups and say so here. -/

namespace Potluck.ServiceTests

open Lanes Lanes.Check Potluck

/-- `Potluck.seated_served` is of the runs the model check searches: its requests are tasks of
the router's. -/
example : (Service.model checked).toSpec.Invariant fun s => Seated config s.db :=
  seated_served config testOrigin checked rfl fun _ => ⟨_, _, rfl⟩

end Potluck.ServiceTests
```

`Proofs/Axioms.lean` is the axiom gate: it stops building if a `sorry` or an axiom of its own
reaches a headline theorem.

```lean examples/tutorial/Proofs/Axioms.lean
import Proofs.Checked
import Proofs.Web

/-!
The axiom gate: each headline theorem depends only on Lean's three standard
axioms. If a `sorry` or a new axiom reaches one, this file stops compiling.
-/

/-- info: 'Potluck.seated_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.seated_always

/-- info: 'Potluck.seated_served' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.seated_served

/-- info: 'Potluck.cmd_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.cmd_preserves

/-- info: 'Potluck.first_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.first_keeps

/-- info: 'Potluck.signUp_stores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.signUp_stores

/-- info: 'Potluck.signUp_refused_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.signUp_refused_full

/-- info: 'Potluck.Web.router_routesDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.Web.router_routesDisjoint

/-- info: 'Potluck.Web.router_enforces_csrf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.Web.router_enforces_csrf

/-- info: 'Potluck.Web.router_405_on_wrong_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.Web.router_405_on_wrong_method

/-- info: 'Potluck.Web.home_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.Web.home_shows
```

</details>

## 8. The tests

The tests make each request from its typed route (`signUpRequest`, from step 6) and read each page
as a page (`Lanes.Testing.page`): which elements, which text, not how it is spelled. The router
runs in `Loopback`, with no socket. The first half of `Tests/Main.lean`:

```lean examples/tutorial/Tests/Main.lean
import Lanes
import Lanes.Testing
import Potluck.Serve
import Tests.Service
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing
import Lanes.Services.Sqlite

/-!
`lake test`: the proofs and their axiom gate built, the router in `Loopback`, the same requests to
a server answered alike, the server on SQLite and PostgreSQL (when `LANES_POSTGRES` is set), then
the model check and the counterexample search (`Tests/Service.lean`).
-/

open Lanes Potluck Potluck.ServiceTests
open Lanes.Testing (page)

/-- A server on a port of its own. -/
def server : Http.ServerConfig := { port := 0, cores := 1, poll_ms := 20 }

/-- `Web.router` served from `store` on `server`; ready once it returns. -/
def serve (store : Db.Store PotluckDb PotluckError) : IO Http.Running :=
  App.start (writes config) (Web.router config testOrigin) store server

/-- `GET /`, the page. -/
def getHome : Http.Request := Web.Routes.home.request () ()

/-- Whether the page `r` lists `guests`, in its order. -/
def lists (r : Http.Response) (guests : List String) : Bool :=
  page r fun p => (p.elements "li").map (·.text) == guests

/-! ## The router in `Loopback` -/

open Http.Loopback (fetch peek) in
/-- The router in `Loopback`, from the empty database: the page, sign-ups until the seats are
taken, the form's refusals, and requests from another origin or with a wrong method. -/
def loopback : List (String × Bool) :=
  let lb := Http.Loopback.ofSchema (Web.router config testOrigin) (cmdHandler config).run
    PotluckDb.empty
  lb.session do
    let home ← fetch getHome
    let blank ← fetch (signUpRequest " " "")
    let long ← fetch (signUpRequest (String.ofList (List.replicate (Short.max + 1) 'x')) "soup")
    let ada ← fetch (signUpRequest "Ada" "bread")
    let crossOrigin ← fetch (signUpRequest "Eve" "pie" "https://evil.example")
    let wrongMethod ← fetch { signUpRequest "Eve" "pie" with method := .delete }
    let bo ← fetch (signUpRequest "Bo" "soup")
    let full ← fetch (signUpRequest "Cy" "cake")
    let after ← fetch getHome
    let stored ← peek (·.db.guests.size)
    return [
      ("potluck: GET / lists no one in a live region, with the sign-up form",
        home.status == 200
          && page home (fun p =>
            (p.byId Web.guestsId).any (fun ul =>
              ul.attr? "data-lanes-live" == some (Web.Routes.home.link ()) && ul.children.isEmpty)
            && (p.formFor? Web.Routes.signUp ()).isSome)),
      ("potluck: a blank form is answered 422, an error beside each field",
        blank.status == 422
          && page blank (fun p => (p.elements "span").map (·.text)
            == ["Write something here.", "Write something here."])),
      ("potluck: a name too long is answered 422, the error beside it and the texts given back",
        long.status == 422
          && page long (fun p => (p.elements "span").map (·.text) == [s!"At most {Short.max} characters."]
            && (p.elements "input").any (·.attr? "value" == some "soup"))),
      ("potluck: a sign-up is answered 303 back to the page",
        ada.status == 303 && ada.header? "location" == some (Web.Routes.home.link ())),
      ("potluck: a post from another origin is refused 403", crossOrigin.status == 403),
      ("potluck: a method /sign-up does not allow is answered 405", wrongMethod.status == 405),
      ("potluck: with every seat taken, a sign-up is answered 422, why beside the name",
        bo.status == 303 && full.status == 422
          && page full (fun p => (p.elements "span").map (·.text) == ["All 2 seats are taken."])),
      ("potluck: the page lists the guests signed up, and only those",
        lists after ["Ada brings bread", "Bo brings soup"] && stored == 2),
      ("potluck: the pinned migrations make PotluckDb.schema",
        Testing.migrationsDeclare migrations PotluckDb.schema) ]
```

The rest sends the same requests to `Loopback` and to a server and compares the answers, serves
the application on SQLite and again on the same file, on PostgreSQL when one is running, and as
`main` serves it.

<details>
<summary>The rest of <code>Tests/Main.lean</code></summary>

```lean examples/tutorial/Tests/Main.lean
/-! ## `Loopback` and the server answer alike -/

/-- The requests `parity` sends to both. -/
def parityRequests : List Http.Request := [
  getHome,
  signUpRequest "" "soup",
  signUpRequest "Ada" "bread",
  signUpRequest "Eve" "pie" "https://evil.example",
  signUpRequest "Bo" "soup",
  signUpRequest "Cy" "cake",
  getHome ]

/-- `Loopback` and a server on memory answer `parityRequests` alike (`Testing.parity`). -/
def parity : IO (List (String × Bool)) := do
  -- Its live versions from zero, as `Http.Loopback` numbers them.
  let mem ← Db.Memory.Database.new (migrations := migrations) (liveBase := some 0)
  let .ok () ← mem.declareSchema PotluckDb.schema
    | return [("potluck: parity schema declared", false)]
  let running ← serve (mem.store PotluckDb PotluckError PotluckDb.schema.liveTables)
  let lb := Http.Loopback.ofSchema (Web.router config testOrigin) (cmdHandler config).run
    PotluckDb.empty
  let apart ← try Testing.parity lb running.port parityRequests finally Lanes.block running.stop
  return [("potluck: Loopback and the memory server answer a fixed sequence alike", apart.isEmpty)]

/-! ## The server on SQLite, and again on the same file -/

/-- The server on SQLite, and again on the same file, which keeps the guests. -/
def onSqlite : IO (List (String × Bool)) := do
  let dir ← IO.FS.createTempDir
  let path := (dir / "potluck.db").toString
  try
    let sq1 ← Sqlite.Database.open path (Db.Migration.sqliteFiles migrations)
    let (ps1, ada, bo, cy) ← try
      let ps1 ← (sq1.prepareSchema PotluckDb.schema).block
      let srv1 ← serve (sq1.store PotluckDb PotluckError PotluckDb.schema.liveTables)
      try
        pure (ps1, ← Http.Client.fetch srv1.port (signUpRequest "Ada" "bread"),
          ← Http.Client.fetch srv1.port (signUpRequest "Bo" "soup"),
          ← Http.Client.fetch srv1.port (signUpRequest "Cy" "cake"))
      finally Lanes.block srv1.stop
    finally sq1.close
    let sq2 ← Sqlite.Database.open path (Db.Migration.sqliteFiles migrations)
    let (ps2, kept) ← try
      let ps2 ← (sq2.prepareSchema PotluckDb.schema).block
      let srv2 ← serve (sq2.store PotluckDb PotluckError PotluckDb.schema.liveTables)
      try pure (ps2, ← Http.Client.fetch srv2.port getHome)
      finally Lanes.block srv2.stop
    finally sq2.close
    return [
      ("potluck: on SQLite two guests sign up, the third is refused 422, and a restart keeps both",
        ps1.isEmpty && ps2.isEmpty && ada.status == 303 && bo.status == 303 && cy.status == 422
          && lists kept ["Ada brings bread", "Bo brings soup"]) ]
  finally
    IO.FS.removeDirAll dir

/-! ## The server on PostgreSQL -/

/-- The server on PostgreSQL: two guests sign up, the third is refused, and a new instance reads
the guests the first left. -/
def onPostgres : IO (List (String × Bool)) :=
  Postgres.Testing.withServer "potluck on PostgreSQL" fun pg => do
    let postgresMigrations := Db.Migration.postgresFiles migrations
    let resetErrs ← (Postgres.Database.once pg
      (Postgres.reset PotluckDb.schema (postgresMigrations.map (·.1)))).block
    unless resetErrs.isEmpty do
      return [(s!"potluck: postgres reset failed: {resetErrs}", false)]
    let dbA ← Postgres.Database.open
      { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations }
    let (prepared, ada, bo, cy) ← try
      let prepared ← (dbA.prepareSchema PotluckDb.schema PotluckDb.schema.liveTables).block
      let srvA ← serve (dbA.store PotluckDb PotluckError PotluckDb.schema.liveTables)
      try
        pure (prepared, ← Http.Client.fetch srvA.port (signUpRequest "Ada" "bread"),
          ← Http.Client.fetch srvA.port (signUpRequest "Bo" "soup"),
          ← Http.Client.fetch srvA.port (signUpRequest "Cy" "cake"))
      finally Lanes.block srvA.stop
    finally Lanes.block dbA.close
    let dbB ← Postgres.Database.open { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations }
    let kept ← try
      let srvB ← serve (dbB.store PotluckDb PotluckError PotluckDb.schema.liveTables)
      try Http.Client.fetch srvB.port getHome
      finally Lanes.block srvB.stop
    finally Lanes.block dbB.close
    return [
      ("potluck: postgres prepareSchema on the reset database", prepared.isEmpty),
      ("potluck: on PostgreSQL two guests sign up, the third is refused 422, and a new instance lists both",
        ada.status == 303 && bo.status == 303 && cy.status == 422
          && lists kept ["Ada brings bread", "Bo brings soup"]) ]

/-! ## What `main` serves -/

/-- `App.run` of `Serve.app`, the configuration `main` runs, in memory: it starts with no store
but memory and answers a sign-up. -/
def served : IO (List (String × Bool)) := do
  let env : App.EnvConfig :=
    { host := "127.0.0.1", origin := some testOrigin, idle_ms := 10000, drain_ms := 1000,
      database := none, liveKey := none, uses := .live }
  let answer ← IO.mkRef none
  let exit ← App.run
    { Serve.app { env, config } with
      waitForStop := some fun srv => do
        try answer.set (some (← Http.Client.fetch srv.port (signUpRequest "Ada" "bread")))
        finally Lanes.block srv.stop }
    ["--memory", "0"]
  let status := (← answer.get).map (·.status)
  return [("potluck: Serve.app, as main runs it, serves --memory and signs a guest up",
    exit == 0 && status == some 303)]

def main (args : List String) : IO UInt32 := do
  if let some find := Find.command args searches then return ← find
  Testing.report args
    ([← Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]]
    ++ Testing.Result.tests (loopback ++ (← parity) ++ (← onSqlite) ++ (← onPostgres) ++ (← served))
    ++ modelCheck :: searches.map (·.result))
```

</details>

```bash
lake test
```

It builds the proofs, then runs the tests and the checks:

```text
ok (proof) the proofs and their axiom gate
ok (test) potluck: GET / lists no one in a live region, with the sign-up form
ok (test) potluck: a blank form is answered 422, an error beside each field
…
ok (check) potluck in the service model: no request seats more guests than there are seats, with a crash and calls to the store failed and not answered
ok (check) every command keeps the guests within the seats
15 passed, 0 bounded, 1 skipped, 0 failed
```

## 9. Break it

A proof is only worth something if the code it is about could have failed it. Let a full table
seat one more: in `Potluck/Domain.lean`, change `<` to `≤` in `signUp`,

```lean
  if (← PotluckDb.guestsRef.countWhere .true_) ≤ config.seats.val then
```

and run `lake test` again. The proof stops building where the invariant needs the guard:

```text
error: Proofs/Domain.lean:23:4: omega could not prove the goal:
a possible counterexample may satisfy the constraints
…
 a := ↑config.seats.val
 b := ↑db.guests.size
 c := ↑(db.guests.upsert guest.name guest).size
FAIL (proof) the proofs and their axiom gate
```

and the model check, which does not read the proof, finds the run that breaks it:

```text
FAIL: "never more guests than seats" violated after 6 steps
```

Change it back. Lanes keeps such a change for each guarantee of its examples
(`scripts/app_mutants.py`, run every night): one that no proof and no test catches fails the run.

## 10. Before you commit

```bash
lake exe potluck --env-example > .env.example   # the variables read, as the binary prints them
lake exe lanesReach --app . --receipt --write   # SPEC.md: every theorem's statement, from the build
lake exe lanesReach --app .                     # main's theorems are about what it serves
lake build --wfail && lake exe lanes lint
```

`lanesReach --app .` fails when a command has no gated theorem, when something writes outside
`App.Writes`, when `SPEC.md` or `.env.example` is not what the build gives, and when a doc names a
declaration that does not exist. The README `lanes new` wrote still names the counter's theorems:
say what the potluck is and what is proved of it, as `examples/tutorial/README.md` does.

## Where next

- `docs/APP_LAYOUT.md`: every slot, what it may import, and the examples' layouts.
- `docs/FORMS.md`: `Form` with a session's token, htmx, element ids, testing a page.
- `docs/ROUTES.md`: routes with captures and query parameters.
- `docs/SCHEMA.md`: `lanes_data`, keys, indexes, and the migrations after day one.
- The examples (`examples/README.md`): `chat` (htmx and a bounded table), `rookery` (sessions,
  a JSON API), `shelf` (OAuth and uploads), `payments` (an outbox, a worker and an outside
  service).
