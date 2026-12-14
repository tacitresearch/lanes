# chat

A chat room whose page stays current: a line said in one window shows in every other, on this
process and on every instance on the same PostgreSQL. The page is server-rendered, its list of
lines is a live region (`<Live>`, refreshed over `/_lanes/live`), and the form to say a line is
submitted by htmx, or posted plainly where htmx is not loaded.

## Run it

```bash
cd examples/chat
lake build                          # the room, its proofs, and the executable
lake exe chat --memory 8080         # the lines in memory; open http://127.0.0.1:8080/ in two windows
lake test                           # proofs, Loopback, the room served in memory and on SQLite, model checks
lake exe check find                 # the counterexample search alone
LANES_REQUIRE=postgres ../../scripts/with-postgres lake test   # and on two instances of one PostgreSQL
```

With `DATABASE_URL=sqlite:chat.db` the lines are in SQLite, and reach the windows on this process.
With a `postgresql://` URL (or libpq's `PGHOST`…) they are in PostgreSQL and reach the windows on
every instance on that database, which must share `LANES_LIVE_KEY`:

```bash
DATABASE_URL=postgresql://USER@HOST/DB LANES_LIVE_KEY=<32 or more bytes> lake exe chat 8080
```

Given no store, `chat` refuses to start and says so. It reads its settings once at start
(`Chat.setup`, in `Chat/Config.lean`): the library's (`App.envReader`: listen address, public
origin, timeouts, `DATABASE_URL`, `LANES_LIVE_KEY`) and its own, `CHAT_LINES_KEPT` (how many lines
the room keeps, 1 to 100000, 500 by default; other text is refused at start). `.env.example` lists
them, printed by `lake exe chat --env-example`.

## What it does

- `GET /` shows the latest 50 lines (`shown_max`) in a live region, and the form.
- `POST /say` says the form's line. A line is not empty, at most 500 bytes (`line_max`), on one
  line and without NUL bytes (`Line`, parsed by `Line.parse`); anything else is answered `422` with
  the form and the reason beside the field. A line said is answered `303` to the page, or to htmx
  with an empty form while the live region shows the line.
- The room keeps its latest `CHAT_LINES_KEPT` lines (`Config.kept`): saying one more deletes the
  oldest. Lines are numbered from 1 (`LineId`, above zero). When the latest line has the greatest
  `Int64`, no id is left: a say is answered `422` with why beside the field, and nothing is stored.
  The bound holds of a room that started under it: lowering `CHAT_LINES_KEPT` below the lines a
  room holds does not shrink it, since each say then deletes one line and adds one.
- Migration `0002` adds a `channel` column to a table that already holds lines, each put in the
  `general` channel (`Channel`, the room's one channel).

## What is proved

Each is gated in `Proofs/Axioms.lean`. `python3 scripts/app_mutants.py chat` (from the
repository's root) breaks each of the room's own with a mutant of the code it is about;
`Chat.valid_always`, `valid_served` and `valid_live` stop building with `cmd_preserves`, which they
apply. The empty start `Chat.first_keeps` and `Chat.parse_ok` have none: a parse that answers
another text, or an empty one, does not compile against `Line`.

- `Chat.cmd_preserves`: every command keeps the room `Valid`: every stored line is valid text
  under its own id, and there are at most `config.kept`.
- `Chat.valid_always`: in every database the SQL semantics reaches running the room's
  transactions, with retries, aborts, unanswered commits and crashes, the room is `Valid`.
- `Chat.valid_served` and `Chat.valid_live`: the same in every state of the service model, for
  any requests through `Web.router`, and with the windows served live (stream cuts, restarts,
  lost announcements). `Proofs/Checked.lean` applies them to the runs `lake test` checks
  (`Chat.ServiceTests.checked`).
- `Chat.say_above`: a line said is stored under its id, above every other line's id.
- `Chat.say_commits`: in a `Valid` room, while an id is left, `say` commits, answers the line with
  the next id and the text given, and stores it there; every other line keeps its row, but for
  the oldest, deleted when the room held `config.kept`.
- `Chat.say_refused_full`: when the latest line has the greatest `Int64`, `say` aborts with
  `full` and commits nothing, rather than wrap around.
- `Chat.migration_0002_keeps`: migration `0002` keeps every stored line's valid text and puts it
  in `general`. It is about the raw rows: the room keeps no Day-1 commands, so it is not composed
  with `valid_always` (`App.Writes.invariant_sql_after_migration` does that, as
  `LanesTests/Migration.lean` shows).
- `Chat.Web.router_routesDisjoint`, `Chat.Web.router_enforces_csrf` (every state-changing request
  from another origin is answered before any query or transaction) and
  `Chat.Web.router_405_on_wrong_method` (a method no route of a path serves is answered `405`).
- `Chat.Web.home_shows`: the page is the lines `recentLines` reads, in the region `#lines` live on
  the page's own route, and the form.

What the tests check and no theorem states (which status a refused or full say gets, the htmx
answer) is listed with each mutant in `scripts/app_mutants.py`'s `TESTED`.

## Modules

- `Chat/Config.lean`: `Config` (`kept`), `Setup` and its reader `setup`.
- `Chat/Schema.lean`: `ChatLine` in the live table `lines`, `LineId`, `Channel`, and what a
  valid line is (`ValidText`, `Line`, `Line.parse`).
- `Chat/Migrations.lean`: the Day-1 table pinned as written, and migration `0002`.
- `Chat/Domain.lean`: `recentLines`, the command `say` (`sayLine`), `writes`, and `Valid`.
- `Chat/Web.lean`: the routes, views and handlers, `Web.answer` (what a say's outcome is
  answered), and `Web.router`.
- `Chat/Serve.lean`: `Serve.app`, the `App.Config` a `Setup` gives, which `Main` runs.
- `Chat/Model.lean`: the room as `Check.Service.model` runs it, and the properties its checks
  search.
- `Proofs/`: the theorems above. `Tests/`: the model checks and the counterexample search
  (`Service.lean`, with a room that keeps two lines, so they reach a full room), and the room over
  `Http.Loopback` and served (`Main.lean`).
- `Main.lean`: reads `setup`, and runs `Serve.app` with the PostgreSQL and SQLite stores.
