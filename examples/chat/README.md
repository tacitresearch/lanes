# chat

A chat room whose page stays current: a line said in one window shows in every other, on this
process and on every instance on the same PostgreSQL. The page is server-rendered, its list of
lines is a live region (`<Live>`, refreshed over `/_lanes/live`), and the form to say a line is
submitted by htmx, or posted plainly where htmx is not loaded.

Lanes' API docs, <https://tacitresearch.github.io/lanes/Lanes.html>, document each library module this
application uses: search them before writing a helper.

```bash
# The proofs, the room over Loopback and served in memory and on SQLite, then the model checks:
lake test
# Serve http://127.0.0.1:8080 in memory, and open it in two windows: the lines end with the process.
lake exe chat --memory 8080
# Serve it on SQLite: the lines are kept in a file, and reach the windows on this process.
DATABASE_URL=sqlite:chat.db lake exe chat 8080
```

`lake exe lanes dev` serves it in memory and builds and serves it again when a file changes.
`AGENTS.md` lists the rest of the commands, PostgreSQL among them. With a `postgresql://` URL (or
libpq's `PGHOST`…) the lines are in PostgreSQL and reach the windows on every instance on that
database, which must share `LANES_LIVE_KEY`:

```bash
DATABASE_URL=postgresql://USER@HOST/DB LANES_LIVE_KEY=<32 or more bytes> lake exe chat 8080
```

Given no store, `chat` refuses to start and says so.

## Settings

`chat` reads the variables every Lanes binary reads (`LANES_ORIGIN`, `LANES_HOST`,
`DATABASE_URL`, `LANES_LIVE_KEY` and the rest; `docs/DEPLOY.md` in Lanes) and one of its own:

| Variable | Default | What it is |
| --- | --- | --- |
| `CHAT_LINES_KEPT` | `500` | The most lines the room keeps: saying one more deletes the oldest. A whole number from 1 to 100000; other text is refused at start. |

`lake exe chat --env-example` prints them all (`.env.example`); a copy filled in as `.env` is read
beside the process's environment, where the process wins.

## What it does

- `GET /` shows the latest 50 lines (`shown_max`) in a live region, and the form.
- `POST /say` says the form's line. A line is not empty, at most 500 bytes (`line_max`), on one
  line and without NUL bytes (`Line`, parsed by `Line.parse`); anything else is answered `422` with
  the form and the reason beside the field. A line said is answered `303` to the page, or to htmx
  with an empty form while the live region shows the line.
- The room keeps its latest `CHAT_LINES_KEPT` lines (`Config.kept`): saying one more deletes every
  line with `id ≤ new - kept`, shrinking a room that held more under a larger setting before. Lines
  are numbered from 1 (`LineId`, above zero). When the latest line has the greatest `Int64`, no id
  is left: a say is answered `422` with why beside the field, and nothing is stored.
- Migration `0002` adds a `channel` column to a table that already holds lines, each put in the
  `general` channel (`Channel`, the room's one channel).

## What is proved

Each is gated in `Proofs/Axioms.lean`. `python3 scripts/app_mutants.py chat` (from the
repository's root) breaks each of the room's own with a mutant of the code it is about;
`Chat.valid_always`, `valid_served` and `valid_live` stop building with `cmd_preserves`, which they
apply. The empty start `Chat.first_keeps` has none.

- `Chat.cmd_preserves`: every command keeps the room `Valid`: every stored line is valid text
  under its own id, and there are at most `config.kept`.
- `Chat.say_shrinks`: in any keyed room, even one holding more than `config.kept` lines after
  `CHAT_LINES_KEPT` was lowered, a committed `say` leaves at most `config.kept` lines.
- `Chat.valid_always`: in every database the SQL semantics reaches running the room's
  transactions, with retries, aborts, unanswered commits and crashes, the room is `Valid`.
- `Chat.valid_served` and `Chat.valid_live`: the same in every state of the service model, for
  any requests through `Web.router`, and with the windows served live (stream cuts, restarts,
  lost announcements). `Proofs/Checked.lean` applies them to the runs `lake test` checks
  (`Chat.ServiceTests.checked`).
- `Chat.say_above`: a line said is stored under its id, above every other line's id.
- `Chat.say_commits`: in a `Valid` room, while an id is left, `say` commits, answers the line with
  the next id and the text given, and stores it there. Every line at or below `id - config.kept` is
  deleted; every other line keeps its row.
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
- `Chat.parse_ok`: a text the form parses as a line is that text, and not empty.

What the tests check and no theorem states (which status a refused or full say gets, the htmx
answer) is listed with each mutant in `scripts/app_mutants.py`'s `TESTED`. `TRUST.md` lists the
code of this application outside the proofs: none yet.
