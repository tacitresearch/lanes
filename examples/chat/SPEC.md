# What is proved of `chat`

The receipt of this application, written from its built modules by
`lake exe lanesReach --app <dir> --receipt --write`. Do not edit it: `lake exe lanesReach --app <dir>`
fails when it is not what that command writes.

Of what the application does, only what the statements of section 4 say is proved. Anything
else is at most model-checked or tested, and this file does not say which. Nor does it show the
models of outside services the theorems are about, or the IO the application gives its routes
and workers.

## 1. Writes: `App.Writes` and its commands
- `Chat.writes` (`Chat/Domain.lean`): a gated theorem names it
- Nothing writes to the store outside an `App.Writes`.

Commands (the top-level write transactions):
- `Chat.sayLine`: commits by `Chat.say_commits`

## 2. Migrations that change rows (run at start, outside `App.Writes`)
- `Chat.migration0002`: `Lanes.Db.Migration.addColumn`; kept by `Chat.migration_0002_keeps`

## 3. Routes
- `Chat.Web.router` (`Chat/Web.lean`)
  - GET `/` (`home`): anonymous
  - GET `/lines` (`lines`): anonymous
  - POST `/say` (`say`): anonymous, CSRF checked
  - GET `/style.css`, `/_lanes/htmx.js` (`assets`): no login required
  - Auth scheme in `Chat.Web.subRouter`: none (no request is logged in)

## 4. Gated theorems (statements, without proofs)
- `Chat.preserves`: Every command keeps every stored line valid.
  ```lean
  ∀ {R : Type} (cmd : Chat.Cmd R), Lanes.Db.DbM.Preserves (Chat.cmdHandler.run cmd) Chat.ValidDb
  ```
- `Chat.say_visible`: **A line said is stored.** When `sayLine line` commits with `row`, the database it leaves holds `row` at `row.id`.
  ```lean
  ∀ (line : Chat.Line) (m : Lanes.Moment) (ids : Nat → Int64) (i : Nat) {db db' : Chat.ChatDb}
    {row : Chat.ChatLine} {i' : Nat},
    Lanes.Db.DbM.run (Chat.sayLine line) m ids i db = Except.ok (row, db', i') →
      db'.lines.get row.id = some row
  ```
- `Chat.say_commits`: **A line is said when its id is free.** When no stored line has the id `sayLine` picks, it commits, answers the row with that id and `line`'s text, stores it, and leaves every other line as it was.
  ```lean
  ∀ (line : Chat.Line) {m : Lanes.Moment} {db : Chat.ChatDb},
    db.lines.contains
          (Chat.nextLineId
            ((Chat.ChatDb.linesRef.scanWhereOp Lanes.Db.WhereClause.true_ Chat.lines.col.id.desc
                  1).eval
              db)) =
        false →
      Lanes.Db.DbM.wpTotal (Chat.sayLine line)
        (fun r db' ↦
          r =
              {
                id :=
                  Chat.nextLineId
                    ((Chat.ChatDb.linesRef.scanWhereOp Lanes.Db.WhereClause.true_
                          Chat.lines.col.id.desc 1).eval
                      db),
                body := line.val } ∧
            db'.lines.get r.id = some r ∧ ∀ (k : Int64), k ≠ r.id → db'.lines.get k = db.lines.get k)
        m db
  ```
- `Chat.first_keeps`: The empty database, which the room starts from, has every line valid.
  ```lean
  Chat.ValidDb Chat.ChatDb.empty
  ```
- `Chat.valid_always`: **Every stored line is valid in SQL.** In every database `DbM.Semantics.sqlSpec` reaches running every transaction the room writes with (`writes`) as SQL, with retries, aborts, commits not answered and crashes, the tables hold a `ChatDb` whose lines are all valid.
  ```lean
  Chat.writes.Always Chat.ValidDb
  ```
- `Chat.valid_served`: **Every stored line is valid, whatever is asked.** In every state `Check.Service.model` reaches of an application that starts on the empty room and whose every task is a request through `Web.router`: every line stored is at most `line_max` bytes, on one line, with no NUL byte. Every interleaving of the requests' steps is a run, with crashes, store calls failed or not answered that commit late or never, and moves of the clock.
  ```lean
  ∀ {X R D OE : Type} [inst : BEq X] (origin : String)
    (app : Lanes.Check.Service.Setup X Chat.ChatDb Chat.ChatError Unit Unit R D OE),
    app.db = Chat.ChatDb.empty →
      (∀ (x : X), ∃ observe request keys, app.task x = Chat.route origin observe request keys) →
        autoParam (app.taskAt = none) Chat.valid_served._auto_1 →
          (Lanes.Check.Service.model app).toSpec.Invariant fun s ↦ Chat.ValidDb s.db
  ```
- `Chat.valid_live`: **Every stored line is valid with the room's windows live.** In every state `Check.Service.Live.model` reaches of the room served with live routes, whose every task is a request through `Web.router`: every line stored is valid. Its runs are those of `valid_served` with the windows' fetches, their streams cut, instances started again and announcements lost.
  ```lean
  ∀ {X R D OE : Type} [inst : BEq X] (origin : String)
    (lv : Lanes.Check.Service.Live.Served X Chat.ChatDb Chat.ChatError Unit Unit R D OE),
    lv.app.db = Chat.ChatDb.empty →
      (∀ (x : X), ∃ observe request keys, lv.app.task x = Chat.route origin observe request keys) →
        autoParam (lv.app.taskAt = none) Chat.valid_live._auto_1 →
          (Lanes.Check.Service.Live.model lv).toSpec.Invariant fun s ↦ Chat.ValidDb s.base.db
  ```
- `Chat.migration_0002_keeps`: **Day-2 migration preserves valid lines.** Adding `channel` defaulted to `"general"` keeps every existing valid line body intact and populates the new column. It speaks of the raw rows of `lines` before and after the migration only: it is not composed with `valid_always`, which starts from the empty database, so a database upgraded from Day 1 has no end-to-end theorem. Composing them (`App.Writes.invariant_sql_after_migration`) needs the Day-1 tables as a typed schema with their `App.Writes`, which chat no longer keeps.
  ```lean
  Chat.migration0002.Keeps Chat.ValidV1Sql Chat.ValidV2Sql
  ```
- `Chat.parse_ok`: **A line parsed is the text given, and not empty.** `Line.parse` answers a line only for a text that is not empty, and the line is that text.
  ```lean
  ∀ {text : String} {line : Chat.Line},
    Chat.Line.parse text = Except.ok line → line.val = text ∧ text.isEmpty = false
  ```
- `Chat.nextLineId_above`: **The id picked is one above the latest line's.** Unless the latest line has the last id of `Int64`, the next id is its id plus one as integers: it does not wrap, and is not the latest's.
  ```lean
  ∀ (last : Chat.ChatLine) (rest : List Chat.ChatLine) {bound : Int64},
    last.id < bound → (Chat.nextLineId (last :: rest)).toInt = last.id.toInt + 1
  ```
- `Chat.router_routesDisjoint`: No two routes answer one request or share a name, and the sub-router's name is its own: what a server checks before it starts, proved, so a route or a sub-router copied under a name already there does not build.
  ```lean
  ∀ (origin : String), Lanes.Http.Router.routesDisjoint (Chat.Web.router origin) = true
  ```

## 5. The propositions those statements name
- `Chat.ValidDb`: Every line stored is valid.
  ```lean
  fun db ↦ Lanes.Db.TableMap.Every (fun l ↦ Chat.ValidText l.body) db.lines
  ```
- `Chat.ValidText`: A valid line text: at most `line_max` bytes, with no line break or NUL byte.
  ```lean
  fun s ↦ s.utf8ByteSize ≤ Chat.line_max ∧ ¬'\n' ∈ s.toList ∧ ¬'\x00' ∈ s.toList
  ```
- `Lanes.App.Writes.Always`: **`I` holds always**: every raw database the store reaches from the empty database of the schema `S` declares (`Sql.State.empty (DbState.schema S)`), running any of `writes`'s transactions as SQL across commits, aborts, commits not answered and database crashes, stores a state satisfying `I`. An application's headline invariant is stated as `writes.Always I` and proved by `Writes.always`.
  ```lean
  fun {S E} [Lanes.Db.DbState S] {Cmd} writes I ↦
    (Lanes.Db.DbM.Semantics.sqlSpec writes.alphabet
          (Lanes.Db.Sql.State.empty (Lanes.Db.DbState.schema S))).Invariant
      fun w ↦ ∃ s, Lanes.Db.DbState.Stores w.db s ∧ I s
  ```
- `Chat.ValidV1Sql`: Day-1 SQL rows in `lines`: two columns, valid body text.
  ```lean
  fun db ↦
    ∀ (r : Lanes.Db.Sql.Row),
      r ∈ db.rows "lines" →
        List.length r = 2 ∧ ∃ s, r[1]? = some (Lanes.Db.Sql.Value.text s) ∧ Chat.ValidText s
  ```
- `Chat.ValidV2Sql`: Day-2 SQL rows in `lines`: three columns, valid body text, and `"general"` channel.
  ```lean
  fun db ↦
    ∀ (r : Lanes.Db.Sql.Row),
      r ∈ db.rows "lines" →
        List.length r = 3 ∧
          (∃ s, r[1]? = some (Lanes.Db.Sql.Value.text s) ∧ Chat.ValidText s) ∧
            r[2]? = some (Lanes.Db.Sql.Value.text "general")
  ```

Sections 4 and 5 print with the notation of Lean and Lanes only.

## 6. Unproved library code `main` reaches (sections of Lanes' `TRUST.md`)
- The C
- TLS
- Authenticated encryption
- SQLite's binding
- The server on loops
- Serving with a store
- Live routes served
- The store in memory
- The worker of a jobs table
- A hint to wake one waiter
- What the server tells its operators
- A deadline, resolver, and connection pool on network work
- Waiting for a stop signal
- Wall clock and randomness
- Writing log lines
- Reading the environment
- The PostgreSQL client's IO
- The typed store's driver
- SQLite as a store
- The HTTP wire format
- The template macro
- SQL compilation
- Unproved runtime and PostgreSQL state-machine modules
