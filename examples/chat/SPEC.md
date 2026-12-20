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
Cache policies describe the mounted routes. Credentials or the response can restrict storage further.
- `Chat.Web.router` (`Chat/Web.lean`)
  - GET `/` (`home`): anonymous, cache headers left to handler
  - POST `/say` (`say`): anonymous, CSRF checked, cache headers left to handler
  - GET `/style.css`, `/_lanes/htmx.js` (`assets`): anonymous, cache headers left to handler
  - Auth scheme in `Chat.Web.subRouter`: none (no request is logged in)
  - Process memory: none

## 4. Gated theorems (statements, without proofs)
- `Chat.cmd_preserves`: Every command keeps every stored line valid text under its own id, and the room within `config.kept` lines.
  ```lean
  ∀ (config : Chat.Config),
    Lanes.Db.DbM.CmdPreserves (fun {R} ↦ (Chat.cmdHandler config).run) (Chat.Valid config)
  ```
- `Chat.say_shrinks`: **A say shrinks an over-bound room back to `config.kept`.** In any keyed room (even one holding more than `config.kept` lines after `CHAT_LINES_KEPT` was lowered), when `sayLine` commits, the room it leaves holds at most `config.kept` lines.
  ```lean
  ∀ (config : Chat.Config) (line : Chat.Line) (m : Lanes.Moment) (db : Chat.ChatDb),
    Lanes.Db.TableMap.EveryEntry (fun id l ↦ l.id = id) db.lines →
      Lanes.Db.DbM.wp (Chat.sayLine config line) (fun x db' ↦ db'.lines.size ≤ config.kept.val) m
        db
  ```
- `Chat.say_above`: **A line said is stored above every other.** When `sayLine line` commits with `row`, the database it leaves holds `row` at its id, and every other line in it has a smaller id.
  ```lean
  ∀ (config : Chat.Config) (line : Chat.Line) (m : Lanes.Moment) (db : Chat.ChatDb),
    Lanes.Db.DbM.wp (Chat.sayLine config line)
      (fun r db' ↦
        db'.lines.get r.id = some r ∧
          ∀ (k : Chat.ChatDb.linesCodec.KeyType) (l : Chat.ChatDb.linesCodec.RowType),
            db'.lines.get k = some l → k ≠ r.id → l.id.val.toInt < r.id.val.toInt)
      m db
  ```
- `Chat.nextLineId_some_of_empty_or_lt_max`: An empty room, or one whose every stored line has id below `Int64.maxValue`, always has a next line id.
  ```lean
  ∀ {db : Chat.ChatDb},
    (∀ (k : Chat.ChatDb.linesCodec.KeyType) (l : Chat.ChatDb.linesCodec.RowType),
        db.lines.get k = some l → l.id.val < Int64.maxValue) →
      ∃ id,
        Chat.nextLineId
            ((Chat.ChatDb.linesRef.scanWhereOp Lanes.Db.WhereClause.true_
                    Chat.lines.col.id.desc 1).eval
                db).head? =
          some id
  ```
- `Chat.say_commits`: **A line is said while an id is left.** In a `Valid` room whose every stored line is below the greatest `Int64` (including the empty room), `sayLine line` commits, answers the line with the id after the latest's and `line`'s text, and stores it at that id. Every line at or below `id - config.kept` is deleted; every other line keeps its row.
  ```lean
  ∀ (config : Chat.Config) (line : Chat.Line) {m : Lanes.Moment} {db : Chat.ChatDb},
    Chat.Valid config db →
      (∀ (k : Chat.ChatDb.linesCodec.KeyType) (l : Chat.ChatDb.linesCodec.RowType),
          db.lines.get k = some l → l.id.val < Int64.maxValue) →
        Lanes.Db.DbM.wpTotal (Chat.sayLine config line)
          (fun r db' ↦
            Chat.nextLineId
                  ((Chat.ChatDb.linesRef.scanWhereOp Lanes.Db.WhereClause.true_
                          Chat.lines.col.id.desc 1).eval
                      db).head? =
                some r.id ∧
              r = { id := r.id, body := line.val } ∧
                db'.lines.get r.id = some r ∧
                  ∀ (k : Chat.LineId), Chat.KeptWindow config db db' r.id k)
          m db
  ```
- `Chat.first_keeps`: The empty database, which the room starts from, is `Valid`.
  ```lean
  ∀ (config : Chat.Config), Chat.Valid config Chat.ChatDb.empty
  ```
- `Chat.valid_always`: **Every stored line is valid in SQL.** In every database `DbM.Semantics.sqlSpec` reaches running every transaction the room writes with (`writes`) as SQL, with retries, aborts, commits not answered and crashes, the tables hold a `ChatDb` whose lines are all valid text under their own ids, at most `config.kept` of them.
  ```lean
  ∀ (config : Chat.Config), (Chat.writes config).Always (Chat.Valid config)
  ```
- `Chat.valid_served`: **Every stored line is valid, whatever is asked.** In every state `Check.Service.model` reaches of an application that starts on the empty room and whose every task is a request through `Web.router`: every line stored is valid text under its own id, at most `config.kept` of them. Every interleaving of the requests' steps is a run, with crashes, store calls failed or not answered that commit late or never, and moves of the clock.
  ```lean
  ∀ {X R D OE : Type} [inst : BEq X] (config : Chat.Config) (origin : String)
    (app : Lanes.Check.Service.Setup X Chat.ChatDb Chat.ChatError Unit Unit R D OE),
    app.db = Chat.ChatDb.empty →
      (∀ (x : X),
          ∃ observe request keys, app.task x = Chat.route config origin observe request keys) →
        autoParam (app.taskAt = none) Chat.valid_served._auto_1 →
          (Lanes.Check.Service.model app).toSpec.Invariant fun s ↦ Chat.Valid config s.db
  ```
- `Chat.valid_live`: **Every stored line is valid with the room's windows live.** In every state `Check.Service.Live.model` reaches of the room served with live routes, whose every task is a request through `Web.router`: every line stored is valid. Its runs are those of `valid_served` with the windows' fetches, their streams cut, instances started again and announcements lost.
  ```lean
  ∀ {X R D OE : Type} [inst : BEq X] (config : Chat.Config) (origin : String)
    (lv : Lanes.Check.Service.Live.Served X Chat.ChatDb Chat.ChatError Unit Unit R D OE),
    lv.app.db = Chat.ChatDb.empty →
      (∀ (x : X),
          ∃ observe request keys, lv.app.task x = Chat.route config origin observe request keys) →
        autoParam (lv.app.taskAt = none) Chat.valid_live._auto_1 →
          (Lanes.Check.Service.Live.model lv).toSpec.Invariant fun s ↦ Chat.Valid config s.base.db
  ```
- `Chat.migration_0002_keeps`: **Migration `0002` keeps every line valid.** Adding `channel` keeps every stored line's text and puts each line in the `general` channel. It speaks of the raw rows of `lines` before and after the migration: the room keeps no Day-1 commands to run before it, so this is not composed with `valid_always`. Composed, with a Day-1 application, it is `App.Writes.invariant_sql_after_migration`, as `LanesTests/Migration.lean` does for a table of notes.
  ```lean
  Chat.migration0002.Keeps Chat.ValidV1Sql Chat.ValidV2Sql
  ```
- `Chat.say_refused_full`: **A room with no id left refuses a line.** When the latest line has the greatest `Int64`, `sayLine` aborts with `full` and commits nothing: an id past it would wrap.
  ```lean
  ∀ (config : Chat.Config) (line : Chat.Line) {m : Lanes.Moment} {db : Chat.ChatDb}
    {last : Chat.ChatLine} {rest : List Chat.ChatLine},
    db.lines.scanInOrder Lanes.Db.WhereClause.true_.eval Chat.lines.col.id.desc.before 1 =
        last :: rest →
      last.id.val = Int64.maxValue →
        Lanes.Db.DbM.wpResult (Chat.sayLine config line) (fun x x_1 ↦ False)
          (fun x ↦ x = Chat.ChatError.full) m db
  ```
- `Chat.parse_ok`: **A line parsed is the text given, and not empty.**
  ```lean
  ∀ {text : String} {line : Chat.Line},
    Chat.Line.parse text = Except.ok line → line.val = text ∧ text ≠ ""
  ```
- `Chat.Web.router_routesDisjoint`: **No two routes answer one request or share a name, and the sub-router's name is its own**: what a server checks before it starts, proved, so a route or a sub-router copied under a name already there does not build.
  ```lean
  ∀ (origin : String), Lanes.Http.Router.routesDisjoint (Chat.Web.router origin) = true
  ```
- `Chat.Web.router_enforces_csrf`: **Every state-changing request needs the same origin**: whatever its path, a request of a mutating method that fails `sameOrigin origin` is answered without a query or a transaction.
  ```lean
  ∀ (origin : String) (req : Lanes.Http.Request),
    req.method.isMutating = true →
      req.sameOrigin origin = false →
        Lanes.Db.Workflow.Of.isDone (Lanes.Http.Router.decide (Chat.Web.router origin) req) = true
  ```
- `Chat.Web.router_405_on_wrong_method`: **A method a path does not allow is answered `405 Method Not Allowed`**: whatever its path, a request whose path some route serves, but by none of the request's method, is answered `405` at once, without a query or a transaction.
  ```lean
  ∀ (origin : String) (req : Lanes.Http.Request),
    Lanes.Http.Router.allowedMethods (Chat.Web.router origin) req.path ≠ [] →
      ¬req.method ∈ Lanes.Http.Router.allowedMethods (Chat.Web.router origin) req.path →
        ∃ resp,
          Lanes.Http.Router.decide (Chat.Web.router origin) req =
              Lanes.Db.Workflow.Of.done (Lanes.Http.RouteResult.response resp) ∧
            resp.status = 405
  ```
- `Chat.Web.home_shows`: **The page shows what is stored, in a region live on the page itself**: run in `Loopback` on any database, the page's handler for any request ends in a response, not a store fault, and its body is the page with the lines `recentLines` reads from it, in the region `linesId` that watches the request's own route, and the form to say a line.
  ```lean
  ∀ (db : Chat.ChatDb) (request : Lanes.Http.Request),
    have lb :=
      Lanes.Http.Loopback.ofSchema (Lanes.Http.Router.of []) (fun {β} c ↦ nomatch c) db
        (Lanes.Mem.held Lanes.Rpc.Fake.unanswered) Lanes.Mem.Kept.none;
    ∃ ns,
      Lanes.Db.DbM.runQuery Chat.recentLines lb.moment db = Except.ok ns ∧
        Except.map (fun x ↦ x.body)
            (lb.runProgram (Lanes.Http.HandlerM.run (Chat.Web.home request))).snd =
          Except.ok
            (Chat.Web.Page
                  (Lanes.Live (lb.mint request.target (Lanes.Db.Version.ofCount lb.commits) [])
                    Chat.Web.linesId "ul" [] [Lanes.ToHtml.toHtml (Chat.Web.LinesView ns)])
                  Chat.Web.SayForm).document.toUTF8
  ```

## 5. The propositions those statements name
- `Chat.Valid`: Every stored line is valid text under its own id, and the room holds at most `config.kept`.
  ```lean
  fun config db ↦
    Lanes.Db.TableMap.Every (fun l ↦ Chat.ValidText l.body) db.lines ∧
      Lanes.Db.TableMap.EveryEntry (fun id l ↦ l.id = id) db.lines ∧ db.lines.size ≤ config.kept.val
  ```
- `Chat.ValidText`: A valid line text: not empty, at most `line_max` bytes, with no line break or NUL byte.
  ```lean
  fun s ↦
    s ≠ "" ∧ s.utf8ByteSize ≤ Chat.line_max ∧ s.contains '\n' = false ∧ s.contains '\x00' = false
  ```
- `Chat.KeptWindow`: What a say leaves of every other line: every line with `id ≤ new - config.kept` is deleted, and every line above `new - config.kept` keeps its row as it was.
  ```lean
  fun config db db' id k ↦
    k ≠ id →
      if k.val.toInt ≤ id.val.toInt - ↑config.kept.val then db'.lines.get k = none
      else db'.lines.get k = db.lines.get k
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
- `Chat.ValidV2Sql`: Day-2 SQL rows in `lines`: three columns, valid body text, and the `general` channel.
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
- Shared application configuration and public GET snapshots
- The HTTP wire format
- The template macro
- SQL compilation
