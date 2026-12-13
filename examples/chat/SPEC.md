# What is proved of `chat`

The receipt of this application, written from its built modules by
`lake exe lanesReach --app <dir> --receipt --write`. Do not edit it: `lake exe lanesReach --app <dir>`
fails when it is not what that command writes.

It does not show the models of outside services the theorems are about, the IO the application
gives its routes and workers, or what is only model-checked or tested.

## 1. Writes: `App.Spec` and its commands
- `Chat.spec` (`Chat/Domain.lean`): a gated theorem names it
- Nothing writes to the store outside an `App.Spec`.

Commands (the top-level write transactions):
- `Chat.sayLine`: commits by `Chat.say_commits`

## 2. Migrations that change rows (run at start, outside `App.Spec`)
- `Chat.migration0002`: `Lanes.Db.Migration.addColumn`; kept by `Chat.migration_0002_keeps`

## 3. Routes
- `Chat.Web.router` (`Chat/Web.lean`)
  - GET `/` (`home`): no login required
  - GET `/lines` (`lines`): no login required
  - POST `/say` (`say`): no login required
  - GET `/style.css`, `/_lanes/htmx.js` (`assets`): no login required
  - Auth scheme in `Chat.Web.subRouter`: none (no request is logged in)

## 4. Gated theorems (statements, without proofs)
- `Chat.preserves`
  ```lean
  ∀ {R : Type} (cmd : Chat.Cmd R), Lanes.Db.DbM.Preserves (Chat.cmdHandler.run cmd) Chat.ValidDb
  ```
- `Chat.say_visible`: **A line said is stored.** When `sayLine line` commits with `row`, the database it leaves …
  ```lean
  ∀ (line : Chat.Line) (m : Lanes.Moment) (ids : Nat → Int64) (i : Nat) {db db' : Chat.ChatDb}
    {row : Chat.ChatLine} {i' : Nat},
    Eq (Lanes.Db.DbM.run (Chat.sayLine line) m ids i db)
        (Except.ok { fst := row, snd := { fst := db', snd := i' } }) →
      Eq (db'.lines.get row.id) (Option.some row)
  ```
- `Chat.say_commits`: **A line is said when its id is free.** When no stored line has the id `sayLine` picks, it …
  ```lean
  ∀ (line : Chat.Line) {m : Lanes.Moment} {db : Chat.ChatDb},
    Eq
        (db.lines.contains
          (Chat.nextLineId
            ((Chat.ChatDb.linesRef.scanWhereOp Lanes.Db.WhereClause.true_ Chat.lines.col.id.desc
                  1).eval
              db)))
        Bool.false →
      Lanes.Db.DbM.wpTotal (Chat.sayLine line)
        (fun r db' ↦
          And
            (Eq r
              {
                id :=
                  Chat.nextLineId
                    ((Chat.ChatDb.linesRef.scanWhereOp Lanes.Db.WhereClause.true_
                          Chat.lines.col.id.desc 1).eval
                      db),
                body := line.val })
            (And (Eq (db'.lines.get r.id) (Option.some r))
              (∀ (k : Int64), Ne k r.id → Eq (db'.lines.get k) (db.lines.get k))))
        m db
  ```
- `Chat.first_keeps`
  ```lean
  Chat.ValidDb Chat.ChatDb.empty
  ```
- `Chat.valid_always`: **Every stored line is valid in SQL.** In every database `DbM.Semantics.sqlSpec` reaches running …
  ```lean
  (Lanes.Db.DbM.Semantics.sqlSpec Chat.spec.alphabet
        (Lanes.Db.Sql.State.empty Chat.ChatDb.schema)).Invariant
    fun w ↦ Exists fun db ↦ And (Chat.instDbStateChatDb.Stores w.db db) (Chat.ValidDb db)
  ```
- `Chat.valid_served`: **Every stored line is valid, whatever is asked.** In every state `Check.Service.model` …
  ```lean
  ∀ {X R D OE : Type} [inst : BEq X] (origin : String)
    (app : Lanes.Check.Service.Setup X Chat.ChatDb Chat.ChatError Unit Unit R D OE),
    Eq app.db Chat.ChatDb.empty →
      (∀ (x : X),
          Exists fun observe ↦
            Exists fun request ↦
              Exists fun keys ↦ Eq (app.task x) (Chat.route origin observe request keys)) →
        autoParam (Eq app.taskAt Option.none) Chat.valid_served._auto_1 →
          (Lanes.Check.Service.model app).toSpec.Invariant fun s ↦ Chat.ValidDb s.db
  ```
- `Chat.valid_live`: **Every stored line is valid with the room's windows live.** In every state …
  ```lean
  ∀ {X R D OE : Type} [inst : BEq X] (origin : String)
    (lv : Lanes.Check.Service.Live.Served X Chat.ChatDb Chat.ChatError Unit Unit R D OE),
    Eq lv.app.db Chat.ChatDb.empty →
      (∀ (x : X),
          Exists fun observe ↦
            Exists fun request ↦
              Exists fun keys ↦ Eq (lv.app.task x) (Chat.route origin observe request keys)) →
        autoParam (Eq lv.app.taskAt Option.none) Chat.valid_live._auto_1 →
          (Lanes.Check.Service.Live.model lv).toSpec.Invariant fun s ↦ Chat.ValidDb s.base.db
  ```
- `Chat.migration_0002_keeps`: **Day-2 migration preserves valid lines.** Adding `channel` defaulted to `"general"` keeps …
  ```lean
  Chat.migration0002.Keeps Chat.ValidV1Sql Chat.ValidV2Sql
  ```
- `Chat.parse_ok`: **A line parsed is the text given, and not empty.** `Line.parse` answers a line only for a …
  ```lean
  ∀ {text : String} {line : Chat.Line},
    Eq (Chat.Line.parse text) (Except.ok line) → And (Eq line.val text) (Eq text.isEmpty Bool.false)
  ```
- `Chat.nextLineId_above`: **The id picked is one above the latest line's.** Unless the latest line has the last id of …
  ```lean
  ∀ (last : Chat.ChatLine) (rest : List Chat.ChatLine) {bound : Int64},
    instLTInt64.lt last.id bound →
      Eq (Chat.nextLineId (List.cons last rest)).toInt (instHAdd.hAdd last.id.toInt 1)
  ```
- `Chat.router_routesDisjoint`: No two routes answer one request or share a name, and the sub-router's name is its own: what a …
  ```lean
  ∀ (origin : String), Eq (Lanes.Http.Router.routesDisjoint (Chat.Web.router origin)) Bool.true
  ```

## 5. The application's propositions those statements name
- `Chat.ValidDb`: Every line stored is valid.
  ```lean
  fun db ↦ Lanes.Db.TableMap.Every (fun l ↦ Chat.ValidText l.body) db.lines
  ```
- `Chat.ValidText`: A valid line text: at most `line_max` bytes, with no line break or NUL byte.
  ```lean
  fun s ↦
    And (instLENat.le s.utf8ByteSize Chat.line_max)
      (And (Not (List.instMembership.mem s.toList '\n'))
        (Not (List.instMembership.mem s.toList '\x00')))
  ```
- `Chat.ValidV1Sql`: Day-1 SQL rows in `lines`: two columns, valid body text.
  ```lean
  fun db ↦
    ∀ (r : Lanes.Db.Sql.Row),
      List.instMembership.mem (db.rows "lines") r →
        And (Eq (List.length r) 2)
          (Exists fun s ↦
            And
              (Eq (List.instGetElem?NatLtLength.getElem? r 1)
                (Option.some (Lanes.Db.Sql.Value.text s)))
              (Chat.ValidText s))
  ```
- `Chat.ValidV2Sql`: Day-2 SQL rows in `lines`: three columns, valid body text, and `"general"` channel.
  ```lean
  fun db ↦
    ∀ (r : Lanes.Db.Sql.Row),
      List.instMembership.mem (db.rows "lines") r →
        And (Eq (List.length r) 3)
          (And
            (Exists fun s ↦
              And
                (Eq (List.instGetElem?NatLtLength.getElem? r 1)
                  (Option.some (Lanes.Db.Sql.Value.text s)))
                (Chat.ValidText s))
            (Eq (List.instGetElem?NatLtLength.getElem? r 2)
              (Option.some (Lanes.Db.Sql.Value.text "general"))))
  ```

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
