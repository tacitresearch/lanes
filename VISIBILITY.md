# Visibility pilot on `Lanes/Db/`

A spike for the pre-v0.1 visibility pass: make internals non-public with Lean's module system, so
that "public" means API, and take the public definitions as the roots of `lanesReach`'s library
gate. It was run on one directory to settle the method and size the rest.

## Findings

- **Use `private`, `@[no_expose]` and `import all`.** The internal definition is `private`, the
  public definitions whose bodies call it are `@[no_expose]`, and the modules that prove things
  about it `import all` their subject.
- **It is cheap.** 140 declarations of `Lanes/Db/` went private with 3 proofs to fix by hand.
- **`@[expose]` means nothing to an application.** The examples and the template are not `module`
  files, and a file that is not a `module` loads every body. Only `private` hides anything from
  an application, so non-exposure alone buys nothing for the gate or the compatibility promise.
- **With public roots the gate passes by construction.** A gated theorem's statement cannot name
  a private definition. The review moves to the list of public definitions.

## What each level means

Measured on the toolchain pinned in `lean-toolchain`, by experiment.

| Level | An application importing `Lanes` | A `*Sound` module | Compiled code |
|---|---|---|---|
| `@[expose] public` | names it and unfolds it | unfolds it | unchanged |
| `public`, not exposed | names it and unfolds it | unfolds it only with `import all` | unchanged |
| `private` | cannot name it; bodies that call it still unfold | names and unfolds it only with `import all` | see the specialisation trap |

- An exposed body may not call a private definition: Lean rejects it where it is defined.
- A public theorem's statement may not name a private definition, with `import all` or without.
- `theorem t : f x = y := rfl` about an `f` that is not exposed fails, in the module of `f` too.
  `:= by rfl` passes.
- The bodies of `abbrev`s and instances are exposed. `@[inline]` exposes nothing.
- A structure's field can be `private`. Its constructor is then private to importers.
- `import all` needs `module`, and by default both modules in one Lake package. The examples are
  other packages and cannot reach a private name.
- A file that is not a `module` loads private constants under `_private.<Module>.0.<name>`. Tools
  that read the built modules see them.
- **The specialisation trap.** A `private` helper under a public function that importers
  specialise builds in its own module and fails in an importer with
  `Unknown constant _private…`. Nothing warns where it is defined. `Table.clashes`, under
  `TableRef.insert`, is public for this reason.

## What changed in `Lanes/Db/`

- 23 files, 242 lines added and 217 removed.
- 140 declarations are newly private: 104 definitions and 36 lemmas that are only about them.
- 84 definitions are `@[no_expose]`, and 25 `import all` lines were added.
- 3 proofs broke. Each was `:= rfl`, now `:= by rfl`.
- No example, template, test or `#print axioms` gate changed.

The scripts that did it:

- `scripts/visibility/uses.sh` and `scripts/visibility/Uses.lean` read the built modules for who
  names each declaration, in its signature or its body.
- `scripts/visibility/plan.py` makes a list of candidates private where nothing pinned stands in
  the way, and places the `@[no_expose]` and `import all` lines. A candidate is pinned when an
  example, the bench, `LanesTests`, another layer, a gate or `docs/CLAIMS.md` names it, or when it
  is in the signature of something public.
- `scripts/visibility/db-candidates.txt` is the list of candidates that was used.

Removing `@[expose]` from a whole file was tried on four files. It gave 95 errors in the first
three modules that failed, nearly all "cannot unfold" in a proof module, each cured by one
`import all`. It hides nothing from an application, so it is not the tool for v0.1.

## `lanesReach --library --public-roots`

The roots are `Lanes.Http.serve` and every production declaration whose name is not private, read
from the built modules. `--only Lanes/Db/` keeps one directory. On `Lanes/Db/`:

- No executable definition in a gated statement is unreached.
- 15 public definitions are in a gated statement and called by nothing:
  - probably the specification beside what runs: `Live.step`, `Live.Config.interval`,
    `Migration.applyLayout`, `DbM.runQueryViaSql`, `DbM.IdMemo.stream`, `Tallies.get`,
    `Tallies.slot`;
  - probably API that no example calls: `Jobs.Queue.finishM`, `Jobs.Queue.pruneTerminalBeforeM`,
    `Keys.pruneBeforeM`, `Migration.addColumn`, `Jobs.JobRow.standaloneRef`, `Jobs.Run.next`,
    `Program.map`, `TableMap.rows`.
- 6 private definitions are reached by nothing: `CallFlow.expired`, `CallFlow.remaining_ms`,
  `CallFlow.isRetryableSqlState`, `KeyOf.singleValues`, `minInt64Step`, `maxInt64Step`.

## What keeps an internal public

- **Example proofs unfold internals.** The `Proofs/Domain.lean` of the examples name
  `TableRef.getOp`, `scanWhereOp`, `clashes`, `patchMap`, `updateWhereClashes` and
  `decodeOptRow`. Every public body is proof API for an application that is not a `module`.
- **Gates are stated about the builders.** `TableRef.insert_sql_sound` and its like are about
  `insertOp`. Stating them about `TableRef.insert` would free 20 builders.
- **Tests name internals.** `LanesTests` files are not `module`s and cannot `import all`. The
  entries marked † below are public for a test alone.
- **Lean has no library-internal visibility.** `import all` from another layer reaches a private
  name in a body or a private proof, never in a public signature. The entries marked ° are public
  because `Lanes/Web/` or `Lanes/Services/` name them.
- **`lanes_data` makes public declarations** (`JobRow.ofRow`, `KeyEntry.tableOf`) and takes no
  `private`.

## The remaining directories

| Order | Directory | Lean lines | Estimate | Note |
|---|---|---|---|---|
| 1 | `Lanes/Lib/` and `Lanes/Data/` | 48 000 | half a day to a day | the lowest layer |
| 2 | `Lanes/Db/`, the rest | | 2 hours after review | apply the marks on the list below |
| 3 | `Lanes/Runtime/` | 2 000 | 1 hour | |
| 4 | `Lanes/Web/` | 95 000 | 2 to 3 days | most ° marks of `Lanes/Db/` resolve here |
| 5 | `Lanes/Services/` | 46 000 | 1 day, one agent a service | the top layer |

- The owner's review of each list of public definitions is the larger cost.
- The directories can go in parallel: the edits stay in the directory and its proof modules.
- A name another layer uses is pinned by the planner, so a lower layer never breaks an upper one.
- The data comes from a full build, so each agent needs a worktree of its own.
- A `private` in a trusted file changes no line count; a new `import all` line does, and
  `lake exe lanes lint --fix` updates it.

## The public definitions of `Lanes/Db/`

Printed by `scripts/visibility/plan.py surface Lanes.Db`. Theorems and instances are left out. No
mark: an example or the bench names it. °: another layer of the library. †: only `LanesTests`.
·: only `Lanes/Db/` or nothing.

```
Lanes.Db.Basic
  types: Ty° Value Column Index OnDelete· ForeignKey° Table Db
  defs: Row Schema Value.hasTy° Value.compare† compareRows° Column.admits° identifier† reservedColumns† Index.project° Table.indexBytes_max· Table.rowBytes_max† Table.keyOf Table.fitsBounds° Table.admits Table.valid† Table.admitsKey† Schema.valid† Db.empty Db.rows Db.holds Db.setRows† Db.drop· Db.rename·
Lanes.Db.Call
  types: Call†
Lanes.Db.CallFlow
  types: CallFlow.Config° CallFlow.RetryState° CallFlow.Decision° Ids.Lane° Ids.Supply° Ids.Move·
  defs: CallFlow.clampUInt32° CallFlow.isSerializationFailure† CallFlow.decide° CallFlow.takeId° CallFlow.recordId° Ids.Supply.take° Ids.Supply.refill° Ids.Supply.given· Ids.Apart· Ids.Fits· Ids.Supply.ids· Ids.fetched·
Lanes.Db.Columns
  types: TableOf Scalar ColumnOf· ColOf Columns· KeyOf IndexOf TableCodec
  defs: TableOf.Every· TableOf.decidableEvery· Scalar.ofIso· Scalar.ofFin† ColOf.of Columns.column Columns.unit· Columns.pair Columns.map Columns.table Columns.keyOf Columns.indexOf
Lanes.Db.Counts
  types: Tally° Tallies°
  defs: Tally.called° Tally.attempted° Tally.ended° Tally.outcomes° overflow† Tallies.named† Tallies.slot· Tallies.get† Tallies.count° Tallies.all° Tallies.merge°
Lanes.Db.DbM
  defs: TableRef.get TableRef.contains TableRef.getMany TableRef.countWhere TableRef.existsWhere TableRef.scanWhere TableRef.scanKeyset TableRef.sumWhere TableRef.minWhere TableRef.maxWhere TableRef.avgWhere TableRef.insert TableRef.upsert TableRef.replace TableRef.replaceReturning TableRef.patch TableRef.patchReturning TableRef.modify† TableRef.modifyReturning· TableRef.updateWhere TableRef.updateWhereReturning· TableRef.updateWhereCount TableRef.delete TableRef.deleteReturning TableRef.deleteWhere TableRef.deleteWhereReturning· TableRef.deleteWhereCount OneTable° OneTable.ref°
Lanes.Db.DbMCore
  types: WhereClause OrderBy SetClause KeysetCursor FromRawDb Tables TableCodec.Represents ReadSpec WriteSpec° ReadOp WriteOp Effect DbM SqlError° DbM.IdMemo° CmdHandlerE TypedRunnerE† TableRef
  defs: WhereClause.true_ WhereClause.and WhereClause.or† WhereClause.not† compareSpecs· OrderBy.pk OrderBy.then· OrderBy.before SetClause.andThen· KeysetCursor.of1 KeysetCursor.of2 KeysetCursor.of3· ColOf.isNull† ColOf.isNotNull† ColOf.eqSome† ColOf.neSome· ColOf.eq ColOf.ne† ColOf.anyOf ColOf.lt† ColOf.le ColOf.gt† ColOf.ge† ColOf.cmpLt· ColOf.cmpLe· ColOf.cmpGt· ColOf.cmpGe· ColOf.like† ColOf.ilike† ColOf.asc ColOf.desc ColOf.setCol† ReadSpec.Sound WriteSpec.Sound° QueryME TxnME QueryM† TxnM° DbM.bind DbM.mapError DbM.liftQuery DbM.getMoment DbM.nowMs DbM.freshId DbM.both DbM.run DbM.runQuery DbM.runViaSql† DbM.runQueryViaSql† DbM.IdMemo.stream· DbM.runMemo† CmdHandler† TypedRunner· TypedRunnerE.runQuery· TypedRunnerE.exec† TypedRunner.runQuery· TypedRunner.exec· TableRef.table TableRef.name° TableRef.Disjoint TableRef.clashes TableRef.patchMap TableRef.updateWhereClashes TableRef.decodeOptRow TableRef.decodeBool° TableRef.getOp TableRef.containsOp· TableRef.getManyOp· TableRef.countWhereOp· TableRef.existsWhereOp· TableRef.scanWhereOp TableRef.scanKeysetOp· TableRef.sumWhereOp· TableRef.minWhereOp· TableRef.maxWhereOp· TableRef.avgWhereOp· TableRef.insertOp· TableRef.upsertOp° TableRef.replaceOp· TableRef.replaceReturningOp· TableRef.patchOp· TableRef.patchReturningOp· TableRef.updateWhereOp· TableRef.updateWhereCountOp· TableRef.deleteOp° TableRef.deleteReturningOp· TableRef.deleteWhereOp· TableRef.deleteWhereCountOp·
Lanes.Db.DbMModel
  types: DbM.Store.PackedCmd° DbM.Store.PackedOutcome° DbM.Store.Snapshot DbM.Store.Event DbM.Store.RemoveOne° DbM.Store.Step·
  defs: DbM.Store.Exec· DbM.Store.leanExec° DbM.Store.sqlExec· DbM.Store.spec DbM.Store.sqlSpec
Lanes.Db.DbMSound
  defs: DbM.wp DbM.wpTotal DbM.wpResult DbM.commits DbM.Preserves DbM.CmdPreserves DbM.CmdCommits· dbWp· DbM.refused†
Lanes.Db.DbMStoreSound
  defs: DbM.Store.Stores·
Lanes.Db.Ddl
  defs: Ddl.onDeleteSql° Ddl.postgresCreateTable· Ddl.postgresCreateIndex· Ddl.postgresTableStmts° Ddl.postgresMigrationsTable· Ddl.postgresSchemaStmts· Ddl.postgresSchemaDdl Ddl.sqliteCreateTable· Ddl.sqliteCreateIndex· Ddl.sqliteTableStmts° Ddl.sqliteMigrationsTable· Ddl.sqliteSchemaStmts· Ddl.sqliteSchemaDdl
Lanes.Db.Footprint
  types: Span° Change° SpanBucket°
  defs: Change.cell° Change.meets° Span.buckets° Change.buckets° Change.ofRow° Change.ofKey† Table.only° SqlOp.spans° Seen.seen_max· Seen° Seen.change° SqlResult.returned° SqlOp.returned° SqlOp.changes° Seen.after° Db.Changed· Disjoint· Change.touches°
Lanes.Db.FootprintSound
  defs: Table.UniqueKeys· Seen.Valid·
Lanes.Db.Jobs
  types: Jobs.Status Jobs.Payload Jobs.Payload.Lawful Jobs.Job Jobs.Run Jobs.Config Jobs.Verdict Jobs.Queue Jobs.JobRow Jobs.Queue.Enqueued
  defs: Jobs.Status.code Jobs.Status.ofCode Jobs.Payload.text† Jobs.Payload.int64 Jobs.Payload.iso· Jobs.Payload.pair Jobs.Payload.bool Jobs.Payload.nat† Jobs.Payload.option† Jobs.Payload.sum† Jobs.Payload.json Jobs.Job.run Jobs.Run.payload Jobs.KeyName° Jobs.KeyName.of?† Jobs.Run.key† Jobs.Run.next· Jobs.Run.sentKey° Jobs.Job.Same· Jobs.Config.clampMs Jobs.Config.addMsSat Jobs.Config.attemptsMax· Jobs.Config.backoff Jobs.Config.clean Jobs.Config.spent Jobs.Config.claimed Jobs.Config.finished Jobs.byKey· Jobs.byDue· Jobs.columns† Jobs.Queue.table Jobs.JobRow.table† Jobs.JobRow.toRow Jobs.JobRow.ofRow† Jobs.JobRow.tableOf· Jobs.JobRow.keyOf· Jobs.JobRow.tableCodec Jobs.JobRow.colKey Jobs.JobRow.colDueMs Jobs.JobRow.colStatus Jobs.JobRow.StandaloneDb† Jobs.JobRow.standaloneRef† Jobs.Queue.encodeJobRow Jobs.Queue.decodeJobRow Jobs.Queue.fitsHeadroom Jobs.Queue.enqueueWithIdM Jobs.Queue.enqueueM† Jobs.Queue.listDueM Jobs.Queue.claimM Jobs.Queue.finishWithM Jobs.Queue.finishM† Jobs.Queue.pruneTerminalBeforeM† Jobs.Queue.cancelM† Jobs.Queue.findM†
Lanes.Db.JobsSound
  defs: Jobs.Queue.Once· Jobs.Queue.IdWell Jobs.Queue.HasM Jobs.Queue.KeepsM Jobs.Queue.FixedM· Jobs.Queue.KeepsFixedM· Jobs.Queue.LeaseBoundM· Jobs.Queue.LeaseMonoM· Jobs.Queue.KeyNoClashM· Jobs.Queue.LeaseNonNegM· Jobs.Queue.LeaseKeepsM· Jobs.Queue.DoneM· Jobs.Queue.KeepsDoneM·
Lanes.Db.Lease
  types: Lease.Config Lease.Call Lease.Start Lease.Result
  defs: Lease.claimEachM Lease.claimDueM Lease.finishM Lease.program Lease.follow° Lease.next°
Lanes.Db.LeaseCheck
  types: Lease.View
  defs: Lease.Held Lease.Of Lease.World† Lease.keyed· Lease.rounds· Lease.jobs Lease.wake· Lease.due· Lease.beside Lease.lease_max† Lease.fits† Lease.World.view Lease.OneLease† Lease.LeasesApart† Lease.ClaimedOnly· Lease.OncePerRun· Lease.DoneAnswered† Lease.invariants Lease.pending· Lease.finishes†
Lanes.Db.LeaseSound
  types: Lease.Records· Lease.Proof· Lease.Proof.Late·
  defs: Lease.LeaseApart· Lease.Leased· Lease.LeaseSafe· Lease.Routed· Lease.Answered· Lease.Below· Lease.Seat· Lease.held· Lease.Later· Lease.Proof.Task· Lease.Proof.Apart· Lease.Proof.tasks· Lease.ClaimedFor Lease.Safe Lease.claimed· Lease.leased· Lease.answered·
Lanes.Db.Live
  types: Live.Config° Live.Footprint° Live.Watch† Live.State° Live.In° Live.Out° Live.IndexSpec° Live.WatchEntry° Live.IndexedState°
  defs: Live.Config.recheck· Live.Config.interval† Live.Watch.is† Live.held† Live.missed† Live.commit† Live.told· Live.tell· Live.step† Live.accepts† Live.IndexSpec.Sound· Live.Indexed.held· Live.Indexed.liveLru† Live.Indexed.toWatch† Live.Indexed.step°
Lanes.Db.LiveSound
  types: Live.Indexed.Refines·
  defs: Live.Bounded· Live.Notified· Live.recheckTick· Live.recheckTicks·
Lanes.Db.Memory
  types: Memory.State° Memory.Held°
  defs: Memory.block° Memory.begin_max Memory.first° Memory.next_max° Memory.Held.declare° Memory.Held.migrate°
Lanes.Db.Migration
  types: CompiledSql† MigrationOp Migration Migration.Plan°
  defs: Db.create· CompiledSql.text† MigrationOp.applySchemaAll† MigrationOp.applyLayoutAll· MigrationOp.applyAll· MigrationOp.compilePostgres† MigrationOp.compileSqlite† Migration.ofOps Migration.ofRawSql† Migration.sqliteFile° Migration.applyLayout· Migration.apply Migration.schema Migration.postgresFiles Migration.sqliteFiles† Migration.Keeps° Migration.addColumn† Migration.editedMessage† Migration.plan°
Lanes.Db.MigrationSound
  defs: Memory.Held.Tabled·
Lanes.Db.MigrationText
  defs: MigrationText.statements° MigrationText.noTransactionDirective· MigrationText.noTransaction° MigrationText.usesConcurrently·
Lanes.Db.Once
  types: Keys Keys.KeyEntry Keys.CheckResult
  defs: Keys.KeyEntry.byCreated· Keys.KeyEntry.table† Keys.KeyEntry.toRow· Keys.KeyEntry.ofRow· Keys.KeyEntry.tableOf· Keys.KeyEntry.keyOf· Keys.KeyEntry.tableCodec Keys.KeyEntry.colCreatedAt· Keys.checkM Keys.recordM Keys.onceM Keys.pruneBeforeM†
Lanes.Db.Program
  types: Program
  defs: Program.map°
Lanes.Db.Query
  types: Order° SqlCond° SqlWhere° KeysetBound° OrderSpec° RichScan° AggFn° AggResult° SqlResult° SqlOp°
  defs: Scan.limit_max Scan.in_max Table.clashes· SqlCond.holds° SqlWhere.holds· SqlWhere.valid† KeysetBound.holds· RichScan.valid† SqlOp.Ret† SqlOp.table° SqlOp.table?† SqlOp.writes° applySets· SqlOp.valid° SqlOp.onRows† SqlOp.apply† SqlOp.toResult† SqlOp.exec°
Lanes.Db.RawSql
  types: RawQuery°
  defs: RawQuery.toSqlOp° RawQuery.run· RawQuery.mapError·
Lanes.Db.Retry
  types: Failure Outcome Attempt°
  defs: Failure.describe† Outcome.map° Outcome.mapError· Outcome.lostCommit° Attempt.map° Retry.next° Retry.backoff_ms° Retry.loop°
Lanes.Db.Store
  types: Heard° Announcements Choice
  defs: Choice.sqlite? Choice.of
Lanes.Db.TableMap
  types: TableMap
  defs: sqlLike† Pred.isNull† Pred.isNotNull† Pred.eq· Pred.ne† Pred.lt· Pred.le· Pred.gt· Pred.ge· Pred.anyOf† Pred.like† Pred.ilike† Pred.andP· Pred.orP· Pred.notP· TableMap.empty TableMap.size† TableMap.keys· TableMap.rows† TableMap.get TableMap.contains TableMap.getMany TableMap.delete· TableMap.deleteReturning TableMap.upsert TableMap.ofList† TableMap.insert TableMap.updateReturning TableMap.update TableMap.updateWhere TableMap.deleteWhere TableMap.countWhere TableMap.existsWhere TableMap.whereIn· TableMap.scanInOrder TableMap.scanKeyset TableMap.sumWhere TableMap.minWhere TableMap.maxWhere TableMap.avgWhere
Lanes.Db.TableRefSql
  defs: TableRef.Represents· ReadSpec.SqlSound· WriteSpec.SqlSoundOn·
Lanes.Db.Version
  types: Version°
  defs: Version.ofCount° Version.sees° Version.atLeast° Span.table° liveChecked°
```
