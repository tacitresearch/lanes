# Cookbook

Short, copyable idioms for the common tasks in a Lanes application. Run `python3 scripts/cookbook.py` in a built
checkout to compile the Lean blocks and run their tests. The query and authentication examples
use additional schema fixtures in that script. Blocks marked schematic show application-specific
pieces and link to their complete examples.

When you need a declaration beyond these patterns:
- **Local (no network needed):** read `.lake/packages/lanes/Lanes.lean` (module index),
  `.lake/packages/lanes/docs/` (`APP_LAYOUT.md`, `SCHEMA.md`, `ROUTES.md`, `FORMS.md`, `LIVE.md`,
  `DEPLOY.md`), or the examples in `.lake/packages/lanes/examples/`.
- **Web:** <https://tacitresearch.github.io/lanes/Lanes.html> (full `doc-gen4` API reference with
  search).

## The edit loop

1. Edit `MyApp/Schema.lean` and `MyApp/Migrations.lean` (tables and append-only migrations).
2. Edit `MyApp/Domain.lean` (pure `QueryM`, `TxnM`, `Cmd`, `cmdHandler`, `writes`, invariants).
3. Edit `MyApp/Web.lean` (typed `Route`, views, handlers, `subRouter`).
4. Run `lake test` (fast: `Tests/` imports no proofs, so tests run while proofs are in progress).
5. Update `Proofs/` (`cmd_preserves`, commit theorems, router/migration proofs, `Proofs/Axioms.lean`).
6. Run `lake build --wfail && lake test && lake exe lanes lint && lake exe lanesReach --app .`.
7. When routes, commands, or theorems changed, run
   `lake exe lanesReach --app . --receipt --write` and review the `SPEC.md` diff.

---

## 1. Add a table and migration

In `MyApp/Schema.lean`:

```lean
import Lanes

namespace MyApp
open Lanes Lanes.Db

lanes_data structure Count where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson
  live table counts key name

lanes_data schema AppDb where
  counts

end MyApp
```

- Use `table` for a normal table, or `live table` when a `<Live>` page watches it.
- `lanes_data schema` generates `countsRef`, `empty`, `schema`, and `stores_empty` on `AppDb`.
- Add indexes with `index <name> on <cols>` or `unique index <name> on <cols>` after `key ...` (see `docs/SCHEMA.md`).

In `MyApp/Migrations.lean` (append-only — add `0002_...` instead of editing `0001_initial`):

```lean
import MyApp.Schema

namespace MyApp
open Lanes Lanes.Db

def migrations : List Migration :=
  [ Migration.ofOps "0001_initial"
      [ .createTable
          { name := "counts", key := 1
            columns := [{ name := "name", ty := .text }, { name := "value", ty := .int }] } ] ]

end MyApp
```

Pin migrations against the schema in `Tests/Main.lean` with
`Testing.migrationsDeclare migrations MyApp.AppDb.schema`.

---

## 2. Write a query, transaction, and command

In `MyApp/Domain.lean`:

```lean
import MyApp.Schema

namespace MyApp
open Lanes Lanes.Db Lanes.Db.DbM

inductive AppError where
  | atLimit (count limit : Int64)
  deriving DecidableEq, Repr

def mainKey : String := "main"

/-- Total read (`Error = Empty`): lifts automatically into any `TxnM`. -/
def readCount : QueryM AppDb Empty Count := do
  let value := ((← AppDb.countsRef.get mainKey).map (·.value)).getD 0
  return { name := mainKey, value }

/-- Pure `SERIALIZABLE` write transaction. -/
def increment (limit : Int64) : TxnM AppDb AppError Count := do
  let c ← readCount
  if c.value < limit then
    let next := { c with value := c.value + 1 }
    AppDb.countsRef.upsert_ next
    return next
  else
    DbM.abort (.atLimit c.value limit)

lanes_data inductive Cmd : Type → Type where
  | increment : Cmd Count
  deriving CmdKind

def cmdHandler (limit : Int64) : CmdHandler AppDb AppError Cmd where
  run
    | .increment => increment limit

def writes (limit : Int64) : App.Writes AppDb AppError Cmd where
  commands := cmdHandler limit

def Within (limit : Int64) (db : AppDb) : Prop :=
  db.counts.Every fun (c : Count) => 0 ≤ c.value ∧ c.value ≤ limit
  deriving Decidable

end MyApp
```

Common `TableRef` operations (`Lanes.Db.DbM`):
- By key: `get`, `getMany`, `getManyChunked`, `contains`, `insert`, `upsert`, `upsert_`, `replace`,
  `patch`, `modify`, `delete`, `delete_`.
- Filtered: `scanWhere`, `scanKeyset`, `countWhere`, `existsWhere`, `sumWhere`, `minWhere`,
  `maxWhere`, `updateWhere`, `deleteWhere`.
- Use `TableRef.modify` for read-modify-write on one key, `DbM.freshId` for unique surrogate IDs
  (striped across `pool.max` 1,024-ID lanes — **not** monotonic, so never use `DbM.freshId` as a
  `WHERE id > cursor` stream cursor; use `Http.WsWatch.changes` + `TableRef.keysFromChanges` for
  concurrent event streams), and `DbM.both` to pipeline two independent queries in one round trip.

### A counter many requests write

Every write runs at `SERIALIZABLE`, so requests that each read and write one row conflict, and a
request whose five attempts all conflict is answered `503` (`Lanes/Db/Retry.lean`). On one server
CPU at 64 connections, one such row served 2,010 requests a second, ran each 2.3 times, and
answered 10,592 with `503` in 30 s (`bench/README.md`, "One hot counter"). The same run measured
two ways out:

- **Append a row a request:** 11,682 a second, 9% run again, 89 `503`s. Insert `+1` under a fresh
  id and read no row. The count is the sum of the counter's rows, so its read grows with its
  writes; the run does not measure that read.

  ```lean
  lanes_data structure Increment where
    id : Int64
    counter : Int64
    delta : Int64
    deriving DecidableEq, Repr, Hashable
    table increments key id

  def add (counter : Int64) : TxnM AppDb AppError (Option Int64) :=
    AppDb.incrementsRef.insertFresh fun id => { id, counter, delta := 1 }

  def total (counter : Int64) : QueryM AppDb Empty Int64 :=
    AppDb.incrementsRef.sumWhere (increments.col.counter.eq counter) increments.col.delta
  ```
- **Shard it over rows:** 4,596 a second with 16 rows, each request run 1.7 times, 2,627 `503`s.
  Add one to the row the transaction's `Moment` draws (`(← DbM.getMoment).seed % 16`), and read
  the 16 rows. Its read stays at 16 rows; two requests of 64 still draw the same row often.

---

## 3. Filter, order, and paginate queries

Use `Column` combinators (`Column.eq`, `Column.lt`, `Column.anyOf`, `OrderBy`, `KeysetOrder`, `KeysetPage`)
instead of scanning a table and filtering in Lean:

This extension assumes a `members` table keyed by name and a `posts` table with `id`,
`posted_s` and `author`. Open `Lanes` and `Lanes.Db` in `MyApp`.

```lean
structure PostCursor where
  before_s : Int64
  before_id : Int64

def postOrder : KeysetOrder posts PostCursor :=
  KeysetOrder.of2 posts.col.posted_s posts.col.id .desc
    (·.before_s) (·.before_id) PostCursor.mk

def postsOf (author : String) (cursor? : Option PostCursor := none) :
    QueryM AppDb Empty (List Post) :=
  AppDb.postsRef.scanKeyset (posts.col.author.eq author) postOrder (.ofAfter? cursor?) 20

def profileQuery (name : String) : QueryM AppDb Empty (Bool × List Post) :=
  DbM.both (AppDb.membersRef.contains name) (postsOf name)
```

- `Column.anyOf` accepts up to `Scan.in_max` (512) values (`Lanes.Db.Query`).
- `scanWhere` takes a `WhereClause`, an `OrderBy` (or `.pk`), and a row limit.

---

## 4. Add routes, views, forms, live regions, and JSON APIs

In `MyApp/Web.lean`:

```lean
import Lanes
import MyApp.Domain

namespace MyApp.Web
open Lanes
open scoped Lanes.Html

namespace Routes
def home : Http.Route Unit := .get .root
def increment : Http.Route Unit := .post (.seg "increment")
def profile : Http.Route Http.Slug (Option Int64) :=
  .get ("u" /> Http.Path.slug) (Http.Query.optInt64 "before_id")
end Routes

/-- Declare element IDs once as `Html.Id`; literal `id="..."` does not compile. -/
def countId : Html.Id := .lit "counter"

def CounterView (value : Int64) : Html :=
  <>
    <p class="count">{s!"Count: {value}"}</p>
    <Form route={Routes.increment} csrf={.originOnly} htmx
        {Hx.target (.id countId)} {Hx.swap .innerHTML}>
      <button type="submit">"Add one"</button>
    </Form>
  </>

def Page (region : Html) : Html :=
  <html lang="en">
    <head><meta charset="utf-8"/><Hx.Head csrf={.originOnly}/></head>
    <body>{region}</body>
  </html>

def home (request : Http.Request) : Http.ReadHandlerM AppDb AppError Http.Response :=
  Http.HandlerM.liveTotal request readCount fun c live =>
    return .html (Page <Live of={live} id={countId}>{CounterView c.value}</Live>).document

def increment (request : Http.Request) : Http.HandlerM AppDb AppError Cmd Http.Response := do
  match ← Http.HandlerM.cmd Cmd.increment with
  | .ok c =>
    if request.isHtmx then return Http.Response.view request regionPage (CounterView c.value)
    else return Http.Response.redirectFor request Routes.home ()
  | .error (.atLimit count _) =>
    return Http.Response.view request regionPage (CounterView count) 422
where
  regionPage (view : Html) : Html := Page <div id={countId}>{view}</div>

def subRouter (origin : String) : Http.SubRouter AppDb AppError Cmd where
  name := "app"
  auth := { origin := some origin }
  endpoints := [
    .read "home" Routes.home .anon fun r => home r.request,
    .write "increment" Routes.increment .anon fun r => increment r.request,
    .static "assets" [Hx.script]
  ]

def router (origin : String) : Http.Router AppDb AppError Cmd :=
  Http.Router.of [(subRouter origin).mount]

end MyApp.Web
```

For a public JSON API mounted under `/api`, import the queries from section 3 and the web
module above. Open `Lanes` in `MyApp.Web`. The profile route takes a slug. Its text is the key
of the query. For a protected API see section 5 and `examples/rookery/Rookery/Web/Router.lean`.

```lean
def apiSubRouter : Http.SubRouter AppDb AppError Cmd where
  name := "api"
  prefixSegs := ["api"]
  defaultPolicy := some (Http.RoutePolicy.api (body_max := some 16384))
  formatError := fun _ st msg => Http.Response.jsonError msg st
  endpoints := [
    .read "api-profile" Routes.profile .anon fun r => do
      let (found, posts) ← Http.HandlerM.total (profileQuery r.captures.text)
      if found then return Http.Response.ofJson posts
      else return Http.Response.jsonError "not found" 404
  ]

def withApi (origin : String) : Http.Router AppDb AppError Cmd :=
  Http.Router.of [(subRouter origin).mount, apiSubRouter.mount]
```

- Every endpoint declares `Http.Access` explicitly: `.anon`, `.required`, or `.optional`.
- `.read` takes a `ReadHandlerM`. Its type rules out issuing any `Cmd`. When the same
  signature occurs often, give the partially applied type a local name, as Chat
  and Rookery do. For example, `abbrev ReadHandler := Http.ReadHandlerM AppDb AppError`
  and `abbrev Handler := Http.HandlerM AppDb AppError Cmd` keep the distinction
  visible at each definition. Use `Http.ReadHandlerM.Of` for explicit call,
  reply and memory types, as in Mirror.
- For read-only queries that cannot abort (`QueryM AppDb Empty α`), use `Http.HandlerM.total` (or
  `Http.HandlerM.liveTotal` for live pages), `Db.QueryM.ofTotal` / `Db.DbM.ofTotal` (instead of
  `.mapError nofun`), and `Http.WsWatch.perSocketTotal` / `Http.WsWatch.topicTotal` /
  `Http.WsWatch.changesTotal` on WebSockets.
- Handlers receive one record (`r.captures`, `r.params`, `r.me`, `r.env`, `r.csrf`, `r.request`).
- Unhashed `Http.Static.Asset.ofBytes` / `Http.Static.Asset.ofText` default to
  `Cache-Control: no-cache` (revalidating via their automatic SHA-256 ETag → `304`); call
  `Http.Static.Asset.fingerprinted` for content-hashed `immutable` URLs.
- Behind a CDN, declare what caches may keep in the policy, not in a handler's headers:
  `defaultPolicy := some { cache := some (.publicFor 60 (some 600)) }` sends anonymous pages
  `public` with an ETag (`304` on `If-None-Match`), sends them `private` (varying by `Cookie` and `Authorization`) to a request with a cookie
  or authorization or from a route that is not `.anon`, and never stores an answer that sets a
  cookie or is not a `200` (`docs/ROUTES.md`, "Caching a response"; `examples/site`).
- Store faults (`503`/`504`), `405 Method Not Allowed`, CSRF refusals (`403`), and security
  headers are handled by the router; do not re-implement them in handlers.
- Parse and validate HTML forms with `Form.run` (and `Form.fieldError` for `422` field errors; see
  `docs/FORMS.md` and `examples/chat/Chat/Web.lean`).

---

## 5. Authenticate sessions and bearer tokens

Seal session cookies with `Http.SealedCookie` (`Auth.Box`) and resolve them against a DB row via
`AuthScheme` (`Lanes.Web.Auth.Rows`, `examples/rookery/Rookery/Web/Auth.lean`):

Add `sessions : (Auth.Rows.Sessions.tableCodec {})` to the schema and migrate it.
This module imports `MyApp.Domain`, opens `Lanes` in `MyApp` and receives `Settings` with
`keys : Auth.Keys`, `origin : String`, `secure : Bool` and `sessions : Auth.Rows.Sessions.Config`.

```lean
lanes_data structure SessionClaim where
  session : Int64
  name : String
  deriving ToJson, FromJson

def sessionBox : Auth.Box SessionClaim := ⟨{ name := "app-session" }⟩

def sessionCookie (secure : Bool) : Http.SealedCookie SessionClaim :=
  { box := sessionBox, name := "app_session", secure, lifetime := .browserSession }

abbrev Cred := SessionClaim × Int64

def resolve (s : Settings) : Http.AuthResolver AppDb AppError Cred SessionClaim :=
  .db fun (c, at_s) _ =>
    (fun h => if h == some c.name then some c else none) <$>
      Auth.Rows.Sessions.holder s.sessions AppDb.sessionsRef c.session at_s

def browserAuth (s : Settings) : Http.AuthScheme AppDb SessionClaim AppError Cred :=
  Auth.cookieScheme (sessionCookie s.secure) s.keys s.origin Json.text
    (fun now c => (c, Int64.ofNat now)) (resolve s)

def apiAuth (s : Settings) : Http.AuthScheme AppDb SessionClaim AppError Cred :=
  Auth.bearerScheme (⟨{ name := "app-api" }⟩ : Auth.Box SessionClaim) s.keys
    (fun now c => (c, Int64.ofNat now)) (resolve s)
```

- On `.required` routes, `r.me.user` is already verified and resolved; pass `csrf={.token t r.csrf}`
  to `<Form>` for session-bound CSRF tokens (see `docs/FORMS.md`).
- Use distinct box names for cookies and API tokens so one cannot be presented as the other.
- Hash passwords with `Auth.Password` (Argon2id, `Lanes.Web.Auth.Password`); for OAuth/OIDC
  sign-in, mount `OAuth.subRouter` (`examples/shelf`).

---

## 6. Add a transactional outbox worker

Commit a job row in the same `TxnM` as domain data, then declare a pure `App.Worker` in
`App.Writes` (`Lanes.Db.Jobs`, `examples/payments/Shop/Jobs.lean`):

Schematic worker wiring for a charge queue. See `examples/payments/Shop/Jobs.lean` for the runnable version.

```text
def classify : ServiceAnswer → Jobs.Verdict
  | .ok _ => .ok
  | .retryable msg => .retry msg
  | .fatal msg => .fatal msg

def chargeWorker (config : Config) : App.Worker AppDb AppError where
  W := Charge
  A := ServiceAnswer
  queue := charges          -- `Jobs.Queue` over a `jobs table` in `Schema.lean`
  lease := { jobs := config.jobs, attempt_ms := config.attempt_ms
             attempt_lt_lease := config.attempt_lt_lease, classify }
  onAnswer := onChargeAnswered   -- lease-fenced `TxnM` run when an attempt finishes
  poll_ms := config.poll_ms

def writes (config : Config) : App.Writes AppDb AppError Cmd where
  commands := cmdHandler config
  workers := [chargeWorker config]
  prunes := pruneTasks config
```

Pair each pure worker with its IO call in `Serve.lean` (`App.Config`); `App.Config` checks the
pairing against `writes` by `rfl`. Derive outbound idempotency keys from `Db.Jobs.Run.key` (proved
injective), and deduplicate incoming write requests with `Db.IdempotencyKeys.once` (`examples/payments`,
`examples/rookery`).

When a command needs evidence from an earlier reply, `Service.CommandsAfter`
tracks it through the actual route. The transfer theorem
`Service.CommandsAfter.toWorkflow` requires a proof about each command and
all replies after the model projects them, including an unknown result. Shelf's
`Proofs/Service.lean` uses it to require a successful HEAD for the same file.

For model checks, pass that same worker to `Lease.besideWorker`. Supply a
`Lease.Scenario` for the number of workers, initial tasks, outside answers, events,
bounds and faults. The worker supplies the lease and the transactions run at completion.
See `examples/payments/Shop/Model/Service.lean`. With no workers, `Service.routeOnly`
lifts a route server and its answer generator, requiring a proof that the worker list
is empty. Mirror uses it to keep the same bucket in Loopback and the service model.

---

## 7. Test with `Loopback.session` and `Testing.page`

In `Tests/Main.lean`:

```lean
import Lanes
import Lanes.Testing
import MyApp.Web

open Lanes MyApp
open Lanes.Testing (shows page)
open Http.Loopback (fetch)

def checkRouter : IO (List (String × Bool)) := do
  let origin := "http://localhost:8080"
  let lb := Http.Loopback.ofSchema (Web.router origin) (cmdHandler 2).run AppDb.empty
  return lb.session do
    let home ← fetch (Web.Routes.home.request () ())
    let post := Web.Routes.increment.request () () [("origin", origin)]
    let r1 ← fetch post.fromHtmx
    let bad ← fetch (Web.Routes.increment.request () () [("origin", "https://evil.example")])
    return [
      ("GET / shows 0",
        home.status == 200
          && page home (fun p => p.missingTargets.isEmpty
            && (p.byId Web.countId).any (shows ·.text "Count: 0"))),
      ("htmx POST increments",
        r1.status == 200 && shows r1 "Count: 1"),
      ("cross-origin POST is refused", bad.status == 403)
    ]
```

- Build requests from typed routes (`Route.request`, `Route.formRequest`, `Request.fromHtmx`) so
  renaming a route updates tests with it.
- Inspect HTML structurally with `Testing.page` (`Page.byId`, `Page.formFor?`, `Page.elements`,
  `Element.field?`, `Page.missingTargets`) instead of substring checks on raw HTML.
- A route's outside calls (`HandlerM.call`) are answered in `Loopback` by its `outside`, a fake
  (`Rpc.Fake`) that keeps a state from one call to the next: `Rpc.Fake.stateless` answers each
  call alone, and `Model.Rpc.Server.fake server choose` answers as the outside's model allows,
  with the answer `choose` picks of the model's state, so a test never gets an answer the
  service could not give (`examples/mirror/Tests/Main.lean`):
  `Loopback.ofUnit router (Mem.held ((bucket files).fake choose)) (kept cfg)`.
- For live HTTP tests against a running server, use `Testing.Browser` (`Browser.send`,
  `Browser.submit`), `Testing.parity`, and `Testing.waitFor` (`Lanes.Testing`); for PostgreSQL
  tests, wrap with `Postgres.Testing.withReset`.

---

For a deterministic fault test, use the same machine and invariant in bounded search and
seeded simulation. Check the witness in search only. A random run may never take a given branch.

```lean
import Lanes.Check
import Lanes.Testing
import MyApp.Web

open Lanes Lanes.Check MyApp

def scenario : Service.Closed Http.Request AppDb AppError Nat :=
  let origin := "http://localhost:8080"
  let routes : Service.Routes AppDb AppError Cmd Unit Unit := { cmd := (cmdHandler 2).run }
  { task := routes.decide (Web.router origin) (·.status)
    db := AppDb.empty
    todo := [Web.Routes.increment.request () () [("origin", origin)]]
    faults := { crashes := 1, storeFails := 1, storeUnknowns := 1 } }

def checks : Bool :=
  let machine := Service.model scenario
  let count := fun (s : Service.State Http.Request AppDb Unit Nat Unit) =>
    ((s.db.counts.get mainKey).map (·.value)).getD 0
  let safe := Check.Property.always "no duplicate write" fun s => count s ≤ 1
  let search := Check.search machine [safe, .sometimes "commits" fun s => count s == 1]
  let sim := Check.dstWithRole machine [safe] Service.Label.role { firstSeed := 7, runs := 64 }
  search.ok && sim.ok

-- Run `checks` in your compiled test driver. HTTP responses use native hashing.
```

## 8. Prove invariants, commits, routers, and migrations

In `Proofs/Domain.lean`:

```lean
import Lanes.Proofs
import MyApp.Domain

namespace MyApp
open Lanes Lanes.Db Lanes.Db.DbM

theorem add_one_within {v : Int64} {limit : Int64} (h0 : 0 ≤ v) (hlt : v < limit) :
    0 ≤ v + 1 ∧ v + 1 ≤ limit := by
  have hmax : v < Int64.maxValue :=
    Int64.lt_of_lt_of_le hlt (Int64.le_iff_toInt_le.mpr (Int64.toInt_le _))
  rw [Int64.le_iff_toInt_le, Int64.le_iff_toInt_le, Int64.toInt_add_one_of_lt hmax]
  rw [Int64.le_iff_toInt_le] at h0
  rw [Int64.lt_iff_toInt_lt] at hlt
  simp only [Int64.toInt_zero] at h0 ⊢
  omega

/-- Every command preserves `Within limit`. -/
theorem cmd_preserves (limit : Int64) :
    CmdPreserves (cmdHandler limit).run (Within limit) := by
  intro _ cmd m db hinv
  cases cmd <;> unfold cmdHandler
  unfold increment readCount
  db_wp
  intro hlt
  have h0 : 0 ≤ ((db.counts.get mainKey).map (·.value)).getD 0 := by
    cases hg : db.counts.get mainKey with
    | none => decide
    | some row => exact (hinv _ ((TableMap.get_some_iff_mem _ _ _).mp hg)).1
  exact TableMap.every_upsert hinv (add_one_within h0 hlt)

/-- Lift per-command preservation to every reachable SQL state across retries and crashes. -/
theorem within_always (limit : Int64) : (writes limit).Always (Within limit) :=
  App.Writes.always AppDb.stores_empty (TableMap.every_empty _)
    (.of_commands rfl rfl (cmd_preserves limit))

/-- Positive witness (required by `lanesReach --app` for every write transaction): -/
theorem increment_adds_one (limit : Int64) {m : Moment} {db : AppDb}
    (hlt : ((db.counts.get mainKey).map (·.value)).getD 0 < limit) :
    (increment limit).wpTotal (fun r db' =>
      r = { name := mainKey, value := ((db.counts.get mainKey).map (·.value)).getD 0 + 1 } ∧
      db'.counts.get mainKey = some r ∧
      ∀ k, k ≠ mainKey → db'.counts.get k = db.counts.get k) m db := by
  unfold increment readCount
  db_wp
  simp_all

end MyApp
```

In `Proofs/Web.lean` (no endpoint is named, so adding a route never breaks these proofs):

```lean
import Lanes.Proofs
import MyApp.Web
open Lanes MyApp.Web

theorem router_routesDisjoint (origin : String) : (router origin).routesDisjoint = true := rfl

theorem router_enforces_csrf (origin : String) (req : Http.Request)
    (hmut : req.method.isMutating = true) (hbad : req.sameOrigin origin = false) :
    ((router origin).decide req).isDone = true :=
  Http.Router.enforces_csrf_of_subrouters req hmut fun sub hsub ep hep hm => by
    simp only [List.mem_singleton] at hsub; subst hsub
    exact Http.SubRouter.csrf_of_mem_mount _ rfl hep hmut hm
      (Http.AuthScheme.checkCsrf_cross_origin _ req rfl rfl hbad rfl)
```

For `Int64` inequalities, ranges, and bounded arithmetic goals in domain or proof modules, use the
`int64_omega` tactic. For protected routes (`.required`), use `Http.Router.forall_protected_routes` (see
`examples/rookery/Proofs/Web.lean`). For a row-changing migration, prove `Migration.Keeps` using
`Migration.rows_addColumn` (see `examples/chat/Proofs/Domain.lean`):

Schematic proof for that schema change.

```text
theorem migration_0002_keeps : migration0002.Keeps ValidV1Sql ValidV2Sql := by
  intro db hb r hr
  rw [show "lines" = linesV1.name from rfl, migration0002, Migration.rows_addColumn] at hr
  obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
  -- show the transformed row satisfies `ValidV2Sql` from `hb r0 h0`
  sorry
```

- Gate headline theorems in `Proofs/Axioms.lean` with `lanes_gate [...]` (no `sorry`, no custom
  axioms).
- **Do not unfold library internals** in `Proofs/` — use `db_wp` and library simp/soundness lemmas
  (`lanes lint` rejects unfolding internal library definitions).
- Every write transaction (`TxnM`) needs a gated commit theorem (`DbM.wpTotal`,
  `DbM.wpTotalFresh`, or `DbM.commits`); every migration that alters or drops rows needs a gated
  `Migration.Keeps` theorem.

---

## 9. Keep state in process memory

State a handler reads back but may lose (a cache, a count, the last value seen) is a `Lanes.Mem`:
one pure `step` over a state, which `Check.Service.model`, `Http.Loopback`, and the server all run.
Each instance holds its own copy from `init`, takes each step whole, and loses it when it
restarts; a database crash leaves it. State another instance must see, or that must outlive a
restart, belongs in the database.

```lean
import MyApp.Domain
open Lanes MyApp

inductive HitOp : Type → Type where
  | hit : HitOp Nat

def hits : Mem HitOp Nat where
  init := 0
  step n
    | .hit => let next := min (n + 1) 1000; (next, next)

theorem bounded : hits.Preserves (fun n => n ≤ 1000) where
  init := Nat.zero_le _
  step n op _ := by cases op; exact Nat.min_le_right _ _

def keptHits := Mem.keep hits bounded

#guard hits.step 999 .hit == (1000, 1000)
#guard hits.step 1000 .hit == (1000, 1000)

def countHit : Http.HandlerM.Of AppDb AppError Cmd Empty Empty HitOp Http.Response := do
  let n ← Http.HandlerM.mem HitOp.hit
  return .text s!"{n}"
```

The router is a `Router AppDb AppError Cmd Empty Empty HitOp`. The memory is a value, built at
start and given to each runner, so the server, the tests, and the model run the same `step`. A
server takes it only with the proof of what its steps keep within, as `Loopback`'s constructors
do: a `Mem.Kept`, made by `Mem.keep hits bounded` above. The proof lives beside the memory, since a server's module imports no proofs.
So `App.Config`'s `memory := keptHits` (or `App.start ... (memory := keptHits)`),
`Loopback.ofSchema router runCmd db (memory := keptHits)` (`Loopback.restart` starts it
again), and `Check.Service.ofApp writes router db requests observe { instances := 2, faults := { restarts := 1 } } (memory := hits)`
to model-check it across instances and restarts. An application with no memory passes none. The
invariant holds of every instance's memory in every state (`Check.Service.memInvariant`,
`Mem.Kept.invariant`).

The library has two memories to start from, each with its bounds proved: `Mem.cache K V cfg`
(at most `capacity` entries, each for at most `ttl_ms`: `Mem.Cache.preserves_bounded`,
`Mem.Cache.get_put`) and `Mem.breaker cfg` (no call while open: `Mem.Breaker.allow_blocked`; opened
by `failures` calls in a row reported `.unanswered`: `Mem.Breaker.report_opens`). A call the breaker
lets go gets a ticket, which its report names, so a late report of a call from before the breaker
last opened changes nothing (`Mem.Breaker.report_stale`).

An application with several stores names each: one constructor of its operations per store, one
field of its state per store, and a `step` that steps the store an operation names and leaves the
others as they were. Its config is a record read from the environment at start, so a deploy sets
a cache's capacity or a breaker's threshold without a rebuild, and its theorems hold under every
config:

Schematic excerpt from `examples/mirror/Mirror/Web.lean`. The response branches are omitted.

```text
inductive MemOp : Type → Type where
  | breaker {β : Type} (op : Mem.Breaker.Op β) : MemOp β
  | cache {β : Type} (op : Mem.Cache.Op String ByteArray β) : MemOp β

structure MemState where
  breaker : Mem.Breaker.State
  cache : List (Mem.Cache.Entry String ByteArray)

structure MemConfig where
  breaker : Mem.Breaker.Config
  cache : Mem.Cache.Config

def memory (cfg : MemConfig) : Mem MemOp MemState where
  init := { breaker := (Mem.breaker cfg.breaker).init, cache := (Mem.cache String ByteArray cfg.cache).init }
  step s
    | .breaker op => let (r, b) := (Mem.breaker cfg.breaker).step s.breaker op; (r, { s with breaker := b })
    | .cache op => let (r, c) := (Mem.cache String ByteArray cfg.cache).step s.cache op; (r, { s with cache := c })

def file (name : String) (now_ms : Nat) : Http.HandlerM.Of Unit Empty Db.NoCmd Call Reply MemOp Http.Response := do
  let some key := S3.Key.of? name | return noFile
  if let some body ← Http.HandlerM.mem (.cache (.get now_ms name)) then return served body
  let some ticket ← Http.HandlerM.mem (.breaker (.allow now_ms)) | return shut
  let reply ← Http.HandlerM.call (.get key) 5_000
  -- No clock is read after a call: it is reported as ended at its deadline.
  let outcome : Mem.Breaker.Outcome := match reply with | .answer _ => .answered | .unknown => .unanswered
  Http.HandlerM.mem (.breaker (.report ticket (now_ms + 5_000) outcome))
  ...
```

Each store's invariant is kept by the step that names it, so the memory's is their conjunction,
proved a case per store from the library's (`Mem.Breaker.preserves_bounded`,
`Mem.Cache.preserves_bounded`). A sub-router or route written with no memory (`Mem.None`) joins
an application that has one by `SubRouter.mapMem Mem.None.elim` (`Endpoint.mapMem`,
`RouteM.mapMem` for one route), and runs in `Loopback` as it did before, whatever the memory
(`Loopback.runProgram_liftMem`). One written against one store's operations joins by
`RouteM.mapMem .cache`, and runs as it runs on the memory seen through `.cache`
(`Loopback.runProgram_mapMem`, `Mem.Held.comap`).

Serve it with `Mem.keep (memory cfg) (memory_preserves cfg)` (`App.Definition.memory`): a server
starts it at `init`, and a memory without its proof does not type-check there. The receipt
(`SPEC.md`) lists the memory's operations and stores and the gated theorems that state a
`Mem.Preserves` of a memory of them; which of them the served memory's proof is, Lean checked
where it was given.

`examples/mirror` is this application whole, with its theorems in `Loopback` and its model check.

---

## Common pitfalls

- **HTML syntax vs `<`:** Write `<tag>` with **no space** after `<`; `a < b` is comparison.
- **No raw `id="..."`:** Declare an `Html.Id` once and pass `id={myId}` and `Hx.target (.id myId)`.
- **No IO in pure slots:** `Schema`, `Migrations`, `Domain`, `Web`, and `Model` cannot use `IO`
  (`lanes lint` checks slot imports; IO wiring belongs only in `Serve.lean` and `Main.lean`).
- **Don't hand-roll library helpers:** Before writing cookie signing, form/CSRF handling, route
  matching, or test HTTP helpers, search `.lake/packages/lanes/Lanes.lean` or
  <https://tacitresearch.github.io/lanes/Lanes.html>.
