# Cookbook

Short, copyable idioms for the common tasks in a Lanes application. Every snippet follows the
canonical patterns checked by `lanes lint` and `lanesReach --app`.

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
5. Update `Proofs/` (`cmd_preserves`, commit theorems, `Proofs/Axioms.lean`).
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
- Add indexes with `index <col>` or `unique index <col>` after `key ...` (see `docs/SCHEMA.md`).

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
- By key: `get`, `getMany`, `contains`, `insert`, `upsert`, `upsert_`, `replace`, `patch`,
  `modify`, `delete`, `delete_`.
- Filtered: `scanWhere`, `scanKeyset`, `countWhere`, `existsWhere`, `sumWhere`, `minWhere`,
  `maxWhere`, `updateWhere`, `deleteWhere`.
- Use `TableRef.modify` for read-modify-write on one key, `DbM.freshId` for sequence IDs, and
  `DbM.both` to pipeline two independent queries in one round trip.

---

## 3. Add a route, view, form, and live region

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
    if request.isHtmx then return Http.Response.view request Page (CounterView c.value)
    else return Http.Response.redirectFor request Routes.home ()
  | .error (.atLimit count _) =>
    return Http.Response.view request Page (CounterView count) 422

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

- Every endpoint declares its `Http.Access` explicitly: `.anon`, `.required`, or `.optional`.
- `.read` takes a `ReadHandlerM` — its type rules out issuing any `Cmd`.
- Store faults (`503`/`504`), `405 Method Not Allowed`, CSRF refusals (`403`), and security
  headers are handled by the router; do not re-implement them in handlers.
- For sealed session or preference cookies, use `Http.SealedCookie` (`Lanes.Web.Http.SealedCookie`).

---

## 4. Test with `Loopback.session` and `Testing.page`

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
        r1.status == 200 && shows (Testing.text r1) "Count: 1"),
      ("cross-origin POST is refused", bad.status == 403)
    ]
```

- Build requests from typed routes (`Route.request`, `Route.formRequest`, `Request.fromHtmx`) so
  renaming a route updates tests with it.
- Inspect HTML structurally with `Testing.page` (`Page.byId`, `Page.formFor?`, `Page.elements`,
  `Page.missingTargets`) instead of substring checks on raw HTML.
- For live HTTP tests against a running server, use `Testing.Browser` (`Browser.send`,
  `Browser.submit`), `Testing.parity`, and `Testing.waitFor` (`Lanes.Testing`).

---

## 5. Prove invariants and command commits with `db_wp`

In `Proofs/Domain.lean`:

```lean
import Lanes.Proofs
import MyApp.Domain

namespace MyApp
open Lanes Lanes.Db Lanes.Db.DbM

/-- Every command preserves `Within limit`. -/
theorem cmd_preserves (limit : Int64) :
    CmdPreserves (cmdHandler limit).run (Within limit) := by
  intro _ cmd m db hinv
  cases cmd <;> unfold cmdHandler
  unfold increment readCount
  db_wp
  intro hlt
  -- discharge arithmetic / TableMap.every_upsert goal here
  sorry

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

- Gate headline theorems in `Proofs/Axioms.lean` with `#print axioms ...` (no `sorry`, no custom
  axioms).
- **Do not unfold library internals** in `Proofs/` — use `db_wp` and library simp/soundness lemmas
  (`lanes lint` rejects unfolding internal library definitions).
- Every write transaction (`TxnM`) needs a gated commit theorem (`DbM.wpTotal`,
  `DbM.wpTotalFresh`, or `DbM.commits`); every migration that alters or drops rows needs a gated
  `Migration.Keeps` theorem.
- Use `.lake/packages/lanes/scripts/lean-goals --daemon Proofs/Domain.lean <LINE>` for fast
  millisecond LSP goal inspection while proving.

---

## Common pitfalls

- **HTML syntax vs `<`:** Write `<tag>` with **no space** after `<`; `a < b` is comparison.
- **No raw `id="..."`:** Declare an `Html.Id` once and pass `id={myId}` and `Hx.target (.id myId)`.
- **No IO in pure slots:** `Schema`, `Migrations`, `Domain`, `Web`, and `Model` cannot use `IO`
  (`lanes lint` checks slot imports; IO wiring belongs only in `Serve.lean` and `Main.lean`).
- **Don't hand-roll library helpers:** Before writing cookie signing, form/CSRF handling, route
  matching, or test HTTP helpers, search `.lake/packages/lanes/Lanes.lean` or
  <https://tacitresearch.github.io/lanes/Lanes.html>.
