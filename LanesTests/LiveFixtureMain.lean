/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
The page `scripts/live_browser_test.py` checks `live.js`'s fragments on, in a real browser:
`lanesLiveFixture --memory PORT`. `GET /` is a page whose region is live, so it loads `live.js`;
`GET /items` is a fragment of two items, which an element the test adds with
`data-lanes-live="/items"` takes whole. No application serves a fragment route that only a test
reaches, so the library keeps this one.
-/

namespace LanesTests.LiveFixture

open Lanes Lanes.Db Lanes.Http
open scoped Lanes.Html

/-- An item of the page's live region. -/
lanes_data structure Item where
  id : Int64
  body : String
  deriving DecidableEq, Repr, Hashable
  live table items key id

lanes_data schema FixtureDb where
  items

/-- The page's live region reads every item. -/
def allItems : QueryM FixtureDb Empty (List Item) :=
  FixtureDb.itemsRef.scanWhere .true_ items.col.id.asc 100

/-- The page's live region. -/
def itemsId : Html.Id := .lit "items"

/-- `GET /`: a page whose live region shows the items, which loads `live.js`. -/
def home (request : Request) : ReadHandlerM FixtureDb String Response :=
  HandlerM.liveTotal request allItems fun xs live =>
    return .html (<html lang="en"><head><meta charset="utf-8"/><title>"fixture"</title></head>
      <body><Live of={live} id={itemsId} tag="ul">{Html.fragment (xs.map fun x => <li>{x.body}</li>)}</Live></body>
      </html>).document

/-- `GET /items`: a fragment of two items. -/
def itemsPage : ReadHandlerM FixtureDb String Response :=
  return .html (Html.fragment [<li>"one"</li>, <li>"two"</li>]).render

/-- The fixture's router for the public origin `origin`. -/
def router (origin : String) : Router FixtureDb String Db.NoCmd :=
  Router.of [SubRouter.mount (U := Unit) {
    name := "fixture"
    auth := { origin := some origin }
    endpoints := [
      .read "home" (.get .root : Route Unit) .anon fun r => home r.request,
      .read "items" (.get (.seg "items") : Route Unit) .anon fun _ => itemsPage ] }]

end LanesTests.LiveFixture

open Lanes LanesTests.LiveFixture in
def main (args : List String) : IO UInt32 :=
  App.run
    { name := "lanesLiveFixture"
      migrations := [Db.Migration.ofSchema "0001_items" FixtureDb.schema]
      writes := App.Writes.unit, router }
    args
