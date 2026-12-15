/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Testing.Http
public import Lanes.Testing.Html
public import Lanes.Testing.Browser
public import Lanes.Testing.FindDb
public import Lanes.Testing.FindMigration
public import Lanes.Testing.Live
public import Lanes.Testing.Mail
public import Lanes.Testing.Migrations
public import Lanes.Testing.OAuth
public import Lanes.Testing.Route
public import Lanes.Testing.Run
public import Lanes.Testing.Unstored
public import Lanes.Testing.Wait

/-!
# The test kit

What an application's tests run against, imported as `Lanes.Testing` beside `Lanes` and never by
`import Lanes`, so no deployed binary links it. Use it so that no test copies a helper:

- requests in order on the router with no socket (`Loopback`, part of `import Lanes`): a
  `Loopback.session` with `Loopback.fetch` and `Loopback.peek` (`Lanes.Testing.Http`);
- requests from typed routes: `Route.request`, `Route.formRequest`, `Request.fromHtmx`
  (`Lanes.Testing.Route`);
- a page read by its elements, not its spelling: `Testing.page` with `Page.byId`,
  `Page.formFor?`, `Page.elements`, `Element.attr?`, `Element.text`, `Element.formData`
  (`Lanes.Testing.Html`);
- a served instance: `Http.Client.fetch`, a scripted `Testing.Browser` that keeps cookies
  (`Browser.send` for a typed route, `Browser.submit` for a page's form with its hidden fields),
  `Testing.setCookie`, `Testing.parity` against `Loopback`, a live subscription
  (`Testing.Live.subscribe`), and `Testing.waitFor` in place of a sleep;
- the migrations against the schema (`Testing.migrationsDeclare`), a fake identity provider
  (`Lanes.Testing.OAuth`), a fake mail transport (`Lanes.Testing.Mail`), and the runner of a
  test program (`Testing.report`).

The fakes of services are with the services: PostgreSQL for a test is
`Lanes.Services.Postgres.Testing` (`Postgres.Testing.withReset`), and the fake S3, which checks
signatures, is `Lanes.Services.S3.Testing`.
-/
