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
public import Lanes.Testing.Migrations
public import Lanes.Testing.OAuth
public import Lanes.Testing.Route
public import Lanes.Testing.Run
public import Lanes.Testing.Unstored
public import Lanes.Testing.Wait

/-!
The test kit: what an application's tests run against, imported as `Lanes.Testing` beside
`Lanes`, and never by `import Lanes`, so no deployed binary links it.
A fake identity provider, a scripted browser, helpers for HTTP, a rendered page read by its
elements (`Testing.page`), requests made from typed routes (`Route.formRequest`), a live
subscription (`Testing.Live.subscribe`), whether the migrations make the declared schema
(`Testing.migrationsDeclare`), a wait until something holds (`Testing.waitFor`), and the runner of a
test program (`Testing.report`). The fakes of services are with the services: the fake S3, which checks
signatures, is `Lanes.Services.S3.Testing`.
-/
