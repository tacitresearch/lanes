/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Shelf.Check
import LanesTests.Shelf.EndToEnd

/-!
The shelf, a small site that is an end-to-end test. `tests` runs the model check of
`LanesTests/Shelf/Check.lean` on the shelf, which passes it, and on the shelf with its seeded bug,
which fails it. `live` is the site over HTTP against the test kit's fakes. `LanesTests.Shelf.Main`
defines `main`, so it is built, not imported.
-/

namespace LanesTests.Shelf

def tests : IO (List (String × Bool)) := do
  let fixed := report Shelf.handler
  let bug := report buggy
  return [("shelf: the shelf passes its check", fixed.ok),
      ("shelf: its seeded bug fails it", !bug.passed)]

def live : Std.Async.Async (List (String × Bool)) := Shelf.EndToEnd.live

end LanesTests.Shelf
