import Lanes.Check
import Lanes.Testing
import Chat.Model

/-! The room's model checks: requests through its router, with a crash and store calls failed and
not answered, and windows that show its lines live. -/

namespace Chat.ServiceTests

open Lanes Lanes.Db Lanes.Check Chat

/-- The origin the tests serve the room on. -/
def testOrigin : String := "http://127.0.0.1:8080"

/-- The asks of the search with faults. -/
def asks : List Ask := [.say "hi", .say "yo", .say twoLines, .watch 0]

/-- One crash, one store call failed and one not answered. -/
def faults : Service.Faults := { crashes := 1, storeFails := 1, storeUnknowns := 1 }

def result : Lanes.Testing.Result :=
  let report := Check.search (Service.model (service testOrigin asks faults)) properties
    { states_max := 250000 } Service.Label.kind
  .check "chat in the service model: every stored line is valid, with a crash and calls to the store failed and not answered"
    report (report.render (fun _ => "") reprStr)

def refused : Lanes.Testing.Result :=
  let report := Check.search (Service.model (service testOrigin [.say "hi", .say twoLines, .say tooLong]))
    refusals { states_max := 250000 } Service.Label.kind
  .check "chat in the service model: a line that is not valid is refused with the form's errors"
    report (report.render (fun _ => "") reprStr)

/-! ## The windows' live lines -/

/-- Two says and a window, with a crash and store calls failed and not answered. -/
def twoSays := room testOrigin [.say "hi", .say "yo"] 1 1 { crashes := 1, storeFails := 1, storeUnknowns := 1 } {}

/-- A say and a window, with its stream cut, its instance started again, an announcement lost
and one dropped, and a re-check. -/
def told := room testOrigin [.say "hi"] 1 1 {} { cuts := 1, restarts := 1, losses := 1, drops := 1, rechecks := 1 }

/-- A say and two windows, each on an instance of its own, one of which starts again. -/
def across := room testOrigin [.say "hi"] 2 2 {} { restarts := 1 }

def liveResults : List Lanes.Testing.Result :=
  let search lv extra :=
    let report := Check.search (Service.Live.model lv) (promised lv ++ extra)
      { states_max := 250000 } Service.Live.Label.kind
    (report, report.render (fun _ => "") reprStr)
  let (r₁, d₁) := search twoSays
    [ .sometimes "a window shows both lines, at the version of the second" fun s =>
        showsAt s 0 "hi" 2 && showsAt s 0 "yo" 2,
      .sometimes "a line whose say was not answered and committed late is shown" fun s =>
        (s.base.results.any fun (ask, r) => ask == .say "hi" && r.status == 504) && showsAt s 0 "hi" 1,
      .sometimes "a window whose fetch the store failed shows the line after" fun s =>
        s.base.faults.storeFails == 0 && quiet s && showsAt s 0 "hi" 2,
      .sometimes "a window whose fetch crashed fetches again" fun s =>
        s.base.faults.crashes == 0 && quiet s && showsAt s 0 "yo" 2 ]
  let (r₂, d₂) := search told
    [ .sometimes "a commit the window's watch reads waits for its pull as changed" fun s =>
        !(waiting s 0 told).changed.isEmpty,
      .sometimes "a watch sent after a commit it did not see is marked at once" fun s =>
        s.faults.rechecks == 1 && s.instances.any fun i => i.machine.watches.any (·.dirty),
      .sometimes "an announcement lost waits for the window's pull as resync" fun s =>
        (waiting s 0 told).resync,
      .sometimes "a window cut off opens a stream again and shows the line" fun s =>
        s.faults.cuts == 0 && (window s 0).conn.isSome && showsAt s 0 "hi" 1,
      .sometimes "an instance started again holds the window's watch again" fun s =>
        s.faults.restarts == 0 && s.instances.any fun i => !i.machine.watches.isEmpty,
      .sometimes "an announcement dropped leaves the window behind with nothing owed it" fun s =>
        s.faults.drops == 0 && Service.Live.Behind told s 0 && quiet s
          && !(window s 0).due && !(window s 0).fetching && !(window s 0).unsent
          && (s.instances.all fun i => !i.marked && i.heard == s.announced.length)
          && waiting s 0 told == {},
      .sometimes "a re-check tells a window an announcement dropped left behind" fun s =>
        s.faults.drops == 0 && s.faults.rechecks == 0 && s.faults.cuts == 1 && s.faults.restarts == 1
          && s.faults.losses == 1 && showsAt s 0 "hi" 1 ]
  let (r₃, d₃) := search across
    [ .sometimes "a line said is shown by the windows of both instances" fun s =>
        showsAt s 0 "hi" 1 && showsAt s 1 "hi" 1 && s.faults.restarts == 0 ]
  -- No drop: an announcement dropped is told only by a re-check, which no fair run owes.
  let fair := room testOrigin [.say "hi"] 1 1 { crashes := 1, storeUnknowns := 1 } { cuts := 1, restarts := 1, losses := 1 }
  let live := Check.live (Service.Live.model fair) (Service.Live.fairness fair) [Service.Live.catchesUp fair 0]
  let silent := room testOrigin [.say "hi"] 1 1 {} { drops := 1 }
  let starved := Check.live (Service.Live.model silent) (Service.Live.fairness silent)
    [Service.Live.catchesUp silent 0]
  [ .check "chat's live lines in the service model: a window shows the room at the version shown, with a crash and store calls failed and not answered"
      r₁ d₁,
    .check "chat's live lines in the service model: with a stream cut, an instance started again, an announcement lost and one dropped"
      r₂ d₂,
    .check "chat's live lines in the service model: two windows on two instances" r₃ d₃,
    .live "chat's live lines: a window behind a commit is in time shown it, in every fair run" live
      (live.render (fun _ => "") reprStr),
    .ofBool .check "chat's live lines: an announcement dropped with no re-check starves the window"
      !starved.ok ]

end Chat.ServiceTests
