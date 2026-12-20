import Lanes.Check
import Lanes.Testing
import Chat.Model

/-! The room's model checks: requests through its router, with a crash and store calls failed and
not answered, and windows that show its lines live. -/

namespace Chat.ServiceTests

open Lanes Lanes.Db Lanes.Check Chat

private def taskName : Ask → String
  | .say _ => "say"
  | .watch w => s!"watch {w}"

/-- A room that keeps two lines, so the checks reach a full room. -/
def config : Config := { kept := ⟨2, by decide⟩ }

/-- The origin the tests' server is configured with and their requests come from. -/
def testOrigin : String := "http://127.0.0.1"

/-- The id `n`, which must be above zero. -/
def lid (n : Int64) (h : 0 < n := by decide) : LineId := ⟨n, h⟩

/-- The request a window sends: a say is the form posted without htmx from `testOrigin`. -/
def Ask.request : Ask → Http.Request
  | .say text => Web.Routes.say.formRequest () () [("line", text)] [("origin", testOrigin)]
  | .watch _ => Web.Routes.home.request () ()

/-- What the model check runs: two lines and one on two lines said, and a read of the page, with
a crash and a store call failed and one not answered. -/
def checked : Service.Closed Ask ChatDb ChatError Nat :=
  service config testOrigin Ask.request [.say "hi", .say "yo", .say twoLines, .watch 0]
    { crashes := 1, storeFails := 1, storeUnknowns := 1 }

/-- The model check of `checked` against `properties`. -/
def modelCheck : IO Lanes.Testing.Result := do
  let report := Check.search (Service.model checked) (properties config) { states_max := 250000 }
    Service.Label.kind
  return .check "chat in the service model: every stored line is valid, with a crash and calls to the store failed and not answered"
    report (report.render Service.State.summary (Service.Label.describe taskName))

/-- The model check of refusals, and of a full room: a line said, two refused, and two more said
past the two the room keeps, without faults to multiply their steps. -/
def refused : IO Lanes.Testing.Result := do
  let report := Check.search
    (Service.model (service config testOrigin Ask.request
      [.say "hi", .say twoLines, .say tooLong, .say "yo", .say "hey"]))
    (refusals config) { states_max := 250000 } Service.Label.kind
  return .check "chat in the service model: a line that is not valid is refused with the form's errors, and a full room deletes its oldest"
    report (report.render Service.State.summary (Service.Label.describe taskName))

/-- Rooms of up to three lines, valid or not, each under its own id or another. -/
def candidateDbs : List ChatDb :=
  let rows : List (LineId × ChatLine) :=
    [ (lid 1, { id := lid 1, body := "a" }), (lid 2, { id := lid 2, body := "b" }),
      (lid 3, { id := lid 3, body := "" }), (lid 3, { id := lid 1, body := "c" }),
      (lid Int64.maxValue, { id := lid Int64.maxValue, body := "last" }) ]
  (Find.Db.tableMaps rows 3).map fun m => { lines := m }

/-- The counterexample search: from each candidate room `valid` holds of, no say leaves one it
does not (`lake exe check find` runs it alone). -/
def searches : List Find.Search :=
  let problem : Find.Db.Problem ChatDb Line ChatLine ChatError := {
    handler := fun _ line => (cmdHandler config).run (.say line)
    invariants := [valid config]
    dbs := candidateDbs
    requests := (Line.parse "hi").toOption.toList
    kinds := ["say"]
    kind := fun _ => "say"
    showState := fun db => db.lines.entries.map fun (k, l) => s!"{k.val}: {l.id.val} {l.body}"
  }
  [problem.toSearch "every command keeps the room valid"]

/-! ## The windows' live lines -/

/-- The window shows the line, at the version `n` commits reach: exactly one item of the page it
was answered has the text `text`. -/
def showsAt (s : Room) (w : Nat) (text : String) (n : Nat) : Bool :=
  (window s w).shown.any fun (v, r) =>
    v == .ofCount n && Lanes.Testing.page r fun p => ((p.elements "li").filter (·.text == text)).length == 1

/-- Two says and a window, with a crash and store calls failed and not answered. -/
def twoSays := room config testOrigin Ask.request [.say "hi", .say "yo"] 1 1 { crashes := 1, storeFails := 1, storeUnknowns := 1 } {}

/-- A say and a window, with its stream cut, its instance started again, an announcement lost
and one dropped, and a re-check. -/
def told := room config testOrigin Ask.request [.say "hi"] 1 1 {} { cuts := 1, restarts := 1, losses := 1, drops := 1, rechecks := 1 }

/-- A say and two windows, each on an instance of its own, one of which starts again. -/
def across := room config testOrigin Ask.request [.say "hi"] 2 2 {} { restarts := 1 }

/-- A say and two windows of one client, which may hold one watch: one window's watch is over the
client's share, and is sent again until there is room. -/
def crowded :=
  { room config testOrigin Ask.request [.say "hi"] 2 1 {} {} with
    machine := { watches_per_session_max := 1 }, client := fun _ => .session "one" }

/-- The fetch and its live stream can be on different hosts. Include both restart
orders, a listener restart and a database crash in the same finite model. -/
private def restartRoom :=
  let lv := room config testOrigin Ask.request [] 2 2 { restarts := 1, dbCrashes := 1 } { restarts := 1 }
  { lv with app := { lv.app with instances := 2 } }

private def fetches : Check.Property Room :=
  .always "each fetching window has exactly one running request" fun s =>
    [0, 1].all fun w =>
      (s.base.tasks.filter (·.start == .watch w)).length == (if (window s w).fetching then 1 else 0)

/-- A restart cuts the request on its host only, even when the streams are crossed.
The survivor completes the original read and cannot start a second one. -/
private def restartTrace (i j : Nat) : Bool := Id.run do
  let m := Service.Live.model restartRoom
  let start := fun w host => Service.Live.Label.base (A := Unit) (OE := Empty)
    (.start (Ask.watch w) .recur host)
  let some both := Check.replayLabels m restartRoom.init [start 0 i, start 1 j] | return false
  let some cut := Check.replayLabels m both.last [.base (.restart i)] | return false
  let some db := Check.replayLabels m both.last [.base .dbCrash] | return false
  let some listener := Check.replayLabels m both.last [.restart i] | return false
  let ran := Service.Live.Label.base (A := Unit) (OE := Empty) (.step 0 (Ask.watch 1) .ran)
  let some done := Check.replayLabels m cut.last [ran, ran] | return false
  return (window cut.last 0).due && !(window cut.last 0).fetching &&
    (window cut.last 1).fetching && !(window cut.last 1).due &&
    (Check.replayLabels m cut.last [start 1 i]).isNone && (window done.last 1).shown.isSome &&
    db.last.clients.all (fun c => c.due && !c.fetching) && listener.last.clients.all (·.fetching)

/-- The model checks of the windows' live lines (`twoSays`, `told`, `across`, `crowded`), with
the states each must reach, and the liveness checks: a window behind a commit is shown it in
every fair run, and an announcement dropped with no re-check starves it. -/
def liveResults : IO (List Lanes.Testing.Result) := do
  let search lv extra :=
    let report := Check.search (Service.Live.model lv) (promised config lv ++ extra)
      { states_max := 250000 } Service.Live.Label.kind
    (report, report.render (fun s => s.base.summary) (Service.Live.Label.describe taskName))
  let (restarts, detail) := search restartRoom [fetches]
  let dst := Check.dstWithRole (Service.Live.model restartRoom) [fetches] Service.Live.Label.role
    { runs := 128, maxSteps := 32, firstSeed := 1351 }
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
  let (r₄, d₄) := search crowded
    [ .always "the instance holds at most the client's share of watches" fun s =>
        s.instances.all fun i => i.machine.watches.length ≤ 1,
      .sometimes "a window's watch past the client's share waits for its pull as share" fun s =>
        [0, 1].any fun w => !(waiting s w crowded).share.isEmpty,
      .sometimes "the window whose watch is held shows the line, while the other's is over the share" fun s =>
        [0, 1].any fun w => showsAt s w "hi" 1 && s.instances.any (·.machine.watches.length == 1) ]
  -- No drop: an announcement dropped is told only by a re-check, which no fair run owes.
  let fair := room config testOrigin Ask.request [.say "hi"] 1 1 { crashes := 1, storeUnknowns := 1 } { cuts := 1, restarts := 1, losses := 1 }
  let live := Check.live (Service.Live.model fair) (Service.Live.fairness fair) [Service.Live.catchesUp fair 0]
  let silent := room config testOrigin Ask.request [.say "hi"] 1 1 {} { drops := 1 }
  let starved := Check.live (Service.Live.model silent) (Service.Live.fairness silent)
    [Service.Live.catchesUp silent 0]
  return [ .ofBool .check "a restart cuts only fetches running on that host"
      (restartTrace 0 1 && restartTrace 1 0),
    .check "fetches on two hosts through restarts" restarts detail,
    .dst "fetches through restarts" dst (dst.render (fun s => s.base.summary) (Service.Live.Label.describe taskName)),
    .check "chat's live lines in the service model: a window shows the room at the version shown, with a crash and store calls failed and not answered"
      r₁ d₁,
    .check "chat's live lines in the service model: with a stream cut, an instance started again, an announcement lost and one dropped"
      r₂ d₂,
    .check "chat's live lines in the service model: two windows on two instances" r₃ d₃,
    .check "chat's live lines in the service model: two windows of one client, at its share of watches and one past it"
      r₄ d₄,
    .live "chat's live lines: a window behind a commit is in time shown it, in every fair run" live
      (live.render (fun s => s.base.summary) (Service.Live.Label.describe taskName)),
    .ofBool .check "chat's live lines: an announcement dropped with no re-check starves the window"
      !starved.ok ]

end Chat.ServiceTests
