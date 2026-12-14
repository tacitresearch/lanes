import Lanes
import Lanes.Check
import Lanes.Testing
import Chat.Model

/-! The room in `Check.Service.model`: requests through its router, with a crash and store calls failed and not answered. -/

namespace Chat.ServiceTests

open Lanes Lanes.Db Lanes.Check Chat

/-- What a window asks of the room over HTTP. -/
inductive Ask where
  | say (text : String)
  | lines
  /-- A window's fetch of the page whose lines it shows live. -/
  | watch (window : Nat)
  deriving DecidableEq, Hashable, Repr

def testOrigin : String := "http://127.0.0.1:8080"

/-- The tables `/_lanes/live` watches: those the schema marks `live`, as `App.Config` takes them. -/
def liveTables : List String := (ChatDb.schema.filter (·.live)).map (·.name)

/-- A browser's post of the form, without htmx. -/
def formHeaders : List (String × String) :=
  [("origin", testOrigin), ("content-type", "application/x-www-form-urlencoded")]

def Ask.request : Ask → Http.Request
  | .say text => Web.Routes.say.request () () formHeaders (Http.encodeForm [("line", text)]).toUTF8
  | .lines => Web.Routes.lines.request () none
  | .watch _ => Web.Routes.home.request () ()

def twoLines : String := "a\nb"
def tooLong : String := String.ofList (List.replicate (line_max + 1) 'x')

def app (asks : List Ask) (faults : Service.Faults) : Service.Closed Ask ChatDb ChatError Nat where
  task ask := route testOrigin (·.status) ask.request
  db := ChatDb.empty
  todo := asks
  faults

abbrev St := Service.State Ask ChatDb Unit Nat Unit

instance : DecidableEq St := Service.instDecidableEqState
instance : BEq St := instBEqOfDecidableEq

def stored {R : Type} (s : Service.State Ask ChatDb Unit R Unit) : List ChatLine :=
  s.db.lines.entries.map (·.2)
def holds {R : Type} (s : Service.State Ask ChatDb Unit R Unit) (text : String) : Bool :=
  (stored s).any (·.body == text)
def answered (s : St) (text : String) (status : Nat) : Bool := s.results.contains (.say text, status)
def settled (s : St) : Bool := s.todo.isEmpty && s.tasks.isEmpty && s.lost.isEmpty

def claims : List (Check.Property St) :=
  [ valid.always (·.db),
    .always "a line answered as said is stored" fun s =>
      s.results.all fun
        | (.say text, 303) => holds s text
        | _ => true,
    .always "a line is stored under its id" fun s => s.db.lines.entries.all fun (id, l) => l.id == id ]

def witnesses : List (Check.Property St) :=
  [ .sometimes "two lines are said" fun s => (stored s).length == 2,
    .sometimes "a line on two lines is refused" (answered · twoLines 422),
    .sometimes "a say the store fails says nothing" fun s =>
      settled s && answered s "hi" 503 && !holds s "hi",
    .sometimes "a say not answered commits late" fun s =>
      settled s && answered s "hi" 504 && holds s "hi",
    .sometimes "a say not answered never commits" fun s =>
      s.todo.isEmpty && s.tasks.isEmpty && answered s "hi" 504 && !holds s "hi",
    .sometimes "a say is cut by a crash after it commits" fun s =>
      settled s && holds s "hi" && !s.results.any (·.1 == .say "hi") ]

/-- A refused say reads the lines to answer the form on the page. The search with faults holds
one; both kinds are refused here, beside a say that commits, without faults to multiply their
steps. -/
def refusals : List (Check.Property St) :=
  [ .sometimes "a line on two lines is refused" (answered · twoLines 422),
    .sometimes "a line past line_max is refused" (answered · tooLong 422),
    .always "a refused line is not stored" fun s => !holds s twoLines && !holds s tooLong ]

def asks : List Ask := [.say "hi", .say "yo", .say twoLines, .lines]

def faults : Service.Faults := { crashes := 1, storeFails := 1, storeUnknowns := 1 }

def result : Lanes.Testing.Result :=
  let report := Check.search (Service.model (app asks faults)) (claims ++ witnesses)
    { states_max := 250000 } Service.Label.kind
  .check "chat in the service model: every stored line is valid, with a crash and calls to the store failed and not answered"
    report (report.render (fun _ => "") reprStr)

def refused : Lanes.Testing.Result :=
  let report := Check.search (Service.model (app [.say "hi", .say twoLines, .say tooLong] {}))
    (claims ++ refusals) { states_max := 250000 } Service.Label.kind
  .check "chat in the service model: a line that is not valid is refused with the form's errors"
    report (report.render (fun _ => "") reprStr)

/-! ## The windows' live lines -/

open Lanes.Check.Service (Live.Served Live.Faults)

def keys : Auth.Keys := .of (Hmac.Key.of "the chat's model key, thirty-two bytes or more of it".toUTF8)

/-- The room with windows that show its lines live, each on an instance. -/
def room (asks : List Ask) (windows instances : Nat) (faults : Service.Faults) (live : Service.Live.Faults) :
    Service.Live.Served Ask ChatDb ChatError Unit Unit Http.Response Unit Empty where
  app :=
    { task := fun ask => route testOrigin id ask.request (some keys)
      keep := fun ask => ask matches .say _
      db := ChatDb.empty
      raw := some ChatDb.toSqlState
      liveTables
      todo := asks
      faults }
  subs := (List.range windows).map fun w => (.watch w, w % instances)
  instances
  keys
  got := Service.Live.Got.ofResponse
  faults := live

abbrev Room := Service.Live.State Ask ChatDb Unit Http.Response Unit

instance : DecidableEq Room := Service.Live.instDecidableEqState
instance : BEq Room := instBEqOfDecidableEq

def window (s : Room) (w : Nat) : Service.Live.Client Http.Response := s.clients.getD w {}

/-- The window shows the line, at the version `n` commits reach. -/
def shows (s : Room) (w : Nat) (text : String) (n : Nat) : Bool :=
  (window s w).shown.any fun (v, r) =>
    v == .ofCount n && (String.fromUTF8? r.body).any fun body => (body.splitOn s!">{text}<").length == 2

def quiet (s : Room) : Bool := s.base.todo.isEmpty && s.base.tasks.isEmpty && s.base.lost.isEmpty

/-- What waits for the window's pull on its instance. -/
def waiting (s : Room) (w : Nat) (lv : Service.Live.Served Ask ChatDb ChatError Unit Unit Http.Response Unit Empty) :
    Http.Live.Pending :=
  ((window s w).conn.bind fun conn =>
    (s.instances[lv.instanceOf w]?).bind (·.pending.lookup conn)).getD {}

def promised (lv : Service.Live.Served Ask ChatDb ChatError Unit Unit Http.Response Unit Empty) :
    List (Check.Property Room) :=
  [ .always "what a window shows is what its route answers on the room at the version shown"
      (Service.Live.Honest lv),
    .always "no instance holds more watches than its windows" fun s =>
      s.instances.all fun i => i.machine.watches.length ≤ lv.subs.length,
    valid.always (·.base.db) ]

/-- Two says and a window, with a crash and store calls failed and not answered. -/
def twoSays := room [.say "hi", .say "yo"] 1 1 { crashes := 1, storeFails := 1, storeUnknowns := 1 } {}

/-- A say and a window, with its stream cut, its instance started again, an announcement lost
and one dropped, and a re-check. -/
def told := room [.say "hi"] 1 1 {} { cuts := 1, restarts := 1, losses := 1, drops := 1, rechecks := 1 }

/-- A say and two windows, each on an instance of its own, one of which starts again. -/
def across := room [.say "hi"] 2 2 {} { restarts := 1 }

/-- A say and two windows of one client, which may hold one watch: one window's watch is over the
client's share, and is sent again until there is room. -/
def crowded :=
  { room [.say "hi"] 2 1 {} {} with
    machine := { watches_per_session_max := 1 }, client := fun _ => .session "one" }

def liveResults : List Lanes.Testing.Result :=
  let search lv extra :=
    let report := Check.search (Service.Live.model lv) (promised lv ++ extra)
      { states_max := 250000 } Service.Live.Label.kind
    (report, report.render (fun _ => "") reprStr)
  let (r₁, d₁) := search twoSays
    [ .sometimes "a window shows both lines, at the version of the second" fun s =>
        shows s 0 "hi" 2 && shows s 0 "yo" 2,
      .sometimes "a line whose say was not answered and committed late is shown" fun s =>
        (s.base.results.any fun (ask, r) => ask == .say "hi" && r.status == 504) && shows s 0 "hi" 1,
      .sometimes "a window whose fetch the store failed shows the line after" fun s =>
        s.base.faults.storeFails == 0 && quiet s && shows s 0 "hi" 2,
      .sometimes "a window whose fetch crashed fetches again" fun s =>
        s.base.faults.crashes == 0 && quiet s && shows s 0 "yo" 2 ]
  let (r₂, d₂) := search told
    [ .sometimes "a commit the window's watch reads waits for its pull as changed" fun s =>
        !(waiting s 0 told).changed.isEmpty,
      .sometimes "a watch sent after a commit it did not see is marked at once" fun s =>
        s.faults.rechecks == 1 && s.instances.any fun i => i.machine.watches.any (·.dirty),
      .sometimes "an announcement lost waits for the window's pull as resync" fun s =>
        (waiting s 0 told).resync,
      .sometimes "a window cut off opens a stream again and shows the line" fun s =>
        s.faults.cuts == 0 && (window s 0).conn.isSome && shows s 0 "hi" 1,
      .sometimes "an instance started again holds the window's watch again" fun s =>
        s.faults.restarts == 0 && s.instances.any fun i => !i.machine.watches.isEmpty,
      .sometimes "an announcement dropped leaves the window behind with nothing owed it" fun s =>
        s.faults.drops == 0 && Service.Live.Behind told s 0 && quiet s
          && !(window s 0).due && !(window s 0).fetching && !(window s 0).unsent
          && (s.instances.all fun i => !i.marked && i.heard == s.announced.length)
          && waiting s 0 told == {},
      .sometimes "a re-check tells a window an announcement dropped left behind" fun s =>
        s.faults.drops == 0 && s.faults.rechecks == 0 && s.faults.cuts == 1 && s.faults.restarts == 1
          && s.faults.losses == 1 && shows s 0 "hi" 1 ]
  let (r₃, d₃) := search across
    [ .sometimes "a line said is shown by the windows of both instances" fun s =>
        shows s 0 "hi" 1 && shows s 1 "hi" 1 && s.faults.restarts == 0 ]
  let (r₄, d₄) := search crowded
    [ .always "the instance holds at most the client's share of watches" fun s =>
        s.instances.all fun i => i.machine.watches.length ≤ 1,
      .sometimes "a window's watch past the client's share waits for its pull as share" fun s =>
        [0, 1].any fun w => !(waiting s w crowded).share.isEmpty,
      .sometimes "the window whose watch is held shows the line, while the other's is over the share" fun s =>
        [0, 1].any fun w => shows s w "hi" 1 && s.instances.any (·.machine.watches.length == 1) ]
  -- No drop: an announcement dropped is told only by a re-check, which no fair run owes.
  let fair := room [.say "hi"] 1 1 { crashes := 1, storeUnknowns := 1 } { cuts := 1, restarts := 1, losses := 1 }
  let live := Check.live (Service.Live.model fair) (Service.Live.fairness fair) [Service.Live.catchesUp fair 0]
  let silent := room [.say "hi"] 1 1 {} { drops := 1 }
  let starved := Check.live (Service.Live.model silent) (Service.Live.fairness silent)
    [Service.Live.catchesUp silent 0]
  [ .check "chat's live lines in the service model: a window shows the room at the version shown, with a crash and store calls failed and not answered"
      r₁ d₁,
    .check "chat's live lines in the service model: with a stream cut, an instance started again, an announcement lost and one dropped"
      r₂ d₂,
    .check "chat's live lines in the service model: two windows on two instances" r₃ d₃,
    .check "chat's live lines in the service model: two windows of one client, at its share of watches and one past it"
      r₄ d₄,
    .live "chat's live lines: a window behind a commit is in time shown it, in every fair run" live
      (live.render (fun _ => "") reprStr),
    .ofBool .check "chat's live lines: an announcement dropped with no re-check starves the window"
      !starved.ok ]

end Chat.ServiceTests
