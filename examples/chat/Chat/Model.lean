import Lanes.Check
import Chat.Web

/-! The room as `Check.Service.model` runs it, each task a request through its router, and the
properties its model checks search. The proofs and the tests both import it; `Main` does not. -/

namespace Chat

open Lanes Lanes.Db Lanes.Check

/-- The room's routes as tasks: what `Web.router` decides, its commands run by `cmdHandler`. -/
def routes (config : Config) : Service.Routes ChatDb ChatError Cmd Unit Unit where
  cmd c := (cmdHandler config).run c

/-- A request to the room as a task: the router's own decision. With keys, its live queries are
given the token a server with those keys mints. -/
def route {R : Type} (config : Config) (origin : String) (observe : Http.Response → R) (request : Http.Request)
    (keys : Option Auth.Keys := none) : Workflow ChatDb ChatError Unit Unit R :=
  ((keys.map fun keys => (routes config).serving {} keys 0 request).getD (routes config)).decide (Web.router origin) observe request

/-- What a window asks of the room over HTTP. -/
inductive Ask where
  | say (text : String)
  /-- A window's fetch of the page whose lines it shows live. -/
  | watch (window : Nat)
  deriving DecidableEq, Hashable, Repr

/-- The room as `Check.Service.model` runs it: each ask the request `request` makes of it, through
`Web.router`, answered with the response's status. -/
def service (config : Config) (origin : String) (request : Ask → Http.Request) (asks : List Ask)
    (faults : Service.Faults := {}) : Service.Closed Ask ChatDb ChatError Nat where
  task ask := route config origin (·.status) (request ask)
  db := ChatDb.empty
  todo := asks
  faults

/-- A state of the room in the model. -/
abbrev State := Service.State Ask ChatDb Unit Nat Unit

instance : DecidableEq State := Service.instDecidableEqState
instance : BEq State := instBEqOfDecidableEq

/-- The lines stored. -/
def stored {R : Type} (s : Service.State Ask ChatDb Unit R Unit) : List ChatLine :=
  s.db.lines.entries.map (·.2)

/-- Whether a line with the text `text` is stored. -/
def holds {R : Type} (s : Service.State Ask ChatDb Unit R Unit) (text : String) : Bool :=
  (stored s).any (·.body == text)

/-- Whether saying `text` was answered `status`. -/
def answered (s : State) (text : String) (status : Nat) : Bool := s.results.contains (.say text, status)

/-- Nothing is left to ask, run, or commit late. -/
def settled (s : State) : Bool := s.todo.isEmpty && s.tasks.isEmpty && s.lost.isEmpty

/-- A text on two lines, which the form refuses. -/
def twoLines : String := "a\nb"

/-- A text one byte past `line_max`, which the form refuses. -/
def tooLong : String := String.ofList (List.replicate (line_max + 1) 'x')

/-- A line answered as said is stored, or was deleted as the oldest when the room filled. -/
def saidKept (config : Config) : Check.Property State :=
  .always "a line answered as said is stored, or deleted as the oldest of a full room" fun s =>
    s.results.all fun
      | (.say text, 303) => holds s text || (stored s).length == config.kept.val
      | _ => true

/-- What the model check searches for: `valid` in every state and `saidKept`, and states where
each outcome of a say is reached, so that the search is seen to reach each. -/
def properties (config : Config) : List (Check.Property State) :=
  [ (valid config).always (·.db),
    saidKept config,
    .sometimes "two lines are said" fun s => (stored s).length == 2,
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
one; both kinds are refused here, beside says that fill the room past `config.kept`, without
faults to multiply their steps. -/
def refusals (config : Config) : List (Check.Property State) :=
  [ (valid config).always (·.db),
    saidKept config,
    .sometimes "a line on two lines is refused" (answered · twoLines 422),
    .sometimes "a line past line_max is refused" (answered · tooLong 422),
    .always "a refused line is not stored" fun s => !holds s twoLines && !holds s tooLong,
    .sometimes "a full room keeps its latest lines: of three said, those of the two greatest ids" fun s =>
      settled s && ["hi", "yo", "hey"].all (answered s · 303)
        && (stored s).length == 2 && (stored s).all (2 ≤ ·.id.val) ]

/-! ## The windows' live lines -/

open Lanes.Check.Service (Live.Served Live.Faults)

/-- The key the model's instances sign live tokens with. -/
def keys : Auth.Keys := .of (Hmac.Key.of "the chat's model key, thirty-two bytes or more of it".toUTF8)

/-- The room with windows that show its lines live, each on an instance. -/
def room (config : Config) (origin : String) (request : Ask → Http.Request) (asks : List Ask) (windows instances : Nat) (faults : Service.Faults) (live : Service.Live.Faults) :
    Service.Live.Served Ask ChatDb ChatError Unit Unit Http.Response Unit Empty where
  app :=
    { task := fun ask => route config origin id (request ask) (some keys)
      keep := fun ask => ask matches .say _
      db := ChatDb.empty
      raw := some ChatDb.toSqlState
      liveTables := ChatDb.schema.liveTables
      todo := asks
      faults }
  subs := (List.range windows).map fun w => (.watch w, w % instances)
  instances
  keys
  got := Service.Live.Got.ofResponse
  faults := live

/-- A state of the room served live. -/
abbrev Room := Service.Live.State Ask ChatDb Unit Http.Response Unit

instance : DecidableEq Room := Service.Live.instDecidableEqState
instance : BEq Room := instBEqOfDecidableEq

/-- The window `w`. -/
def window (s : Room) (w : Nat) : Service.Live.Client Http.Response := s.clients.getD w {}

/-- The window shows the line, at the version `n` commits reach. -/
def showsAt (s : Room) (w : Nat) (text : String) (n : Nat) : Bool :=
  (window s w).shown.any fun (v, r) =>
    v == .ofCount n && (String.fromUTF8? r.body).any fun body => (body.splitOn s!">{text}<").length == 2

/-- Nothing is left to ask, run, or commit late. -/
def quiet (s : Room) : Bool := s.base.todo.isEmpty && s.base.tasks.isEmpty && s.base.lost.isEmpty

/-- What waits for the window's pull on its instance. -/
def waiting (s : Room) (w : Nat) (lv : Service.Live.Served Ask ChatDb ChatError Unit Unit Http.Response Unit Empty) :
    Http.Live.Pending :=
  ((window s w).conn.bind fun conn =>
    (s.instances[lv.instanceOf w]?).bind (·.pending.lookup conn)).getD {}

/-- What holds of every run with windows live. -/
def promised (config : Config) (lv : Service.Live.Served Ask ChatDb ChatError Unit Unit Http.Response Unit Empty) :
    List (Check.Property Room) :=
  [ .always "what a window shows is what its route answers on the room at the version shown"
      (Service.Live.Honest lv),
    .always "no instance holds more watches than its windows" fun s =>
      s.instances.all fun i => i.machine.watches.length ≤ lv.subs.length,
    (valid config).always (·.base.db) ]

end Chat
