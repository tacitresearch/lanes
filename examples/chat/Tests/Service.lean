import Lanes
import Lanes.Check
import Lanes.Testing
import Proofs.Service

/-! The room in `Check.Service.model`: requests through its router, with a crash and store calls failed and not answered. -/

namespace Chat.ServiceTests

open Lanes Lanes.Db Lanes.Check Chat

/-- What a window asks of the room over HTTP. -/
inductive Ask where
  | say (text : String)
  | lines
  deriving DecidableEq, Hashable, Repr

def Ask.request : Ask → Http.Request
  | .say text => { method := .post, path := ["say"], body := text.toUTF8 }
  | .lines => { method := .get, path := ["lines"] }

def twoLines : String := "a\nb"
def tooLong : String := String.ofList (List.replicate (line_max + 1) 'x')

def app (asks : List Ask) (faults : Service.Faults) :
    Service.App Ask ChatDb ChatError Unit Unit Nat Unit Empty where
  task ask := route (·.status) ask.request
  db := ChatDb.empty
  todo := asks
  outside := Service.silent Unit Unit
  faults

instance : Hashable ChatDb where
  hash db := hash db.lines

abbrev St := Service.State Ask ChatDb Unit Nat Unit

instance : DecidableEq St := Service.instDecidableEqState
instance : BEq St := instBEqOfDecidableEq

instance : DecidablePred ValidLine := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def stored (s : St) : List ChatLine := s.db.lines.entries.map (·.2)
def holds (s : St) (text : String) : Bool := (stored s).any (·.body == text)
def answered (s : St) (text : String) (status : Nat) : Bool := s.results.contains (.say text, status)
def settled (s : St) : Bool := s.todo.isEmpty && s.tasks.isEmpty && s.lost.isEmpty

def claims : List (Check.Property St) :=
  [ .always "every stored line is at most line_max bytes, on one line, with no NUL byte" fun s =>
      (stored s).all fun l => decide (ValidLine l),
    .always "a line answered as said is stored" fun s =>
      s.results.all fun
        | (.say text, 204) => holds s text
        | _ => true,
    .always "a line is stored under its id" fun s => s.db.lines.entries.all fun (id, l) => l.id == id ]

def witnesses : List (Check.Property St) :=
  [ .sometimes "two lines are said" fun s => (stored s).length == 2,
    .sometimes "a line on two lines is refused" (answered · twoLines 400),
    .sometimes "a line past line_max is refused" (answered · tooLong 413),
    .sometimes "a say the store fails says nothing" fun s =>
      settled s && answered s "hi" 503 && !holds s "hi",
    .sometimes "a say not answered commits late" fun s =>
      settled s && answered s "hi" 504 && holds s "hi",
    .sometimes "a say not answered never commits" fun s =>
      s.todo.isEmpty && s.tasks.isEmpty && answered s "hi" 504 && !holds s "hi",
    .sometimes "a say is cut by a crash after it commits" fun s =>
      settled s && holds s "hi" && !s.results.any (·.1 == .say "hi") ]

def asks : List Ask := [.say "hi", .say "yo", .say twoLines, .say tooLong, .lines]

def faults : Service.Faults := { crashes := 1, storeFails := 1, storeUnknowns := 1 }

def result : Lanes.Testing.Result :=
  let report := Check.search (Service.model (app asks faults)) (claims ++ witnesses) {}
    Service.Label.kind
  .check "chat in the service model: every stored line is valid, with a crash and calls to the store failed and not answered"
    report (report.renderModel (fun _ => "") reprStr)

/-- The theorem `Chat.valid_served` is of these runs: the requests are tasks of the router's. -/
example (asks : List Ask) (faults : Service.Faults) :
    (Service.model (app asks faults)).toSpec.Invariant fun s => ValidDb s.db :=
  valid_served _ rfl fun _ => ⟨_, _, rfl⟩

end Chat.ServiceTests
