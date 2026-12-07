import Lanes.Check
import Lanes.Testing
import Tests.Web

/-!
# Rookery's log-in route between its steps (`Check.Service.model`)

`POST /login` reads the stored hash, checks the password off the loop, then opens a session in
a transaction. Two log-ins of an account whose hash has an older cost run here as `Web.router`
decides them, every way their steps interleave: the first to commit stores the hash again, which
makes the other's check stale.
-/

namespace Rookery.Check.ServiceTests

open Lanes Lanes.Db Lanes.Check Rookery Rookery.Web Rookery.Check.RouterTests

def config : Config := { Rookery.Check.config with maxSessions := 2 }

def start : RookeryDb :=
  match (signUpTxn config "ann" storedOther false).run {} (fun i => Int64.ofNat i) 0 RookeryDb.empty with
  | .ok (_, db, _) => db
  | .error _ => RookeryDb.empty

def logIn : Http.Request :=
  webPost "login" [("name", "ann"), ("password", "longenough"),
    ("csrf", Auth.formToken settings.keys "")] none (arrived_ms := 3000 * 1000)

def routes : Service.Routes RookeryQuery RookeryTxn PasswordExt RookeryDb RookeryError Unit Unit where
  query q := q
  cmd c := c
  ext := runPasswordExtPure settings salt rfl

abbrev St := Service.State Nat RookeryDb Unit Nat Unit

instance : BEq St := instBEqOfDecidableEq

def app (requests : List Http.Request) (faults : Service.Faults := {}) :
    Service.App Nat RookeryDb RookeryError Unit Unit Nat Unit Empty where
  task i := match requests[i]? with
    | some request => routes.decide (Web.router config settings) (·.status) request
    | none => .done 0
  db := start
  todo := List.range requests.length
  outside := Service.silent Unit Unit
  now_ms := 3000 * 1000
  faults

def answered (s : St) (status : Nat) : Nat := (s.results.filter (·.2 == status)).length

def idle (s : St) : Bool := s.todo.isEmpty && s.tasks.isEmpty && s.lost.isEmpty

def sessions (s : St) : Nat := s.db.sessions.entries.length

def hash (s : St) : Option String := (s.db.members.get "ann").map (·.hash)

def claims (crashes : Nat) : List (Check.Property St) :=
  [ .always "a session is open only once the hash is stored at the present cost" fun s =>
      sessions s == 0 || hash s == some stored,
    .always "the sessions open are at most the log-ins let in, not answered, in flight or crashed" fun s =>
      sessions s ≤ answered s 303 + answered s 504 + s.tasks.length + (crashes - s.faults.crashes),
    .always "with every log-in answered, each one let in has its session" fun s =>
      !idle s || answered s 504 > 0 || s.results.length < 2 || sessions s == answered s 303 ]

def check (faults : Service.Faults := {}) (extra : List (Check.Property St) := []) :=
  Check.search (Service.model (app [logIn, logIn] faults)) (claims faults.crashes ++ extra) {} Service.Label.kind

def interleaved :=
  check {}
    [ .sometimes "a log-in checked against a hash stored again since is refused, and opens no session"
        fun s => idle s && answered s 303 == 1 && answered s 503 == 1 && sessions s == 1,
      .sometimes "a log-in that reads the hash after it was stored again is let in" fun s =>
        idle s && answered s 303 == 2 && sessions s == 2,
      .sometimes "both log-ins have read the older hash and neither has committed" fun s =>
        s.tasks.length == 2 && s.tasks.all (·.seen.length == 1) && hash s == some storedOther ]

def faulty :=
  check { crashes := 1, storeFails := 1, storeUnknowns := 1 }
    [ .sometimes "a log-in not answered opens its session late" fun s =>
        idle s && answered s 504 == 1 && sessions s == 2,
      .sometimes "a log-in crashes after its session is open" fun s =>
        idle s && s.results.length == 1 && sessions s == 2 ]

def results : List Testing.Result :=
  [ .check "rookery's log-in route, two at once: a stale check opens no session" interleaved
      (interleaved.renderModel (fun _ => "") reprStr),
    .check "rookery's log-in route, two at once, with a crash, a failed and an unanswered store call"
      faulty (faulty.renderModel (fun _ => "") reprStr) ]

end Rookery.Check.ServiceTests
