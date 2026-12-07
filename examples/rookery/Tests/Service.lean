import Lanes.Check
import Lanes.Testing
import Proofs.Service
import Tests.Web

/-!
# Rookery's routes between their steps (`Check.Service.model`)

Requests run here as `Web.router` decides them, every way their steps interleave. `POST /login`
reads the stored hash, checks the password off the loop, then opens a session in a transaction:
of two log-ins of an account whose hash has an older cost, the first to commit stores the hash
again, which makes the other's check stale. Posts, a sign-up, a follow and failed log-ins keep
`Valid` at its bounds.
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

abbrev St := Service.State Nat RookeryDb Unit Nat Unit

instance : BEq St := instBEqOfDecidableEq

def app (db : RookeryDb) (now_ms : Nat) (requests : List Http.Request) (faults : Service.Faults) :
    Service.App Nat RookeryDb RookeryError Unit Unit Nat Unit Empty where
  task i := match requests[i]? with
    | some request => route config settings (runPasswordExt settings salt rfl) (·.status) request
    | none => .done 0
  db
  todo := List.range requests.length
  outside := Service.silent Unit Unit
  now_ms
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
  Check.search (Service.model (app start (3000 * 1000) [logIn, logIn] faults))
    (claims faults.crashes ++ extra) {} Service.Label.kind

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

/-! ## `Valid` at its bounds -/

def now_ms : Nat := 1500 * 1000

def asAnn (path : String) (fields : List (String × String)) : Http.Request :=
  webPost path (fields ++ [("csrf", Auth.formToken settings.keys (sessionOf ann 7))])
    (some (cookieOf ann 7)) (arrived_ms := now_ms)

def anonymous (path : String) (fields : List (String × String)) : Http.Request :=
  webPost path (fields ++ [("csrf", Auth.formToken settings.keys "")]) none (arrived_ms := now_ms)

def valid : Check.Property St :=
  .always "no window or account is over its bound, and every post and follow names members"
    fun s => decide (Valid config s.db)

def faults : Service.Faults := { crashes := 1, storeFails := 1, storeUnknowns := 1 }

def posts :=
  Check.search
    (Service.model (app seededDb now_ms
      [asAnn "post" [("body", "one")], asAnn "post" [("body", "two")], asAnn "post" [("body", "three")]]
      faults))
    [ valid,
      .sometimes "the window is full, and a third post was refused" fun s =>
        idle s && answered s 303 == 3 && s.db.posts.entries.length == 2
          && (s.db.windows.get "ann").map (·.count) == some 2 ]
    {} Service.Label.kind

def follow :=
  Check.search
    (Service.model (app seededDb now_ms
      [anonymous "signup" [("name", "bob"), ("password", "bob password")],
        asAnn "follow" [("name", "bob")]]
      faults))
    [ valid,
      .sometimes "ann follows bob, signed up beside her" fun s =>
        (s.db.follows.get ("ann", "bob")).isSome,
      .sometimes "a follow before the sign-up finds no account" fun s =>
        idle s && (s.db.members.get "bob").isSome && s.db.follows.entries.isEmpty ]
    {} Service.Label.kind

def failed :=
  Check.search
    (Service.model (app seededDb now_ms
      [anonymous "login" [("name", "ann"), ("password", "not the one")],
        anonymous "login" [("name", "ann"), ("password", "nor this one")]]
      faults))
    [ valid,
      .sometimes "ann's failed log-ins are at the bound, and she is locked out" fun s =>
        (s.db.failures.get "ann").any fun r => r.locked && r.failures == 2 ]
    {} Service.Label.kind

def results : List Testing.Result :=
  [ .check "rookery's log-in route, two at once: a stale check opens no session" interleaved
      (interleaved.renderModel (fun _ => "") reprStr),
    .check "rookery's log-in route, two at once, with a crash, a failed and an unanswered store call"
      faulty (faulty.renderModel (fun _ => "") reprStr),
    .check "rookery's post route, three at once at a window of two, with faults: Valid" posts
      (posts.renderModel (fun _ => "") reprStr),
    .check "rookery's sign-up beside a follow of the account, with faults: Valid" follow
      (follow.renderModel (fun _ => "") reprStr),
    .check "rookery's log-in route, two failed at a bound of two, with faults: Valid" failed
      (failed.renderModel (fun _ => "") reprStr) ]

end Rookery.Check.ServiceTests
