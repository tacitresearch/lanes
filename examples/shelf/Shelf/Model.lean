import Lanes.Check
import Shelf.Web

/-! The shelf as `Check.Service.model` runs it, and the properties its model check searches.
The proofs and the tests both import it; `Main` does not. -/

namespace Shelf

open Lanes Lanes.Db Lanes.Check Web

/-- The router's commands as the store runs them. Its calls reach one outside, which answers
each, whatever it asked, with what a store says of a file (`Head`) or not at all: a sign-in's
call so answered is not answered. -/
def routes (config : Config) :
    Service.Routes ShelfDb ShelfError ShelfCmd Unit Head ShelfCall ShelfReply where
  cmd c := (cmdHandler config).run c
  liftCall _ := ()
  projectReply
    | .answer head => .answer (.head head)
    | .unknown => .unknown

/-- A request as a task: what `Web.router` decides for it, answered as `observe` reads the
response. -/
def route {R : Type} (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config)
    (observe : Http.Response → R) (request : Http.Request) :
    Workflow ShelfDb ShelfError Unit Head R :=
  (routes config).decide (router config s signIn) observe request

/-- What the model runs: a request, or a prune of the pending uploads begun before `cutoff_ms`,
as `writes`' prune task runs it. -/
inductive Task where
  | request (request : Http.Request)
  | prune (cutoff_ms : Int64)
  deriving DecidableEq, Hashable, Repr

/-- How many uploads a prune took off: `0` when it did not commit. -/
def pruned : Db.Outcome ShelfError Nat → Nat
  | .ok n => n
  | _ => 0

/-- A task as the model runs it: a request through `route`, answered with its status; a prune,
answered with how many uploads it took off (`pruned`). -/
def Task.run (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config) :
    Task → Workflow ShelfDb ShelfError Unit Head Nat
  | .request r => route config s signIn (·.status) r
  | .prune cutoff_ms => .txn (prunePending cutoff_ms) fun o => .done (pruned o)

/-- The shelf as `Check.Service.model` runs it: each of `tasks` from the empty database, under
`faults`. The outside takes every call and may give it any of `answers`, the right kind or not,
or none (`Service.Faults.callUnknowns`). -/
def service (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config)
    (tasks : List Task) (answers : List Head) (faults : Service.Faults := {}) :
    Service.Setup Task ShelfDb ShelfError Unit Head Nat Unit Empty where
  task := Task.run config s signIn
  db := ShelfDb.empty
  todo := tasks
  outside := Model.Rpc.Server.any _ _
  answers _ _ := answers
  faults

/-- A state of `service`'s runs. -/
abbrev State := Service.State Task ShelfDb Head Nat Unit

/-- What the model check searches for: `shelfInv` in every state, and states where a file is
listed, a write is refused, the store's answer is not known and a pending upload is pruned, so
that the search is seen to reach each. -/
def properties (config : Config) : List (Check.Property State) :=
  [ (shelfInv config).always (·.db),
    .sometimes "a file is listed" fun s => s.db.uploads.rows.any (·.state matches .stored _),
    .sometimes "a write is refused" fun s => s.results.any (·.2 == 403),
    .sometimes "whether the store holds a file is not known" fun s => s.results.any (·.2 == 504),
    .sometimes "a pending upload is pruned" fun s =>
      s.results.any fun (t, n) => (t matches .prune _) && 0 < n ]

end Shelf
