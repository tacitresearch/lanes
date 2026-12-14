import Lanes.Check
import Shelf.Web

/-! The shelf as `Check.Service.model` runs it, and the properties its model check searches.
The proofs and the tests both import it; `Main` does not. -/

namespace Shelf

open Lanes Lanes.Db Lanes.Check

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

/-- The shelf as `Check.Service.model` runs it: each request is a task of what `router` decides,
answered with the response's status. The outside takes every call and may give it any of
`answers`, the right kind or not, or none (`Service.Faults.callUnknowns`). -/
def service (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config)
    (requests : List Http.Request) (answers : List Head) (faults : Service.Faults := {}) :
    Service.Setup Http.Request ShelfDb ShelfError Unit Head Nat Unit Empty where
  task := (routes config).decide (router config s signIn) (·.status)
  db := ShelfDb.empty
  todo := requests
  outside := Model.Rpc.Server.any _ _
  answers _ _ := answers
  faults

abbrev State := Service.State Http.Request ShelfDb Head Nat Unit

/-- What every run keeps, and what some run reaches. -/
def properties : List (Check.Property State) :=
  [ oneOwner.always (·.db),
    .sometimes "a file is listed" fun s => s.db.uploads.rows.any (·.state matches .stored _),
    .sometimes "a write is refused" fun s => s.results.any (·.2 == 403),
    .sometimes "whether the store holds a file is not known" fun s => s.results.any (·.2 == 504) ]

end Shelf
