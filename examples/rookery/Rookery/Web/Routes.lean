import Rookery.Domain

/-! # Rookery's routes: the browser's pages and forms, and those the API serves under `/api` -/

namespace Rookery.Web

open Lanes Lanes.Http

namespace Routes

/-- Where a page of a feed starts, in the query string: `?before_s=…&before_id=…`, the
`TimelineCursor` the API answers with as `next_cursor`. -/
def cursorQuery : Query (Option TimelineCursor) :=
  (Query.both (Query.optInt64 "before_s") (Query.optInt64 "before_id")).map
    (fun | (some before_s, some before_id) => some { before_s, before_id } | _ => none)
    (fun | some c => (some c.before_s, some c.before_id) | none => (none, none))

/-- The home page: the log-in page to no one, the timeline to a member. -/
def home : Route Unit (Option TimelineCursor) := (Route.get .root).params cursorQuery
/-- The log-in and sign-up page. -/
def login : Route Unit := .get (.seg "login")
/-- Log in. -/
def logIn : Route Unit := .post (.seg "login")
/-- Sign up. -/
def signUp : Route Unit := .post (.seg "signup")
/-- Log out of this session. -/
def logOut : Route Unit := .post (.seg "logout")
/-- Make a new API token, which ends every earlier one. -/
def token : Route Unit := .post (.seg "token")
/-- Post. -/
def post : Route Unit := .post (.seg "post")
/-- Delete one's own post. -/
def delete : Route Unit := .post (.seg "delete")
/-- Follow a member. -/
def follow : Route Unit := .post (.seg "follow")
/-- Stop following a member. -/
def unfollow : Route Unit := .post (.seg "unfollow")
/-- A member's profile and posts, a page at a time: `/u/<name>`. A segment that is no name
matches no route, so it is answered `404` before a handler runs. -/
def profile : Route Name (Option TimelineCursor) :=
  (Route.get ("u" /> Path.slug.refine Name.ofSlug? Name.slug Name.ofSlug?_slug
    Name.slug_of_ofSlug?)).params cursorQuery
/-- A bot's timeline, a page at a time: the API's alone. -/
def timeline : Route Unit (Option TimelineCursor) :=
  (Route.get (.seg "timeline")).params cursorQuery

/-- The prefix the API is served under: `/api`. -/
def apiPrefix : List String := ["api"]

/-- A route of the API as a client sends it, under `/api`. The API's sub-router serves some of the
routes above under that prefix (`apiSubRouter`), so each is written once. -/
def api {α β : Type} (r : Route α β) : Route α β := r.under apiPrefix

end Routes

end Rookery.Web
