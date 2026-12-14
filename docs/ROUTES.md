# Routes

A `Http.Route α β` is one value that both matches requests and prints links: its method, a
path whose captures are an `α`, and query parameters read as a `β`. A link printed from a route
is matched by that route with the value it was printed from (`Http.Route.match?_link`), and two
values print two links (`Http.Route.link_injective`).

## Paths

A path is written as its URL reads. `"posts" /> p` puts a fixed segment before `p`, `p </ "edit"`
puts one after it, and a fixed segment adds nothing to the captures:

```lean
def home : Route Unit := .get .root
def about : Route Unit := .get (.seg "about")
def post : Route Slug := .get ("posts" /> .slug)
def uploaded : Route Int64 := .post ("files" /> .int64 </ "uploaded")
```

A capture is `.slug` (a clean segment), `.nat`, or `.int64`, each in its one canonical spelling
(`7`, not `007`), so one resource has one URL.

## Several captures

`p </> q` is one path after another, its captures paired. `Path.map` names them, as `Query.map`
names query parameters: a structure built from its own fields, and the projections back. The
handler reads `r.captures.post`, a link takes `{ user := 7, post := 42 }`, and a link given the
pair `(7, 42)` does not compile:

```lean
structure PostAt where
  user : Int64
  post : Int64

def userPost : Route PostAt :=
  .get <| ("users" /> .int64 </> "posts" /> .int64).map
    (fun (user, post) => { user, post }) (fun r => (r.user, r.post))

#eval userPost.link { user := 7, post := 42 }  -- "/users/7/posts/42"
```

`Path.map` asks that reading back what it printed gives the same value
(`toB (fromB b) = b`); for a structure built from its own fields that holds by `rfl`, and it is
discharged for you. Write the names once, in the order the URL has them, in `fun (user, post)`.

## Query parameters and mounting

`(Route.get p).params q` adds query parameters (`Query.optInt64 "after"`, `Query.both`,
`Query.map`). `Route.under segs r` moves a route under a sub-router's prefix and keeps its links
(`Http.Route.under_link`). `Route.catchAllGet p` captures every remaining segment.
