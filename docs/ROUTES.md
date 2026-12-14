# Routes

A `Http.Route α β` is one value that both matches requests and prints links: its method, a
path whose captures are an `α`, and query parameters read as a `β`. A link printed from a route
is matched by that route with the value it was printed from (`Http.Route.match?_link`), and two
different values print two different links (`Http.Route.link_injective`).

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

`Path.map` asks that `toB` and `fromB` be inverse, both ways. Reading back what a link printed gives
its value, and no capture is dropped, so a value has one URL
(`Http.Path.map_parse_eq_some`). For a structure built from its own fields both hold by `rfl`
and are discharged for you; a map that drops a capture does not compile.

What is not checked is which capture is which field. The binder `fun (user, post)` names the
captures in the order the URL has them, and the projections `(r.user, r.post)` must follow the
same order. Written `fun (post, user)` with `(r.post, r.user)`, both laws still hold by `rfl` and
the route reads the user's id as the post's. Two captures of different types cannot be swapped
there, since the structure would not build, but two captures of one type, such as two `Int64`
ids, are not protected. Once the route is right, a caller cannot swap them: a link and a handler
use the field names.

## Query parameters and mounting

`(Route.get p).params q` adds query parameters (`Query.optInt64 "after"`, `Query.both`,
`Query.map`). `Route.under segs r` moves a route under a sub-router's prefix and keeps its links
(`Http.Route.under_link`). `Route.catchAllGet p` captures every remaining segment.
