# Live routes

A live route is a route whose page stays current. The server tells a client that what the
route read may have changed, and the client fetches the route again (or dispatches a
`lanes:changed` event for HTMX). The server pushes no data of its own: a refetch goes through
the same `Router` endpoint, session check, and encoding as the first fetch.

The API: `HandlerM.live` and the `<Live>` component in
[`Lanes.Web.Http.Router.RouteM`](https://tacitresearch.github.io/lanes/Lanes/Web/Http/Router/RouteM.html).

The server tells clients over Server-Sent Events. Nothing in a live route runs over a WebSocket.

## Live routes or WebSocket routes

Lanes has two ways to keep a client current, and an application may use both on the same table:

| | Live route (`HandlerM.live` in a read) | WebSocket route (`Http.Endpoint.ws`) |
| --- | --- | --- |
| What the server sends | That the route may have changed; the client fetches it again | The data itself, as text or binary messages |
| What the client sends | Nothing on the stream; writes are ordinary requests | Messages, each handled by `onMessage`, which writes only through the application's commands |
| State on the server | None: a subscription is a signed token the client holds | A cursor per open socket, in memory, lost with the connection |
| Evidence (`TRUST.md`) | Proved and model-checked with crashes, lost announcements and several instances | The session's frames and bounds and the route's checks are proved; its serving is tested |

Use a live route for a page that should stay current. Use a WebSocket route when the client must
be sent each change rather than fetch again, or sends many small messages. "WebSocket routes",
at the end of this page, describes them; the rest is about live routes.

## What a subscriber is promised

A subscriber is a page that shows a live route. `Check.Service.Live.model`
(`Lanes/Check/ServiceLive.lean`) is the service with its live routes, and states the promise:

- **At a version.** What a subscriber shows is what its route answers on the database the store
  held at the version shown (`Service.Live.Honest`).
- **Never back.** The version a subscriber shows never goes back (`Service.Live.shown_forward`).
- **In time.** A subscriber behind a commit that changed what its watch reads is in time shown an
  answer at a version that saw the commit, or stops watching (`Service.Live.catchesUp`). This
  holds of runs weakly fair to the service's tasks, to each instance hearing and telling, and to
  each subscriber sending its watch and pulling.

At each limit and fault:

- **The store fails or does not answer a fetch.** The response is not rendered: the subscriber
  keeps what it shows and fetches again. A write not answered that commits late is announced when
  it commits.
- **A crash between a commit and its announcement.** There is none to lose: the announcement is
  part of the commit ("On PostgreSQL"). An instance that starts again holds no watch and hears
  `lost`; its subscribers' streams end, and each opens a stream, watches and fetches again.
- **A store in one process starts again.** On SQLite and in memory the store is the process's,
  and a version is the boot's base (`HeardRing.base`) plus its commits since. Each boot begins
  past the versions of earlier ones: on SQLite at the greater of the file's last boot number
  plus one and the clock's milliseconds (`Sqlite.Store.boot`), in memory at the clock's, times
  `HeardRing.span`. A subscriber that shows a version of an earlier boot, of the file or of a
  store it replaced, takes the new boot's answers (`LanesTests/LiveRestart.lean`). Two processes
  serving one SQLite file at once are not one store: each counts only its own commits.
- **A subscriber cut off.** Its instance lets go of its watches. It opens a stream again and
  watches under the version it shows, so a commit it missed marks its watch at once
  (`Db.Live.missed`), and it fetches again.
- **An announcement lost.** A listener that fell behind hears `lost`, and every watch of its
  instance is told (`resync`). One lost with nothing to say so is told only by a re-check
  ("Timing"), which no fair run owes: without one the subscriber stays behind.
- **A commit heard late.** An instance does not keep a watch's version. A watch made at a version
  that saw a commit its instance has not yet heard is told when the instance hears it, if the
  commit wrote what the watch reads: a refetch that finds nothing new, within
  `Reader.Config.poll_ms` of the commit on PostgreSQL.
- **Several instances.** Each hears the store's announcements itself, through the database, so a
  subscriber is told by its own instance of a write any instance made.

`TRUST.md` ("The checker", "Chat") says which of these are proved and which model-checked.

## The pieces

- `Db.Live` (`Lanes/Db/Live.lean`) is the pure indexed machine of an instance's watches,
  model-checked alone in `LanesTests/LiveWatch.lean` and with the service in
  `Check.Service.Live.model`.
- A store answers a live query (`HandlerM.live`'s `watch` step, via `Db.Driver.watchQuery`)
  with the version it read at and the spans it read (`Sql.Op.spans`), and announces each commit's
  changes to the declared `liveTables` (`Db.Announcements`).
- `Lanes/Web/IO/Live.lean` (backed by pure `Lanes/Web/LiveState.lean`) runs the live machine
  beside `Http.Site.serve`, which starts it when `Live.Options.keys` (`RouterOptions.live`) and
  `RouterOptions.announcements` are configured.
- `Lanes/Web/Http/LiveWire.lean` holds the wire format of versions, spans, encrypted tokens, and
  `POST /_lanes/live` subscription handles, paths, headers, and bounds.
- `Lanes/Web/IO/live.js` is the browser's client, served at `/_lanes/live.js` with SHA-256 ETag.

## Declaring one

```lean
-- In Schema.lean: mark tables that announce commits with `live table`
lanes_data structure Count where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson
  live table counts key name

-- In Web.lean: run a live query in a read endpoint, and mark the region it shows
def home (request : Http.Request) : Http.ReadHandlerM CounterDb CounterError Http.Response :=
  Http.HandlerM.liveTotal request readCount fun c live =>
    let view := CounterView c.value
    return .html (Page <Live of={live} id={countId}>{view}</Live>).document

.read "home" Routes.home .anon fun r => home r.request
```

- Declaring `live table <name> key <cols>` (or `unlogged live table ...`) in `lanes_data` sets
  `Table.live = true` in the generated `Schema`, automatically populating `App.Config.liveTables`
  (`Db.Sql.Schema.liveTables`).
- A page becomes live by calling `HandlerM.live request q k` (or `HandlerM.liveTotal`, for a
  query of `QueryM S Empty` that cannot abort, with no abort to match) in a read handler. It
  attaches the minted `LiveToken` headers (`lanes-live`, `lanes-version`, `lanes-rewatch`) to its
  response, and its store fault the endpoint answers `503`/`504`.
- `k` is handed `Except E (β × LiveToken)`: the rows with the page's handle (the route to fetch
  again, which is `request.target`, the request's own path and query string, and the token and
  version to watch it by), or the application's abort, which has no handle. `liveTotal`'s `k`
  takes the rows and the handle. The page marks its region with the handle, `<Live of={live} id={regionId}>…</Live>` (an `Html.Id`, `docs/FORMS.md`), the one
  way to write the attribute. See "A live region" below.
- `Live.Options.keys` are `Auth.Signer`s, a key under an id: the first encrypts and
  authenticates new tokens, and a token is decrypted and verified with the key of the id it names.
  `Site.serve` enables `/_lanes/live` only when both `keys` and `announcements` are
  present.
- `App.run` takes the key from `LANES_LIVE_KEY` (at least 32 bytes of text, or it refuses to
  start), or from the keys the app's `App.Config.options` gives, and on PostgreSQL with
  `liveTables` watched refuses to start with neither (`docs/DEPLOY.md`, "Live routes need one key on every instance").
- A live query runs directly on the core's loop like any other read: the router dispatches each
  request on the core, and the query runs on the core's `Driver` with its token encrypted
  there. `/_lanes/live.js` is answered inline on the core too.

## A live region

A live region is one element of a page that stays current. It is the page's own: what refreshes
it is the page fetched again, by the same handler and the same query.

```lean
Http.HandlerM.liveTotal request readCount fun c live =>
  return .html (Page <Live of={live} id={countId}>{CounterView c.value}</Live>).document
```

- **One route.** The handle's route is `request.target`, so the token's route, the URL the
  client fetches and the handler that answers it cannot disagree: there is no second route to
  name, and no fragment endpoint to keep in step with the page.
- **A `GET` of this router.** `HandlerM.live` is a step of a read handler (`ReadHandlerM`, with no
  commands), and a read serves `GET` and `HEAD` only (`Endpoint.read`), so there the route is one
  the client can fetch. A write handler of an application with commands cannot call it; one of an
  application with none has the same type, and must not, since the target of a `POST` is no page.
- **A form posted without htmx** (no script, or htmx not loaded yet) is answered by a write, so
  what it is answered is not live. Answer it with a redirect to the page where it can be: `chat`'s
  line said is `303` to `/`. Its refused line, answered `422` with the form's errors, is not live.
- **The query string is kept.** A page of older posts (`/?before_s=…&before_id=…`) refreshes
  as that page, not as the first.
- **The script is placed with the region.** `<Live>` renders the element, then
  `<script src="/_lanes/live.js" defer>`; a page with several regions loads it once.
- **One live query a page.** The page's response carries one token. A page that shows two live
  things reads them in one query (`DbM.both`).
- The refetch returns the whole page; `live.js` takes the region out of it by `id`.

## A live route's response

The response to a live query carries up to three headers:

| Header | Value |
| --- | --- |
| `lanes-version` | the version it read at, `xmin:xmax:xip,…` |
| `lanes-live` | the encrypted watch token |
| `lanes-rewatch` | `1` or `0` (when `lanes-watching` was sent) |

- The token holds the route as fetched, the version, and the spans read, encrypted and
  authenticated with `Auth.box` (ChaCha20-Poly1305 AEAD) under the server's first key for
  `token_s` (a day). For `POST /_lanes/live` subscriptions, watch tokens may be up to
  `subToken_max` (16,384 bytes) before coarsening to table-level ranges (`Live.coarsen`); URL-sized
  tokens use `token_max` (480 bytes). Only if even the coarsened token passes the budget is no
  token given, in which case the client stops watching the route.
- A client fetching the route again sends the token it watches it under in `lanes-watching`.
  `lanes-rewatch` is `0` when that token is of the same route and its spans cover what the
  response read, so the subscription need not be updated; else `1`.
- A span covers a key that it holds or whose cells its conditions admit, and a range whose every
  condition is one of its own. Then every commit that touches what the response read touches
  the watch (`Lanes.Http.Live.covered_touches`). A range whose bounds moved is watched again.
- A request's session is what `Live.Options.sessionOf` (`Request → Option String`) finds, else
  the session cookie one of the router's sub-routers' auth schemes verifies (`Router.sessionOf`,
  the first that finds one); the server combines the two (`Router.liveOptions`), so an app with a
  cookie scheme binds its tokens with no wiring. A bearer header or no credential has no session.
  Where two sub-routers' cookie schemes both find a session in one request, it is the first's,
  whichever served the page; an app with two such schemes gives `sessionOf` to choose.
  When there is one, the caller's session identity is
  bound as AEAD associated data so a leaked token cannot be replayed by another session. Open
  streams re-check both the stateless `sessionOf` identity and token expiry on each pull, and when
  `Http.Router.liveCheckSession` is configured, background polling checks DB-backed session
  revocation via a pure `QueryM` query only for `some session` slots and skips `none` (emitting
  `expired` immediately on revocation). On public routes where `sessionOf` returns `none`, the
  token is a bearer credential until it expires, though its payload remains encrypted.

## Stateless subscriptions and the SSE stream

Watch tokens stay **off the URL**. Clients negotiate subscriptions over `POST /_lanes/live` (JSON
actions `create`, `upsert`, `remove`, `close`, body bounded by `subBody_max`, 256 KiB) and stream
Server-Sent Events over `GET /_lanes/live?sub=<handle>`:

- `POST /_lanes/live` validates every watch token (up to `subWatches_max` = 64 watches per
  subscription), registers the handle in the instance's `StreamTable`, and returns an `HttpOnly`,
  `SameSite=Lax`, `Path=/_lanes/live`-scoped encrypted cookie (`__lanes_live`) containing the
  `StatelessSub` snapshot.
- Because the cookie is strictly scoped to `Path=/_lanes/live` and encrypted under the shared
  `Auth.Keys`, **any replica behind a load balancer** receiving `GET /_lanes/live?sub=<handle>`
  transparently hydrates the watches from the `__lanes_live` cookie with zero shared RAM and zero
  sticky-session requirement. An in-place `POST /_lanes/live` (`upsert` or `remove`) landing on a
  replica that does not hold the open SSE stream answers `404` so `live.js` immediately drops the
  old stream and re-subscribes (`create` + `GET`) with the updated watch set.
- Missing, forged, expired, or session-mismatched handles/tokens fail closed with `403` on `POST`
  or a single `denied` event on `GET`.
- When a commit touches a watch, the live machine wakes the stream's owning core loop immediately
  via `Shared.wakeStream` for push-on-notify SSE delivery.
- Each event's id is `conn:n`, the connection and the event's number on it.

| Event | Data | The client |
| --- | --- | --- |
| `watching` | the number of watches | fetches nothing: a route that changed while the stream was down is told `changed`; starts each route's share backoff over |
| `changed` | the watch ids, separated by spaces | dispatches `lanes:changed` and refetches those routes (unless handled by HTMX/listener) |
| `resync` | `all` | refetches every watched route |
| `refused` | watch ids | refetches those routes and stops watching them until the page reloads |
| `share` | watch ids | over the client's share of watches: keeps their tokens and sends them again, each route backing off from 500 ms to 30 s until a change or resync told for it, or a new stream |
| `denied` | why | drops tokens, refetches routes, and re-subscribes |
| `expired` | redirect URL or reason | closes stream, dispatches cancelable `lanes:expired`, and reloads/redirects |
| `full`, `busy` | `conns_max`, `conns_per_session_max` or `conns_per_peer_max`; `inbox_max` or `handle` | retries subscription with exponential backoff |

- A stream not pulled for `lease_ms` (30 s) expires and releases its watches. When a client
  disconnects, `Shell.disconnect` lets go of its stream at once, handle and all, and the live
  machine is told it is gone, once (`Http.Live.StreamTable.claim`). An `upsert` or `remove` on
  that handle is then answered `404`. On that, or on a stream that ends, `live.js` subscribes again
  with the tokens its routes hold and fetches nothing: a watch whose token is older than a commit
  that touched what it read is told `changed` at once (`Db.Live.missed`), so only the routes that
  changed meanwhile are fetched again.
- **Each client's share.** One client holds at most a share of the streams and watches on an
  instance (`Db.Live.Config`), so no one client fills `conns_max` or `watches_max` and stops live
  updates for everyone else (`Lanes.Db.Live.opened_of_room`, `Lanes.Db.Live.watch_of_room`). A
  client is its session, where the server finds one (`Router.liveOptions`), held to
  `conns_per_session_max` (16) streams and `watches_per_session_max` (256) watches; else the
  address the request came from, read through the router's trusted proxies (`Router.proxy`, none by
  default; an IPv6 address counts by its `/64`, an IPv4-mapped one as IPv4), held to the larger
  `conns_per_peer_max` (64) and `watches_per_peer_max` (1024), since clients behind one NAT share
  an address. A request that says it was passed on (`X-Forwarded-For`, `Forwarded`, `X-Real-IP`
  or `Via`) by a peer the router does not list is counted by that peer's own address: the
  forwarding headers are not believed, so a client cannot escape its share by sending them. Behind
  a proxy or CDN left out of `Router.proxy`, every client so shares the proxy's address and one
  share; the server warns once, naming `TrustedProxyConfig.trustedCidrs` (`Router.proxy`), and
  warns once more when a stream counted by its peer's own address, the peer on the host or a
  private network, is refused at `conns_per_peer_max`: a proxy there that sends no
  `X-Forwarded-For` has every client share its address. A listed proxy must set the header,
  appending the address it was reached from: one that passes on the client's own lets the client
  choose its address (`docs/DEPLOY.md`). Only a request with no known address is of no known client
  (`Db.Live.Client.unknown`), which only `conns_max` and `watches_max` hold.
- One past a share: a `create` is answered `429` with
  `{"code":"limit","message":"conns_per_session_max"}` (or `conns_per_peer_max`), a stream opened
  from the cookie ends with `full` naming the limit (`Db.Live.Limit`), and a watch past the
  client's watch share is answered `share`. The client backs off and tries again, and is let in
  when one of its own streams or watches ends. A new stream is refused rather than the client's
  oldest dropped, so clients that share an address cannot take each other's streams. A client's
  streams are counted until the live machine is told they are gone
  (`StreamTable.accounted`), so the machine never refuses a stream the server let in.
  `TRUST.md` has what is left: shares are per instance, and a crowd of clients still fills the
  instance.
- What waits for a pull is kept once per kind and per route, and a pull sends one event: a
  connection refused ends the rest, `resync` covers what changed, and a refusal covers the changes
  of the routes it names, which it stops; a `share` stops nothing, so their changes wait for the
  next pull. What a pull does not send waits for the next
  (`Lanes.Http.Live.next_changed`, `Lanes.Http.Live.next_refused`, `Lanes.Http.Live.next_share`).
- **HTTP/1.1 connection limit:** Lanes serves HTTP/1.1 only, and each open browser tab with live
  routes holds one `EventSource` SSE connection. Browsers limit HTTP/1.1 connections per origin to
  6, so opening 6 tabs directly against a Lanes server starves regular fetches and navigations in
  that origin. In production, terminate HTTP/2 at a load balancer or reverse proxy in front of
  Lanes (`docs/DEPLOY.md`) so the browser multiplexes SSE streams and fetches over one HTTP/2
  connection.

## The client's rules

`lanesLive.watch(url, render, initial)` fetches `url`, calls `render(body, response)` with each
response it takes, and fetches again when told. `lanesLive.unwatch(url)` stops and sends a
`remove` update to the active subscription handle without reconnecting the SSE stream. Passing
`initial` (`{ token, version }`) hydrates a server-rendered snapshot already on screen: the client
subscribes immediately without an initial fetch, and a reconnect fetches nothing either.

- It never takes a response whose version is older than the one it shows (`Version.atLeast`).
- When a response says `lanes-rewatch: 1`, it sends an in-place `upsert` to `POST /_lanes/live`
  rather than tearing down the SSE connection (dropping the old stream and re-subscribing with the
  updated watch set if a replica that does not hold the stream answers `404`).
- A response with no token stops the route's watch and removes it from the subscription.
- A `503`, `504`, or network error is not rendered: the client keeps what it shows and retries the
  route with exponential backoff (500 ms up to 30 s).
- A `401`, redirected response (`res.redirected`), or `hx-redirect` triggers `lanes:expired` (and
  navigates/reloads unless canceled); other non-2xx responses drop the route's token without
  overwriting the DOM.
- An element with `data-lanes-live="<url>"` (emitted by `<Live>`) is watched automatically
  on page load, with `data-lanes-token` and `data-lanes-version` for SSR hydration. Binding again
  (`lanesLive.bind`) skips an element already watched, a page that loads the script more than
  once runs it once (a later copy binds the regions that came since), and a region htmx swaps in
  is bound on `htmx:load`. Several regions of one page share its route and one fetch of it, each
  morphed from its own `id`; one bound later, to a route whose token was lost or refused, brings
  its own token and is watched again. A `MutationObserver` unwatches elements removed from the
  DOM; one moved (removed and added back) stays watched.
- **HTMX composition (`lanes:changed`):** Before refetching a changed `data-lanes-live` element,
  `live.js` dispatches a bubbling, cancelable `lanes:changed` `CustomEvent` (`detail: { path, id }`).
  Elements declaring `hx-trigger="lanes:changed"` or `data-lanes-event-only` (or calling
  `event.preventDefault()`) are left to HTMX and not rendered by `live.js`; each element decides
  for itself, and the route is fetched when any other element of it takes the built-in render.
  The route of a `<Live>` region is its whole page, so such an element also needs
  `hx-select="#<id>"` for htmx to take the region out of it.
- Otherwise, for `text/html` responses (written and escaped by the server), `live.js` finds the
  element of the region's `id` in the page it fetched and morphs its children into the region in
  place (`lanesLive.morph`, preserving focused inputs, open `<details>`/`<dialog>`, and elements
  keyed by `id`), calls `window.htmx.process(el)` when present, and dispatches a bubbling
  `lanes:updated` `CustomEvent`. A whole page (`<!doctype` or `<html`) that no longer has the
  region (its session ended, say) is another page now: it triggers `lanes:expired` and is loaded
  in full unless canceled. A response that is not a whole page is a fragment, which the element
  takes whole.

These rules are model-checked in `LanesTests/LiveWatch.lean`, unit-tested in Node
(`scripts/test_live_js.py`), and verified end-to-end across two PostgreSQL-backed Lanes instances
in real Chromium (`scripts/live_browser_test.py`).

An application's tests subscribe as `live.js` does with `Testing.Live.subscribe` (the tokens of
the routes a page watches, from the page's origin), and read the stream, on the same server or
another sharing the live key, with `Testing.Live.Sub.events`, or with `Testing.Live.Sub.watch`,
which runs a write once the stream is watching and reads until it says `changed`.

## Timing

- A tick, every `tick_ms` (50) plus up to `jitter_ms` (25), flushes any remaining marked watches;
  commits arriving on the live machine flush immediately and wake owning core loops via
  `Shared.wakeStream`.
- A re-check, every `recheck_ms` (30 s), marks the `Config.recheck_max` (16) watches told least
  recently, whether or not anything changed. Every watch is told within `Config.interval`
  re-checks, whatever the store announced. A re-check the runner's full inbox cannot take is
  sent again at the next tick.
- Re-checks are a safety net for an announcement lost silently. On PostgreSQL none is lost
  silently: a reader that missed rows tells `lost` ("On PostgreSQL"). So `recheck_ms` trades the
  staleness after a store's silent loss, about `interval` re-checks, against refetches that find
  nothing new:
  - with 16 watches or fewer, each client refetches each route every `recheck_ms`;
  - at `watches_max` (10,000), each watch is re-checked every 625 re-checks, about 5 hours at
    30 s, and the instance answers about one refetch every 2 s for them.
- On PostgreSQL, a change reaches an instance within `Reader.Config.poll_ms` (50 ms) of commit and
  is pushed to subscribed clients immediately on wake.

## On PostgreSQL

A write never waits for another write to announce. `NOTIFY` would: PostgreSQL holds one lock from
a `NOTIFY` until its transaction has committed, so the commits that notify run one at a time.

- A write whose changes touch a live table inserts one row of `lanes_announced` before `COMMIT`:
  its transaction id (`pg_current_xact_id()`) and its changes (`Live.announcement`). The row is
  there exactly when the write commits.
- Each instance reads the table every `Reader.Config.poll_ms` (50 ms) in one statement: the snapshot
  now, and the rows its last snapshot did not see and this one does (`Live.Reader.read`). It
  tells their changes as one commit, which every version at least the new snapshot sees.
- A read at its start, a read that finishes more than half of `keep_ms` (10 s) after the previous
  read began, a read finding more than `rows_max` (4,096) rows, or a read with a row that does not
  decode tells `lost` at its snapshot. When the serialized changes of a read exceed `told_max`
  (65,536 bytes), it coarsens them to table-level changes.
- Each reader deletes the rows seen by a marked snapshot whose read finished at least `keep_ms`
  before the current read began. A reader whose last read began less than half of `keep_ms` before
  its next read finishes saw them all, since a later snapshot sees what an earlier one saw. To keep
  `lanes_announced` bounded even when no listener runs, writers also prune excess rows past
  `announced_max` (16,384) every `pruneEvery announced_max` (4,096) committed writes to live tables
  of an instance, with one such prune in flight an instance whatever its cores
  (`Live.Pruner`), so its walk past the newest `announced_max` rows costs a write a constant share.
- Both prunes skip the rows another prune holds (`FOR UPDATE SKIP LOCKED`), so the prunes of
  several cores, readers, and instances never wait on each other or deadlock. A row skipped stays
  for a later prune; keeping a row loses nothing (`Live.pruneExcessModel_keeps_held`). Writers
  never read `lanes_announced`, so its rows take no `SERIALIZABLE` predicate lock and an
  announcement adds no read-write dependency between writers of different rows.
- A read is bounded in bytes: at most `rows_max` (4,096) rows of at most `changes_max` (7,900)
  bytes each, and at most `told_max` (65,536) bytes of serialized changes told before coarsening
  to table names.
- `Postgres.Database.prepareSchema` creates `lanes_announced` when `liveTables` is non-empty, so
  the database role needs `CREATE` on the schema once (as for `lanes_migrations`), plus `INSERT`,
  `SELECT`, and `DELETE` on `lanes_announced`. Instances need no `LISTEN` connection: each polls
  the table through its database's runner (`Postgres.Database.listen`).

## WebSocket routes

A WebSocket route is one endpoint of a router, `Http.Endpoint.ws`, on a `GET` route. It goes
through the same `Router.decide` as every other endpoint: the same rate limits, the same `Access`
check, and commands allowed by the same rule. No example application has one: their pages stay
current on live routes. The route shown here is `feedRouter` in `LanesTests/WebSocket.lean`, which
`lake test` builds and runs in `Http.Loopback` and on a live server.

It has three parts and a cursor type of the application's choosing, kept per socket in memory:

- `onConnect` runs once, read-only, before the `101`, in `HandlerM` like any handler: it is given
  the request's record (`r.me`, `r.captures`, …) and answers `.accept cursor messages`, with the
  first messages to send, or `.reject response` with an ordinary HTTP response; a store fault is
  answered `503`/`504` by the sub-router's formatter.
- `onMessage` runs for each message the client sends, with the record and the cursor. It may run
  queries and the application's commands (`RouteM.runCmd`, `RouteM.Of`: there is no HTTP answer to
  a fault mid-socket, so it sees every outcome itself), so a write over a socket is the same command, under
  the same theorems, as a write over HTTP. It answers `.reply cursor messages` or
  `.close code reason`.
- `watch` (`Http.WsWatch`, default `.none`) is how one client's change reaches the others:
  - `Http.WsWatch.perSocket` (or `Http.WsWatch.perSocketTotal` for a total `QueryM S Empty`): a read-only query run once per open socket per round (`O(sockets)` DB queries).
  - `Http.WsWatch.topic` (or `Http.WsWatch.topicTotal` for a total `QueryM S Empty` poll): a shared read-only `poll` query run **once per active `(endpoint, topic)` per core** (`O(topics)` DB queries), fanning out cursor-stamped `Http.WsTopicBatch` frames in RAM to every socket subscribed to that topic. Only safe when the cursor is a true serialized per-topic monotonic key (never `DbM.freshId`).
  - `Http.WsWatch.changes` (or `Http.WsWatch.changesTotal` for a total `QueryM S Empty`): a snapshot-safe announcement-driven topic watch whose steady-state fan-out runs **once per active `(endpoint, topic)` per core** (`O(topics)` DB queries; a subscriber joining an already-active topic after commits landed between `onConnect` and attachment runs a bounded subscriber-private catch-up query or fails closed with `onLost` / `1012 "lagged"`). Receives committed `List Db.Change` entries directly from `lanes_announced` (immune to striped `DbM.freshId` lanes and PostgreSQL MVCC commit reordering), extracts exact primary keys with `TableRef.keysFromChanges`, fetches committed rows with `TableRef.getMany` / `TableRef.getManyChunked`, and fans out frames in RAM.

```lean
.ws "feed" (.get (.seg "feed")) .anon
  (onConnect := fun _ => do
    match ← Http.HandlerM.query (feedAfter 0) with
    | .ok rows =>
      let (cursor, messages) := feedMessages 0 rows
      return .accept cursor messages
    | .error _ => return .reject (.text "The feed cannot be read.\n" 500))
  (onMessage := fun _ cursor msg => do
    match msg with
    | .text body =>
      match ← Http.RouteM.runCmd (FeedCmd.post body) with
      | .ok _ =>
        match ← Http.RouteM.runQuery (feedAfter cursor) with
        | .ok rows =>
          let (cursor', messages) := feedMessages cursor rows
          return .reply cursor' messages
        | .aborted _ | .failed _ | .unknown _ => return .reply cursor []
      | .aborted _ | .failed _ => return .reply cursor [.text "not posted"]
      | .unknown _ => return .reply cursor []
    | .binary _ => return .close 1003 "text frames only")
  (watch := .perSocket fun _ cursor => do
    return feedMessages cursor (← feedAfter cursor))
```

`feedAfter cursor` is a query of the rows whose id is after the cursor, and `feedMessages` turns
rows into text messages and the cursor after them. The cursor is the id of the last row the socket
was sent. `onMessage` answers with every row since the cursor, not only the row it posted, so a
row another socket committed just before is not skipped; when that read fails it answers nothing
and `watch` sends the rows. A post whose outcome is unknown may have committed, so it is not
answered "not posted": `watch` sends the row if it did. Each socket is sent each row once.

**Snapshot-safe announcement-driven watches (`Http.WsWatch.changes`).** For concurrent `live table`
event streams — especially tables keyed by `DbM.freshId` — use `Http.WsWatch.changes` (or
`Http.WsWatch.changesTotal`):

> **Warning (`DbM.freshId` is unique, NOT monotonic):** `DbM.freshId` intentionally stripes
> allocations across `pool.max` separate 1,024-ID lanes to eliminate PostgreSQL `SERIALIZABLE`
> B-tree rightmost-page contention, and PostgreSQL MVCC commits concurrent transactions out of
> sequence order (`id = 101` committing before `id = 100`). Never use `DbM.freshId` as a
> `WHERE id > cursor` keyset cursor under concurrent writes — lower-ID rows from other lanes or
> late-committing transactions will be permanently skipped. Use `Http.WsWatch.changes` instead.

- `topic : In U Env α β access → σ → String` chooses the topic name from the authenticated upgrade
  request and `onConnect` state. Topics are namespaced per `(endpointName, topic)` on each core.
- `onChanges : Env → String → List Db.Change → QueryM S E (Option (List WebSocket.Message))`
  receives the committed `Db.Change` entries broadcast from `opts.announcements` (`lanes_announced`)
  for all commits that happened while the topic was active on that core. Use
  `TableRef.keysFromChanges` to extract exact primary keys for your `live table` (returning `none`
  if any matching change was coarsened past `Postgres.Live.changes_max`) and `TableRef.getMany` /
  `TableRef.getManyChunked` to load the committed rows. By type `onChanges` and `onLost` receive
  only `(env, topic)` and never `r.me` or `r.request` (`Http.Endpoint.ws_changes_independent`).
- `onLost : Env → String → List WebSocket.Message` (optional, default `[]`) specifies resync frames
  to send when changes are lost (`Db.Heard.lost`, queue overflow past
  `Http.WsTopic.Config.changes_max`, `onChanges` returning `none` on table-level coarsening, or a
  query failure/abort). When `onLost` is empty, the runtime fails closed by closing subscribers on
  that topic with `1012 "lagged"` so clients reconnect from `onConnect` rather than silently
  dropping events.
- **Bounds (`Http.WsTopic.Config`, on `Http.RouterOptions.wsTopics`):** each core keeps at most
  `topics_max` (1,024) active topics (overflow joins close with `1013 "topics full"`) and buffers at
  most `changes_max` (2,048) `Db.Change` entries per active topic before failing closed to `.lost`.
  A newly created topic starts with an empty queue so a prior startup `Db.Heard.lost` never
  spuriously fails a later subscriber.

**Coalesced cursor-ring topic watches (`Http.WsWatch.topic`).** When many sockets watch a shared
stream that has a **true serialized per-topic monotonic cursor** (not `DbM.freshId` and not
concurrently committed out-of-order sequences), use `Http.WsWatch.topic`:

- `subscribe : In U Env α β access → σ → Http.WsSubscription` chooses the topic name (`topic`) and
  initial cursor (`initCursor`) from the authenticated upgrade request and `onConnect` state. Topics
  are namespaced per `(endpointName, topic)` on each core. Applications must authorize topic
  membership in `Access` / `onConnect` and choose tenant-scoped topic keys whenever data is
  tenant-private.
- `poll : Env → String → Int64 → QueryM S E (List WsTopicBatch)` reads cursor-stamped batches after
  the topic's `headCursor`. By type it receives only `(env, topic, cursor)` and never `r.me` or
  `r.request`, so for a fixed `(env, topic, cursor)` the shared poll query is independent of which
  caller triggered it (`Http.Endpoint.ws_topic_poll_independent`).
- `advance : σ → Int64 → σ` (optional) keeps the socket's `onMessage` state in sync with topic
  pushes; `cursorOf : σ → Option Int64` (optional) advances the subscriber's topic cursor after
  `onMessage` directly sends rows, preventing duplicate echoes (including discarding deferred topic
  batches with `b.cursor ≤ echoedCursor` that arrived while `onMessage` was in flight). `cursorOf`
  must return a **contiguous delivered prefix** — i.e., only advance `cursorOf` when every row up
  to that cursor has been delivered to the socket (such as a post-commit query returning all rows
  `> prevCursor`). If `onMessage` only echoes its own inserted row without reading concurrent
  writers' rows, leave `cursorOf := fun _ => none` so the topic poll delivers every row in order.
- **Per-core coalescing & replay.** Each core runs one single-flight `poll` query per active
  `(endpoint, topic)` on each announcement round (and at least once a second while any socket is
  open), using a synthetic per-core `ReqId` so disconnecting one socket never cancels the shared
  query. When the last subscriber leaves a topic, the topic is erased and its query is cancelled.
  Subscribers joining at `initCursor` replay only retained batches with `cursor > initCursor`.
- **Bounds (`Http.WsTopic.Config`, on `Http.RouterOptions.wsTopics`):** each core keeps at most
  `topics_max` (1,024) active topics; a new topic past the cap closes the joining socket with
  `1013 "topics full"`. Each topic retains at most `ring_max` (256) batches, `ringBytes_max`
  (4 MiB) of payload bytes, and `ringFrames_max` (4,096) total frames (including empty frames),
  accepting at most `batch_max` (1,024) batches per poll. Evicting old
  batches advances `floorCursor`; any subscriber whose cursor falls behind `floorCursor` is closed
  with `1012 "lagged"` so it reconnects from `onConnect` rather than silently missing rows.

Before `onConnect`, a request that is not a valid RFC 6455 upgrade is refused, and so is a
browser's upgrade from another origin (`403`): with no origin configured, an upgrade that carries
an `Origin` header or a cookie is refused.

**When `watch` runs.** Each core runs `perSocket` watch queries, active `topic` watch queries, and
active `changes` watch queries when the store announces a commit (and `perSocket`/`topic` at least
once a second while it holds any socket). A socket or topic whose query is still in flight is marked
and runs once more when it finishes, so rounds do not queue up. Write `watch` / `poll` as an indexed
query (or `TableRef.keysFromChanges` + `TableRef.getManyChunked` for `.changes`), not a read of the
whole table.

**Session bounds** (`WebSocket.Session.Config`, the `.ws` endpoint's `config`, `{}` unless given):
a frame is at most `frame_max` bytes (64 KiB), the bytes waiting to be written to one socket at
most `outbox_max` (4 MiB), and a message with no room closes the socket `1008`. A quiet peer is
pinged after `ping_ms` (20 s) and closed after `idle_ms` (60 s).

**Limits.** Cursors, topic rings, and change queues live in memory and are lost on restart: a client
that reconnects starts from `onConnect`. Topic coalescing is per core (`O(topics × cores)` queries
per round). Authentication and session revocation are checked at the WebSocket upgrade (`onConnect`),
not re-checked mid-socket on pushed topic frames. There is no WebSocket client in Lanes and no
compression (permessage-deflate). `TRUST.md` has the claims and the rest of the limits.
