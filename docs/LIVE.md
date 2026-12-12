# Live routes

A live route is a route whose page stays current. The server tells a client that what the
route read may have changed, and the client fetches the route again (or dispatches a
`lanes:changed` event for HTMX). The server pushes no data of its own: a refetch goes through
the same `Router` endpoint, session check, and encoding as the first fetch.

The server tells clients over Server-Sent Events. WebSocket routes (`Http.Endpoint.ws`,
`TRUST.md`) are a separate endpoint type: nothing here runs over a WebSocket.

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
- A store answers a live query (`Http.RouteM.runLiveQuery` via `Db.Driver.watchQuery`)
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
-- In Domain.lean: mark tables that announce commits with `live table`
lanes_data structure Count where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson
  live table counts key name

-- In Web.lean: run a live query inside a read-only `Http.Router` endpoint
.read "count" Routes.count .anon {} fun () () _ () =>
  Http.RouteM.withLiveQuery readCount (Routes.count.link ()) (render · ·)

-- App.run derives `liveTables` automatically from `Table.live`; in a custom main:
let liveTables := (AppDb.schema.filter (·.live)).map (·.name)
let opts : Http.RouterOptions :=
  { live := { keys := [⟨1, Hmac.Key.of key⟩] }
    announcements := some { listen := db.listen } }
let store := db.store AppDb AppError liveTables
Http.serve (Http.Site.serve router store id (opts := opts)) serverConfig
```

- Declaring `live table <name> key <cols>` (or `unlogged live table ...`) in `lanes_data` sets
  `Table.live = true` in the generated `Schema`, automatically populating `App.Config.liveTables`.
- A route becomes live by calling `RouteM.withLiveQuery`, which attaches the minted
  `LiveToken` headers (`lanes-live`, `lanes-version`, `lanes-rewatch`) to its response
  (`runLiveQuery` hands the token to the route, which attaches it itself), and HTML templates attach the SSR attributes with `live={(Routes.count, live)}`.
- On PostgreSQL (when wiring a custom `main` without `App.run`), pass `liveTables` to
  `db.prepareSchema AppDb.schema liveTables` and `db.store AppDb AppError liveTables` so writes
  touching those tables announce to `lanes_announced`.
- `Live.Options.keys` are `Auth.Signer`s, a key under an id: the first encrypts and
  authenticates new tokens, and a token is decrypted and verified with the key of the id it names.
  `Site.serve` enables `/_lanes/live` only when both `keys` and `announcements` are
  present.
- `App.run` takes the key from `LANES_LIVE_KEY`, and on PostgreSQL with `liveTables` watched
  refuses to start without it (`docs/DEPLOY.md`, "Live routes need one key on every instance").
- A live query runs directly on the core's loop like any other read: the router dispatches each
  request on the core, and `runLiveQuery` runs on the core's `Driver` with its token
  encrypted there. `/_lanes/live.js` is answered inline on the core too.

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
- `Live.Options.sessionOf` (`Request → Option String`, wired automatically by `Http.Site.serve`
  from the router's session) returns `none` for public/unauthenticated routes and `some session`
  for authenticated sessions. When `some session` is present, the caller's session identity is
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
| `watching` | the number of watches | refetches routes when reconnecting after a drop (skipped for freshly hydrated SSR routes) |
| `changed` | the watch ids, separated by spaces | dispatches `lanes:changed` and refetches those routes (unless handled by HTMX/listener) |
| `resync` | `all` | refetches every watched route |
| `refused` | watch ids | refetches those routes and stops watching them until the page reloads |
| `denied` | why | drops tokens, refetches routes, and re-subscribes |
| `expired` | redirect URL or reason | closes stream, dispatches cancelable `lanes:expired`, and reloads/redirects |
| `full`, `busy` | `conns_max`, `inbox_max` | retries subscription with exponential backoff |

- A stream not pulled for `lease_ms` (30 s) expires and releases its watches. When a client
  disconnects, `Shell.disconnect` detaches its socket immediately while keeping its POST handle
  valid until explicit `close` or lease expiry.
- What waits for a pull is kept once per kind and per route, and a pull sends one event: a
  connection refused ends the rest, `resync` covers what changed, and a refusal covers the
  changes of the routes it names. What a pull does not send waits for the next
  (`Lanes.Http.Live.next_changed`, `Lanes.Http.Live.next_refused`).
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
subscribes immediately without an initial fetch and skips the first `watching` refetch for that
route (subsequent reconnects still refetch).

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
- An element with `data-lanes-live="<url>"` (emitted by `Hx.liveRegion`) is watched automatically
  on page load, with `data-lanes-token` and `data-lanes-version` for SSR hydration. A
  `MutationObserver` automatically unwatches elements removed from the DOM.
- **HTMX composition (`lanes:changed`):** Before refetching a changed `data-lanes-live` element,
  `live.js` dispatches a bubbling, cancelable `lanes:changed` `CustomEvent` (`detail: { path, id }`).
  Elements declaring `hx-trigger="lanes:changed"` or `data-lanes-event-only` (or calling
  `event.preventDefault()`) skip `live.js`'s built-in fetch so HTMX handles the swap directly.
- Otherwise, for `text/html` responses (written and escaped by the server), `live.js` morphs the
  element's DOM children in place (`lanesLive.morph`, preserving focused inputs, open
  `<details>`/`<dialog>`, and elements keyed by `id`), calls `window.htmx.process(el)` when
  present, and dispatches a bubbling `lanes:updated` `CustomEvent`.

These rules are model-checked in `LanesTests/LiveWatch.lean`, unit-tested in Node
(`scripts/test_live_js.py`), and verified end-to-end across two PostgreSQL-backed Lanes instances
in real Chromium (`scripts/live_browser_test.py`).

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
