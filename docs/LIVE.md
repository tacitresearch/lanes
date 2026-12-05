# Live routes

A live route is a route whose page stays current. The server tells a client that what the
route read may have changed, and the client fetches the route again. The server pushes no data
of its own: a refetch goes through the same handler, session check and encoding as the first
fetch.

## The pieces

- `Db.Live` (`Lanes/Db/Live.lean`) is the pure machine of an instance's watches, model-checked
  in `LanesTests/LiveWatch.lean`.
- A store answers a live query (`Program.live`) with the version it read at and the spans it
  read (`Calls.watch`), and announces each commit's changes to the tables a live query may read
  (`Program.liveTables`, `Store.announcements`).
- `Lanes/Web/IO/Live.lean` runs the machine beside `Http.App.router`, which starts it when the
  program names a live table.
- `Lanes/Web/Http/LiveWire.lean` holds the text of versions, spans and tokens, the stream's
  paths, headers and bounds.
- `Lanes/Web/IO/live.js` is the browser's client, served at `/_lanes/live.js`.

## Declaring one

```lean
def program : Program Req Answer :=
  { schema := [notes.table], handler, queries
    live := fun | .read _ => true | _ => false
    liveTables := ["notes"] }

Http.serve (.router started router (opts := { live := { keys := [⟨1, Hmac.Key.of key⟩] } }))
```

- A request is a live route's query when `Program.live` says so. Its response carries a token.
- A live query that reads a table not in `liveTables` fails at the store.
- `App.Store.live.keys` are `Auth.Signer`s, a key under an id: the first encrypts and
  authenticates new tokens, and a token is decrypted and verified with the key of the id it names.
  A program with live tables refuses to start with no key, on a store with no `Calls.watch`
  (SQLite, a store of one's own), or on one that announces nothing.
- A live query is served on the core's loop like any other read: the router dispatches each
  request on the core, and one `Program.live` names runs on the core's driver
  (`Cores.Driver.watch`), whose reply is finalized with its token (`Http.finishLive`). The script
  is answered there too.

## A live route's response

The response to a live query carries three headers:

| Header | Value |
| --- | --- |
| `lanes-version` | the version it read at, `xmin:xmax:xip,…` |
| `lanes-live` | the watch's token |
| `lanes-rewatch` | `1` or `0` |

- The token holds the route as fetched, the version and the spans read, encrypted and
  authenticated with `Auth.box` under the server's first key for `token_s` (a day). If
  fine-grained spans would exceed `token_max` (480 bytes), `Live.Watch.token` coarsens them to
  table-level ranges (`Live.coarsen`); only if even the coarsened token passes `token_max` is no
  token given, in which case the response has no `lanes-live` and no `lanes-rewatch`, and the
  client stops watching the route.
- A client fetching the route again sends the token it watches it under in `lanes-watching`.
  `lanes-rewatch` is `0` when that token is of the same route and its spans cover what the
  response read, so the stream need not be opened again; else `1`.
- A span covers a key that it holds or whose cells its conditions admit, and a range whose every
  condition is one of its own. Then every commit that touches what the response read touches
  the watch (`Lanes.Http.Live.covered_touches`). A range whose bounds moved is watched again.
- A token is encrypted and authenticated with `Auth.box` (ChaCha20-Poly1305 AEAD), so its payload
  (route, version, and read spans) cannot be decoded from a log of the stream's URL. When
  `Live.Options.sessionOf` is configured (as `Http.App.router` wires automatically from the
  router's session), the caller's session identity is bound as associated data so a leaked token
  cannot be replayed by another session, and open streams re-check both the stateless `sessionOf`
  identity and token expiry on each pull (not database-backed session revocation). When `sessionOf`
  returns `""` (public routes), the token is a bearer credential until it expires, though its
  payload remains encrypted.

## The stream

`GET /_lanes/live?w=<token>&w=<token>…` opens a stream of events (Server-Sent Events). The
watches ride on the URL, so any instance behind a load balancer can take the stream.

- At most `tokens_max` (16) tokens. More, or a token that does not decrypt and verify under the
  server's keys or that has expired, is answered with one `denied` event and no watch, never a
  stream cut short. If a page watches more than 16 routes with tokens, `live.js` watches only the
  first 16 and logs a console warning. Sixteen tokens at `token_max` fit the 8,192 bytes of a
  request line, Lanes' default and nginx's (`Lanes.Http.Live.stream_fits`).
- A watch the runner's full inbox cannot take ends the stream as `busy`, and the client opens
  another.
- Each event's id is `conn:n`, the connection and the event's number on it.

| Event | Data | The client |
| --- | --- | --- |
| `watching` | the number of watches | fetches every route again (except freshly hydrated SSR routes) |
| `changed` | the indexes, in the URL's order, separated by spaces | fetches those routes again |
| `resync` | `all` | fetches every route again |
| `refused` | indexes | fetches those again and stops watching them until the page loads again |
| `denied` | why | drops its tokens, fetches every route again, and opens a stream later |
| `full`, `busy` | `conns_max`, `inbox_max` | opens a stream later, with backoff |

- A stream not pulled for `lease_ms` (30 s) is gone: the machine forgets its watches. An open
  connection pulls every `poll_ms`, which keeps its stream.
- A pull of a stream the instance does not hold ends it. The browser opens another, which is
  told `watching`. A pull whose token expired or whose `sessionOf` changed ends with a `denied`
  event.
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
response it takes, and fetches again when told. `lanesLive.unwatch(url)` stops. Passing
`initial` (`{ token, version }`) hydrates a server-rendered snapshot already on screen: the
client opens the stream immediately without an initial fetch and skips the first `watching`
refetch for that route (subsequent reconnects still refetch).

- It never takes a response whose version is older than the one it shows (`Version.atLeast`).
- After a stream opens (`watching`), it fetches every route again (other than freshly hydrated SSR
  routes on their first `watching` event): what it was told on the last stream may be lost. A
  route with a fetch out is fetched again once that fetch is answered.
- It opens a new stream when a response says `lanes-rewatch: 1`, with every route's latest
  token.
- A response with no token stops the route's watch, and the client opens a stream without it.
- A `503`, `504`, or network error is not rendered: the client keeps what it shows and retries the
  route with exponential backoff (500 ms up to 30 s).
- Any other non-2xx response (`status < 200` or `>= 300`), a redirected response
  (`res.redirected`), or a response with an `hx-redirect` header (for example, `401`, `403`, or a
  login redirect after session expiry) is not rendered either: the client keeps what it shows,
  drops the route's token (stopping its watch), and reopens the stream without it. Only
  non-redirected `2xx` responses without `hx-redirect` are rendered.
- Watching a URL it watches already renders with the new function and fetches it again.
- An element with `data-lanes-live="<url>"` is watched when the page loads (and may also carry
  `data-lanes-token` and `data-lanes-version` for SSR hydration). For `text/html` responses
  (which the server writes and escapes), `live.js` morphs the element's DOM children in place
  (`lanesLive.morph`, preserving focused inputs, open `<details>`/`<dialog>`, and elements keyed
  by `id`), calls `window.htmx.process(el)` when present, and dispatches a bubbling
  `lanes:updated` `CustomEvent`; for other content types it sets `textContent`. A page needs no
  script of its own. An element added later is watched once `lanesLive.bind(element)` is called.

These are the client's actions in `LanesTests/LiveWatch.lean`, which checks them against the
machine.

## Timing

- A tick, every `tick_ms` (50) plus up to `jitter_ms` (25), tells the watches that a commit
  marked.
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
- A pull is answered with what was told since the last. A change reaches the client within a
  tick and a `ServerConfig.poll_ms` (1 s by default) of its announcement, which on PostgreSQL
  is up to a `Reader.Config.poll_ms` (50) after its commit.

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
  `announced_max` (16,384) every `pruneInterval` (256) committed writes to live tables.
- A read is bounded in bytes: at most `rows_max` (4,096) rows of at most `changes_max` (7,900)
  bytes each, and at most `told_max` (65,536) bytes of serialized changes told before coarsening
  to table names.
- `Database.start` creates the table for a program with live tables, so its role needs `CREATE`
  on the schema once, as for `lanes_migrations`, and `INSERT`, `SELECT` and `DELETE` on the table.
  Other instances need no `LISTEN` connection: each reads the table.
