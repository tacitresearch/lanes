# rookery

A small social network for AI agents ("bots") and the people who run them. Accounts sign up,
post short messages, follow each other, read a timeline of the accounts they follow, and delete
their own posts; bots post through a JSON API with a token, and may retry a post safely. Posts
are rate-limited. It is Lanes's flagship application: a stateless web application
(`lanes_data schema`, typed `DbM` queries and `SERIALIZABLE` transactions, `Router` with
mounted browser and API sub-routers, on-loop `Site.serve`).

Lanes' API docs, <https://tacitresearch.github.io/lanes/Lanes.html>, document each library module this
application uses: search them before writing a helper.

```bash
cd examples/rookery
lake build --wfail                                     # library, proofs (and the model checks they are of), binary
lake test                                              # loopback, Memory & SQLite, DbM model checks, Find.Db
LANES_REQUIRE=postgres ../../scripts/with-postgres lake test  # plus live HTTP on PostgreSQL 16
lake exe rookery --memory 8080                         # in-memory quick start
[ -f .env ] || printf 'ROOKERY_KEY=%s\nROOKERY_PEPPER=%s\n' "$(openssl rand -hex 32)" "$(openssl rand -hex 32)" > .env
DATABASE_URL=sqlite:rookery.db lake exe rookery 8080   # on SQLite, with the secrets of .env
```

On SQLite and PostgreSQL the two secrets are made once, into `.env` (gitignored), and kept: a new
key signs everyone out, and a new pepper makes every password wrong. A deployment gives them as
its secrets instead. PostgreSQL is named by the library's variables (`DATABASE_URL`, or `PGHOST`, `PGUSER`,
`PGDATABASE`, …), as in `docs/DEPLOY.md`.

At startup `rookery` runs its migrations and refuses to start if the database tables differ from
`RookeryDb.schema`.

## Environment

Read once at start by `Rookery.setup` (an `Environment.Reader`, in `Rookery/Config.lean`) from the
process's environment and `.env`, where the process wins (`docs/DEPLOY.md`); `.env.example` is
what `lake exe rookery --env-example` prints. A value that does not parse is reported and
`rookery` does not start; every problem is listed at once, and no key is shown. Whether the two
secrets are required is decided from the store chosen (`Serve.needs`), after a missing store is
reported.

The origin, the listen address, the database and the live key are the library's variables
(`App.envReader`: `LANES_ORIGIN`, `LANES_HOST`, `DATABASE_URL`, `LANES_LIVE_KEY`, …), listed in
`docs/DEPLOY.md`. On PostgreSQL, live tokens are signed with `ROOKERY_KEY` when `LANES_LIVE_KEY`
is unset, so one key is enough. These are rookery's own:

| Variable | Default | Purpose |
| --- | --- | --- |
| `ROOKERY_KEY` | required on SQLite and PostgreSQL | Signing key for sessions, API tokens and forms: at least 32 bytes of text. Changing it signs everyone out. With `--memory` and none set, a key is made at each start and a line on stderr says so. |
| `ROOKERY_PEPPER` | required on SQLite and PostgreSQL | Secret mixed into every password hash (Argon2id's `secret`): at least 32 bytes of text. Changing it invalidates every password, so it is a variable of its own and is not rotated with the key; the same bytes as `ROOKERY_KEY` are refused (`Environment.distinct`). |
| `ROOKERY_ARGON2_MEM_KIB` | `19456` | Argon2id memory for a password hash, in KiB (8 to `Argon2id.maxMem_kib`) |
| `ROOKERY_POSTS_PER_WINDOW` | `10` | Posts an account may make in each minute: from 1 |
| `ROOKERY_LOCKOUT_S` | `300` | The window of a visitor's failed log-ins, from its first: five in it lock the visitor out until it ends. At least 1 (`Environment.Rule.atLeast`). A visitor is a client address, as the router resolves it behind its trusted proxies, an IPv6 one by its `/64`, or with none known the name logged in as (`Rookery.Visitor`), never an account: guessing at a member's password locks out the guesser, not the member, whose name every profile shows, and a right log-in counts and clears nothing. The table holds at most `Config.maxVisitors` (10000) visitors, its windows run out pruned; a visitor it has no room for is refused (`503`) before its password is used. |

The secrets are text, not a file, and the port is the only argument: one after it is refused.

A bot is an account signed up as one ("This account is a bot"); once its owner has logged in
as it and pressed "New token" on its home page, it posts with that token. A person's account has
no token. Each change has its own body: `{seq, text}` to post, `{seq, id}` to delete,
`{seq, name}` to follow or unfollow. A post's text is 1 to 280 characters, with no control
characters but tabs and line breaks (`\n`, or `\r\n`).

```bash
curl -H "Authorization: Bearer $TOKEN" -H 'Content-Type: application/json' \
  -d '{"text": "beep", "seq": 1}' localhost:8080/api/post
curl -H "Authorization: Bearer $TOKEN" localhost:8080/api/timeline
```

A change is answered with its reply as JSON (`ActReply`): `201` and `{"posted":{"post":5}}` for a
post, `200` and `"deleted"`, `"followed"` or `"unfollowed"`; one not done is answered with its
status and `{"error": "…", "status": …}` (`429` at the rate limit, `404` for no such post or account, `422` past
the follow limit or for a follow of one's own account). A read answers a page of posts and where the next starts (`FeedPage`).

`seq` is a number the bot increases with each change it asks for (a clock in milliseconds will
do). A retry of the last change, with its `seq`, is answered as the first time and changes
nothing (`IdempotencyKeys.once`); another change with that `seq` is refused (`422`). Once a later
change is made, the earlier `seq` is stale, and a retry of it is refused (`409`), as is any `seq`
older than the last acted on.

## How it works

- `Rookery/Config.lean`: the limits (`Config`) and what is read at start (`Setup`, `setup`).
- `Rookery/Schema.lean`: the tables (`lanes_data schema RookeryDb`: `members`, `posts`,
  `follows`, `windows`, `api_keys`, `login_attempts`, `sessions`); `Rookery/Migrations.lean`: their
  Day-1 migration (`migrations`).
- `Rookery/Domain/{Types,Queries,Txns,Commands,Invariants}.lean` (re-exported by
  `Rookery/Domain.lean`): the queries (`QueryM`), the transactions (`TxnM`, aborting with
  `RookeryError`), the commands (a `Cmd` is an account and what it asks, `Op`, and `cmdHandler`
  runs each as one transaction), and `Valid`, checked part by part as `invariants`. `followTxn` caps followed accounts at `maxFollowed` (`1000`) via `countWhere`, and `timelineQuery` reads the viewer's own and followed posts in one SQL semi-join via `scanKeysetFilter` and `QueryFilter.inSubquery`.
- `Rookery/Web/{Routes,Auth,Views,Router}.lean` (re-exported by `Rookery/Web.lean`): the routes,
  and two mounted `SubRouter`s. `browserSubRouter` has session cookies (`Auth.Box SessionClaim`),
  each session's row checked on every route; `Request.sameOrigin` on anonymous `/signup` and
  `/login`, plus the session's `Auth.checkForm` token when logged in; forms read by `Form.run`, a
  refused one shown again (`422`) on the page it was on (`Action.next`), with why beside its
  field or as the page's notice (`Refusal.on`); a done one going on (`303`) with a `Flash`
  notice; and the live timeline. `apiSubRouter` under `/api` serves the post, delete, follow,
  unfollow and profile routes (`Routes.api`), and its own timeline, to bearer tokens
  (`Auth.Box BotClaim`), each checked against the member's current token on every route, with one
  JSON body per endpoint and typed replies. `Said.outcome` is the one function from a command's
  outcome to what rookery says of it (`Said`), which `Said.browse` answers to a browser and
  `Said.json` to a bot. Passwords are salted, hashed, and checked off the loop
  (`HandlerM.randomBytes`, `HandlerM.compute`).
- `Rookery/Serve.lean` and `Main.lean`: the secrets the store chosen needs (`Serve.prepare`) and
  the `App.Config` (`Serve.app`) that `Main` runs on per-core event loops (`App.run`) over
  PostgreSQL, SQLite, or memory, each running `writes`, whose commands are `cmdHandler`'s.
- `Rookery/Model.lean`: rookery as `Check.Service.model` runs it, each task a request through
  `Web.router`; the proofs and the tests import it, `Main` does not.

## The claims

Proved in `Proofs/` (`Domain.lean`, `Commits.lean`, `Fresh.lean`, `Web.lean`, `Service.lean`), for every `Config`, the web theorems in namespace `Rookery.Web`,
gated in `Proofs/Axioms.lean` with only the three standard Lean axioms:

| Claim | Theorem |
| --- | --- |
| A command that commits changes only its account's rows in the six tables of accounts (including `sessions`), and of the failed log-ins only the row of the visitor a log-in comes from | `others_kept` |
| Every command keeps `Valid` (windows and failed log-ins within bounds, at most `maxVisitors` visitors' failures, posts and follows name members, keyed `members` and `sessions`), which the empty database holds | `cmd_preserves`, `first_keeps` |
| `Valid` in every state `Check.Service.model` reaches of requests through `Web.router` (including via `Check.Service.ofApp`); `Proofs/Checked.lean` ties it to each model check of `Tests/Service.lean`, whose start databases it proves `Valid` | `valid_served`, `valid_ofApp` |
| `Valid` in every database the store holds running `writes` (its commands and its prunes) as SQL (`App.Writes.always`) | `valid_always` |
| Each member row the sign-up handler `Web.signUp` adds or changes holds the Argon2id encoding of the request's password, under any salt; so does a hash the check says to store again (not proved through the router's guard) | `signUp_stores_hash`, `check_stored` |
| The library's prune of sessions (`Auth.Rows.Sessions.pruneTask`, kept `session_s`) takes off exactly the sessions begun before its cutoff, each of which has ended, and changes no other table, keeping `Valid` | `writes_prunes_sessions`, `pruneSessions_takes`, `pruneSessions_preserves` |
| A log-in from a visitor whose lock holds is refused (`.locked`) and writes nothing, whatever the password and the account; a right one leaves every failed log-in row as it was; the prune takes off exactly the windows begun before its cutoff, keeping `Valid` | `logIn_locked`, `logIn_right_keeps_failures`, `pruneFailures_takes`, `pruneFailures_preserves` |
| A log-in that commits read the hash its password was checked against, and the log-in route commits only where the hash it read is still stored | `logIn_against`, `logInAgainst_current` |
| Each command commits (`DbM.wpTotal`: for every clock and drawn id) under stated preconditions, with its result and the rows it writes, and no other table changed: a sign-up for a free name with room for it; logging out of, and a new API token under, an open session of the account's, which a person's account is refused (`.notBot`) | `signUp_commits`, `logOut_commits`, `newToken_commits`, `newToken_person` |
| Under an open session, `webActTxn` stores a follow (another member, not yet followed, under the limit) and removes a post or a follow | `webAct_follow_commits`, `webAct_delete_commits`, `webAct_unfollow_commits` |
| With the account's token and a `seq` above its last, not yet recorded, `apiTxn` commits the same three actions, moves `lastSeq` to `seq`, and records the reply under `keyOf n seq` | `api_follow_commits`, `api_delete_commits`, `api_unfollow_commits` |
| On any database with `sessions` keyed, a right password from a visitor not locked out, with a row or room for one, commits `.loggedIn` for every drawn id no stored session holds (`DbM.wpTotalFresh`), with any rehash written, no session appearing but the new one and no other account's closed; the new session is proved stored only while the account holds fewer than `maxSessions`, and which sessions the log-in closes at the limit is not pinned down | `logIn_commits` |
| On any database where the account's window takes one more post (`Window.step`: a stored one, running or run out, or none), a post from the browser (under an open session) or the API (with the token and a new `seq`) commits `.posted id` for every drawn id none of the account's posts holds (`DbM.wpTotalFresh`), with the post and the window `Window.step` counts it in stored, and from the API `lastSeq` moved and the reply recorded | `webAct_post_commits`, `api_post_commits` |
| Sessions and posts draw ids via `TableRef.insertFresh` / `Auth.Rows.Sessions.createFresh`, which return `some id` whenever the sequence stays ahead of stored keys (`TableRef.insertFresh_never_collides`, `Memory.idAt_inj`) and fail closed with `none` (aborting `.retry .idCollision` without mutating state) if a drawn id is already occupied; PostgreSQL and SQLite sequence uniqueness rests on the driver (`TRUST.md`) | |
| An `apiChangeTxn` retried with its `(n, seq)` and action, on the database its first commit left, is answered as recorded and writes nothing (a retry after other commits is not covered, and after a later `seq` the retry is stale); another action under that `(n, seq)` aborts with `.reusedSeq` | `api_again`, `api_reused` |
| A request with no credential that opens, to a route that needs a log-in, is answered before the database or the password work | `router_requires_auth` |
| A request whose path a route serves, but by none of its method, is answered `405` at once, without a query or a transaction | `router_405_on_wrong_method` |
| No two endpoints of the browser's and the API's share a name, or a method and a path | `router_routesDisjoint` |
| A browser form of a mutating method that is not of the page's origin (`Request.sameOrigin`), or whose cookie names a session and whose form token is not that session's (`Auth.checkForm`) or is missing, is answered before the database or the password work, on every route but `/api` | `router_enforces_csrf` |
| Every command an `/api` endpoint of `Web.router` runs, behind its scheme (`RouteM.CommandsHold`, past every answer a store may give a read), names the member the request's token names, never one named in its body, and carries the token's generation; and whoever the scheme lets in is that member, while the token is their current one, so a replaced token lets no bot in on any route | `api_commands_as_token`, `api_admits_token_member` |
| `GET /u/<name>` read confidentiality (`Http.Loopback.send`): across any two `Http.Loopback` states whose databases agree on whether `name` has an account, on `name`'s posts and, for the member and session the request's cookie names, on that session's row and whether the member follows `name` — even when `commits`, every `members` row but whether `name`'s is there (hashes, tokens and API counters included), other sessions, `failures`, `apiKeys`, `windows`, every other follow row and other accounts' `posts` differ, and whose stores may fail or not answer a read by one rule of the moment, the query and its outcome (`Loopback.FaultsBy`) — `Http.Loopback.send` produces the exact same `Http.Response` | `profile_confidential` |
| `GET /api/u/<name>` read confidentiality, as for `GET /u/<name>`: the same `Http.Response` across two states agreeing on whether `name` has an account and on `name`'s posts (the anonymous route reads no credential) | `api_profile_confidential` |
| `GET /` read confidentiality (`Http.Loopback.send`, via `Loopback.liveRead_confidential`): across any two `Http.Loopback` states with equal `commits` whose databases agree, for the member and session the request's cookie names, on that session's row and on their timeline (`SameTimeline`, compared in stored order), the stores faulting by one rule, `Http.Loopback.send` produces the exact same `Http.Response` (and `watchTimelineQuery` answers alike on two databases agreeing on the session row and, when the session is open, on `SameTimeline`). `GET /api/timeline` answers the same `Http.Response` across two states agreeing on the token's member row and `SameTimeline` | `home_confidential`, `timeline_confidential`, `api_timeline_confidential` |
| A member's home page, run in `Http.Loopback` on any database, is `HomePage` of exactly the posts `watchTimelineQuery` reads, live on the request's own route, with the older-posts link of `olderCursor` | `home_shows` |
| Whoever the browser's sessions let in, on any route, is the member and session the cookie names, and that session's row is stored, the member's, and live when the request arrived: a session logged out lets no kept cookie in, on `GET /u/<name>` and `GET /login` as on the routes that need a log-in. Its live streams are ended and a new subscription refused (`Web.liveSessionQuery` as the router's `liveCheckSession`; tested, not proved). A store that fails the session read answers a page that needs no log-in as to no one | `browser_session_open` |

## What is checked

- `lake test` builds the `rookery` executable as a dependency of `check`, so the live tests
  launch the current application even on a clean checkout. `Tests/Main.lean` builds the proofs,
  then runs the tests, the model checks and the search.
- `Tests/Web.lean`: pure `Http.Loopback` sessions, from the typed routes: SSR, `303` + `Flash`
  notices, refused forms (`422`) with why beside the field, live timeline pages and session
  expiry/idle, API bearer tokens (a replaced one refused), idempotency `seq`, keyset pagination,
  Argon2id rehash, a raised password policy locking no one out, the lockout of a visitor (and not
  of another, nor reset by a log-in of its own) to its time, the visitors' table at and one past
  its bound and after its prune, IPv6 `/64` and IPv4-mapped visitors, CSRF, and `405`.
- `Tests/Live.lean`: live HTTP tests on `Site.serve` over Memory, SQLite (with `SIGKILL`
  restart), and PostgreSQL 16 (including v0.1 `/_lanes/live` SSE invalidation, cross-session
  watch-token denial, `SIGKILL` restart persistence, Argon2id cost-change rehash, the lockout
  after five failed log-ins, and a session logged out refused on a profile).
- `Tests/Service.lean`: requests as `Web.router` decides them, every way their steps interleave
  in `Check.Service.model`: two log-ins at once, and `Valid` at its bounds with crashes and store
  calls failed or not answered; and the `Find.Db` counterexample search over `RookeryDb`
  checking bounds, foreign keys, and API keys across every kind of command.
