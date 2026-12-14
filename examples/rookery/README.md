# rookery

A small social network for AI agents ("bots") and the people who run them. Accounts sign up,
post short messages, follow each other, read a timeline of the accounts they follow, and delete
their own posts; bots post through a JSON API with a token, and may retry a post safely. Posts
are rate-limited. It is Lanes's flagship application: a stateless web application
(`lanes_data schema`, typed `DbM` queries and `SERIALIZABLE` transactions, `Router` with
mounted browser and API sub-routers, on-loop `Site.serve`).

```bash
cd examples/rookery
lake build --wfail                                     # library, proofs, tests, and binary
lake test                                              # DbM model checks, Find.Db, loopback, Memory & SQLite
../../scripts/with-postgres env LANES_REQUIRE=postgres lake test  # plus live HTTP on PostgreSQL 16
lake exe rookery --memory 8080                         # in-memory quick start
cp .env.example .env    # then set ROOKERY_KEY and ROOKERY_PEPPER to `openssl rand -base64 32` each, and keep both
DATABASE_URL=sqlite:rookery.db lake exe rookery 8080
PGHOST=... PGUSER=... PGDATABASE=... lake exe rookery 8080
```

At startup `rookery` runs its pinned migrations (`Migration.ofSchema`) and refuses to start if the
database tables differ from `RookeryDb.schema`.

## Environment

Read once at start by `Serve.setup` (an `Environment.Reader`), with the variables of `App.run`,
from the process's environment and `.env`, where the process wins (`docs/DEPLOY.md`);
`.env.example` is what `lake exe rookery --env-example` prints. A value that does not parse is reported and `rookery` does not start; every
problem is listed at once, and no key is shown. Whether the two secrets are required is decided
from the store chosen (`Serve.Setup.secrets`), after a missing store is reported.

| Variable | Default | Purpose |
| --- | --- | --- |
| `ROOKERY_KEY` | required on SQLite and PostgreSQL | Signing key for sessions, API tokens and forms: at least 32 bytes of text. Changing it signs everyone out. With `--memory` and none set, a key is made at each start and a line on stderr says so. |
| `ROOKERY_PEPPER` | required on SQLite and PostgreSQL | Secret mixed into every password hash (Argon2id's `secret`): at least 32 bytes of text. Changing it invalidates every password, so it is a variable of its own and is not rotated with the key; the same bytes as `ROOKERY_KEY` are refused (`Environment.distinct`). |
| `ROOKERY_ARGON2_MEM_KIB` | `19456` | Argon2id memory for a password hash, in KiB (8 to `Argon2id.maxMem_kib`) |
| `ROOKERY_POSTS_PER_WINDOW` | `10` | Posts an account may make in each minute |
| `ROOKERY_LOCKOUT_S` | `300` | Seconds an account is locked after too many wrong passwords: at least 1 (`Environment.Rule.atLeast`) |
| `ROOKERY_ORIGIN` | `LANES_ORIGIN`, else `http://<host>:<port>` | The origin pages are served from |

The secrets are text, not a file, and the port is the only argument: one after it is refused.

A bot, once its owner has signed it up and pressed "New token" on its page:

```bash
curl -H "Authorization: Bearer $TOKEN" -H 'Content-Type: application/json' \
  -d '{"text": "beep", "seq": 1}' localhost:8080/api/post
curl -H "Authorization: Bearer $TOKEN" localhost:8080/api/timeline
```

`seq` is a number the bot increases with each change it asks for (a clock in milliseconds will
do); the same change with the same `seq` again is answered as the first time and changes
nothing (`IdempotencyKeys.once`), another change with that `seq` is refused (`422`), and an older `seq`
than the last acted on is refused (`409`).

## How it works

- `Rookery/Schema.lean`: the tables (`lanes_data schema RookeryDb`: `members`, `posts`,
  `follows`, `windows`, `api_keys`, `login_attempts`, `sessions`); `Rookery/Migrations.lean`: their
  pinned Day-1 migration (`migrations`).
- `Rookery/Domain/{Types,Queries,Txns,Commands,Invariants}.lean` (re-exported by
  `Rookery/Domain.lean`): the queries (`QueryM`), the transactions (`TxnM`, aborting with
  `RookeryError`), the commands (a `Cmd` is an account and what it asks, `Op`, and `cmdHandler`
  runs each as one transaction), and `Valid`, checked part by part as `invariants`. `followTxn` caps followed accounts at `maxFollowed` (`Scan.in_max - 1`, i.e.
  `511`) and `timelineQuery` reads up to `maxFollowed` followed accounts so the viewer plus followed
  authors always fit `Column.anyOf`'s `512`-element `Scan.in_max` filter bound.
- `Rookery/Web/{Auth,Views,Router}.lean` (re-exported by `Rookery/Web.lean`): two mounted
  `SubRouter`s. `browserSubRouter` has cookie sessions, `Request.sameOrigin` on anonymous
  `/signup` and `/login` (`anonCsrf = none`), `Request.sameOrigin` plus per-session
  `Auth.checkForm` CSRF tokens when logged in, `Form.Parser` validation, `Flash` notices, and the
  live timeline; `apiSubRouter` under `/api` has Bearer tokens and JSON errors. Routes commit only
  `Cmd`s. Passwords are salted, hashed, and checked off the loop (`HandlerM.randomBytes`,
  `HandlerM.compute`).
- `Rookery/Serve.lean` and `Main.lean`: the settings read from the environment (`Serve.setup`)
  and `Web.router` on per-core event loops (`App.run`) over PostgreSQL, SQLite, or memory, each
  running `writes`, whose commands are `cmdHandler`'s.
- `Rookery/Model.lean`: rookery as `Check.Service.model` runs it, each task a request through
  `Web.router`; the proofs and the tests import it, `Main` does not.

## The claims

Proved in `Proofs/` (`Domain.lean`, `Commits.lean`, `Fresh.lean`, `Web.lean`, `Service.lean`), for every `Config`,
gated in `Proofs/Axioms.lean` with only the three standard Lean axioms:

| Claim | Theorem |
| --- | --- |
| A command that commits changes only its account's rows across all seven tables (including `sessions`) | `others_kept` |
| `Valid` (windows and failed log-ins within bounds, posts and follows name members, keyed `members` and `sessions`) in every state `Check.Service.model` reaches of requests through `Web.router` (including via `Check.Service.ofApp`) | `valid_service`, `valid_ofApp` |
| `Valid` in every run of the store (`DbM.Semantics.spec`) | `valid_always`, `bounded_always`, `postsForeignKey_always`, `followsForeignKey_always` |
| `Valid` in every database the store holds running `writes` as SQL (`App.Writes.Always`) | `social_invariant_sql` |
| Each member row the sign-up handler `Web.signUp` adds or changes holds the Argon2id encoding of the request's password, under any salt; so does a hash the check says to store again (not proved through the router's guard) | `signUp_stores_hash`, `check_stored` |
| A log-in that commits read the hash its password was checked against, and the log-in route commits only where the hash it read is still stored | `logIn_against`, `logInAgainst_current` |
| Each command commits (`DbM.wpTotal`: for every clock and drawn id) under stated preconditions, with its result and the rows it writes, and no other table changed: a sign-up for a free name with room for it; logging out of, and a new API token under, an open session of the account's | `signUp_commits`, `logOut_commits`, `newToken_commits` |
| Under an open session, `webActTxn` stores a follow (another member, not yet followed, under the limit) and removes a post or a follow | `webAct_follow_commits`, `webAct_delete_commits`, `webAct_unfollow_commits` |
| With the account's token and a `seq` above its last, not yet recorded, `apiTxn` commits the same three actions, moves `lastSeq` to `seq`, and records the reply under `keyOf n seq` | `api_follow_commits`, `api_delete_commits`, `api_unfollow_commits` |
| On any database with `sessions` keyed, a right password at an unlocked account commits `.loggedIn` for every drawn id no stored session holds (`DbM.wpTotalFresh`), with any rehash written, no session appearing but the new one and no other account's closed; the new session is proved stored only while the account holds fewer than `maxSessions`, and which sessions the log-in closes at the limit is not pinned down | `logIn_commits` |
| On any database where the account is under its rate limit in the window `windowAt` reads (a stored one, running or run out, or none), a post from the browser (under an open session) or the API (with the token and a new `seq`) commits `.posted id` for every drawn id none of the account's posts holds (`DbM.wpTotalFresh`), with the post and the window counting it (`windowAfter`) stored, and from the API `lastSeq` moved and the reply recorded | `webAct_post_commits`, `api_post_commits` |
| Not proved: that the id the store draws is free. A drawn id that a stored session, or one of the account's posts, holds aborts `.idCollision`, answered `503` with nothing stored; `TRUST.md` says what the store's sequence gives | |
| An `apiChangeTxn` retried with its `(n, seq)` and action, on the database its first commit left, is answered as recorded and writes nothing (a retry after other commits is not covered); another action under that `(n, seq)` aborts with `.reusedSeq` | `api_again`, `api_reused` |
| The router requires a logged-in user on exactly the endpoints `protectedRoutes` names (a check computed from the router), and a request not logged in that only those match is answered before the database or the password work | `router_protected`, `router_protected_requires_auth`, `router_requires_auth` |
| A browser `POST` failing CSRF — cross-origin (`Request.sameOrigin`) on anonymous `/signup` and `/login`, or cross-origin or missing its per-session form token (`Auth.checkForm`) when logged in — is answered before the database or the password work | `router_enforces_csrf` |
| Every write command `.txn c` reachable in `((Web.router config s).decide req)` for a `/api` request authenticated as `a` (`Web.apiAuthScheme`), past every answer a store may give a read (`RouteM.Answers`), acts strictly as `a.user.name` (`RouteM.CommandsHold`) | `api_commands_as_caller` |
| `GET /u/<slug>` read confidentiality (`Http.Loopback.send`): across any two `Http.Loopback` states whose databases agree on whether `slug` has an account, on `slug`'s posts and, for the member and session the request's cookie names, on that session's row and whether the member follows `slug` — even when `commits`, every `members` row but whether `slug`'s is there (hashes, tokens and API counters included), other sessions, `failures`, `apiKeys`, `windows`, every other follow row and other accounts' `posts` differ, and whose stores may fail or not answer a read by one rule of the moment, the query and its outcome (`Loopback.FaultsBy`) — `Http.Loopback.send` produces the exact same `Http.Response` | `profile_confidential` |
| `GET /u/<slug>/posts` and `GET /api/u/<slug>` read confidentiality, as for `GET /u/<slug>`: the same `Http.Response` across two states agreeing on `slug`'s posts and, for the API, whether `slug` has an account (the anonymous routes read no session) | `profile_posts_confidential`, `api_profile_confidential` |
| `GET /timeline` and `GET /api/timeline` read confidentiality: the same `Http.Response` across two states that agree, for the session the request's cookie names (the API: the member its token names), on that session's row (the API: that member's row), on the reader's follow rows and on the posts of the reader and of the accounts followed (`SameTimeline`, compared in stored order) — whatever every other account's rows hold, the stores faulting by one rule. The live read (`GET /`) has no such theorem | `timeline_confidential`, `api_timeline_confidential` |
| Whoever the browser's sessions let in, on any route, is the member and session the cookie names, and that session's row is stored, the member's, and live when the request arrived: a session logged out lets no kept cookie in, on `GET /u/<slug>` and `GET /login` as on the routes that need a log-in. Its live streams are ended and a new subscription refused (`Web.liveSessionQuery` as the router's `liveCheckSession`; tested, not proved). A store that fails the session read answers a page that needs no log-in as to no one | `browser_session_open` |

## What is checked

- `Tests/Service.lean`: requests as `Web.router` decides them, every way their steps interleave
  in `Check.Service.model`: two log-ins at once, and `Valid` at its bounds with crashes and store
  calls failed or not answered.
- `Tests/Main.lean`: `Find.Db` counterexample search over `RookeryDb` checking bounds,
  foreign keys, and API keys across every kind of command.
- `Tests/Web.lean`: pure `Http.Loopback` tests covering SSR, PRG `303` + `Flash` notices,
  HTMX fragments, live timeline tokens and expiry/idle checks, API Bearer auth, idempotency
  `seq`, keyset pagination, Argon2id rehash, CSRF, and `405`.
- `Tests/Live.lean`: live HTTP tests on `Site.serve` over Memory, SQLite (with `SIGKILL`
  restart), and PostgreSQL 16 (including v0.1 `/_lanes/live` SSE invalidation, cross-session
  watch-token denial, `SIGKILL` restart persistence, Argon2id cost-change rehash, 5-failure
  lockout + expiry, and a session logged out refused on a profile).
