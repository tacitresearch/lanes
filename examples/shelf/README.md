# shelf

A file shelf for a team. Members sign in with Google or GitHub (`OAuth.subRouter`), and only
the addresses `SHELF_MEMBERS` lists are members (`admits`). They upload files straight to S3 from
the browser (`S3.Post.form`), and download them by links S3 signs (`S3.presign`). Every member sees every file the store holds; only its uploader can delete it.
The shelf asks S3 whether it holds a file (`HandlerM.call`, a `HEAD`) before listing it. The
router checks every write's session, its CSRF token and its origin.

Lanes' API docs, <https://tacitresearch.github.io/lanes/Lanes.html>, document each library module this
application uses: search them before writing a helper.

```bash
cd examples/shelf
lake build --wfail    # the application, its proofs, and its tests
lake test             # the proofs built, Loopback and served tests, then the model check
LANES_REQUIRE=postgres ../../scripts/with-postgres lake test
SHELF_SESSION_KEY=$(openssl rand -hex 32) SHELF_OAUTH_KEY=$(openssl rand -hex 32) \
  S3_BUCKET=shelf AWS_ACCESS_KEY_ID=dev AWS_SECRET_ACCESS_KEY=dev lake exe shelf --memory 8080
```

The last line needs no outside service: the shelf starts on the store in memory, says that no one
can sign in until `SHELF_MEMBERS` is set, and its page offers a sign-in for each provider
configured (none until you set one, below). For a run that keeps its settings, copy `.env.example`
to `.env` and fill it in.

## Over HTTP

- `GET /`: signed out, a link to sign in with each provider. Signed in, every member's files
  the store holds, each with a link to its bytes and its size, and the member's own uploads not
  yet in the store; a Delete button on each of the member's own, a button that begins an upload,
  and one that signs out.
- `POST /files`: begins an upload (`ShelfCmd.begin`), pending until the store holds its file, and
  sends the member to its page (`303`). A full shelf (`SHELF_MAX_FILES` uploads, pending ones included)
  answers `409` until a member deletes a file or a pending upload expires: once its form has
  (`Config.upload_s`) and an hour's grace after it (`Config.prune_grace_s`), for an upload still on
  its way, a pruner takes it off (`prunePending`). A member who already holds `SHELF_MAX_PENDING`
  pending uploads (`Config.pendingMax`) is answered `429` until one is listed, deleted, or pruned.
  Lowering `SHELF_MAX_FILES` hides no file, but a shelf already over the new bound refuses uploads
  until enough files are gone; lowering `SHELF_MAX_PENDING` likewise refuses new uploads from a
  member already over the new bound until enough of their pending uploads are listed, deleted, or
  pruned.
- `GET /files/<id>`: the page of the member's pending upload, with the form that posts the file to
  S3 under `files/<id>`, within the size range of `Config.length`, good for `Config.upload_s` from
  when the upload was begun. Once that form has expired the page is `410`, saying to begin the
  upload again; any other id, a stored upload's or another member's, is `404`.
- `POST /files/<id>/uploaded`: `upload.js` posts it once S3 took the file. The shelf asks S3 for
  the file (`HEAD`) and lists it with the size S3 gave (`ShelfCmd.seen`, `303` to `/`). It answers
  `409` when S3 does not hold the file, or, without asking S3, when the member began no such
  upload or the upload is already stored, and `504` when S3 gave no answer, since S3 may hold it.
- `POST /files/<id>/delete`: takes the member's own file off the shelf and atomically enqueues an
  S3 `DELETE` job for `files/<id>` in the `deletes` outbox (`ShelfCmd.delete`, `303`); another
  member's is `403`. The job is scheduled at `max(now, begun + upload_s + prune_grace_s)`
  (`deleteDueMs`) so a late client S3 `POST` under an unexpired upload form cannot land after an
  immediate `DELETE` and leave orphaned bytes. The background worker (`deleteWorker`) sends S3
  `DELETE`, treating `200`, `204`, and `404` as success (`.ok`) and retrying transient failures up
  to `attempts_max` in `Config.jobs` (default 5 attempts, with exponential backoff from `backoff_ms`),
  after which the job ends in terminal `.failed` status.
- `POST /sign-out`: deletes the member's session row in `ShelfDb.sessions` (`ShelfCmd.closeSession`)
  and clears the session's cookie, immediately revoking any copy of that cookie.
- `GET /sign-in/<provider>` and `GET /sign-in/<provider>/callback`: the sign-in, which claims its
  one-time state in the database and, for a member, opens a revocable session row in
  `ShelfDb.sessions` (`ShelfCmd.openSession`) and sets the session's cookie sealing the session id
  and member (`sessionBox`) for a week. Session rows begun more than `session_s` ago, all ended, are
  pruned by the library's `Auth.Rows.Sessions.pruneTask`. An
  identity that is not a member is answered `403`, with no session row and no cookie (`signedIn`).
- `GET /style.css` and `GET /upload.js`.

A write with no session is sent to `/` (`303`); one with a wrong CSRF token or from another
origin is `403`. Refusals, the sign-in's included, and store faults are HTML pages; the router's
other errors (`400`, `413`) are in the format the client accepts.

## Environment

Read once at start by `setup` (`Shelf/Config.lean`), from the process's environment and `.env`,
where the process wins (`docs/DEPLOY.md`). The library's own variables (`LANES_ORIGIN`,
`LANES_HOST`, `DATABASE_URL` and the rest) are in `.env.example`, which is what
`lake exe shelf --env-example` prints. The shelf's own:

| Variable | Default | Purpose |
| --- | --- | --- |
| `SHELF_SESSION_KEY` | required | Key session cookies and form tokens are sealed with: at least 32 bytes of text |
| `SHELF_OAUTH_KEY` | required | Key the sign-in's state cookies are signed with: at least 32 bytes, not `SHELF_SESSION_KEY` |
| `SHELF_MAX_FILES` | `100` | Uploads on the shelf at once, begun or stored: from 1 to 10000 |
| `SHELF_MAX_PENDING` | `10` | Pending uploads one member may hold at once: from 1 to 10000 |
| `SHELF_MEMBERS` | none | Who may sign in, separated by commas: `name@example.com` for one verified address, `@example.com` for every verified address at that domain (not its subdomains) of an account the provider says the domain administers, letters in any case |
| `S3_BUCKET` | required | The bucket uploads go to |
| `S3_REGION` | `us-east-1` | Its region, for SigV4 signing |
| `S3_HOST` | `s3.us-east-1.amazonaws.com` | Its endpoint's host |
| `AWS_ACCESS_KEY_ID` | required | The access key forms, links, `HEAD`s and `DELETE`s are signed with |
| `AWS_SECRET_ACCESS_KEY` | required | Its secret |
| `GOOGLE_CLIENT_ID` / `GOOGLE_CLIENT_SECRET` | optional | Sign-in with Google; one without the other is refused at start |
| `GITHUB_CLIENT_ID` / `GITHUB_CLIENT_SECRET` | optional | Sign-in with GitHub; one without the other is refused at start |

`LANES_ORIGIN` is the origin the providers redirect to and the shelf takes writes from; the
cookies are `Secure` and `__Host-` when it is `https:`.

## What a run needs

- **Its members.** `SHELF_MEMBERS` lists who may sign in, by the email address their provider
  verified. A domain entry admits an address at the domain only from an account the provider says
  the domain administers (Google's `hd`, a Google Workspace account): a personal account can keep
  a verified work address after its holder has left, so a verified address alone is not enough.
  GitHub attests no domain, so its users are admitted by address entries only. Unset, the shelf starts, says on stderr that no one can sign in, and refuses every
  sign-in. Membership is checked when a member signs in: taking an address off the list keeps
  out its next sign-in, not a session already open until it is signed out or expires.
- **A provider to sign in with.** Set `GOOGLE_CLIENT_ID` and `GOOGLE_CLIENT_SECRET`, or the
  `GITHUB_` pair, for an OAuth app whose redirect URL is `<origin>/sign-in/<provider>/callback`
  (`google` or `github`). With neither, the shelf starts and its page offers no way in.
- **A bucket whose CORS rule takes the shelf's uploads.** `upload.js` posts the upload form to S3
  with `fetch`, from the shelf's origin. Without a rule like this one, with your origin, the
  browser refuses S3's answer and the page says `Failed to fetch`:

  ```json
  [{ "AllowedOrigins": ["https://shelf.example"], "AllowedMethods": ["POST"], "AllowedHeaders": ["*"] }]
  ```

  Downloads are links the browser follows, which need no rule.
- **S3 over HTTPS.** The endpoint is `S3_HOST` on port 443, with the bucket in the host name; no
  variable names another port, plain HTTP or the bucket in the path. The fake provider and the fake
  S3 of the test kit (`Lanes.Testing.OAuth.Fake`, and the one in `Lanes/Services/S3/Testing.lean`)
  run inside `lake test` only.
- **Revocable sessions.** Each sign-in stores a row in `sessions` (`Auth.Rows.Sessions`), checked
  on every request (`sessionUserQuery`). `POST /sign-out` deletes that row and clears the cookie,
  so any copy of the cookie is rejected immediately; session rows begun more than `session_s` ago
  are pruned by `Auth.Rows.Sessions.pruneTask`.

## What is proved and checked

Each theorem below is gated in `Proofs/Axioms.lean`. `python3 scripts/app_mutants.py shelf`, from
the repository's root, breaks each of the shelf's own with a mutant of the code it is about; the
router's route-agnostic `Shelf.Web.router_405_on_wrong_method` and the empty start
`Shelf.first_keeps` have none.

- **Members and sessions** (`Proofs/Domain.lean`, `Proofs/Web.lean`):
  - `Shelf.admits_iff`: a member is an identity whose provider verified its email address, which an
    entry of `SHELF_MEMBERS` admits, and no other; `Shelf.admits_nil`: with no entry, no one is;
    `Shelf.domain_needs_attestation`: a domain entry admits an address at the domain only from an
    account the provider says the domain administers.
  - `Shelf.Web.signedIn_refuses`: signing in as an identity that is not a member writes no session
    row and answers a page that sets no cookie; `Shelf.Web.signedIn_admits` and
    `Shelf.openSession_stores`: a member's sign-in opens a session row in `ShelfDb.sessions` under
    a fresh id and sets the cookie sealing the session id and member.
  - `Shelf.closeSession_commits`, `Shelf.closeSession_revokes`, `Shelf.Web.shelfAuth_session_open`,
    `Shelf.Web.signOut_closes_session`, `Shelf.Web.signOut_revokes_cookie`: every admitted request
    has an open, live session row in `ShelfDb.sessions`, and `POST /sign-out` deletes that row and
    clears the cookie so any copy of the cookie is rejected immediately.
  - `Shelf.pruneSessions_preserves`, `Shelf.pruneSessions_takes`, `Shelf.writes_prunes_sessions`:
    expired session rows are pruned by `writes` while preserving `ShelfInv`.
  - `Shelf.Web.memberOf_inj`: two identities are one member only when both their issuers and their
    subjects are equal.
- **Isolation** (`Proofs/Domain.lean`, `Proofs/Web.lean`):
  - `Shelf.commands_isolated`: no command changes an upload of a member it is not made as
    (`ShelfCmd.MadeAs`); the sign-in's claim and session commands change none.
  - `Shelf.Web.commands_as_caller`: every command the shelf's own routes issue for a request, past
    every answer a store may give a read (`RouteM.Answers`), comes from a verified session cookie
    (`shelfAuth`), is made as no one but that cookie's member, and closes no session other than
    that cookie's.
- **An id is one member's, the shelf holds at most `maxFiles` uploads, and each member at most
  `pendingMax` pending uploads** (`ShelfInv`: `OneOwner`, `Bounded`, and `PendingBounded`, with
  `Shelf.PendingBounded.of_member` for every member). Two uploads of one id are one member's, so a
  member's upload never names another's file in the bucket. `Shelf.cmd_preserves`,
  `Shelf.deleteWorker_preserves`, `Shelf.prunePending_preserves`, and
  `Shelf.pruneSessions_preserves`: every command, the S3 delete outbox worker, and every prune keep
  it. `Shelf.shelfInv_always`: every database the store reaches in SQL keeps it.
  `Shelf.shelfInv_served`: so does every state of the model check's requests through `Web.router`,
  prunes, and session opens, with crashes, failed and unanswered store calls, and any answer of S3.
  `Shelf.prunePending_takes`: the prune takes off exactly the pending uploads begun before its
  cutoff. `Shelf.writes_prunes_pending`: `writes` holds that prune, kept `pendingRetention_ms`.
  `Shelf.pendingPrune_spares`: no prune of `writes` run before an upload's form expires and the
  grace after it changes the upload. `Bounded` and `PendingBounded` are of the `maxFiles` and
  `pendingMax` the database has always run with.
- **What each command does** (`Proofs/Domain.lean`):
  - `Shelf.begin_full`, `Shelf.begin_tooManyPending`, `Shelf.begin_stores`: a `begin` on a full
    shelf answers `full` and writes nothing; with room on the shelf and at least `pendingMax`
    pending uploads of the member, it answers `tooManyPending` and writes nothing; below both
    bounds it stores the upload pending under an id no upload held and answers that id's form, or
    aborts because the id is taken.
  - `Shelf.seen_lists`, `Shelf.seen_refuses_already_stored`, `Shelf.seen_missing`,
    `Shelf.seen_unknown`: a `seen` stores the size S3 gave on the member's pending upload and
    answers `listed`; when the upload is already stored, S3 does not hold the file, or the member
    has no such upload, it answers `notSeen` and writes nothing.
  - `Shelf.delete_removes`, `Shelf.delete_queues_object_delete`, `Shelf.delete_queues_fresh`,
    `Shelf.delete_refused`, `Shelf.cmd_deletes_grew`: a `delete` removes the member's upload and
    atomically enqueues a pending S3 `DELETE` job decoding to `DeleteJob.mk file` for its object
    key (`deleteKey`) in `ShelfDb.deletesQueue`, scheduled at `deleteDueMs` (after form expiry +
    grace); for an id the member has no upload under it answers `refused` with every upload and
    the delete outbox as they were; and every web command only grows `ShelfDb.deletesQueue`.
  - `Shelf.listed_stored`: every file the page lists is one S3 said it holds, or the member's
    own.
  - `Shelf.claimOAuthState_once`: a sign-in's state is claimed once, on any database, leaving the
    uploads as they were; `Shelf.claimOAuthState_replay`: a claimed state is refused on every later
    claim (the library's `Auth.Rows.OAuthStates.claim_once`).
- **The router** (`Proofs/Web.lean`):
  - `Shelf.Web.router_routesDisjoint`: no two routes answer one request.
  - `Shelf.Web.router_enforces_csrf`: a write from another origin, or with a session and no form
    token that checks against it, is answered without a query, a transaction or a call.
  - `Shelf.Web.router_requires_session`: so is a write with no session.
  - `Shelf.Web.router_405_on_wrong_method`: a method a path does not take is answered `405`.
  - `Shelf.Web.home_shows`: a member's page is the files `listed` reads.
- **The object store** (`Proofs/Service.lean`, `Shelf/Model.lean`):
  - `Shelf.listed_held_sent`: composed with `Outside.ObjectStore.server` (browser uploads through
    the signed form modelled as `granted` puts, `POST /files/<id>/uploaded` as `head` requests,
    alongside outside `put`s and `delete`s, crashes, store faults and unanswered calls), every
    upload the shelf records with a size was answered `present` by a `head`, so a `put` was sent
    under its key (`Outside.ObjectStore.HeldSent`). This does not claim every listed file is still
    in the bucket: an outside `delete` can remove it after `head`.
- **Checked** (`Tests/Main.lean`, `Tests/Service.lean`, `Proofs/Checked.lean`): the model check
  runs a member's upload (`granted` put), listing (`head`), and delete, another member's delete,
  prunes, and an outside bucket delete through `Web.router` composed with
  `Outside.ObjectStore.server` (`Shelf/Model.lean`), witnessing that an upload is listed when put
  and head succeed (and stays listed after an outside delete) and catching seeded bugs that delete
  anyone's file or list a file without a `head` check. Pure `Loopback` tests cover every route's
  answers, and a served test runs the whole flow, an identity that is not a member refused, against
  the test kit's fake OIDC provider and fake S3, in memory and on PostgreSQL, the prunes of
  `writes` included.
