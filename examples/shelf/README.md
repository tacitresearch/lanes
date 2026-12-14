# shelf

A cloud SaaS file shelf with OAuth/OIDC sign-in (`OAuth.subRouter`), direct-to-S3 presigned POST
uploads and presigned GET downloads (`S3.Post.form`, `S3.presign`), and in-route modelled
external calls (`HandlerM.call` for S3 `HEAD` and OAuth token exchange), served through
`App.run` with router-enforced `AuthScheme`, `Access.required`, CSRF, and security headers.

```bash
cd examples/shelf
lake build            # the application, proofs, and tests
lake test             # model checks, ownership proof gate, Loopback, and live fake-OIDC/S3 tests
cp .env.example .env  # then set the two keys to `openssl rand -base64 32` each, and AWS_SECRET_ACCESS_KEY
lake exe shelf --memory 8080
```

## Over HTTP

- `GET /` — renders the sign-in links when signed out, or the authenticated member's uploaded
  files with presigned S3 download links and a direct-to-S3 upload form.
- `GET /sign-in/<provider>` and `GET /sign-in/<provider>/callback` (`OAuth.beginRoute`,
  `OAuth.callbackRoute`) — mounted via `OAuth.subRouter`, binding browser state cookies, claiming one-time `oauth_states` rows in
  `ShelfDb`, exchanging authorization codes via modelled `OAuth.Call`, and setting the signed
  session cookie.
- `POST /files` — allocates a file row (`ShelfCmd.begin`) and returns a direct-to-S3 presigned POST
  form bound to `files/<id>` and the configured byte-length range.
- `POST /files/<id>/uploaded` — checks S3 via an in-route `HandlerM.call` (`HEAD`), records the
  observed object size (`ShelfCmd.seen`) only when S3 confirms it exists, and redirects to `/`.
- `POST /files/<id>/delete` — deletes the file row only for its uploader (`ShelfCmd.delete`).
- `GET /style.css` and `GET /upload.js` — the stylesheet and the script that posts the upload form
  to S3 (`assets/`).

## Environment

Read once at start by `setup`, from the process's environment and `.env`, where the process wins
(`docs/DEPLOY.md`); `.env.example` is what `lake exe shelf --env-example` prints.

| Variable | Default | Purpose |
| --- | --- | --- |
| `SHELF_SESSION_KEY` | required | Signing key for session cookies and CSRF tokens: at least 32 bytes of text |
| `SHELF_OAUTH_KEY` | required | Signing key for OAuth callback state cookies: at least 32 bytes of text, not the same as `SHELF_SESSION_KEY` (`Environment.distinct`) |
| `S3_BUCKET` | `shelf` | S3 bucket for uploaded objects |
| `S3_REGION` | `us-east-1` | S3 region for SigV4 signing |
| `S3_HOST` | `s3.us-east-1.amazonaws.com` | S3 endpoint host |
| `AWS_ACCESS_KEY_ID` | `dev` | S3 access key ID |
| `AWS_SECRET_ACCESS_KEY` | required | S3 secret access key |
| `LANES_ORIGIN` | `http://<host>:<port>` as served | Public origin: OAuth redirect URLs, same-origin checks, and `Secure` cookies when `https:` (`Setup.boot`, `App.publicOrigin`) |
| `GOOGLE_CLIENT_ID` / `GOOGLE_CLIENT_SECRET` | optional | Enables Google OIDC sign-in; one without the other is refused at start (`Environment.pairOrNeither`) |
| `GITHUB_CLIENT_ID` / `GITHUB_CLIENT_SECRET` | optional | Enables GitHub OAuth sign-in; one without the other is refused at start (`Environment.pairOrNeither`) |

## What a run needs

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
  S3 of the test kit (`Lanes.Testing.OAuth.Fake`, and the one in `Lanes/Services/S3/Testing.lean`) run inside `lake test`
  only.

## What is proved and checked

- **Proved (`Proofs/Domain.lean`, `Proofs/Axioms.lean`):**
  - `Shelf.only_uploader_deletes` — no command changes an upload row of a member it is not made as (`ShelfCmd.MadeAs`); the sign-in's claim changes none.
  - `Shelf.commands_as_caller` — every command the shelf's own routes issue (all but the sign-in's) for a request signed in as a member, past every answer a store may give a read (`RouteM.Answers`), is made as that member (`ShelfCmd.OnlyAs`): the member `only_uploader_deletes` speaks of is the caller, not one the request names.
  - `Shelf.claimOAuthState_preserves_uploads` — OAuth callback state claiming leaves `uploads` untouched.
  - `Shelf.keyed_always` — every upload row is keyed by `(owner, id)` in every stored state, so in every state `Shelf.writes` reaches. It is a fact of every stored table (`Lanes.Db.TableRef.keyed_of_stores`), not of shelf's commands.
  - `Shelf.begin_full`, `Shelf.begin_stores` — a `begin` on a full shelf answers `full` and writes nothing; below `maxFiles` it stores the upload unseen under the id drawn, which no upload of any member held, so the file it names in the bucket (`files/<id>`) is no other upload's, and answers that id's form, or aborts because the id is taken.
  - `Shelf.seen_lists`, `Shelf.seen_unknown` — a `seen` stores the size the store gave on the member's upload and answers `listed`; for an id the member has no upload under it answers `notSeen` and writes nothing.
  - `Shelf.delete_removes`, `Shelf.delete_refused` — a `delete` removes the member's upload and answers `deleted`; for an id the member has no upload under it answers `refused` with every upload as it was.
  - `Shelf.list_seen` — every upload on the shelf a member sees (`Shelf.listed`) has a size.
  - `Shelf.claimOAuthState_once` — claiming a sign-in state that is stored answers `false` and writes nothing; one that is not is stored and answers `true`.
  - `Shelf.router_routesDisjoint` — no two routes in `Shelf.router` shadow each other.
- **Model-checked & tested (`Tests/Main.lean`):**
  - `Check.Service` checks ownership and upload invariants on the real `Shelf.cmdHandler` (and verifies a seeded cross-user delete bug is caught).
  - `Setup.boot` builds the redirect URLs, the settings and the cookies' `Secure` for the origin the arguments and `LANES_ORIGIN` give (port 9000 redirects to port 9000), and a short key is refused.
  - End-to-end live HTTP test against the test kit's fake OIDC provider and fake S3 server.
