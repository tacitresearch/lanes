# site

A store-less web application (`App.Writes.unit`, `Db.Choice.none`) with typed HTML routes,
AEAD-encrypted session-cookie preferences (a `lanes_data` value sealed with `Auth.Box`), a
content-hashed static stylesheet (`Http.Endpoint.static`), and build-time static site export
(`--export <dir>`).

```bash
cd examples/site
lake build                    # library, proofs, and executable
lake test                     # proofs, Loopback.ofUnit, live Choice.none server, and export parity
lake exe site 8080            # serves immediately with no --memory and no DATABASE_URL
lake exe site --export dist   # writes static HTML pages, 404.html and the CSS asset into a new or empty dist
```

`.env.example` lists the variables `site` reads (`lake exe site --env-example`); copied to `.env`,
it is read beside the process's environment, where the process wins (`docs/DEPLOY.md`).

## Modules

- `Site/Web.lean` — `SessionPrefs`, a `lanes_data` structure sealed in its cookie with
  `Site.Web.prefsBox` (`Auth.Box`), whose round trip is the library's (`Auth.Box.unbox?_box`),
  the `Http.Static.Asset` stylesheet, the pages (`Site.Web.pages`) mounted in `Site.Web.router` and in
  `Site.Web.exportRouter`, the static host's router (no theme form, default preferences), and
  `Site.Web.exportFiles`, which takes each page's bytes, and the unknown post's page for
  `404.html`, from `exportRouter` through `Http.Loopback`.
- `Site/Serve.lean` — `Site.Serve.appConfig` (`App.Writes.unit`) and `Site.Serve.exportToDir`, which
  refuses a directory that is not empty, so no page of an earlier export is left in it.
- `Main.lean` — `--export <dir>` runs `Site.Serve.exportToDir`; otherwise it reads `App.envReader`
  and the optional `SITE_COOKIE_KEY` (`Environment.key?`: at least 32 bytes of text) with one
  reader and runs `App.run`. Unset, it
  signs with a key made at this start and says so on stderr: preference cookies end at restart
  and differ between replicas.
- `Proofs/Domain.lean` & `Proofs/Axioms.lean` — `Site.Web.router_enforces_csrf`,
  `Site.Web.home_renders`, and `Site.Web.exportRouter_routesDisjoint`.
- `Tests/Main.lean` — pure `Http.Loopback.ofUnit` tests, live `App.run` on `Db.Choice.none` with
  `[]` args, and `--export`: each file it writes, `404.html` included, has the bytes
  `exportRouter` serves at its path, and each page is the one `Site.Web.router` serves there
  without its theme form and footer.

`SPEC.md` lists the store in memory, live routes and the jobs worker in its section 6 though the
site has no database: `App.run` links them for every application, and the receipt reads what
`main` links, not what a run takes. Two of them do run here: a store-less app still takes
`--memory`, and `App.run` starts the live machine at every start.
