# site

A blog with no database. Its posts are values in the program, its pages are served by a Lanes
router on `Db.Choice.none` (`App.Writes.unit`: no `--memory` and no `DATABASE_URL`), and the same
pages are written to disk by `--export <dir>` for a static host. The theme a reader picks is kept
in an encrypted cookie: a `lanes_data` value sealed with `Auth.Box`, a `__Host-` cookie over HTTPS.

```bash
cd examples/site
lake build                    # the site, its proofs, its tests and its executable
lake test                     # proofs, the router in Loopback, the served site, and the export
lake exe site 8080            # serves at once, with no database
lake exe site --export dist   # writes each page, 404.html and the stylesheet into a new or empty dist
```

## Settings

`site` reads the variables every Lanes binary reads (`LANES_ORIGIN`, `LANES_HOST` and the rest,
`docs/DEPLOY.md`) and one of its own:

| Variable | Default | What it is |
| --- | --- | --- |
| `SITE_COOKIE_KEY` | a key made at each start | The key preference cookies are sealed under: at least 32 bytes of text. Unset, a reader's theme is forgotten at each restart and differs between replicas, and `site` says so on stderr. |

`lake exe site --env-example` prints them all (`.env.example`); a copy filled in as `.env` is read
beside the process's environment, where the process wins.

## Modules

- `Site/Config.lean`: `Site.Setup` and its reader, `Site.setup`.
- `Site/Web.lean`: the posts, `Site.Web.Here` (each page by its route: its link, its redirect and
  its response), the theme cookie (`Site.Web.prefsBox`, `Site.Web.readPrefs`,
  `Site.Web.writePrefsCookie`), the pages (`Site.Web.pages`) mounted in `Site.Web.router` and in
  `Site.Web.exportRouter` (the static host's: no theme form, default preferences), and
  `Site.Web.exportFiles`, the bytes `exportRouter` serves at each of `Site.Web.exportTargets`.
- `Site/Serve.lean`: `Site.Serve.app`, the `App.Config` a `Setup` gives, and
  `Site.Serve.exportToDir`, which refuses a directory that is not empty, so no page of an earlier
  export is left in it.
- `Main.lean`: `--export <dir>` runs `exportToDir`; otherwise `Environment.load Site.setup`, then
  `App.run (Serve.app …)`.
- `Proofs/Web.lean`: `Site.Web.router_routesDisjoint` and `Site.Web.exportRouter_routesDisjoint`
  (no two routes answer one request), `Site.Web.router_enforces_csrf` (a write from another
  origin runs no handler), `Site.Web.router_405_on_wrong_method`, `Site.Web.home_renders`
  (`GET /` with a cookie the site sealed renders the home page in that theme), and
  `Site.Web.theme_toggles` (the theme handler answers the cookie of the other theme on the
  redirect back to the form's page).
- `Tests/Main.lean`: the router in `Http.Loopback.ofUnit`, the site served by `App.run` with no
  arguments, and `--export`: each file it writes has the bytes `exportRouter` serves at its
  path, and each page is the server's without its theme form.
