# site

A blog with no database. Its posts are values in the program, its pages are served by a Lanes
router on `Db.Choice.none` (`App.Writes.unit`: no `--memory` and no `DATABASE_URL`), and the same
pages are written to disk by `--export <dir>` for a static host. The theme a reader picks is kept
in an encrypted cookie: a `lanes_data` value in a `SealedCookie`, a `__Host-` cookie over HTTPS.

Lanes' API docs, <https://tacitresearch.github.io/lanes/Lanes.html>, document each library module this
application uses: search them before writing a helper.

```bash
# The proofs, the router, the served site, and the export:
lake test
# Serve http://127.0.0.1:8080, with no database:
lake exe site 8080
# Write each page, 404.html and the stylesheet into dist, which must be new or empty:
lake exe site --export dist
```

`lake exe lanes dev` serves it and builds and serves it again when a file changes. `AGENTS.md`
lists the rest of the commands.

## Settings

`site` reads the variables every Lanes binary reads but the database's (`LANES_ORIGIN`,
`LANES_HOST` and the rest; `docs/DEPLOY.md` in Lanes) and one of its own:

| Variable | Default | What it is |
| --- | --- | --- |
| `SITE_COOKIE_KEY` | a key made at each start | The key preference cookies are sealed under: at least 32 bytes of text. Unset, a reader's theme is forgotten at each restart and differs between replicas, and `site` says so on stderr. |

`lake exe site --env-example` prints them all (`.env.example`); a copy filled in as `.env` is read
beside the process's environment, where the process wins.

## What is proved

`SPEC.md` holds the statement of each theorem, written from the build. In short:

- No two routes answer one request, of the server's router (`Site.Web.router_routesDisjoint`)
  or of the static host's that `--export` writes (`Site.Web.exportRouter_routesDisjoint`).
- A write from another origin runs no handler (`Site.Web.router_enforces_csrf`), and a method a
  path does not allow is answered `405` (`Site.Web.router_405_on_wrong_method`).
- The home page is in the theme the reader's cookie carries (`Site.Web.home_shows`).
- The theme form answers the redirect back to its page with a cookie that a later request reads
  as the other theme, until it expires (`Site.Web.theme_toggles`).

`TRUST.md` lists the code of this application outside the proofs: none yet.
