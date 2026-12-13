# site

A store-less web application (`App.Spec.unit`, `Db.Choice.none`) with typed HTML routes,
AEAD-encrypted session-cookie preferences (`Auth.box` / `Auth.unbox?`), a content-hashed static
stylesheet (`Http.Endpoint.static`), and build-time static site export (`--export <dir>`).

```bash
cd examples/site
lake build                    # library, proofs, and executable
lake test                     # proofs, Loopback.ofUnit, live Choice.none server, and static export
lake exe site 8080            # serves immediately with no --memory and no DATABASE_URL
lake exe site --export dist   # writes static HTML pages and CSS asset into dist
```

## Modules

- `Site/Web.lean` — `SessionPrefs` encrypted via `Auth.box` / `Auth.unbox?`, `Http.Static.Asset`
  stylesheet, typed `Http.Router Unit String Db.NoCmd`, and `Site.Web.exportFiles`.
- `Site/Serve.lean` — `Site.Serve.appConfig` (`App.Spec.unit`), `Site.Serve.exportToDir`, and
  `Site.Serve.run`.
- `Main.lean` — reads the optional `SITE_COOKIE_KEY` (`Environment.key?`: at least 32 bytes of
  text) and runs `Site.Serve.run`. Unset, it signs with a key made at this start and says so on
  stderr: preference cookies end at restart and differ between replicas.
- `Proofs/Domain.lean` & `Proofs/Axioms.lean` — `Site.Web.prefs_roundtrip`,
  `Site.Web.router_enforces_csrf`, and `Site.Web.home_renders`.
- `Tests/Main.lean` — pure `Http.Loopback.ofUnit` tests, live `App.run` on `Db.Choice.none` with
  `[]` args, and `--export` static export verification.
