# site

```bash
lake build --wfail
lake test
lake exe lanes dev
lake exe lanes routes
lake exe site 8080
lake exe site --export dist
lake exe lanesReach --app .
lake exe lanesReach --app . --receipt --write
lake exe site --env-example > .env.example
```

Run `lake build --wfail && lake test && lake exe lanes lint && lake exe lanesReach --app .` before
finishing.

Before writing a helper, search the API docs: <https://tacitresearch.github.io/lanes/Lanes.html>. The
`Lanes` page indexes the library's areas, `Lanes.Testing` and the services included, and each
module it lists says what it gives, when to use it, and what it replaces. A query, cookie, form, request or test
helper the library has is used from it, not written again here.

The site has no database: its posts are values in `Site/Web/Posts.lean` (`posts`), and it serves on
`Db.Choice.none`, with no `--memory` and no `DATABASE_URL`. Each file has one place: settings in
`Site/Config.lean`, the posts in `Site/Web/Posts.lean`, routes, views and handlers in
`Site/Web.lean`, the `App.Config` it is served with and the export in `Site/Serve.lean`, theorems
in `Proofs/`, and checks in `Tests/`.

A page is added in `Site/Web.lean`: its route in `Routes`, a constructor of `Here` (its link, its
path, its redirect and its response), its view, and its endpoint in `pages`, which both `router` and
`exportRouter` mount; `Here.all` lists it so that `--export` writes it. No proof names an
endpoint. The receipt lists the new route, so write it again.

Settings are environment variables read once at start (`setup` in `Site/Config.lean`), from the
process and from `.env`, where the process wins. `.env` is a filled-in copy of `.env.example` that
holds secrets, so it stays out of git (`.gitignore` lists it).

`SPEC.md` is what is proved of this application: its routes and the statements of its gated
theorems. `lanesReach --app .` fails when it is not what the build says, and `--receipt --write`
rewrites it: review its diff like code.
