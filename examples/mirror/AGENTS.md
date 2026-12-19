# mirror

```bash
lake build --wfail
lake test
lake exe lanes routes
lake exe lanesReach --app .
lake exe lanesReach --app . --receipt --write
lake exe mirror --env-example > .env.example
```

Run `lake build --wfail && lake test && lake exe lanes lint && lake exe lanesReach --app .` before
finishing, and from the repository's root `python3 scripts/app_mutants.py mirror --jobs 4` after
changing the route, the memory or a theorem.

Before writing a helper, search the API docs: <https://tacitresearch.github.io/lanes/Lanes.html>. The
`Lanes` page indexes the library's areas, `Lanes.Testing` and the services included, and each
module it lists says what it gives, when to use it, and what it replaces. A cache, breaker, fake or
test helper the library has is used from it, not written again here.

The mirror has no database: it serves on `Db.Choice.none`, with no `--memory` and no
`DATABASE_URL`. What it keeps is process memory (`Mem`), each instance its own, lost at a restart:
its cache and its breaker, two stores of one memory (`Web.memory`) whose config is read at start
and passed to `App.Config`, `Http.Loopback` and `Check.Service.ofApp`. Each file has one place:
settings in `Mirror/Config.lean`, the route, the memory and the handler in `Mirror/Web.lean`, the
bucket as the model check runs it in `Mirror/Model.lean`, the `App.Config` it is served with and
the call to S3 in `Mirror/Serve.lean`, theorems in `Proofs/`, and checks in `Tests/`.

A test of the router runs it in `Loopback` against a fake of the bucket built from its model
(`Model.Rpc.Server.fake`), so a test answers only what the bucket may answer, and the bucket's state
carries from one call to the next.

Settings are environment variables read once at start (`setup` in `Mirror/Config.lean`), from the
process and from `.env`, where the process wins. `.env` is a filled-in copy of `.env.example` that
holds secrets, so it stays out of git (`.gitignore` lists it).

`SPEC.md` is what is proved of this application: its routes and the statements of its gated
theorems. `lanesReach --app .` fails when it is not what the build says, and `--receipt --write`
rewrites it: review its diff like code.
