# shelf

```bash
lake build --wfail
lake test
LANES_REQUIRE=postgres ../../scripts/with-postgres lake test
lake exe lanes routes
lake exe lanesReach --app .
lake exe lanesReach --app . --receipt --write
lake exe shelf --env-example > .env.example
```

Run `lake build --wfail && lake test && lake exe lanes lint && lake exe lanesReach --app .` before
finishing, and from the repository's root `python3 scripts/app_mutants.py shelf --jobs 4` after
changing a command, a route or a theorem.

Before writing a helper, search the API docs: <https://tacitresearch.github.io/lanes/Lanes.html>. The
`Lanes` page indexes the library's areas, `Lanes.Testing` and the services included, and each
module it lists says what it gives, when to use it, and what it replaces. A query, cookie, form, request or test
helper the library has is used from it, not written again here.

Each file has one place: the limits and the environment's reader in `Shelf/Config.lean`, tables
and the types they hold in `Shelf/Schema.lean`, migrations in `Shelf/Migrations.lean`, queries,
transactions and commands in `Shelf/Domain.lean`, routes, views and the router in
`Shelf/Web.lean`, the application as the model check runs it in `Shelf/Model.lean`, what `main`
builds and the outside calls performed in `Shelf/Serve.lean`, theorems in `Proofs/`, and checks
in `Tests/`.

A member is an identity's issuer and subject (`memberOf`), made only by a sign-in that `admits`
lets in (`signedIn`); a session's cookie seals it (`sessionBox`). A write takes the member from
`r.me`, never from the request, so `commands_as_caller` stays proved. Every write's outcome is
answered by one table, `Said` (`Said.outcome`, `Said.response`). A test makes each request from its route (`Routes.delete.request file () …`) in a
`Http.Loopback.session`.

Settings are environment variables read once at start, from the process and from `.env` (a
filled-in copy of `.env.example`, gitignored), where the process wins. `SPEC.md` is what is proved
of this application; `lanesReach --app .` fails when it is not what the build says.
